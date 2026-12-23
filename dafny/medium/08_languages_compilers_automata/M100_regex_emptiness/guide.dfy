/* Guide for M100 (Is a regular expression empty?).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M100_regex_emptiness/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M100` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a tree that spells its keys in
  order: a node has three fields and its word has a middle element, and one bad key blocks the
  whole tree; the exercise has six constructors, two of them binary).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences
  and slices).
*/
module M100Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Words of characters. CountR(w) counts the 'R's in w. Cut(w, a, b) says w can be cut in two,
  // w == w[..i] + w[i..], with a 'R's in the front part and b in the back part.
  function CountR(w: seq<char>): nat {
    if |w| == 0 then 0 else (if w[0] == 'R' then 1 else 0) + CountR(w[1..])
  }

  predicate Cut(w: seq<char>, a: nat, b: nat) {
    exists i :: 0 <= i <= |w| && CountR(w[..i]) == a && CountR(w[i..]) == b
  }

  // Counting the 'R's of a concatenation adds the counts (proved here; R2 calls it).
  lemma {:induction false} CountRAppend(u: seq<char>, v: seq<char>)
    ensures CountR(u + v) == CountR(u) + CountR(v)
  {
    if |u| > 0 {
      assert (u + v)[1..] == u[1..] + v;
      CountRAppend(u[1..], v);
    } else {
      assert u + v == v;
    }
  }

  // Binary trees with an integer key at every node.
  datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

  // ==== Part R ===============================================================================

  // R1 · `requires` on a recursive function changes the GOAL LIST: every application must prove
  // it at its own argument, the function's recursive calls included. In return the body may
  // assume it, so a `match` may leave out a constructor that the requires rules out: here there
  // is no case for Leaf, and Dafny checks that the case cannot occur. R1_Leftmost(t) is the key
  // of t's leftmost node. The step is the guard in front of the recursive call: when l is a
  // Leaf the answer is k, so the call R1_Leftmost(l) is reached only when l.Node? holds, which
  // is its requires. The second probe calls the function on r, where nothing proves it.
  function R1_Leftmost(t: Tree): int
    requires t.Node?
  {
    match t
    case Node(l, k, r) =>
      // ? assert t.Node?;
      // ? var bad := R1_Leftmost(r);
      if l.Leaf? then k else   // ◀ R1
      R1_Leftmost(l)
  }

  // R2 · `forall i | R(i) ensures Q(i) { … }` (a forall statement) changes the CONTEXT: its body
  // proves Q(i) for an arbitrary i, and may call a lemma at i; afterwards `forall i :: R(i) ==>
  // Q(i)` is known. A goal "no cut works", !Cut(w, a, b), is a negated exists, so it is such a
  // forall: every cut point i fails. Here the two parts of any cut hold CountR(w) 'R's between
  // them, so when a + b != CountR(w) no cut has a in front and b behind. In the body, the first
  // step makes w[..i] + w[i..] and w the same term (extensionality), so CountRAppend at the two
  // parts speaks about CountR(w).
  lemma R2_NoCut(w: seq<char>, a: nat, b: nat)
    requires a + b != CountR(w)
    ensures !Cut(w, a, b)
  {
    // ? assert forall i :: 0 <= i <= |w| ==> CountR(w[..i]) + CountR(w[i..]) == CountR(w);
    forall i | 0 <= i <= |w|
      ensures CountR(w[..i]) + CountR(w[i..]) == CountR(w)
    {
      assert w[..i] + w[i..] == w;    // ◀ R2
      CountRAppend(w[..i], w[i..]);   // ◀ R2
    }
  }

  // R3 · an `assert` that mentions the witness changes the CONTEXT of an exists goal. To prove
  // Cut(u + v, …) the verifier needs a cut point, and it never invents one: it tries only terms
  // already in the proof. The assert below mentions (u + v)[..|u|], the front part at i = |u|;
  // with that term present, the exists is proved (Dafny knows the slice equals u by itself).
  lemma R3_CutAt(u: seq<char>, v: seq<char>)
    ensures Cut(u + v, CountR(u), CountR(v))
  {
    // ? assert Cut(u + v, CountR(u), CountR(v));
    assert (u + v)[..|u|] == u;   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // Spells(t, w): the word w lists t's keys in order: Leaf spells only the empty word, and
  // Node(l, k, r) spells a word that has k at some position i, with l spelling the part before i
  // and r the part after it. A negative key blocks its node: a blocked node spells nothing.
  // Blocked(t) says some key of t is negative. InOrder(t) lists t's keys in order.
  predicate Spells(t: Tree, w: seq<int>)
    decreases t
  {
    match t
    case Leaf => w == []
    case Node(l, k, r) =>
      0 <= k && exists i :: 0 <= i < |w| && w[i] == k && Spells(l, w[..i]) && Spells(r, w[i + 1..])
  }

  function Blocked(t: Tree): bool {
    match t
    case Leaf => false
    case Node(l, k, r) => k < 0 || Blocked(l) || Blocked(r)
  }

  function InOrder(t: Tree): seq<int> {
    match t
    case Leaf => []
    case Node(l, k, r) => InOrder(l) + [k] + InOrder(r)
  }

  // W1 · R1 + R2 + recursive calls: a blocked tree spells nothing. Structural induction with
  // {:induction false}, so each induction hypothesis is a call. The requires rules out Leaf
  // (R1). In a Node with a key >= 0, a child is blocked; every position i fails (R2), and the
  // body calls the lemma on the blocked child, at the part of w that child would have to spell.
  // Each call must prove the lemma's requires for that child: the `if` supplies it.
  lemma {:induction false} W1_BlockedSpellsNothing(t: Tree, w: seq<int>)
    requires Blocked(t)
    ensures !Spells(t, w)
  {
    match t
    case Node(l, k, r) =>
      if 0 <= k {
        forall i | 0 <= i < |w|
          ensures !(Spells(l, w[..i]) && Spells(r, w[i + 1..]))
        {
          if Blocked(l) {
            W1_BlockedSpellsNothing(l, w[..i]);       // ◀ W1
          } else {
            W1_BlockedSpellsNothing(r, w[i + 1..]);   // ◀ W1
          }
        }
      }
  }

  // W2 · R3 + recursive calls: an unblocked tree spells its in-order word. The two calls give
  // Spells for each child's word; the goal is then an exists over positions, and the assert
  // mentions the part before the middle key, at i = |u| (R3). The requires of each call holds
  // because !Blocked(t) gives !Blocked(l) and !Blocked(r).
  lemma {:induction false} W2_InOrderSpelled(t: Tree)
    requires !Blocked(t)
    ensures Spells(t, InOrder(t))
  {
    match t
    case Leaf =>
    case Node(l, k, r) =>
      W2_InOrderSpelled(l);   // ◀ W2
      W2_InOrderSpelled(r);   // ◀ W2
      var u, v := InOrder(l), InOrder(r);
      // ? assert Spells(l, u) && Spells(r, v);
      assert (u + [k] + v)[..|u|] == u;   // ◀ W2
  }
}
