/* Guide for H054 (Expression compiler).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/08_languages_compilers_automata/H054_expression_compiler/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H054` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no expressions, no stack machine).
Assumed: Dafny basics (datatypes, recursive functions, lemmas, `requires`/`ensures`, sequences).
*/
module H054Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A binary tree with an int at every node.
  datatype Tree = Leaf | Node(l: Tree, v: int, r: Tree)

  // Flatten(t) = the node values in order: left subtree, the node, right subtree.
  function Flatten(t: Tree): seq<int> {
    match t
    case Leaf => []
    case Node(l, v, r) => Flatten(l) + [v] + Flatten(r)
  }

  // Size(t) = the number of nodes; TreeSum(t) = the sum of the node values.
  function Size(t: Tree): nat {
    match t
    case Leaf => 0
    case Node(l, _, r) => Size(l) + 1 + Size(r)
  }

  function TreeSum(t: Tree): int {
    match t
    case Leaf => 0
    case Node(l, v, r) => TreeSum(l) + v + TreeSum(r)
  }

  // TAcc(t, acc) walks the tree left to right, carrying a running total acc: acc is passed into
  // the left subtree, and what comes out (plus v) is passed into the right subtree.
  function TAcc(t: Tree, acc: int): int {
    match t
    case Leaf => acc
    case Node(l, v, r) => TAcc(r, TAcc(l, acc) + v)
  }

  // On sequences, both functions peel off the FIRST element.
  // CountPos(s) = how many elements of s are positive.
  function CountPos(s: seq<int>): nat {
    if |s| == 0 then 0 else (if s[0] > 0 then 1 else 0) + CountPos(s[1..])
  }

  // Sum(s) = the sum of s; SumAcc(s, acc) adds the elements to a running total acc, one by one.
  function Sum(s: seq<int>): int {
    if |s| == 0 then 0 else s[0] + Sum(s[1..])
  }

  function SumAcc(s: seq<int>, acc: int): int {
    if |s| == 0 then acc else SumAcc(s[1..], acc + s[0])
  }

  // ==== Part R ===============================================================================

  // R1 · structural induction: `match t` in a lemma, and a call of the lemma on each subtree.
  // Each call changes the CONTEXT: the lemma's ensures at that subtree becomes known (the
  // induction hypothesis). In each case the function unfolds one level by itself: in the Node
  // case, Flatten(t) is Flatten(l) + [v] + Flatten(r). `{:induction false}` stops Dafny from
  // adding the hypotheses by itself, so the calls are what proves it.
  lemma {:induction false} R1_len(t: Tree)
    ensures |Flatten(t)| == Size(t)
  {
    match t
    case Leaf =>
    case Node(l, v, r) =>
      // ? assert Flatten(t) == Flatten(l) + [v] + Flatten(r);
      // ? assert |Flatten(l)| == Size(l);
      R1_len(l);                // ◀ R1
      R1_len(r);                // ◀ R1
  }

  // A function by match can be tested on a concrete value: the verifier unfolds it all the way.
  lemma R1_example()
  {
    // ? assert Flatten(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == [1, 2];
    // ? assert Flatten(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == [2, 1];
  }

  // R2 · induction on a sequence: a call of the lemma on s[1..] changes the CONTEXT: the ensures
  // for the shorter sequence becomes known. Dafny proves termination by itself (|s[1..]| < |s|).
  lemma {:induction false} R2_bound(s: seq<int>)
    ensures CountPos(s) <= |s|
  {
    if |s| > 0 {
      // ? assert CountPos(s) == (if s[0] > 0 then 1 else 0) + CountPos(s[1..]);
      R2_bound(s[1..]);         // ◀ R2
    }
  }

  // R3 · the head and tail of a concatenation. CountPos(s + t) unfolds to (s + t)[0] and
  // CountPos((s + t)[1..]). To turn that into a statement about s[1..] + t, the verifier needs
  // `(s + t)[1..] == s[1..] + t`, which it does not see by itself: the assert changes the CONTEXT
  // by comparing the two sequences element by element (extensionality). When s is empty, the same
  // holds for `s + t == t`.
  lemma R3_tail(s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures CountPos(s + t) == (if s[0] > 0 then 1 else 0) + CountPos(s[1..] + t)
  {
    // ? assert (s + t)[0] == s[0];
    assert (s + t)[1..] == s[1..] + t;   // ◀ R3
  }

  lemma R3_empty(s: seq<int>, t: seq<int>)
    requires |s| == 0
    ensures CountPos(s + t) == CountPos(t)
  {
    assert s + t == t;                   // ◀ R3
  }

  // R4 · generalizing the induction hypothesis. SumAcc(s, 0) == Sum(s) cannot be proved by
  // induction as stated: SumAcc(s, 0) unfolds to SumAcc(s[1..], s[0]), a call at accumulator
  // s[0], while the hypothesis is about accumulator 0. Prove the statement for EVERY accumulator;
  // the recursive call then uses it at the new one. The particular case is one call of the
  // general lemma, which changes the CONTEXT.
  lemma {:induction false} R4_general(s: seq<int>, acc: int)
    ensures SumAcc(s, acc) == acc + Sum(s)
  {
    if |s| > 0 {
      // ? assert SumAcc(s, acc) == SumAcc(s[1..], acc + s[0]);
      R4_general(s[1..], acc + s[0]);   // ◀ R4
    }
  }

  lemma R4_zero(s: seq<int>)
    ensures SumAcc(s, 0) == Sum(s)
  {
    R4_general(s, 0);                   // ◀ R4
  }

  // What the acc = 0 statement would give as its induction hypothesis is not enough.
  lemma R4_weak(s: seq<int>)
    requires |s| > 0
    requires SumAcc(s[1..], 0) == Sum(s[1..])
  {
    // ? assert SumAcc(s, 0) == Sum(s);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: CountPos distributes over concatenation, by induction on |s|.
  //   s empty: the R3 step for `s + t == t`;
  //   s nonempty: the R3 step for the tail, then the lemma on s[1..] (R2).
  lemma {:induction false} W1_append(s: seq<int>, t: seq<int>)
    ensures CountPos(s + t) == CountPos(s) + CountPos(t)
  {
    if |s| == 0 {
      assert s + t == t;                   // ◀ W1
    } else {
      assert (s + t)[1..] == s[1..] + t;   // ◀ W1
      W1_append(s[1..], t);                // ◀ W1
    }
  }

  // W2 · W1 twice. `s + [x] + t` is parsed as `(s + [x]) + t`: split there (W1 with the pieces
  // s + [x] and t), and split s + [x] (W1 with s and [x]).
  lemma W2_three(s: seq<int>, x: int, t: seq<int>)
    ensures CountPos(s + [x] + t) == CountPos(s) + (if x > 0 then 1 else 0) + CountPos(t)
  {
    W1_append(s + [x], t);                 // ◀ W2
    W1_append(s, [x]);                     // ◀ W2
    // ? assert (s + [x] + t)[..|s|] == s;
  }

  // W3 · R1 + R4: TAcc(t, 0) == TreeSum(t). The general statement for every accumulator, by
  // structural induction; in the Node case the two hypotheses are used at DIFFERENT accumulators:
  // acc for the left subtree, and what the left walk returns (plus v) for the right subtree.
  lemma {:induction false} W3_general(t: Tree, acc: int)
    ensures TAcc(t, acc) == acc + TreeSum(t)
  {
    match t
    case Leaf =>
    case Node(l, v, r) =>
      // ? assert TAcc(t, acc) == TAcc(r, TAcc(l, acc) + v);
      W3_general(l, acc);                  // ◀ W3
      W3_general(r, TAcc(l, acc) + v);     // ◀ W3
  }

  lemma W3_zero(t: Tree)
    ensures TAcc(t, 0) == TreeSum(t)
  {
    W3_general(t, 0);                      // ◀ W3
  }
}
