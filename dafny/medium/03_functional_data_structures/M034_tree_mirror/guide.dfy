/* Guide for M034 (Tree mirror).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M034_tree_mirror/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M034` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no mirror, no in-order, no reversal).
Assumed: Dafny basics (datatypes, recursive functions, lemmas, `requires`/`ensures`, sequences).
*/
module M034Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A generic binary tree: T is a type parameter, so BTree<int>, BTree<bool>, ... are all trees.
  datatype BTree<T> = Tip | Bin(lo: BTree<T>, key: T, hi: BTree<T>)

  // Tips(t) = how many Tip leaves t has.
  function Tips<T>(t: BTree<T>): nat {
    match t
    case Tip => 1
    case Bin(a, _, b) => Tips(a) + Tips(b)
  }

  // Post(t) = the keys in postorder: the lo subtree, then the hi subtree, then the key.
  function Post<T>(t: BTree<T>): seq<T> {
    match t
    case Tip => []
    case Bin(a, k, b) => Post(a) + Post(b) + [k]
  }

  // Neg(t) = the same shape with every key negated: a function that builds a new tree.
  function Neg(t: BTree<int>): BTree<int> {
    match t
    case Tip => Tip
    case Bin(a, k, b) => Bin(Neg(a), -k, Neg(b))
  }

  // NegS(s) = s with every element negated. Like RevSeq in the exercise, it peels off the FIRST
  // element: NegS(s) is defined from s[0] and NegS(s[1..]).
  function NegS(s: seq<int>): seq<int> {
    if |s| == 0 then [] else [-s[0]] + NegS(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · structural induction: `match t` in a lemma, and a call of the lemma on each subtree.
  // The match changes the GOAL LIST: one goal per constructor, and in the Bin case the context
  // knows t == Bin(a, k, b), so Tips(t) and Post(t) unfold one level by themselves. Each call
  // changes the CONTEXT: the lemma's ensures at that subtree becomes known (the induction
  // hypothesis). `{:induction false}` stops Dafny from adding those hypotheses by itself, so
  // the calls are what proves it.
  lemma {:induction false} R1_tips<T>(t: BTree<T>)
    ensures Tips(t) == |Post(t)| + 1
  {
    match t
    case Tip =>
    case Bin(a, k, b) =>
      // ? assert Post(t) == Post(a) + Post(b) + [k];
      // ? assert Tips(a) == |Post(a)| + 1;
      R1_tips(a);   // ◀ R1
      R1_tips(b);   // ◀ R1
  }

  // Without `{:induction false}`, Dafny tries induction by itself and proves this one with an
  // empty body. With it, the empty body fails.
  // ? lemma R1_auto<T>(t: BTree<T>) ensures Tips(t) == |Post(t)| + 1 { }
  // ? lemma {:induction false} R1_none<T>(t: BTree<T>) ensures Tips(t) == |Post(t)| + 1 { }

  // A function by match (one result per constructor) can be tested on a concrete tree: the
  // verifier unfolds it all the way.
  lemma R1_example()
  {
    // ? assert Post(Bin(Bin(Tip, 1, Tip), 2, Tip)) == [1, 2];
    // ? assert Post(Bin(Bin(Tip, 1, Tip), 2, Tip)) == [2, 1];
    // ? assert Neg(Bin(Tip, 3, Tip)) == Bin(Tip, -3, Tip);
  }

  // R2 · the head and tail of a concatenation. NegS(s + t) unfolds by itself to (s + t)[0] and
  // NegS((s + t)[1..]). To turn that into a statement about s[1..] + t, the verifier needs
  // `(s + t)[1..] == s[1..] + t`, which it does not see by itself: the assert changes the CONTEXT
  // by comparing the two sequences element by element (extensionality). When s is empty, the same
  // holds for `s + t == t`.
  lemma R2_tail(s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures NegS(s + t) == [-s[0]] + NegS(s[1..] + t)
  {
    // ? assert (s + t)[0] == s[0];
    // ? assert NegS(s + t) == [-s[0]] + NegS((s + t)[1..]);
    assert (s + t)[1..] == s[1..] + t;   // ◀ R2
  }

  lemma R2_empty(s: seq<int>, t: seq<int>)
    requires |s| == 0
    ensures NegS(s + t) == NegS(t)
  {
    // ? assert |s + t| == |t|;
    assert s + t == t;                   // ◀ R2
  }

  // R3 · induction on a sequence: a call of the lemma on s[1..] changes the CONTEXT: the ensures
  // for the shorter sequence becomes known. Dafny proves termination by itself (|s[1..]| < |s|).
  lemma {:induction false} R3_len(s: seq<int>)
    ensures |NegS(s)| == |s|
  {
    if |s| > 0 {
      // ? assert NegS(s) == [-s[0]] + NegS(s[1..]);
      // ? assert |NegS(s[1..])| == |s[1..]|;
      R3_len(s[1..]);                    // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 on a function that builds a tree: negating twice gives the tree back.
  //   Bin case: Neg(Neg(t)) unfolds two levels by itself, to a Bin built from Neg(Neg(a)) and
  //   Neg(Neg(b)); the hypothesis on each subtree finishes it.
  lemma {:induction false} W1_negneg(t: BTree<int>)
    ensures Neg(Neg(t)) == t
  {
    match t
    case Tip =>
    case Bin(a, k, b) =>
      // ? assert Neg(Neg(t)) == Bin(Neg(Neg(a)), k, Neg(Neg(b)));
      W1_negneg(a);                      // ◀ W1
      W1_negneg(b);                      // ◀ W1
  }

  // W2 · R2 + R3: NegS of a concatenation, by induction on the first sequence.
  //   s empty:     the concatenation is just t (R2);
  //   s nonempty:  the tail of the concatenation is s[1..] + t (R2), then the lemma on s[1..] (R3).
  lemma {:induction false} W2_concat(s: seq<int>, t: seq<int>)
    ensures NegS(s + t) == NegS(s) + NegS(t)
  {
    if |s| == 0 {
      assert s + t == t;                 // ◀ W2
    } else {
      assert (s + t)[1..] == s[1..] + t; // ◀ W2
      W2_concat(s[1..], t);              // ◀ W2
    }
  }

  // W3 · R1 + W2: a tree function and a sequence function meet. Post(Neg(t)) == NegS(Post(t)).
  //   Bin case: the hypothesis on each subtree (R1); then split NegS of
  //   Post(a) + Post(b) + [k] with W2 twice. `+` groups to the left, so that is
  //   (Post(a) + Post(b)) + [k]: split at [k] first, then inside the first part.
  lemma {:induction false} W3_post(t: BTree<int>)
    ensures Post(Neg(t)) == NegS(Post(t))
  {
    match t
    case Tip =>
    case Bin(a, k, b) =>
      // ? assert Post(t) == (Post(a) + Post(b)) + [k];
      // ? assert (Post(a) + Post(b)) + [k] == Post(a) + (Post(b) + [k]);
      W3_post(a);                        // ◀ W3
      W3_post(b);                        // ◀ W3
      W2_concat(Post(a) + Post(b), [k]); // ◀ W3
      W2_concat(Post(a), Post(b));       // ◀ W3
      // ? assert NegS([k]) == [-k];
  }
}
