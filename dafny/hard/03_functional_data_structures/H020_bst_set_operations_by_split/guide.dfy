/* Guide for H020 (Join-based set operations on BSTs).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/03_functional_data_structures/H020_bst_set_operations_by_split/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H020` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a max-heap, no search tree, no
split of a tree).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `match`, sets and set operators).
*/
module H020Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // BT is a binary tree of ints and Vals(t) the set of its values (a ghost function). AtMost(t, b)
  // says every value of t is <= b, by RECURSION on t: it is not written as a quantifier over
  // Vals(t). Heap(t) is a max-heap built from it: below every node, all values are <= the node's.
  datatype BT = Tip | Bin(lo: BT, val: int, hi: BT)

  ghost function Vals(t: BT): set<int>
  {
    match t
    case Tip => {}
    case Bin(lo, v, hi) => {v} + Vals(lo) + Vals(hi)
  }

  ghost predicate AtMost(t: BT, b: int)
  {
    match t
    case Tip => true
    case Bin(lo, v, hi) => v <= b && AtMost(lo, b) && AtMost(hi, b)
  }

  ghost predicate Heap(t: BT)
  {
    match t
    case Tip => true
    case Bin(lo, v, hi) => Heap(lo) && Heap(hi) && AtMost(lo, v) && AtMost(hi, v)
  }

  // ==== Part R ===============================================================================

  // R1 · a bridge lemma between a recursive predicate and a quantifier changes the CONTEXT for
  // every caller: AtMost(t, b) and "every x in Vals(t) is <= b" say the same thing, but the
  // verifier never turns one into the other by itself (the probe in R2). The lemma states both
  // directions, one `ensures` each. The proof is an induction on t: the lemma on lo and on hi.
  // In the direction from the quantifier to AtMost, the root needs v <= b, and the quantifier
  // gives that only at a term `v in Vals(t)`: the assert writes the term down. Dafny's automatic
  // induction proves that second direction for lo and hi with no call; the two calls are needed
  // for the first direction only (with {:induction false} on the lemma, both directions need them).
  lemma R1_AtMostOk(t: BT, b: int)
    ensures AtMost(t, b) ==> forall x :: x in Vals(t) ==> x <= b
    ensures (forall x :: x in Vals(t) ==> x <= b) ==> AtMost(t, b)
  {
    match t
    case Tip =>
    case Bin(lo, v, hi) =>
      R1_AtMostOk(lo, b);     // ◀ R1
      R1_AtMostOk(hi, b);     // ◀ R1
      assert v in Vals(t);    // ◀ R1
  }

  // R2 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT: L's `ensures` at x
  // are known while e is checked, and while the function's own `ensures` are proved for the value
  // e. Here Heap(Bin(t, v, Tip)) needs AtMost(t, v), and the `requires` says the same thing as a
  // quantifier over Vals(t). (A lemma call cannot go in an `ensures`, only in the body.)
  function R2_Crown(t: BT, v: int): BT
    requires Heap(t)
    requires forall x :: x in Vals(t) ==> x <= v
    ensures Heap(R2_Crown(t, v))
  {
    // ? assert AtMost(t, v);
    R1_AtMostOk(t, v);        // ◀ R2
    Bin(t, v, Tip)
  }

  // R3 · a three-part result `function F(..): (A, bool, B)` changes the GOAL LIST: its `ensures`
  // speak about F(..).0, F(..).1 and F(..).2, and a caller unpacks it with
  // `var (a, f, b) := F(..); e`, writing `_` for a part it does not use. The caller knows the
  // parts ONLY through F's `ensures`, so each part needs one. A set comprehension
  // `set x | x in S && x < k` is a convenient `ensures` for a part: membership in it is known
  // element by element, in both directions, and so is a subset fact, with no step (the probes).
  ghost function R3_Cut(t: BT, k: int): (set<int>, bool, set<int>)
    ensures R3_Cut(t, k).0 == set x | x in Vals(t) && x < k     // ◀ R3
    ensures R3_Cut(t, k).1 <==> k in Vals(t)
    ensures R3_Cut(t, k).2 == set x | x in Vals(t) && x > k
  {
    match t
    case Tip => ({}, false, {})
    case Bin(lo, v, hi) =>
      var (a1, f1, b1) := R3_Cut(lo, k);
      var (a2, f2, b2) := R3_Cut(hi, k);
      (a1 + a2 + (if v < k then {v} else {}), f1 || f2 || v == k, b1 + b2 + (if v > k then {v} else {}))
  }

  ghost function R3_Low(t: BT, k: int): set<int>
    ensures forall x :: x in R3_Low(t, k) ==> x in Vals(t) && x < k
  {
    var (a, _, _) := R3_Cut(t, k);
    // ? assert forall x :: x in Vals(t) && x < k ==> x in a;
    // ? assert a <= Vals(t);
    a
  }

  // R4 · the default termination measure of a function on two trees changes the GOAL LIST:
  // without a `decreases` clause, Dafny compares the parameters in order, lexicographically.
  // A recursive call is accepted when the FIRST parameter gets structurally smaller, whatever
  // the second one is. Here the tree that shrinks, t, is the second parameter, and the first
  // one grows (Bin(acc, v, Tip)), so the default fails: `decreases t` names the right measure.
  // With the shrinking tree first, as in R4_PourFirst, no clause is needed.
  function R4_Pour(acc: BT, t: BT): BT
    decreases t               // ◀ R4
  {
    match t
    case Tip => acc
    case Bin(lo, v, hi) => R4_Pour(R4_Pour(Bin(acc, v, Tip), lo), hi)
  }

  function R4_PourFirst(t: BT, acc: BT): BT
  {
    match t
    case Tip => acc
    case Bin(lo, v, hi) => R4_PourFirst(hi, R4_PourFirst(lo, Bin(acc, v, Tip)))
  }

  // R5 · asserting a pivot, `assert t.val in Vals(t);`, changes the CONTEXT. A `requires` over
  // PAIRS, "x in Vals(t) and y in Vals(u) give x < y", is used only at terms that match both
  // memberships. To learn that every value of u is above the single value t.val, the verifier
  // needs the term `t.val in Vals(t)`; it does not unfold Vals(t) to find it. Once written down,
  // the pair fact fires at (t.val, y) for every y in Vals(u).
  lemma R5_Pivot(t: BT, u: BT)
    requires t.Bin?
    requires forall x, y :: x in Vals(t) && y in Vals(u) ==> x < y
    ensures forall y :: y in Vals(u) ==> t.val < y
  {
    // ? assert forall y :: y in Vals(u) ==> t.val < y;
    assert t.val in Vals(t);  // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: rebuild a heap with its two subtrees swapped, all the way down.
  //   out:  R1 on hi and on lo turns AtMost(hi, v) and AtMost(lo, v), which Heap(t) gives, into
  //         quantifiers over Vals(hi) and Vals(lo);
  //   in:   R1 on the two new subtrees turns those quantifiers back into AtMost, through the
  //         recursive calls' `ensures` about Vals.
  //   Every call sits in the function body, before the node it is about (R2).
  function W1_Flip(t: BT): BT
    requires Heap(t)
    ensures Heap(W1_Flip(t))
    ensures Vals(W1_Flip(t)) == Vals(t)
  {
    match t
    case Tip => Tip
    case Bin(lo, v, hi) =>
      var a := W1_Flip(hi);
      var c := W1_Flip(lo);
      // ? assert AtMost(a, v);
      R1_AtMostOk(hi, v);     // ◀ W1
      R1_AtMostOk(lo, v);     // ◀ W1
      R1_AtMostOk(a, v);      // ◀ W1
      R1_AtMostOk(c, v);      // ◀ W1
      Bin(a, v, c)
  }

  // W2 · R5 + R1 + R2: hang a heap u, whose values are all <= every value of t, below the right
  // side of t. The recursive call's `requires` and the new right subtree's AtMost both need
  // "every value of u is <= v", which is the pair `requires` at the pivot v (R5). Then R1 takes
  // AtMost out of hi and puts it back into the new subtree h.
  function W2_Hang(t: BT, u: BT): BT
    requires Heap(t) && Heap(u)
    requires forall x, y :: x in Vals(t) && y in Vals(u) ==> y <= x
    ensures Heap(W2_Hang(t, u))
    ensures Vals(W2_Hang(t, u)) == Vals(t) + Vals(u)
  {
    match t
    case Tip => u
    case Bin(lo, v, hi) =>
      assert v in Vals(t);    // ◀ W2
      R1_AtMostOk(hi, v);     // ◀ W2
      var h := W2_Hang(hi, u);
      R1_AtMostOk(h, v);      // ◀ W2
      Bin(lo, v, h)
  }
}
