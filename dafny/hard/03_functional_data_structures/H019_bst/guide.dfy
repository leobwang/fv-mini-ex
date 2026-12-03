/* Guide for H019 (Binary search tree).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/03_functional_data_structures/H019_bst/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H019` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a max-heap and its preorder, no
search tree, no in-order traversal).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `match`, sets and sequences).
*/
module H019Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // T is a binary tree of ints. Elems(t) is the set of its values. It is a `ghost function`:
  // usable in `requires`, `ensures`, asserts and lemmas, but not in a compiled body.
  datatype T = Tip | Br(left: T, val: int, right: T)

  ghost function Elems(t: T): set<int>
  {
    match t
    case Tip => {}
    case Br(l, v, r) => {v} + Elems(l) + Elems(r)
  }

  // Heap(t): a max-heap. Every value below a node is <= the node's value (duplicates allowed).
  ghost predicate Heap(t: T)
  {
    match t
    case Tip => true
    case Br(l, v, r) =>
      Heap(l) && Heap(r) &&
      (forall y :: y in Elems(l) ==> y <= v) &&
      (forall y :: y in Elems(r) ==> y <= v)
  }

  // Mirror swaps left and right everywhere. Flat is the PREORDER: the node, then left, then right;
  // like Elems, it is a `ghost function`.
  function Mirror(t: T): T
  {
    match t
    case Tip => Tip
    case Br(l, v, r) => Br(Mirror(r), v, Mirror(l))
  }

  ghost function Flat(t: T): seq<int>
  {
    match t
    case Tip => []
    case Br(l, v, r) => [v] + Flat(l) + Flat(r)
  }

  // ==== Part R ===============================================================================

  // R1 · an invariant as `requires` of a recursive function changes the CONTEXT. In the branch
  // `case Br(l, v, r)` the verifier unfolds Heap(t) one level: Heap(l), Heap(r) and the bounds on
  // Elems(l) and Elems(r) are known. So the recursive calls' `requires` hold, and a subtree that
  // cannot hold x can be skipped: here, when x > v, x is in neither subtree. Elems is ghost, so
  // the body `x in Elems(t)` is rejected ("a call to a ghost function is allowed only in
  // specification contexts"): R1_Has has to walk the tree.
  function R1_Has(t: T, x: int): bool
    requires Heap(t)             // ◀ R1
    ensures R1_Has(t, x) <==> x in Elems(t)
  {
    match t
    case Tip => false
    case Br(l, v, r) =>
      // ? assert Heap(l) && Heap(r);
      if x > v then
        // ? assert x !in Elems(l) && x !in Elems(r);
        false
      else x == v || R1_Has(l, x) || R1_Has(r, x)
  }

  // R2 · rebuilding the path, `Br(F(l, ..), v, r)`, changes the GOAL LIST: the invariant of the
  // new node must be proved from what the recursive call's `ensures` say about F(l, ..), and only
  // that. Here Heap(new node) needs "every value of R2_Ins(l, v) is <= x", which follows only
  // from the set equation. An `ensures` about the CONTENTS is what makes the invariant provable.
  function R2_Ins(t: T, x: int): T
    requires Heap(t)
    ensures Heap(R2_Ins(t, x))
    ensures Elems(R2_Ins(t, x)) == Elems(t) + {x}     // ◀ R2
  {
    match t
    case Tip => Br(Tip, x, Tip)
    case Br(l, v, r) =>
      if x > v then
        // ? assert Elems(R2_Ins(l, v)) == Elems(l) + {v};
        Br(R2_Ins(l, v), x, r)
      else Br(R2_Ins(l, x), v, r)
  }

  // R3 · a tuple result `function F(..): (A, B)` changes the GOAL LIST: its `ensures` speak about
  // F(..).0 and F(..).1, and a caller unpacks it with `var (q, r) := F(..); e`. The caller knows
  // q and r ONLY through F's `ensures` (the body of a recursive F is not unfolded far enough). So
  // an `ensures` must be as strong as the strongest thing a caller needs: LastDigit needs r < b.
  function R3_DivMod(a: nat, b: nat): (nat, nat)
    requires b > 0
    ensures R3_DivMod(a, b).0 * b + R3_DivMod(a, b).1 == a
    ensures R3_DivMod(a, b).1 < b                     // ◀ R3
  {
    if a < b then (0, a)
    else
      var (q, r) := R3_DivMod(a - b, b);
      // ? assert q * b + r == a - b;
      (q + 1, r)
  }

  function R3_LastDigit(a: nat): nat
    ensures R3_LastDigit(a) < 10
  {
    var (q, r) := R3_DivMod(a, 10);
    // ? assert q * 10 + r == a;
    r
  }

  // R4 · structural induction: `match t` and a lemma call on each subtree changes the CONTEXT. In
  // the branch `case Br(l, v, r)`, the call R4_MirrorElems(l) adds the lemma's `ensures` for l
  // (the induction hypothesis), and the same for r. Dafny often does this by itself; the
  // attribute {:induction false} turns that off, so the calls are what proves the lemma here.
  lemma {:induction false} R4_MirrorElems(t: T)
    ensures Elems(Mirror(t)) == Elems(t)
  {
    match t
    case Tip =>
    case Br(l, v, r) =>
      // ? assert Elems(Mirror(l)) == Elems(l);
      R4_MirrorElems(l);         // ◀ R4
      R4_MirrorElems(r);         // ◀ R4
  }

  // R5 · asserting a middle fact, `assert e in E;`, changes the CONTEXT. Two `forall` facts chain
  // only when the verifier has the term that links them: "x in a ==> x in E" and "y in E ==> y > 0"
  // say nothing about (a + b)[i] until `(a + b)[i] in E` is written down. The assert names that
  // term; it is proved from the first fact and then fires the second.
  lemma R5_bridge(a: seq<int>, b: seq<int>, E: set<int>, i: int)
    requires forall x :: x in a ==> x in E
    requires forall y :: y in E ==> y > 0
    requires 0 <= i < |a|
    ensures (a + b)[i] > 0
  {
    // ? assert (a + b)[i] == a[i];
    assert (a + b)[i] in E;      // ◀ R5
  }

  // R6 · shifting an index into a concatenation, `assert s[i] == Flat(r)[i - n - 1];`, changes
  // the CONTEXT. With s = [v] + Flat(l) + Flat(r) and n = |Flat(l)|, position i of s with i > n is
  // position i - n - 1 of Flat(r). A fact about Flat(r) at an index (here the requires) applies
  // only after the shifted term is written down. Inside a `forall i | .. ensures .. { }`
  // statement, the step is made for every i at once. (The probe, asserted in place of the step,
  // also verifies: proving the membership makes the verifier find the index itself. The shift
  // is the direct step, since the hypothesis is about positions.)
  lemma R6_shift(l: T, v: int, r: T)
    requires forall p :: 0 <= p < |Flat(r)| ==> Flat(r)[p] > 0
    ensures forall i :: 1 + |Flat(l)| <= i < |Flat(Br(l, v, r))| ==> Flat(Br(l, v, r))[i] > 0
  {
    var s := Flat(Br(l, v, r));
    var n := |Flat(l)|;
    forall i | n < i < |s| ensures s[i] > 0 {
      // ? assert s[i] in Flat(r);
      assert s[i] == Flat(r)[i - n - 1];   // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: pop a max-heap. TakeTop returns the top value and the rest of the heap; it
  // promotes the larger child's top along one path (R2's rebuilding). DropTop, its caller, knows
  // the rest only through TakeTop's `ensures` (R3): Heap(rest), and which values the rest kept.
  function W1_TakeTop(t: T): (int, T)
    requires Heap(t) && t != Tip
    ensures W1_TakeTop(t).0 == t.val
    ensures Heap(W1_TakeTop(t).1)                               // ◀ W1
    ensures Elems(W1_TakeTop(t).1) <= Elems(t)
    ensures Elems(t) - {t.val} <= Elems(W1_TakeTop(t).1)        // ◀ W1
  {
    match t
    case Br(l, v, r) =>
      if l == Tip then (v, r)
      else if r == Tip then (v, l)
      else if l.val >= r.val then
        var (a, l') := W1_TakeTop(l);
        (v, Br(l', a, r))
      else
        var (b, r') := W1_TakeTop(r);
        (v, Br(l, b, r'))
  }

  function W1_DropTop(t: T): T
    requires Heap(t) && t != Tip
    ensures Heap(W1_DropTop(t))
    ensures Elems(t) - {t.val} <= Elems(W1_DropTop(t))
  {
    var (m, u) := W1_TakeTop(t);
    // ? assert m == t.val;
    u
  }

  // W2 · R4 + R6: every position of the preorder holds a value of the tree.
  //   induction: the lemma for l and for r (R4);
  //   a forall statement over the positions of s = Flat(t), split by where i falls:
  //   i == 0 (the node), 0 < i <= n (inside Flat(l)), i > n (inside Flat(r), shifted: R6).
  lemma {:induction false} W2_FlatIn(t: T)
    ensures forall i :: 0 <= i < |Flat(t)| ==> Flat(t)[i] in Elems(t)
  {
    match t
    case Tip =>
    case Br(l, v, r) =>
      W2_FlatIn(l);                                     // ◀ W2
      W2_FlatIn(r);                                     // ◀ W2
      var s := Flat(t);
      var n := |Flat(l)|;
      forall i | 0 <= i < |s| ensures s[i] in Elems(t) {
        if 0 < i <= n {
          // ? assert s[i] == Flat(l)[i - 1];
        } else if i > n {
          assert s[i] == Flat(r)[i - n - 1];            // ◀ W2
        }
      }
  }

  // W3 · W2 + R6: in the preorder of a heap, the first value is the largest.
  //   W2 for both subtrees supplies "every position holds a value of that subtree";
  //   per position: i == 0 is the node itself; inside Flat(r) the index is shifted (R6); then
  //   Heap's bound on Elems(l) or Elems(r) applies. W2 states membership in Elems at an index, so
  //   no R5 step is needed here (probe it).
  lemma W3_HeapFirst(t: T)
    requires Heap(t)
    ensures forall i :: 0 <= i < |Flat(t)| ==> Flat(t)[i] <= Flat(t)[0]
  {
    match t
    case Tip =>
    case Br(l, v, r) =>
      W2_FlatIn(l);                                     // ◀ W3
      W2_FlatIn(r);                                     // ◀ W3
      var s := Flat(t);
      var n := |Flat(l)|;
      forall i | 0 <= i < |s| ensures s[i] <= s[0] {
        if 0 < i <= n {
          // ? assert s[i] in Elems(l);
        } else if i > n {
          assert s[i] == Flat(r)[i - n - 1];            // ◀ W3
          // ? assert s[i] in Elems(r);
        }
      }
  }
}
