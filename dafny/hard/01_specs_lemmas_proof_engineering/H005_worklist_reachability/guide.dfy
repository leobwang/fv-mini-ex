/* Guide for H005 (Worklist reachability: a cardinality measure).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/01_specs_lemmas_proof_engineering/H005_worklist_reachability/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H005` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no map, no path,
  no reachability).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` and `for` loops with
invariants, sets with `+`, `-`, `*`, `<=`, `in`, `var x :| P(x);`, sequences with `+`, `[..k]`
and `|s|`, and the `forall x | P(x) ensures Q(x) { … }` statement).
*/
module H005Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sets of nats, |X| the number of elements of a finite set X. Predicates, each defined in
  // the entry that uses it:
  //   R4_Holds(S, xs)     every element of the sequence xs is in S.
  //   W2_Covers(A, S)     S contains A and the double 2 * x of every x in A.
  //   R6_Chain(s, a, b)   s is a nonempty sequence from a to b, each element twice the one before.
  //   R6_Linked(a, b)     some chain runs from a to b (an exists).
  //   R8_Big(S, K)        S contains every element of K that is at least 10.
  //   W3_Up(S, K)         S contains 1 and the double of each of its elements whose double is in K.

  // ==== Part R ===============================================================================

  // R1 · a decomposition equation `assert B == X + Y;` (X and Y disjoint) changes the CONTEXT.
  // The verifier knows the cardinality laws of +, - and * (|X + Y| == |X| + |Y| for disjoint X
  // and Y, |A - B| == |A| - |A * B|, …), but it applies them only to set terms that occur in the
  // proof. "A subset is no bigger" is not one of the laws. Writing the bigger set as a disjoint
  // union brings the right terms in: here A == (A * B) + (A - B), so |A| == |A * B| + |A - B|,
  // and |A - B| >= 0 does the rest.
  lemma R1_InterLe(A: set<nat>, B: set<nat>)
    ensures |A * B| <= |A|
  {
    assert A == (A * B) + (A - B);   // ◀ R1
    // ? assert |A| == |A * B| + |A - B|;
  }

  // R2 · the same move for a STRICT increase changes the CONTEXT. A + C need not be a disjoint
  // union (C may overlap A), so its cardinality law says little. Rewrite it as A plus the part
  // of C that is new, C - A, which is disjoint from A. That part is not empty (some element of C
  // is missing from A), so it has at least one element.
  lemma R2_Grow(A: set<nat>, C: set<nat>)
    requires !(C <= A)
    ensures |A| < |A + C|
  {
    // ? assert |C - A| >= 1;
    assert A + C == A + (C - A);     // ◀ R2
    // ? assert |A + C| == |A| + |C - A|;
  }

  // R3 · `decreases |K| - |R|` on a loop changes the GOAL LIST: at the end of every pass, the
  // measure must be smaller than at the start of the pass AND the int measure must be >= 0. With
  // R growing inside a fixed set K, the second goal is |R| <= |K|, which the verifier does not
  // get from R <= K (R1). Here the decrease is automatic: adding one new element x adds 1 to |R|.
  method R3_Fill(K: set<nat>) returns (R: set<nat>)
    ensures R == K
  {
    R := {};
    while R != K
      invariant R <= K
      decreases |K| - |R|
    {
      // ? assert |R| <= |K|;
      assert K == R + (K - R);       // ◀ R3
      // ? assert |R| < |K|;
      var x :| x in K && x !in R;
      R := R + {x};
    }
  }

  // R4 · an invariant over ALL sets, `invariant forall S :: P(S) ==> R <= S`, changes the GOAL
  // LIST like any invariant: true at the start (R is empty here), kept by every pass, and known
  // after the loop. It is how a loop proves "R is the least set with property P": each pass adds
  // only elements that every set with P must contain. Placeholder: R4_Holds(S, xs) says S holds
  // every element of xs.
  predicate R4_Holds(S: set<nat>, xs: seq<nat>) { forall i :: 0 <= i < |xs| ==> xs[i] in S }

  method R4_Collect(xs: seq<nat>) returns (R: set<nat>)
    ensures forall S :: R4_Holds(S, xs) ==> R <= S
  {
    R := {};
    for i := 0 to |xs|
      invariant forall S :: R4_Holds(S, xs) ==> R <= S   // ◀ R4
    {
      // ? assert forall S :: R4_Holds(S, xs) ==> xs[i] in S;
      R := R + {xs[i]};
    }
  }

  // R5 · an invariant about the PROCESSED part of a worklist changes the GOAL LIST. A loop that
  // takes elements x out of a worklist w (starting from w == A) has processed exactly A - w. The
  // invariant says the job is done for every processed element; when w is empty, A - w is all
  // of A, so the invariant becomes the postcondition.
  method R5_Doubles(A: set<nat>) returns (D: set<nat>)
    ensures forall x :: x in A ==> 2 * x in D
  {
    D := {};
    var w := A;
    while w != {}
      invariant w <= A
      invariant forall x :: x in A - w ==> 2 * x in D   // ◀ R5
      decreases |w|
    {
      var x :| x in w;
      // ? assert x in A - w;
      D := D + {2 * x};
      w := w - {x};
      // ? assert x in A - w && 2 * x in D;
    }
  }

  // R6 · a predicate defined by `exists`: a WITNESS assert changes the CONTEXT. To use
  // `exists s :: P(s)`, pick one with `var s :| P(s);` (give the type when Dafny would infer a
  // wider one: here `seq<nat>`, not `seq<int>`). To prove it, the verifier needs a term to
  // try: `assert P(t);` for a concrete t puts it in the context, and the exists follows.
  ghost predicate R6_Chain(s: seq<nat>, a: nat, b: nat) {
    |s| > 0 && s[0] == a && s[|s| - 1] == b && forall i :: 0 <= i < |s| - 1 ==> s[i + 1] == 2 * s[i]
  }

  ghost predicate R6_Linked(a: nat, b: nat) { exists s :: R6_Chain(s, a, b) }

  lemma R6_Twice(a: nat, b: nat)
    requires R6_Linked(a, b)
    ensures R6_Linked(a, 2 * b)
  {
    var s: seq<nat> :| R6_Chain(s, a, b);
    // ? assert R6_Linked(a, 2 * b);
    assert R6_Chain(s + [2 * b], a, 2 * b);   // ◀ R6
  }

  // R7 · induction on a sequence, as a recursive lemma call on the sequence minus its last
  // element, changes the CONTEXT: the call is the induction hypothesis for the shorter
  // sequence. Dafny proves the shorter chain's facts from the longer one by itself, and the
  // call terminates because the sequence gets shorter. `{:induction false}` turns off Dafny's
  // automatic induction, so the call is needed.
  lemma {:induction false} R7_Grows(s: seq<nat>, a: nat, b: nat)
    requires R6_Chain(s, a, b)
    ensures a <= b
  {
    if |s| > 1 {
      // ? assert a <= s[|s| - 2];
      R7_Grows(s[..|s| - 1], a, s[|s| - 2]);   // ◀ R7
      // ? assert s[|s| - 2] >= a;
    }
  }

  // R8 · using a hypothesis over ALL sets, `forall S :: P(S) ==> R <= S`, on one set changes
  // the CONTEXT. Build the set you want (a set comprehension `set x | x in K && Q(x)`, finite
  // because it lies inside K), then mention it in a term the hypothesis can match, P(B) or
  // R <= B: only then does the verifier instantiate the hypothesis at B.
  predicate R8_Big(S: set<nat>, K: set<nat>) { forall x :: x in K && x >= 10 ==> x in S }

  lemma R8_AllBig(K: set<nat>, R: set<nat>)
    requires forall S :: R8_Big(S, K) ==> R <= S
    ensures forall x :: x in R ==> x >= 10
  {
    ghost var B := set x | x in K && x >= 10;
    // ? assert forall x :: x in R ==> x in B;
    assert R8_Big(B, K);   // ◀ R8
    // ? assert R <= B;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: fill K in batches. Each pass picks x in K that is not yet in R, and adds
  // x and x + 1 (when x + 1 is in K). The measure is |K| - |R|.
  //   bounded below: |R| <= |K|, from the decomposition of K at the start of the pass (R1, R3);
  //   decrease: R grows by the batch, which may overlap R. Save R in a ghost variable R0 at the
  //   start of the pass; at the end, write R as R0 plus its new part (R2).
  method W1_Batches(K: set<nat>) returns (R: set<nat>)
    ensures R == K
  {
    R := {};
    while R != K
      invariant R <= K
      decreases |K| - |R|
    {
      ghost var R0 := R;
      assert K == R + (K - R);           // ◀ W1
      var x :| x in K && x !in R;
      R := R + ({x, x + 1} * K);
      // ? assert |R0| < |R|;
      assert R == R0 + (R - R0);         // ◀ W1
    }
  }

  // W2 · R4 + R5: D is the least set that contains A and the double of every element of A
  // (W2_Covers). A worklist w runs over A:
  //   the processed part A - w has its doubles in D (R5);
  //   D is inside every covering set S (R4): it starts as A, and adds only doubles of
  //   elements of A, which S contains too.
  predicate W2_Covers(A: set<nat>, S: set<nat>) { A <= S && forall x :: x in A ==> 2 * x in S }

  method W2_Image(A: set<nat>) returns (D: set<nat>)
    ensures W2_Covers(A, D)
    ensures forall S :: W2_Covers(A, S) ==> D <= S
  {
    D := A;
    var w := A;
    while w != {}
      invariant w <= A <= D
      invariant forall x :: x in A - w ==> 2 * x in D    // ◀ W2
      invariant forall S :: W2_Covers(A, S) ==> D <= S   // ◀ W2
      decreases |w|
    {
      var x :| x in w;
      D := D + {2 * x};
      w := w - {x};
    }
  }

  // W3 · R6 + R8: R lies inside every set that contains 1 and is closed under doubling inside K
  // (W3_Up). Then every element of R is linked from 1. Use the hypothesis on the set L of
  // elements of K linked from 1, after showing W3_Up(L, K):
  //   1 is in L: the chain [1] is the witness (R6);
  //   L is closed under doubling inside K: R6_Twice for every such element, in a forall
  //   statement; then assert W3_Up(L, K) (R8).
  predicate W3_Up(S: set<nat>, K: set<nat>) {
    1 in S && forall x :: x in S && 2 * x in K ==> 2 * x in S
  }

  lemma W3_OnlyLinked(K: set<nat>, R: set<nat>)
    requires 1 in K
    requires forall S :: W3_Up(S, K) ==> R <= S
    ensures forall x :: x in R ==> R6_Linked(1, x)
  {
    ghost var L := set x | x in K && R6_Linked(1, x);
    assert R6_Chain([1], 1, 1);                    // ◀ W3
    forall x | x in L && 2 * x in K ensures 2 * x in L {
      R6_Twice(1, x);                              // ◀ W3
    }
    assert W3_Up(L, K);                            // ◀ W3
  }
}
