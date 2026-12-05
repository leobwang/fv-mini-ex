/* Guide for H082 (Alternating-bit protocol over a lossy FIFO).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma on one line asks whether that lemma verifies.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/12_network_protocols/H082_abp_lossy_fifo/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H082` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bits, no messages, no
channels of a protocol).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `d.(f := v)`, sequences and
slices, `forall`/`exists`, `if`).
*/
module H082Guide {

  // ---- the guide's own objects -------------------------------------------------------------

  // UpOnly(c): c is some falses followed by some trues (either part may be empty). Said with two
  // positions: a true is never followed by a false.
  ghost predicate UpOnly(c: seq<bool>)
  {
    forall j, l :: 0 <= j < l < |c| && c[j] ==> c[l]
  }

  // A lift with two phases. lo and hi are two floor numbers; up says a trip is under way.
  // Raise starts a trip (hi goes up 2); Catch finishes it (lo catches up). GSafe: lo <= hi.
  datatype G = G(lo: int, hi: int, up: bool)

  ghost predicate GInit(g: G)
  {
    g == G(0, 0, false)
  }

  ghost predicate GRaise(g: G, g': G)
  {
    && !g.up
    && g' == g.(hi := g.hi + 2, up := true)
  }

  ghost predicate GCatch(g: G, g': G)
  {
    && g.up
    && g' == g.(lo := g.lo + 2, up := false)
  }

  ghost predicate GNext(g: G, g': G)
  {
    GRaise(g, g') || GCatch(g, g')
  }

  ghost predicate GSafe(g: G)
  {
    g.lo <= g.hi
  }

  // The phase invariant of the lift: one disjunct per phase.
  ghost predicate LiftInv(g: G)
  {
    || (!g.up && g.lo == g.hi)        // ◀ R3
    || (g.up && g.hi == g.lo + 2)     // ◀ R3
  }

  // GTrace(t): t starts at GInit and each state is one GNext step after the one before.
  ghost predicate GTrace(t: seq<G>)
  {
    |t| >= 1 && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // A queue of ints with a counter: Put appends top, Bump raises top, Take removes the head,
  // Lose drops any one element. Sorted: no element is above a later one.
  datatype H = H(xs: seq<int>, top: int)

  ghost predicate Sorted(xs: seq<int>)
  {
    forall j, l :: 0 <= j < l < |xs| ==> xs[j] <= xs[l]
  }

  ghost predicate HNext(h: H, h': H)
  {
    || h' == h.(xs := h.xs + [h.top])
    || h' == h.(top := h.top + 1)
    || (h.xs != [] && h' == h.(xs := h.xs[1..]))
    || (exists j: nat :: j < |h.xs| && h' == h.(xs := h.xs[..j] + h.xs[j + 1..]))
  }

  ghost predicate HInv(h: H)
  {
    && Sorted(h.xs)
    && (forall k :: 0 <= k < |h.xs| ==> h.xs[k] <= h.top)   // ◀ R4
  }

  // Doubling(t): t starts at 0 and each element is 2 more than the one before.
  ghost predicate Doubling(t: seq<int>)
  {
    |t| >= 1 && t[0] == 0 && forall k :: 0 <= k < |t| - 1 ==> t[k + 1] == t[k] + 2
  }

  // ==== Part R ===============================================================================

  // R1 · the three queue operations `c + [m]`, `c[1..]` and `c[..j] + c[j + 1..]` change the
  // CONTEXT. Dafny knows their lengths and where each old element now sits (index facts) by
  // itself. A fact stated by membership (`forall x :: x in c ==> P(x)`) does not always carry over
  // to a shorter queue: the step says that every element of the new queue was in the old one.
  lemma R1_tail(c: seq<int>)
    requires c != [] && forall x :: x in c ==> x > 0
    ensures forall x :: x in c[1..] ==> x > 0
  {
    // ? assert forall k :: 0 <= k < |c| - 1 ==> c[1..][k] == c[k + 1];
    assert forall x :: x in c[1..] ==> x in c;   // ◀ R1
  }

  lemma R1_drop(c: seq<int>, d: seq<int>, j: nat)
    requires j < |c| && d == c[..j] + c[j + 1..]
    requires forall x :: x in c ==> x > 0
    ensures forall x :: x in d ==> x > 0
  {
    // ? assert |d| == |c| - 1;
    // ? assert forall k :: j <= k < |d| ==> d[k] == c[k + 1];
    assert forall x :: x in d ==> x in c;   // ◀ R1
  }

  lemma R1_append(c: seq<int>, m: int)
    requires m > 0 && forall x :: x in c ==> x > 0
  {
    // ? assert forall x :: x in c + [m] ==> x > 0;
    // ? assert (c + [m])[|c|] == m;
  }

  // R2 · a block shape, `forall j, l :: 0 <= j < l < |c| && c[j] ==> c[l]` (UpOnly), changes the
  // CONTEXT: a fact about every pair of positions. Dafny keeps it by itself when a true is
  // appended, the head is removed, or any one element is dropped, and it tells that a true head
  // makes every element true. Building it from a membership fact needs the step: it turns
  // `x in c` facts into facts at each index k.
  lemma R2_kept(c: seq<bool>, j: nat)
    requires UpOnly(c) && j < |c|
  {
    // ? assert UpOnly(c + [true]);
    // ? assert UpOnly(c[1..]);
    // ? assert UpOnly(c[..j] + c[j + 1..]);
    // ? assert c[0] ==> forall k :: 0 <= k < |c| ==> c[k];
    // ? assert UpOnly(c + [false]);
  }

  lemma R2_new(c: seq<bool>)
    requires forall x :: x in c ==> !x
    ensures UpOnly(c + [true])
  {
    assert forall k :: 0 <= k < |c| ==> c[k] in c;   // ◀ R2
  }

  // R3 · an invariant that is a disjunction of phases (`|| (phase 1) || (phase 2)`, see LiftInv)
  // changes the GOAL: after each step, Dafny must show ONE of the disjuncts, and it may use the
  // one that held before. GSafe alone is not kept (the probe): Catch from lo == hi would give
  // lo > hi. Each phase says exactly how far hi is ahead, which is what the next step needs.
  // Dropping a disjunct leaves a phase the lift really reaches outside the invariant.
  // ? lemma R3_safe_only(g: G, g': G) requires GSafe(g) && GNext(g, g') ensures GSafe(g') {}
  lemma R3_init(g: G)
    requires GInit(g)
    ensures LiftInv(g)
  {
  }

  lemma R3_next(g: G, g': G)
    requires LiftInv(g) && GNext(g, g')
    ensures LiftInv(g')
  {
  }

  // R4 · a supporting conjunct changes the GOAL LIST of the next-state lemma: Sorted alone is not
  // kept, because Put appends top, and nothing says top is at least every element. The conjunct
  // marked R4 says so. When it is missing, Dafny's error names the conjunct a step BROKE
  // (Sorted's body, as a related location), not the one that is missing: read the failure as
  // "what would make this step keep that line?".
  lemma R4_next(h: H, h': H)
    requires HInv(h) && HNext(h, h')
    ensures HInv(h')
  {
  }

  // R5 · an induction over an index, `lemma {:induction false} L(t, k)` with the call L(t, k - 1),
  // changes the CONTEXT: L's `ensures` at k - 1 becomes known (the induction hypothesis), and
  // with the link between t[k - 1] and t[k] Dafny gets it at k. `{:induction false}` stops Dafny
  // from looking for the hypothesis by itself, so the call is visibly the step. Then
  // `forall k | R(k) { L(t, k); }` gives the fact at every index at once.
  lemma {:induction false} R5_even(t: seq<int>, k: nat)
    requires Doubling(t) && k < |t|
    ensures t[k] % 2 == 0
  {
    if k > 0 {
      // ? assert t[k - 1] % 2 == 0;
      R5_even(t, k - 1);   // ◀ R5
    }
  }

  lemma {:induction false} R5_all(t: seq<int>)
    requires Doubling(t)
    ensures forall k :: 0 <= k < |t| ==> t[k] % 2 == 0
  {
    forall k | 0 <= k < |t| { R5_even(t, k); }   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R5: GSafe holds in every state of every run of the lift. W1_inv: LiftInv at every
  // index, by induction on k: at 0 from GInit, at k from k - 1 and the GNext step between them
  // (R3_init and R3_next say both hold; Dafny unfolds them here by itself). W1_safe: at every
  // index at once, with two calls in the body (W1_inv, then LiftSafe). A forall statement whose
  // body is more than one call concludes nothing by itself: its `ensures` says what it proves.
  lemma {:induction false} W1_inv(t: seq<G>, k: nat)
    requires GTrace(t) && k < |t|
    ensures LiftInv(t[k])
  {
    if k > 0 {
      W1_inv(t, k - 1);   // ◀ W1
    }
  }

  // LiftInv gives GSafe (Dafny proves it with an empty body).
  lemma LiftSafe(g: G)
    requires LiftInv(g)
    ensures GSafe(g)
  {
  }

  lemma {:induction false} W1_safe(t: seq<G>)
    requires GTrace(t)
    ensures forall k :: 0 <= k < |t| ==> GSafe(t[k])
  {
    forall k | 0 <= k < |t|
      ensures GSafe(t[k])   // ◀ W1
    {
      W1_inv(t, k);   // ◀ W1
      LiftSafe(t[k]);
    }
  }
}
