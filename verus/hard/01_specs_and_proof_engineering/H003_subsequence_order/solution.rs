// H003 | Subsequence is a partial order | 45-90 min | exists over spec_fn, choose, closure witnesses, multi-triggers, induction over a witness, milestones
// GOAL
//   a is a subsequence of b when deleting some elements of b leaves a. As a witness: a map f from
//   the positions of a to positions of b that is strictly increasing, stays in [0, b.len()), and
//   has a[i] == b[f(i)]; embeds(a, b, f) says that, and is_subseq(a, b) says such an f exists
//   (f: spec_fn(int) -> int, a spec function value). Prove that is_subseq is reflexive,
//   transitive and antisymmetric (a partial order on Seq<int>), that deleting position k
//   (s.remove(k)) gives a subsequence, and that a subsequence is no longer than b.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The five proof fns below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_is_subseq_refl
  The goal is_subseq(a, a) is an `exists` over a spec_fn. Verus never invents a function: you
  name one. Assert embeds at a closure, and the `exists` is proved from that instance.
  1. One assert: embeds(a, a, ·) at the map that sends every position of a to an equal
     element of a, increasingly.                                                                R1
  Checkpoints. Without the assert: "postcondition not satisfied" on is_subseq(a, a).
*/
// BEGIN SPEC
spec fn embeds(a: Seq<int>, b: Seq<int>, f: spec_fn(int) -> int) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < a.len() ==> #[trigger] f(i) < #[trigger] f(j)
    &&& forall|i: int| 0 <= i < a.len() ==> 0 <= #[trigger] f(i) < b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> a[i] == b[#[trigger] f(i)]
}

spec fn is_subseq(a: Seq<int>, b: Seq<int>) -> bool {
    exists|f: spec_fn(int) -> int| #[trigger] embeds(a, b, f)
}

proof fn lemma_is_subseq_refl(a: Seq<int>)
    ensures
        is_subseq(a, a),
// END SPEC
{
    assert(embeds(a, a, |i: int| i));
}

/* SKELETON · lemma_is_subseq_trans
  1. The `requires` hold two `exists`. Name their witnesses with choose: f for (a, b) and g for
     (b, c), each with the type spec_fn(int) -> int and the predicate as in is_subseq.          R2
  2. Assert embeds(a, c, ·) at the composition of the two maps, as a closure. The facts about
     g fire at g(f(i)) and g(f(j)), since their triggers are g(·) terms (R3). Mind the order
     of composition.                                                                            R1
  Checkpoints. Without step 2: "postcondition not satisfied" on is_subseq(a, c). With the
  composition in the wrong order: "assertion failed" on the step 2 assert.
*/
// BEGIN SPEC
proof fn lemma_is_subseq_trans(a: Seq<int>, b: Seq<int>, c: Seq<int>)
    requires
        is_subseq(a, b),
        is_subseq(b, c),
    ensures
        is_subseq(a, c),
// END SPEC
{
    let f = choose|f: spec_fn(int) -> int| embeds(a, b, f);
    let g = choose|g: spec_fn(int) -> int| embeds(b, c, g);
    // WHY: first f (a into b), then g (b into c).
    assert(embeds(a, c, |i: int| g(f(i))));
}

/* SKELETON · lemma_is_subseq_remove
  1. One closure witness (R1), defined by cases: positions before k stay, positions from k on
     move one to the right, past the deleted element. An `if … { … } else { … }` closure.       W1
  Checkpoints. Without the assert: "postcondition not satisfied" on is_subseq(s.remove(k), s).
  With the identity closure in its place: "assertion failed" on the assert.
*/
// BEGIN SPEC
proof fn lemma_is_subseq_remove(s: Seq<int>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        is_subseq(s.remove(k), s),
// END SPEC
{
    assert(embeds(s.remove(k), s, |i: int| if i < k { i } else { i + 1 }));
}

/* SKELETON · lemma_is_subseq_len
  The counting is in the milestones at the end of the file, about a map f that is strictly
  increasing from [0, n) into [0, m) (incr(f, n, m), defined there).
  1. Milestone lemma_incr_ge: f(i) >= i for every i < n. Induction on n (add `decreases n,`):
     the call at n - 1 gives it below n - 1 (R4); for i = n - 1 the pair (n - 2, n - 1) of
     the "strictly increasing" fact is needed, and its trigger has two terms: assert that
     instance, under n >= 2 (R3). n == 1 needs nothing more: f(0) >= 0 is the range fact.       W2
  2. Milestone lemma_incr_len: n <= m. From lemma_incr_ge at i = n - 1 (assert it there, for
     n > 0), and f(n - 1) < m.                                                                  W2
  3. The lemma itself: choose f from the `requires` (R2) and call lemma_incr_len with
     n = a.len(), m = b.len(). incr(f, a.len(), b.len()) follows from embeds by itself.         W2
  Checkpoints. lemma_incr_ge without the instance assert: "postcondition not satisfied" on
  its ensures. lemma_incr_len without the assert at n - 1: "postcondition not satisfied" on
  n <= m. This lemma without the call: "postcondition not satisfied" on a.len() <= b.len().
*/
// BEGIN SPEC
proof fn lemma_is_subseq_len(a: Seq<int>, b: Seq<int>)
    requires
        is_subseq(a, b),
    ensures
        a.len() <= b.len(),
// END SPEC
{
    let f = choose|f: spec_fn(int) -> int| embeds(a, b, f);
    lemma_incr_len(f, a.len(), b.len());
}

/* SKELETON · lemma_is_subseq_antisym
  1. Milestone lemma_incr_le: f(i) <= i + (m - n) for every i < n, the mirror image of
     lemma_incr_ge (the last positions are pinned from above). Induction on n (add
     `decreases n,`), but the call at n - 1 with the same m gives a bound one too weak: pass a
     smaller m. (Going downward from n - 1 does not fit this signature: it needs an extra
     helper with an index parameter i and `decreases n - i`.)                                   R4
  2. Milestone lemma_incr_id: a strictly increasing f from [0, n) into [0, n) is the
     identity there: lemma_incr_ge and lemma_incr_le, both with m = n.                          R4
  3. The lemma itself: choose ONE witness f, for (a, b). lemma_is_subseq_len both ways gives
     a.len() == b.len(); then lemma_incr_id(f, a.len()).                                        R2
  4. a == b element by element: a[i] == b[f(i)] == b[i]. The goal mentions a[i] and b[i] but
     never f(i), so the facts about f do not fire. Prove the pointwise equality with
     `assert forall … implies a[i] == b[i] by { … }`, naming f(i) inside; a == b then
     follows (sequence equality is extensional).                                                R5
  Checkpoints. lemma_incr_le without its recursive call: "postcondition not satisfied" on its
  forall ensures. lemma_incr_id without either call: "postcondition not satisfied" on its
  ensures. Without lemma_is_subseq_len(b, a), the call that gives b.len() <= a.len():
  "precondition not satisfied" on the lemma_incr_id call, and "postcondition not satisfied"
  on a == b. Without lemma_is_subseq_len(a, b) only the latter. Without the `assert forall`:
  "postcondition not satisfied" on a == b; a bare assert(a =~= b) in its place: "assertion
  failed" on it.
*/
// BEGIN SPEC
proof fn lemma_is_subseq_antisym(a: Seq<int>, b: Seq<int>)
    requires
        is_subseq(a, b),
        is_subseq(b, a),
    ensures
        a == b,
// END SPEC
{
    let f = choose|f: spec_fn(int) -> int| embeds(a, b, f);
    lemma_is_subseq_len(a, b);
    lemma_is_subseq_len(b, a);
    lemma_incr_id(f, a.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        // WHY: the term f(i) is what fires embeds' third fact and lemma_incr_id's ensures.
        assert(f(i) == i);
    }
}

/// f is strictly increasing on [0, n), with values in [0, m).
spec fn incr(f: spec_fn(int) -> int, n: nat, m: nat) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < n ==> #[trigger] f(i) < #[trigger] f(j)
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] f(i) < m
}

// MILESTONE (optional: change or delete)
proof fn lemma_incr_ge(f: spec_fn(int) -> int, n: nat, m: nat)
    requires
        incr(f, n, m),
    ensures
        forall|i: int| 0 <= i < n ==> i <= #[trigger] f(i),
    decreases n,
{
    if n > 0 {
        lemma_incr_ge(f, (n - 1) as nat, m);
        // WHY: the two-term trigger f(i), f(j) fires only when both terms are present.
        if n >= 2 {
            assert(f(n - 2) < f(n - 1));
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_incr_le(f: spec_fn(int) -> int, n: nat, m: nat)
    requires
        incr(f, n, m),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) <= i + (m - n),
    decreases n,
{
    if n > 0 {
        // WHY: the first n - 1 values lie below f(n - 1), so use f(n - 1) as the new bound m.
        lemma_incr_le(f, (n - 1) as nat, f(n - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_incr_len(f: spec_fn(int) -> int, n: nat, m: nat)
    requires
        incr(f, n, m),
    ensures
        n <= m,
{
    lemma_incr_ge(f, n, m);
    if n > 0 {
        assert(n - 1 <= f(n - 1));
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_incr_id(f: spec_fn(int) -> int, n: nat)
    requires
        incr(f, n, n),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == i,
{
    lemma_incr_ge(f, n, n);
    lemma_incr_le(f, n, n);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three of the five facts need only a witness: assert embeds at a closure (R1), after naming
    the witnesses you are given with choose (R2). Length and antisymmetry need counting, which is
    an induction over the witness function (the milestones, R3 + R4, as in W2).
H2. refl: the identity. trans: the composition, f first. remove: skip position k (W1's
    if-closure). incr_ge: recursion on n plus the instance (n - 2, n - 1). incr_le: f(n - 1)
    bounds the first n - 1 values, so recurse with m := f(n - 1).
    antisym: one witness, equal lengths, incr_id, then R5's `assert forall … by { … }`.
H3. refl: assert(embeds(a, a, |i: int| i));
    trans: let f = choose|f: spec_fn(int) -> int| embeds(a, b, f); (same for g on (b, c))
           assert(embeds(a, c, |i: int| g(f(i))));
    remove: assert(embeds(s.remove(k), s, |i: int| if i < k { i } else { i + 1 }));
    incr_ge: decreases n; if n > 0 { lemma_incr_ge(f, (n - 1) as nat, m);
                                    if n >= 2 { assert(f(n - 2) < f(n - 1)); } }
    incr_le: decreases n; if n > 0 { lemma_incr_le(f, (n - 1) as nat, f(n - 1) as nat); }
    antisym: assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by { assert(f(i) == i); }
*/
