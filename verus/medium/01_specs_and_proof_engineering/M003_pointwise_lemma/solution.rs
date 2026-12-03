// M003 | Pointwise lemma over a Seq | 10-15 min | assert forall, implies, lemma per element, a missing fact (lemma call or induction), map_values
// GOAL
//   pow2 is monotone (lemma provided). Lift it to a whole sorted sequence: if s is sorted, then
//   pow2 of its elements is sorted too. Then prove that pow2 is strictly increasing, and lift that
//   too: mapping a strictly sorted sequence through pow2 (s.map_values) keeps it strictly sorted.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three lemmas below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_pow2_sorted
  1. The goal is a forall over index pairs, and each pair needs a lemma call: prove it with one
     `assert forall|i: int, j: int| <range> implies <the pair's goal> by { … }`, the range and
     the goal copied from the ensures. Write `implies`, not `==>`.                             R2
  2. Inside the block i and j are fixed and the range is known, so sorted(s) gives s[i] <= s[j]:
     that is lemma_pow2_mono's requires. Call the lemma at that pair.                     R1, W1
  3. After the block the forall is known, and it is the ensures: nothing more to add.
  Checkpoints. Empty body: "postcondition not satisfied" on the ensures. Without the lemma call
  inside the block: "assertion failed" on the block's goal. With `==>` instead of `implies`: a
  warning on the assert forall and "precondition not satisfied" on the lemma call (a <= b).
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
    decreases b,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}

spec fn sorted(s: Seq<nat>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

proof fn lemma_pow2_sorted(s: Seq<nat>)
    requires sorted(s),
    ensures forall|i: int, j: int| 0 <= i < j < s.len() ==> pow2(s[i]) <= pow2(s[j]),
// END SPEC
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies pow2(s[i]) <= pow2(s[j]) by {
        lemma_pow2_mono(s[i], s[j]);
    }
}

/* SKELETON · lemma_pow2_strict
  1. a < b, so b > 0 and the verifier unfolds pow2(b) once by itself: pow2(b) == 2 * pow2(b - 1).
     a <= b - 1, so lemma_pow2_mono at (a, b - 1) gives pow2(a) <= pow2(b - 1).          R1, W2
  2. That leaves pow2(a) < 2 * pow2(a), which needs pow2(a) > 0, and the verifier does not know
     it: it sees pow2 only one unfolding deep. Supply that missing fact with one more call: either
     lemma_pow2_mono at (0, a), which gives pow2(a) >= pow2(0) == 1, or a helper lemma of your
     own, outside the spec, that proves pow2(n) > 0 for every n by induction on n.         R1, R3
  Checkpoints. Empty body: "postcondition not satisfied" on the ensures; the same error without
  either of the two calls. If you write the induction helper: without its recursive call,
  "postcondition not satisfied" on the helper's ensures; without its `decreases`, "recursive
  function must have a decreases clause".
*/
// BEGIN SPEC
proof fn lemma_pow2_strict(a: nat, b: nat)
    requires a < b,
    ensures pow2(a) < pow2(b),
// END SPEC
{
    lemma_pow2_pos(a);
    lemma_pow2_mono(a, (b - 1) as nat);
}

proof fn lemma_pow2_pos(n: nat)
    ensures pow2(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_pow2_pos((n - 1) as nat);
    }
}

/* SKELETON · lemma_map_strict
  1. Name the mapped sequence: `let t = s.map_values(|x: nat| pow2(x));`. The verifier knows
     t.len() == s.len() and, for i in range, t[i] == pow2(s[i]) by itself.                     R4
  2. strictly_sorted(t) is a forall over index pairs of t: prove it with one assert forall over
     0 <= i < j < t.len(), with the goal t[i] < t[j]. Inside, strictly_sorted(s) gives
     s[i] < s[j]: call lemma_pow2_strict at that pair.                                     R2, W1
  Checkpoints. Empty body: "postcondition not satisfied" on the ensures. Without the lemma call
  inside the block: "assertion failed" on the block's goal. With `==>` instead of `implies`: a
  warning on the assert forall and "precondition not satisfied" on the lemma call (a < b).
*/
// BEGIN SPEC
spec fn strictly_sorted(s: Seq<nat>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

proof fn lemma_map_strict(s: Seq<nat>)
    requires strictly_sorted(s),
    ensures strictly_sorted(s.map_values(|x: nat| pow2(x))),
// END SPEC
{
    let t = s.map_values(|x: nat| pow2(x));
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies t[i] < t[j] by {
        lemma_pow2_strict(s[i], s[j]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_pow2_mono handles one pair (a, b) (R1); each goal over all pairs i < j needs an
    `assert forall … implies … by` (R2). For the strict lemma, unfold pow2(b) once and ask what
    pow2(a) < 2 * pow2(b - 1) still needs.
H2. lemma_pow2_sorted: one assert forall over the pairs of s, lemma_pow2_mono at each pair (W1).
    lemma_pow2_strict: lemma_pow2_mono at (a, b - 1) (W2), plus pow2(a) > 0, from
    lemma_pow2_mono at (0, a) or from a helper proved by induction (R3). lemma_map_strict: name
    t = s.map_values(..) (R4), then the W1 shape over the pairs of t, with lemma_pow2_strict in
    place of lemma_pow2_mono.
H3. pow2(a) > 0: `lemma_pow2_mono(0, a);`, or the helper proof fn lemma_pow2_pos(n: nat)
    ensures pow2(n) > 0, decreases n, which, when n > 0, calls itself at n - 1.
    lemma_map_strict: assert forall|i: int, j: int| 0 <= i < j < t.len() implies t[i] < t[j]
    by { … } with one call inside, at the pair (s[i], s[j]).
*/
