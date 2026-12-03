// M003 | Pointwise lemma over a Seq | 5-10 min | assert forall, implies, lemma per element
// GOAL
//   pow2 is monotone (lemma provided). Lift it to a whole sorted sequence: if s is sorted,
//   then mapping every element through pow2 keeps it sorted.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_pow2_sorted
  1. The goal is a forall over index pairs, and each pair needs a lemma call: prove it with one
     `assert forall|i: int, j: int| <range> implies <the pair's goal> by { … }`, the range and
     the goal copied from the ensures. Write `implies`, not `==>`.                             R2
  2. Inside the block i and j are fixed and the range is known, so sorted(s) gives s[i] <= s[j]:
     that is lemma_pow2_mono's requires. Call the lemma at that pair.                          R1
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

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_pow2_mono handles one pair (a, b) (R1); the goal is a forall over all pairs i < j.
H2. Prove the forall with `assert forall ... implies ... by { }` (R2): inside, i and j are fixed and
    0 <= i < j < s.len() is known, so sorted(s) gives s[i] <= s[j] and the lemma applies (W1 has
    the same shape over two sequences).
H3. assert forall|i: int, j: int| 0 <= i < j < s.len() implies pow2(s[i]) <= pow2(s[j]) by { … }
    and inside the block one call: lemma_pow2_mono at the pair (s[i], s[j]).
*/
