// M037 | Prefix sums | 10-15 min | recursive sum spec, subrange, =~=, overflow bound [R18]
// GOAL
//   Return out with out.len() == v.len() + 1 and out[i] == v[0] + ... + v[i-1] (out[0] == 0).
//   The length bound makes every sum fit in u64.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · prefix_sums
  1. Start the result with its first entry: a new Vec, then push 0 (so out[0] == 0).          R1
  2. A running total acc: u64 (start 0) and one loop: for i in 0..v.len().                    R2
  3. Invariants. Inside the loop the `requires` are not known, so restate what you need (R3):
       v.len() <= 0xFFFF_FFFF                      restated from `requires`                    R3
       out.len() == i + 1                          where the next push lands                   R7
       acc == sum(v@.subrange(0, i as int))        the running total                           R2
       acc <= i * 0xFFFF_FFFF                      a bound, so `acc + v[i]` cannot overflow     R5
         (enough: i < v.len() <= 2^32 - 1, so (i + 1)(2^32 - 1) <= (2^32 - 1)^2 < 2^64)
       every entry pushed so far is right:  forall|k: int| 0 <= k <= i ==> out[k] == …         R7
         (the second postcondition, with the bound v.len() replaced by i)
  4. In the body: unfold sum one element (R6), add v[i] widened to u64 (R4), then push acc (R1).
  5. After the loop the invariants at i = v.len() are the postconditions: nothing more to add.
  Checkpoints. Without the R6 step: "invariant not satisfied at end of loop body" on the acc
  invariant and on the entries invariant. Without the bound, or without the restated
  `requires`: "possible arithmetic underflow/overflow" on the addition.
*/
// BEGIN SPEC
spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

fn prefix_sums(v: &Vec<u32>) -> (out: Vec<u64>)
    requires v.len() <= 0xFFFF_FFFF,
    ensures
        out.len() == v.len() + 1,
        forall|i: int| 0 <= i <= v.len() ==> out[i] == sum(v@.subrange(0, i)),
// END SPEC
{
    let mut out: Vec<u64> = Vec::new();
    out.push(0);
    let mut acc: u64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 0xFFFF_FFFF,
            out.len() == i + 1,
            acc == sum(v@.subrange(0, i as int)),
            acc <= i * 0xFFFF_FFFF,
            forall|k: int| 0 <= k <= i ==> out[k] == sum(v@.subrange(0, k)),
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        acc = acc + v[i] as u64;
        out.push(acc);
    }
    out
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep a running total acc; push it after adding each element (W1's running count + W2's push).
H2. Invariant: out has i+1 entries, all correct (R7); acc is the sum of the prefix v[0..i) (R2);
    acc <= i * (2^32 - 1) for overflow (R5), with v.len() <= 0xFFFF_FFFF restated (R3). sum peels
    the LAST element, so assert that the longer prefix minus its last element is the shorter
    prefix (R6).
H3. invariant v.len() <= 0xFFFF_FFFF, out.len() == i + 1, acc == sum(v@.subrange(0, i as int)),
        acc <= i * 0xFFFF_FFFF, forall|k: int| 0 <= k <= i ==> out[k] == sum(v@.subrange(0, k)),
    body: assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
*/
