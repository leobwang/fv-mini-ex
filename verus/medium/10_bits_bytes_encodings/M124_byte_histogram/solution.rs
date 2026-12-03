// M124 | Byte histogram | 15-20 min | vec![0; n], count spec, per-bucket invariant, Vec::set
// GOAL
//   Count how often each byte value occurs: h.len() == 256 and h[b] == count(v@, b as u8)
//   for every 0 <= b < 256, where count(s, x) is the number of times x occurs in s.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · histogram
  1. Start with 256 zero buckets, one per byte value: vec![0u64; 256].                        R1
  2. One loop over the bytes: for i in 0..v.len().
  3. Invariants. The loop changes h, so it forgets every fact about h not restated here:
       h.len() == 256                              every byte value is a valid index            R2
       every bucket b holds the count of b in the scanned part v@.subrange(0, i as int):
         forall|b: int| 0 <= b < 256 ==> h[b] == …   (the postcondition, v@ cut at i)          R4 W1
       every bucket is at most i:  forall|b: int| 0 <= b < 256 ==> h[b] <= i                    R4
         (a bucket grows by at most 1 per pass; this is what makes `c + 1` safe)
  4. In the body: unfold count one element on the prefix of length i + 1 (R5); take the byte
     as an index, b = v[i] as usize (R2); read the bucket, then write it back plus one (R3).
  5. After the loop: the scanned part v@.subrange(0, v.len() as int) is v@ (R6).
  Checkpoints. Without the R5 step: "invariant not satisfied at end of loop body" on the count
  invariant. Without the bound: "possible arithmetic underflow/overflow" on `c + 1`. Without
  the R6 step: "postcondition not satisfied" on the count postcondition. Without
  h.len() == 256: "precondition not satisfied" on h[b] and on h.set, and "postcondition not
  satisfied" on h.len() == 256.
*/
// BEGIN SPEC
spec fn count(s: Seq<u8>, x: u8) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat }
    }
}

fn histogram(v: &Vec<u8>) -> (h: Vec<u64>)
    ensures
        h.len() == 256,
        forall|b: int| 0 <= b < 256 ==> h[b] == count(v@, b as u8),
// END SPEC
{
    let mut h: Vec<u64> = vec![0u64; 256];
    for i in 0..v.len()
        invariant
            h.len() == 256,
            forall|b: int| 0 <= b < 256 ==> h[b] == count(v@.subrange(0, i as int), b as u8),
            forall|b: int| 0 <= b < 256 ==> h[b] <= i,
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        let b = v[i] as usize;
        let c = h[b];
        h.set(b, c + 1);
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    h
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from 256 zeros (R1) and bump the bucket of v[i] for each i (R2, R3): W1's loop, counting
    instead of marking. The invariant compares every bucket with the count over the prefix v[..i]
    (R4).
H2. Invariants: the length (R2); for every bucket b, h[b] is the count of b in the prefix of length
    i (R4, as in W1); and for every bucket the bound h[b] <= i, so `c + 1` cannot overflow (R4).
    count peels the LAST element, so unfold it at the top of the body with the drop_last step (R5);
    after the loop, turn the full prefix into v@ (R6).
H3. invariant h.len() == 256,
              forall|b: int| 0 <= b < 256 ==> h[b] == count(v@.subrange(0, i as int), b as u8),
              forall|b: int| 0 <= b < 256 ==> h[b] <= i,
    body starts with assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
    after the loop: assert(v@.subrange(0, v.len() as int) =~= v@);
*/
