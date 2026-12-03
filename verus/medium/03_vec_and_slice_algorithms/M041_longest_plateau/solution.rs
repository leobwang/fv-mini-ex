// M041 | Longest plateau | 15-20 min | optimality spec (exists + forall), ghost witness, run invariant
// GOAL
//   Return the length of the longest block of equal adjacent elements. The spec demands both that
//   such a block exists (exists) and that no block is longer (forall).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · longest_plateau
  1. State: n = v.len(); best: usize = 1 (v[0] alone is a run); start: usize = 0, where the
     current run begins; a ghost index bi: int = 0, where a run of length best begins.        R2
     One loop, for k in 1..n: v[0] is handled before the loop, so k starts at 1.
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need:
       n == v.len(), start < k <= n                       bounds
       the witness: a run of length best starts at bi     is_run(v@, bi, best as int)      R1 R2
       optimality so far: every run that ends inside v[..k] is at most best                  R3
         (the second postcondition, restricted by where the run ends)
       the current run: forall|j: int| start <= j < k ==> v[j] == …                           R4
       its boundary: when start > 0, v[start - 1] and v[start] differ                         R4 R5
  3. Body: if v[k] differs from v[k - 1], a new run starts at k. If the current run (start to k)
     is longer than best, set best to its length and move bi to start in a proof block.       R2
     Why optimality is kept: a run that ends at k and starts before start would contain both
     v[start - 1] and v[start], which differ (R5). You may spell this out with
     `assert forall|i: int, len: int| … implies … by { … }` (ANNOTATION_EFFECTS.md); the
     verifier also finds it from the invariants alone.
  4. After the loop k == n: the witness gives the exists (R1), optimality the forall (R3).
  Checkpoints. Without the proof block that moves bi, or without the current-run invariant:
  "invariant not satisfied at end of loop body" on the witness invariant. Without the witness
  invariant: "postcondition not satisfied" on the exists clause. Without the boundary invariant:
  "invariant not satisfied at end of loop body" on the optimality invariant ("assertion failed"
  on the assert forall if you wrote one). Without the optimality invariant: "postcondition not
  satisfied" on the forall clause (and "assertion failed" on the assert forall if you wrote
  one). Without start < k <= n: "possible arithmetic underflow/overflow" on k + 1 - start, and
  "invariant not satisfied at end of loop body" on the optimality invariant ("assertion failed"
  on the assert inside the assert forall if you wrote one).
*/
// BEGIN SPEC
spec fn is_run(s: Seq<i64>, i: int, len: int) -> bool {
    &&& 0 <= i
    &&& 1 <= len
    &&& i + len <= s.len()
    &&& forall|k: int| i <= k < i + len ==> s[k] == s[i]
}

fn longest_plateau(v: &Vec<i64>) -> (r: usize)
    requires v.len() > 0,
    ensures
        exists|i: int| is_run(v@, i, r as int),
        forall|i: int, len: int| is_run(v@, i, len) ==> len <= r,
// END SPEC
{
    let n = v.len();
    let mut best: usize = 1;
    let mut start: usize = 0;
    let ghost mut bi: int = 0;
    for k in 1..n
        invariant
            n == v.len(),
            start < k <= n,
            is_run(v@, bi, best as int),
            forall|i: int, len: int| is_run(v@, i, len) && i + len <= k ==> len <= best,
            forall|j: int| start <= j < k ==> v[j] == v[start as int],
            start > 0 ==> v[start - 1] != v[start as int],
    {
        if v[k] != v[k - 1] {
            start = k;
        }
        if k + 1 - start > best {
            best = k + 1 - start;
            proof { bi = start as int; }
        }
        assert forall|i: int, len: int| is_run(v@, i, len) && i + len <= k + 1 implies len <= best by {
            if i + len == k + 1 && i < start {
                // WHY: the run would contain both v[start - 1] and v[start], which differ.
                assert(v[start - 1] == v[i] && v[start as int] == v[i]);
            }
        }
    }
    best
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass: track where the current run starts (R4) and the best length so far. Keep a ghost
    index bi where a run of length best starts (R2): it is the witness for the exists (R1).
H2. Invariants: every run that ends inside v[..k] is <= best (R3); the current run v[start..k) is
    constant (R4); and its boundary v[start-1] != v[start] (R5), which rules out a run that ends
    at k but starts before start. When best grows, move bi to start in a proof block (R2).
H3. invariant n == v.len(), start < k <= n,
      is_run(v@, bi, best as int),
      forall|i: int, len: int| is_run(v@, i, len) && i + len <= k ==> len <= best,
      forall|j: int| start <= j < k ==> v[j] == v[start as int],
      start > 0 ==> v[start - 1] != v[start as int],
    and when best grows: proof { bi = start as int; }
*/
