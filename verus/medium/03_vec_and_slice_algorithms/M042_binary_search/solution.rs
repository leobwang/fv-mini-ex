// M042 | Binary search | 10-15 min | sorted Vec, half-open window, overflow-safe midpoint [R09]
// GOAL
//   Search a sorted Vec. Some(i) must point at key; None must mean key is absent.
//   Write a binary search (halve a window each pass): a linear scan also meets the spec, but
//   skips what this exercise teaches.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · binary_search
  1. A window [lo, hi): lo = 0, hi = v.len() (usize); indices outside it are ruled out.        R2
  2. One loop: while lo < hi, with decreases hi - lo (every pass shrinks the window).           R1
  3. Invariants. Inside the loop the `requires` are not known, so restate what you need (R3):
       lo <= hi <= v.len()                   where the window lies, so v[mid] is a valid index   R2
       sortedness, restated from `requires`  carries the one comparison at v[mid] to a whole
                                             discarded half                                      R3
       left region:  forall|i: int| 0 <= i < lo ==> …        everything left of lo is too small  R2
       right region: forall|i: int| hi <= i < v.len() ==> …  everything from hi on is too big    R2
  4. In the body: the midpoint without overflow (R4), then compare v[mid] with key: equal, return
     Some(mid); smaller, lo = mid + 1; bigger, hi = mid. (W1 is the same bisection on numbers.)
  5. After the loop lo == hi: the two regions cover all of v, so return None.
  Checkpoints. Without the decreases clause: "loop must have a decreases clause". Without the
  bounds invariant: "precondition not satisfied" on v[mid] and "postcondition not satisfied" at
  return Some(mid). Without the restated sortedness: "invariant not satisfied at end of loop body"
  on both region invariants. Without either region invariant: "postcondition not satisfied" at the
  final None. With (lo + hi) / 2 as the midpoint: "possible arithmetic underflow/overflow".
*/
// BEGIN SPEC
fn binary_search(v: &Vec<u64>, key: u64) -> (r: Option<usize>)
    requires forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] <= v[j],
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] == key,
            None => forall|i: int| 0 <= i < v.len() ==> v[i] != key,
        },
// END SPEC
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant
            lo <= hi <= v.len(),
            forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] <= v[j],
            forall|i: int| 0 <= i < lo ==> v[i] < key,
            forall|i: int| hi <= i < v.len() ==> v[i] > key,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if v[mid] == key {
            return Some(mid);
        } else if v[mid] < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep a half-open window [lo, hi) that must contain key if key is anywhere in v (R2), and halve
    it at the midpoint every pass (R4), as W1 does on numbers.
H2. Invariant: the bounds lo <= hi <= v.len() and the two ruled-out regions, left of lo all smaller
    than key and from hi on all bigger (R2), plus sortedness restated from `requires` (R3): it
    carries the one comparison at v[mid] to the whole discarded half. decreases hi - lo (R1).
H3. invariant lo <= hi <= v.len(), forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] <= v[j],
        forall|i: int| 0 <= i < lo ==> v[i] < key, forall|i: int| hi <= i < v.len() ==> v[i] > key,
    decreases hi - lo, and in the body let mid = lo + (hi - lo) / 2;
*/
