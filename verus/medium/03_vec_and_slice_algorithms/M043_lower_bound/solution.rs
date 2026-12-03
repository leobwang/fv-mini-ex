// M043 | Lower bound in a sorted slice | 10-15 min | &[u64] slice, sorted spec fn, partition-point window, no early exit, overflow-safe midpoint
// GOAL
//   Return the lower bound r of key in the sorted slice s: the first index whose entry is
//   >= key, or s.len() when there is none. sorted(t) says that t never goes down
//   (t[i] <= t[j] whenever i < j). The ensures pin r on both sides: every entry left of r is
//   < key, and every entry from r on is >= key, so exactly one r is right (0 for an empty s).
//   Write a binary search that halves a window each pass and does not stop early: a linear scan
//   also meets the spec, but skips what this exercise teaches.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   Checkpoint experiments edit this file in place. To try one on a copy instead, run
//   `tools/guide_sync.py --verify FILE` (tools/check-file rejects a copy as "not a problem file").

use vstd::prelude::*;

verus! {

/* SKELETON · lower_bound
  1. Read the contract: sorted(s@) is known at the start (R2), s is a read-only slice, and
     s[i] in the ensures is the entry at index i (R1). r splits s into a left part, all < key,
     and a right part, all >= key.
  2. A window [lo, hi) of indices not decided yet: lo = 0, hi = s.len() (usize). One loop
     `while lo < hi` with `decreases hi - lo` (R5). There is no early exit, not even when
     s[mid] == key: the loop runs until the window is empty.                            R3 R5
  3. Invariants. Inside the loop the `requires` are not known (R2):
       clause                                   gloss                                    tag
       lo <= hi <= s.len()                      where the window lies, so s[mid] is
                                                in bounds                                R1 R3
       sorted(s@)                               restated from `requires`                 R2
       ★ forall|i: int| 0 <= i < lo ==> …       everything left of lo is < key            R3
       ★ forall|i: int| hi <= i < s.len() ==> … everything from hi on is >= key           R3
     ★ = the creative part: what each region says about its entries (H3 has the clauses).
  4. In the body: the midpoint without overflow (R4), then read s[mid] (R1). Below key: mid and
     everything left of it is decided, so lo = mid + 1. Otherwise mid joins the right region:
     hi = mid. (W1 is the same bisection on numbers.)                                   R4 W1
  5. After the loop the window is empty (lo == hi): return lo.                             R3
  Checkpoints. Without `lo <= hi <= s.len()`: "precondition not met: index in bounds for this
  access" on s[mid] and "postcondition not satisfied" on `r <= s.len()`. Without the restated
  sorted(s@): "invariant not satisfied at end of loop body" on both regions. Without the left
  region (or the right one): "postcondition not satisfied" on the second (or third) ensures.
  Without the decreases clause: "loop must have a decreases clause". With `lo = mid`:
  "decreases not satisfied at end of loop". With (lo + hi) / 2: "possible arithmetic
  underflow/overflow". A "recommendation not met" note may appear next to these errors; it is
  not an extra error.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn lower_bound(s: &[u64], key: u64) -> (r: usize)
    requires
        sorted(s@),
    ensures
        r <= s.len(),
        forall|i: int| 0 <= i < r ==> s[i] < key,
        forall|i: int| r <= i < s.len() ==> key <= s[i],
// END SPEC
{
    let mut lo: usize = 0;
    let mut hi: usize = s.len();
    while lo < hi
        invariant
            lo <= hi <= s.len(),
            // WHY: loops do not see `requires`; without this the regions are not kept
            sorted(s@),
            forall|i: int| 0 <= i < lo ==> s[i] < key,
            forall|i: int| hi <= i < s.len() ==> key <= s[i],
        decreases hi - lo,
    {
        // WHY: (lo + hi) / 2 can overflow usize
        let mid = lo + (hi - lo) / 2;
        if s[mid] < key {
            lo = mid + 1;
        } else {
            // WHY: no early exit on s[mid] == key; mid joins the right region (hi is exclusive)
            hi = mid;
        }
    }
    lo
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep a window [lo, hi) of indices not decided yet and halve it at its midpoint every pass, as
    W1 does on numbers. Do not return when s[mid] == key: an equal entry further left may come
    first.
H2. Invariant: the bounds lo <= hi <= s.len(); sorted(s@) restated from `requires` (R2); and the
    two decided regions, left of lo all < key and from hi on all >= key (R3). decreases hi - lo
    (R5). s[mid] < key moves lo past mid; anything else moves hi down to mid.
H3. invariant lo <= hi <= s.len(), sorted(s@), forall|i: int| 0 <= i < lo ==> s[i] < key,
        forall|i: int| hi <= i < s.len() ==> key <= s[i],
    decreases hi - lo, and in the body:
        let mid = lo + (hi - lo) / 2; if s[mid] < key { lo = mid + 1; } else { hi = mid; }
    After the loop return lo.
*/
