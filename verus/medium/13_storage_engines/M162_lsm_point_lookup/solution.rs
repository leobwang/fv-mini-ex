// M162 | Point lookup across LSM levels | 15-20 min | recursive spec indexed from the front, rest-equals-whole invariant, choose with strict order, binary search with a not-found clause, nested Vec, Entry match
// GOAL
//   An LSM store (log-structured merge tree) keeps its data in levels, ordered newest first:
//   levels[0] is the newest. Each level is a run: a Vec of (key, Entry) pairs whose keys strictly
//   increase, sorted(run). An Entry is Put(v) (the key's value is v) or Del (a tombstone: the key
//   was deleted). level_entry(run, k) is the Entry stored with key k in run, or None if no pair
//   has key k. It names the position with choose: `choose|j: int| P(j)` is some j with P(j)
//   (the verifier picks one; nothing says which). Strict order makes it the only such j.
//   lsm_get(levels, k, i) is the answer from level i on: the first level at or after i whose run
//   holds k decides, through visible: Put(v) gives Some(v), Del gives None. No such level: None.
//   1. find: binary search one run for k. Some(j) points at k; None means no pair has key k.
//      (A linear scan also meets find's spec; binary search is the access path a level is
//      sorted for.)
//   2. get: walk the levels newest first and return lsm_get(levels, k, 0). A tombstone stops the
//      walk: an older level's Put for k must not show through it.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
enum Entry {
    Put(u64),
    Del,
}

spec fn visible(e: Option<Entry>) -> Option<u64> {
    match e {
        Some(Entry::Put(v)) => Some(v),
        _ => None,
    }
}

spec fn sorted(run: Seq<(u64, Entry)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < run.len() ==> run[a].0 < run[b].0
}

spec fn level_entry(run: Seq<(u64, Entry)>, k: u64) -> Option<Entry> {
    if exists|j: int| 0 <= j < run.len() && run[j].0 == k {
        Some(run[choose|j: int| 0 <= j < run.len() && run[j].0 == k].1)
    } else {
        None
    }
}

spec fn lsm_get(levels: Seq<Vec<(u64, Entry)>>, k: u64, i: int) -> Option<u64>
    decreases levels.len() - i,
{
    if i >= levels.len() {
        None
    } else if level_entry(levels[i]@, k) is Some {
        visible(level_entry(levels[i]@, k))
    } else {
        lsm_get(levels, k, i + 1)
    }
}
// END SPEC

/* SKELETON · find
  M042's binary search, with the key of a pair, run[mid].0, in place of v[mid].
  1. A window [lo, hi) with lo = 0, hi = run.len(), one loop `while lo < hi` with
     decreases hi - lo, and the midpoint mid = lo + (hi - lo) / 2 (M042).
  2. Compare run[mid].0 with k: equal, return Some(mid); smaller, lo = mid + 1; bigger, hi = mid.
  3. Invariants. Inside the loop the `requires` are not known, so restate what you need:
       lo <= hi <= run.len()                         where the window lies (M042)
       sorted(run@)                                  restated from `requires` (M042)
       left region:  forall|j: int| 0 <= j < lo ==> …           keys left of lo are below k
       right region: forall|j: int| hi <= j < run.len() ==> …   keys from hi on are above k
  4. After the loop lo == hi, the two regions cover the run: return None. Those regions are
     find's None clause; get (R1) needs exactly that clause to step past a level.
  Checkpoints. Without the bounds invariant: "precondition not satisfied" at run[mid] and
  "postcondition not satisfied" at return Some(mid), plus a "note: recommendation not met" at
  run[j] in the left region (lo is no longer known to be <= run.len()). Without the restated sortedness: "invariant
  not satisfied at end of loop body" on both regions. Without either region: "postcondition not
  satisfied" on the None clause, at the final None.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn find(run: &Vec<(u64, Entry)>, k: u64) -> (r: Option<usize>)
    requires
        sorted(run@),
    ensures
        r matches Some(j) ==> j < run.len() && run[j as int].0 == k,
        r is None ==> forall|j: int| 0 <= j < run.len() ==> run[j].0 != k,
// END SPEC
{
    let mut lo: usize = 0;
    let mut hi: usize = run.len();
    while lo < hi
        invariant
            lo <= hi <= run.len(),
            sorted(run@),
            forall|j: int| 0 <= j < lo ==> run[j].0 < k,
            forall|j: int| hi <= j < run.len() ==> run[j].0 > k,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if run[mid].0 == k {
            return Some(mid);
        } else if run[mid].0 < k {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

/* SKELETON · get
  1. One loop over the levels, newest first: i: usize from 0, `while i < levels.len()` with
     decreases levels.len() - i. The body returns from inside the loop.                       R2
  2. Invariants:
       every level is sorted            restated from `requires`, #[trigger] included         R4
       the answer from level i on is the whole answer:
         lsm_get(levels@, k, i as int) == …                                                   R2
  3. In the body, look k up in level i: match find(&levels[i], k). (levels[i] is level i's
     Vec; in spec code its Seq is levels@[i as int]@.)                                         R4
       Some(j): level i holds k at j, so level i decides. Match levels[i][j].1 with one arm
         per shape: Put(v) returns Some(v); Del returns None and does not look at older
         levels (E118). Strict order makes j the position level_entry chooses.                R3
       None: find's None clause says no pair of level i has key k, so the answer from i is
         the answer from i + 1. Then i = i + 1.                                            R1 R2
  4. After the loop i == levels.len(), where lsm_get is None: return None.
  Checkpoints. Without the restated sortedness: "precondition not satisfied" at
  find(&levels[i], k) (it points at find's sorted(run@)) and "postcondition not satisfied" at
  return Some(v). Without strict order, j need not be the position level_entry picks; the Del
  arm's return None has the same gap, but Verus names only one of the two returns here ("note:
  while loop: not all errors may have been reported").
  Without the R2 invariant: "postcondition not satisfied" at all three returns (Some(v), the
  Del arm's None, the final None). A Del arm that goes on to the next level instead of
  returning: "invariant not satisfied at end of loop body" on the R2 invariant. With no Del
  arm at all: rustc error E0004 "non-exhaustive patterns: `Entry::Del` not covered", before
  verification.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn get(levels: &Vec<Vec<(u64, Entry)>>, k: u64) -> (r: Option<u64>)
    requires
        forall|n: int| 0 <= n < levels.len() ==> sorted(#[trigger] levels[n]@),
    ensures
        r == lsm_get(levels@, k, 0),
// END SPEC
{
    let mut i: usize = 0;
    while i < levels.len()
        invariant
            forall|n: int| 0 <= n < levels.len() ==> sorted(#[trigger] levels[n]@),  // WHY: loops don't see the requires
            lsm_get(levels@, k, i as int) == lsm_get(levels@, k, 0),
        decreases levels.len() - i,
    {
        match find(&levels[i], k) {
            Some(j) => {
                match levels[i][j].1 {
                    Entry::Put(v) => {
                        return Some(v);
                    },
                    Entry::Del => {
                        return None;  // WHY: a tombstone decides; older levels must not show through
                    },
                }
            },
            None => {},
        }
        i = i + 1;
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. find is M042's binary search on run[mid].0. get walks the levels with one loop whose
    invariant says "the answer from level i on is the whole answer" (R2), and asks find about
    each level (R1). W1 is get without tombstones and with a linear scan.
H2. get restates the requires about every level, with its #[trigger] (R4); strict order is also
    what lets the verifier match find's j with the position level_entry chooses (R3). In the
    Some arm both shapes return: Put(v) gives Some(v), Del gives None. Only the None arm goes on.
H3. find: invariant lo <= hi <= run.len(), sorted(run@),
        forall|j: int| 0 <= j < lo ==> run[j].0 < k, forall|j: int| hi <= j < run.len() ==> run[j].0 > k,
    get: invariant forall|n: int| 0 <= n < levels.len() ==> sorted(#[trigger] levels[n]@),
        lsm_get(levels@, k, i as int) == lsm_get(levels@, k, 0),
*/
