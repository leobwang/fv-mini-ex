// E118 | A tombstone hides the older value | 2-3 min | enum with payload, nested match on Option, matches/is/== in ensures, derive Structural
// GOAL
//   A two-level LSM store (log-structured merge tree): the memtable mem (in memory, newer) sits
//   over disk (an older on-disk run). Each level holds, for one key, Some(e) or None (no entry
//   there). An Entry is Put(v) (the key's value is v) or Del (a tombstone: the key was deleted).
//   The newest level with an entry decides: get2 returns Some(v) for Put(v), and None for Del
//   without looking further. When mem has no entry, it returns visible(disk), where
//   visible(Some(Put(v))) == Some(v) and visible of Some(Del) or None is None. Entry derives
//   Structural, so an exec == on Entry or Option<Entry> means spec ==; plain derive(PartialEq)
//   would leave the result unknown to the verifier.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · get2
  1. One match on mem, with an arm for each shape it can have (newest level first):        R1
       Some(Entry::Put(v))   the memtable has the value: return Some(v)                      R1
       Some(Entry::Del)      a tombstone: return None, and do not look at disk               R2
       None                  no entry in mem: the answer comes from disk (step 2)
  2. In the None arm, a second match, on disk, that gives visible(disk): Some of the Put
     value, otherwise None. (Testing the tombstone first with an exec `==` also works,
     since Entry derives Structural; W1 is written that way.)                             R1 R3 W1
  Each return proves only the ensures clauses whose test its input passes.                 R2
  Checkpoints. Without the Del arm, nothing else changed: rustc error E0004 "non-exhaustive
  patterns: `Some(Entry::Del)` not covered", before verification. Without the Del arm and with
  `_ =>` in place of `None =>`, so a tombstone falls through to disk: "postcondition not
  satisfied" on `mem == Some(Entry::Del) ==> r is None` (✘ on `r is None`). Try each on a copy
  with `tools/check-file <copy>`.
*/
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

fn get2(mem: Option<Entry>, disk: Option<Entry>) -> (r: Option<u64>)
    ensures
        mem matches Some(Entry::Put(v)) ==> r == Some(v),
        mem == Some(Entry::Del) ==> r is None,
        mem is None ==> r == visible(disk),
// END SPEC
{
    match mem {
        Some(Entry::Put(v)) => Some(v),
        Some(Entry::Del) => None,
        None => match disk {
            Some(Entry::Put(v)) => Some(v),
            _ => None,
        },
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. mem has three shapes (R1). Only one of them may look at disk: the one with no entry in mem.
    A tombstone is an entry (R2).
H2. Outer match on mem with the arms Some(Entry::Put(v)), Some(Entry::Del) and None; the None arm
    matches disk (R1). A Del in mem returns None even when disk holds a Put: that is the whiteout
    arm of W1.
H3. match mem {
        Some(Entry::Put(v)) => Some(v),
        Some(Entry::Del) => None,
        None => match disk { Some(Entry::Put(v)) => Some(v), _ => None },
    }
*/
