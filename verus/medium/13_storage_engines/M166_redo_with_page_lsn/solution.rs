// M166 | Redo replay with the pageLSN test | 10-15 min | redo log, pageLSN test, recursive Seq spec, tuple read and Vec::set, conditional write, old() in invariant, subrange/drop_last =~=
// GOAL
//   Crash recovery replays a redo log against the pages on disk. There are 8 pages, numbered 0..7
//   by their page id (pid), and pages[pid] is page pid. A page is a pair (pageLSN, value); an LSN
//   (log sequence number) numbers an update, and a page's pageLSN is the LSN of the last update
//   written into it. A log record (lsn, pid, value) says "update lsn set page pid to value", and
//   every pid in the log is < 8. If page pid's pageLSN >= lsn, the page already holds that update
//   (it reached disk before the crash), so redo skips the record; otherwise redo writes
//   (lsn, value) into page pid. This is the ARIES pageLSN test. redo_spec(s, log) replays log from
//   the pages s in order, applying a record only when pid is a page and lsn > that page's pageLSN.
//   Write redo: replay log into pages in place. Here you prove only that redo follows redo_spec;
//   that the test makes a second replay harmless (idempotence) is proved later, in H090 and H091.
//   old(x) / final(x) are x at the start / at the return of the function.
//
// GUIDE
//   Entries R1–R6 and the worked combinations W1–W2: one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn redo_spec(s: Seq<(u64, u64)>, log: Seq<(u64, u32, u64)>) -> Seq<(u64, u64)>
    decreases log.len(),
{
    if log.len() == 0 {
        s
    } else {
        let t = redo_spec(s, log.drop_last());
        let (lsn, pid, val) = log.last();
        if (pid as int) < t.len() && lsn > t[pid as int].0 {
            t.update(pid as int, (lsn, val))
        } else {
            t
        }
    }
}
// END SPEC

/* SKELETON · redo
  1. One loop, for i in 0..log.len(). Inside it the verifier knows only the invariants:
       pages.len() == 8                          set changes pages, so its length is forgotten   R3
       forall|j: int| 0 <= j < log.len() ==> …   restated from `requires`: every pid < 8         R4
       pages@ == redo_spec(old(pages)@, …)       the original pages with the first i records
                                                 replayed (old(pages) is pages at the start)     R5
  2. Body: read record i as a tuple, `let (lsn, pid, val) = log[i];` (R1), and unfold redo_spec
     one record on log's prefix (R6).
  3. The pageLSN test: write (lsn, val) into page pid only when lsn > that page's pageLSN, and
     otherwise leave the page alone (R2, W2). Inside a loop an early `return` would end the whole
     function, so use an `if` with no `else` around the write.
  4. After the loop the R5 invariant holds at i = log.len(): one =~= turns that prefix into log@
     (W1).
  Checkpoints. Without the R3 invariant, or without the R4 invariant: "precondition not
  satisfied" at pages[pid as usize] and at pages.set(…). Without the R6 assert:
  "invariant not satisfied at end of loop body" on the redo_spec invariant. The same error
  appears if the test is lsn >= pageLSN, or if every record is written: redo_spec skips a record
  whose lsn is not above the page's pageLSN. Without the step-4 assert: "postcondition not
  satisfied" at final(pages)@ == redo_spec(old(pages)@, log@).
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn redo(pages: &mut Vec<(u64, u64)>, log: &Vec<(u64, u32, u64)>)
    requires
        old(pages).len() == 8,
        forall|j: int| 0 <= j < log.len() ==> #[trigger] log[j].1 < 8,
    ensures
        final(pages)@ == redo_spec(old(pages)@, log@),
// END SPEC
{
    for i in 0..log.len()
        invariant
            pages.len() == 8,
            forall|j: int| 0 <= j < log.len() ==> #[trigger] log[j].1 < 8,
            pages@ == redo_spec(old(pages)@, log@.subrange(0, i as int)),
    {
        let (lsn, pid, val) = log[i];
        // WHY: redo_spec peels off the LAST record; it unfolds on this prefix only after =~=.
        assert(log@.subrange(0, i + 1).drop_last() =~= log@.subrange(0, i as int));
        // WHY: strict >. An equal LSN means the page already holds this update: skip it.
        if lsn > pages[pid as usize].0 {
            pages.set(pid as usize, (lsn, val));
        }
    }
    assert(log@.subrange(0, log.len() as int) =~= log@);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One loop over the log keeps "pages is the original pages with the first i records replayed"
    (W1's replay loop). Each pass reads one record as a tuple (R1) and writes it only when the
    pageLSN test passes (W2's guarded write, turned into an `if` because it sits in a loop).
H2. Invariants: pages' length (R3), every pid < 8 restated (R4), and
    pages@ == redo_spec(old(pages)@, the first i records) (R5). In the body, unfold redo_spec on
    the prefix (R6). After the loop, the prefix =~= log@. The test is strict: an equal LSN means
    the page already holds that update.
H3. invariant pages.len() == 8, forall|j: int| 0 <= j < log.len() ==> #[trigger] log[j].1 < 8,
        pages@ == redo_spec(old(pages)@, log@.subrange(0, i as int)),
    body: assert(log@.subrange(0, i + 1).drop_last() =~= log@.subrange(0, i as int));
*/
