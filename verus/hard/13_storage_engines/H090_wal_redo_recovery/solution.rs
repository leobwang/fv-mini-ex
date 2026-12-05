// H090 | The WAL rule makes redo recovery correct | 1.5-2 h | spec-level state machine, write-ahead log, pageLSN redo, frozen crash and recover, learner-found inductive invariant, induction over a recursive Seq spec, induction over a prefix length, take/push/drop_last =~=, assert forall with a lemma call, match on Step, struct update syntax, induction over a behavior, milestones
// GOAL
//   A database keeps 4 pages (page ids p = 0, 1, 2, 3) and a write-ahead log (WAL). This is a
//   state machine at spec level: there is no exec code. In a state s: Wal, s.log is the log, a
//   Seq of records (lsn, pid, value), "update number lsn sets page pid to value". An LSN (log
//   sequence number) numbers an update; Update keeps record j's lsn at j + 1 (inv must say
//   so). s.flushed is how many records have reached the disk: the durable prefix of the log
//   (the rest is still in memory). A page is a pair (pageLSN, value), where pageLSN is the lsn
//   of the last update written into the page. s.buf holds the pages in memory (the buffer
//   pool: what reads see) and s.disk the pages on disk. page_at(log, p) is (lsn, value) of the
//   last record of log for page p, or (0, 0) when there is none: the page that the log says p
//   holds.
//   init: an empty log, nothing flushed, every page (0, 0) in buf and on disk. A Step is one of:
//   Update(p, v): append the record (log.len() + 1, p, v) and write (log.len() + 1, v) into
//     buf[p].
//   FlushLog: the whole log becomes durable (flushed = log.len()).
//   FlushPage(p): copy buf[p] to disk[p], allowed only when buf[p]'s pageLSN <= flushed. This
//     is the WAL rule: a page goes to disk only after the log records of its updates.
//   Crash: the next state is recover(crash(s)). crash(s) keeps what is durable, the disk and
//     the durable log prefix log.take(flushed); buf is volatile, so it is lost and the buffer
//     pool reloads every page from disk. recover(s) is redo recovery: buf becomes
//     redo_spec(disk, log), which replays the log over the disk pages in order and applies a
//     record only when its lsn is above the page's pageLSN (the pageLSN test of ARIES,
//     "Algorithms for Recovery and Isolation Exploiting Semantics", the classic WAL recovery
//     algorithm: an lsn <= pageLSN means the page already holds that update).
//   safety(s): every page in buf is what the log says, buf[p] == page_at(log, p). Right after a
//   Crash this is recovery correctness: reads see exactly the latest durable update of each
//   page. behavior_safe: every state of every behavior is safe (is_behavior: bh[0] satisfies
//   init, and steps[k] is a step from bh[k] to bh[k + 1]).
//   safety is not inductive: you write the invariant inv (its body is the hole). The
//   MILESTONEs are inv's three obligations (init_inv, step_preserves, inv_safe), the redo lemma
//   that the Crash case needs (lemma_redo), and the induction inv_at. While inv is still
//   `true // TODO`, init_inv, step_preserves and inv_at verify with empty bodies; they are not
//   done until inv is written.
//   Notation, for a Seq xs: xs.take(n) is its first n entries, xs.drop_last() all but the last
//   one, xs.last() the last one, xs.push(x) xs with x appended. Wal { buf: e, ..s } is s with the
//   field buf replaced by e (struct update syntax).
//   Model: redo only (no undo, no transactions, no checkpoints); a page write is atomic.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and behavior_safe below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn redo_spec(s: Seq<(nat, int)>, log: Seq<(nat, nat, int)>) -> Seq<(nat, int)>
    decreases log.len(),
{
    if log.len() == 0 {
        s
    } else {
        let t = redo_spec(s, log.drop_last());
        let (lsn, pid, val) = log.last();
        if pid < t.len() && lsn > t[pid as int].0 {
            t.update(pid as int, (lsn, val))
        } else {
            t
        }
    }
}

spec fn page_at(log: Seq<(nat, nat, int)>, p: nat) -> (nat, int)
    decreases log.len(),
{
    if log.len() == 0 {
        (0, 0)
    } else if log.last().1 == p {
        (log.last().0, log.last().2)
    } else {
        page_at(log.drop_last(), p)
    }
}

struct Wal {
    log: Seq<(nat, nat, int)>,
    flushed: nat,
    buf: Seq<(nat, int)>,
    disk: Seq<(nat, int)>,
}

enum Step {
    Update(nat, int),
    FlushLog,
    FlushPage(nat),
    Crash,
}

spec fn init(s: Wal) -> bool {
    &&& s.log.len() == 0
    &&& s.flushed == 0
    &&& s.buf == seq![(0nat, 0int), (0nat, 0int), (0nat, 0int), (0nat, 0int)]
    &&& s.disk == s.buf
}

// keeps the durable state; the buffer pool restarts cold, reloading every page from disk
spec fn crash(s: Wal) -> Wal {
    Wal { log: s.log.take(s.flushed as int), buf: s.disk, ..s }
}

// redo recovery: replay the log over the disk pages
spec fn recover(s: Wal) -> Wal {
    Wal { buf: redo_spec(s.disk, s.log), ..s }
}

spec fn next(s: Wal, s2: Wal, step: Step) -> bool {
    match step {
        Step::Update(p, v) => p < 4 && s2 == Wal {
            log: s.log.push((s.log.len() + 1, p, v)),
            buf: s.buf.update(p as int, ((s.log.len() + 1) as nat, v)),
            ..s
        },
        Step::FlushLog => s2 == Wal { flushed: s.log.len(), ..s },
        // the WAL rule: the page's updates must be in the durable log
        Step::FlushPage(p) => p < 4 && s.buf[p as int].0 <= s.flushed && s2 == Wal {
            disk: s.disk.update(p as int, s.buf[p as int]),
            ..s
        },
        Step::Crash => s2 == recover(crash(s)),
    }
}

spec fn safety(s: Wal) -> bool {
    forall|p: nat| p < 4 ==> #[trigger] s.buf[p as int] == page_at(s.log, p)
}

// steps[k] is the step from bh[k] to bh[k + 1]
spec fn is_behavior(bh: Seq<Wal>, steps: Seq<Step>) -> bool {
    &&& bh.len() >= 1
    &&& steps.len() == bh.len() - 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next(bh[k], bh[k + 1], #[trigger] steps[k])
}
// END SPEC

/* SKELETON · inv
  inv is yours: the facts that keep safety true through every step. Write one conjunct per
  line, with a comment naming its role. Start with inv = safety(s) and let step_preserves
  fail: its ✘ lines name what the new state breaks, and you ask which fact about the old state
  would rule that out. The solution's conjuncts have these roles (the formulas are yours):
    1. shape: buf and disk have 4 entries each. update keeps a length, but only inv carries
       it from one state to the next.
    2. the durable prefix lies inside the log.
    3. LSNs: every record's lsn is its position + 1 (a forall over the log). redo's skips
       and page_at's lsns are only predictable with it.
    4. safety itself.
    5. what the WAL rule leaves on disk, two foralls over the pages:
       a. every disk page's pageLSN is within the durable prefix;
       b. every disk page is exactly the page that the log described for it at the moment of
          its own pageLSN, that is, after that many records (a page_at of a prefix).
  5a and 5b can both use the trigger s.disk[p as int]: two foralls may share a trigger, and
  each fires wherever that term appears. 5a and 5b are the heart of the problem: a Crash
  replays only the durable log, so the disk must never be ahead of it (5a), and redo must be
  able to rebuild each page from its disk copy (5b, the hypothesis of lemma_redo).
  Checkpoints, each a conjunct deleted from the solution's inv. Without buf's length:
  "postcondition not satisfied" on `ensures inv(s2)` in step_preserves, ✘ under safety (the
  buf entries after an update are unknown). Without disk's length: the same, and
  "precondition not satisfied" at the lemma_redo call, ✘ `q < tmp%.len()` (that is,
  `p < d.len()`). Without 2: "precondition not satisfied" at the lemma_page_at_take call,
  and "assertion failed" on the =~= inside the assert forall of the Update arm and of the
  Crash arm (a prefix that may be longer than the log). Without 3: "precondition not
  satisfied" at the lemma_page_at_take call and at the lemma_redo call, on their lsn forall,
  and nothing else. Without 4: "postcondition not satisfied" on `ensures safety(s)` in
  inv_safe and on `ensures inv(s2)`, and "precondition not satisfied" at the
  lemma_page_at_take call. Without 5a: "precondition not satisfied" at the lemma_redo call,
  on `d[p as int].0 <= log.len()`, and "assertion failed" on the two =~= inside the assert
  foralls. Without 5b: "assertion failed" on the assert forall over the disk pages in the
  Update arm and on the one in the Crash arm. Most of these also print
  "note: recommendation not met" (a spec index such as s2.buf[q as int] whose bound is not
  known there) and "not all errors may have been reported"; both are harmless.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
spec fn inv(s: Wal) -> bool {
    // 1. shape
    &&& s.buf.len() == 4
    &&& s.disk.len() == 4
    // 2. the durable prefix lies inside the log
    &&& s.flushed <= s.log.len()
    // 3. record j has lsn j + 1
    &&& forall|j: int| 0 <= j < s.log.len() ==> #[trigger] s.log[j].0 == j + 1
    // 4. safety
    &&& safety(s)
    // 5a. the disk is never ahead of the durable log (the WAL rule)
    &&& forall|p: nat| p < 4 ==> (#[trigger] s.disk[p as int]).0 <= s.flushed
    // 5b. a disk page is what the log said after as many records as its pageLSN
    &&& forall|p: nat| p < 4 ==> #[trigger] s.disk[p as int] == page_at(s.log.take(s.disk[p as int].0 as int), p)
}

// redo keeps the number of pages
proof fn lemma_redo_len(d: Seq<(nat, int)>, log: Seq<(nat, nat, int)>)
    ensures
        redo_spec(d, log).len() == d.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_redo_len(d, log.drop_last());
    }
}

// the records before position d[p].0 have lsn <= d[p].0: the pageLSN test skips them
proof fn lemma_skip(d: Seq<(nat, int)>, log: Seq<(nat, nat, int)>, p: nat, k: int)
    requires
        p < d.len(),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] log[j].0 == j + 1,
        0 <= k <= d[p as int].0,
        k <= log.len(),
    ensures
        redo_spec(d, log.take(k))[p as int] == d[p as int],
        redo_spec(d, log.take(k)).len() == d.len(),
    decreases k,
{
    if k > 0 {
        // WHY: redo_spec unfolds through drop_last, which is not syntactically take(k - 1)
        assert(log.take(k).drop_last() =~= log.take(k - 1));
        lemma_skip(d, log, p, k - 1);
    }
}

// from position d[p].0 on, every record for p passes the test (its lsn k + 1 > pageLSN <= k)
proof fn lemma_apply(d: Seq<(nat, int)>, log: Seq<(nat, nat, int)>, p: nat, k: int)
    requires
        p < d.len(),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] log[j].0 == j + 1,
        d[p as int].0 <= k <= log.len(),
        d[p as int] == page_at(log.take(d[p as int].0 as int), p),
    ensures
        redo_spec(d, log.take(k))[p as int] == page_at(log.take(k), p),
        redo_spec(d, log.take(k)).len() == d.len(),
        redo_spec(d, log.take(k))[p as int].0 <= k,
    decreases k,
{
    if k == d[p as int].0 {
        lemma_skip(d, log, p, k);
    } else {
        assert(log.take(k).drop_last() =~= log.take(k - 1));
        lemma_apply(d, log, p, k - 1);
    }
}

// no record for p sits at a position >= page_at(log, p).0
proof fn lemma_page_at_take(log: Seq<(nat, nat, int)>, p: nat, k: int)
    requires
        forall|j: int| 0 <= j < log.len() ==> #[trigger] log[j].0 == j + 1,
        page_at(log, p).0 <= k <= log.len(),
    ensures
        page_at(log.take(k), p) == page_at(log, p),
    decreases log.len(),
{
    if k == log.len() {
        assert(log.take(k) =~= log);
    } else if log.last().1 != p {
        assert(log.drop_last().take(k) =~= log.take(k));
        lemma_page_at_take(log.drop_last(), p, k);
    }
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv.
proof fn init_inv(s: Wal)
    requires
        init(s),
    ensures
        inv(s),
{
}

// MILESTONE (optional: change or delete)
// The redo lemma: if page p's disk copy d[p] is what the log said after d[p].0 records, then
// replaying the whole log over d rebuilds page p as the log says it is now. (The records
// before position d[p].0 are all skipped; every later record for p is applied.)
proof fn lemma_redo(d: Seq<(nat, int)>, log: Seq<(nat, nat, int)>, p: nat)
    requires
        p < d.len(),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] log[j].0 == j + 1,
        d[p as int].0 <= log.len(),
        d[p as int] == page_at(log.take(d[p as int].0 as int), p),
    ensures
        redo_spec(d, log)[p as int] == page_at(log, p),
{
    lemma_apply(d, log, p, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv (its ✘ lines are your counterexamples to induction).
proof fn step_preserves(s: Wal, s2: Wal, step: Step)
    requires
        inv(s),
        next(s, s2, step),
    ensures
        inv(s2),
{
    match step {
        Step::Update(p, v) => {
            assert forall|q: nat| q < 4 implies #[trigger] s2.disk[q as int] == page_at(s2.log.take(s2.disk[q as int].0 as int), q) by {
                // WHY: a Seq equality inside page_at's argument is not compared element by element
                assert(s2.log.take(s.disk[q as int].0 as int) =~= s.log.take(s.disk[q as int].0 as int));
            }
            assert(s2.log.drop_last() =~= s.log);
        },
        Step::FlushLog => {},
        Step::FlushPage(p) => {
            lemma_page_at_take(s.log, p, s.buf[p as int].0 as int);
        },
        Step::Crash => {
            let l2 = s.log.take(s.flushed as int);
            assert forall|q: nat| q < 4 implies #[trigger] s.disk[q as int] == page_at(l2.take(s.disk[q as int].0 as int), q) by {
                assert(l2.take(s.disk[q as int].0 as int) =~= s.log.take(s.disk[q as int].0 as int));
            }
            assert forall|q: nat| q < 4 implies #[trigger] s2.buf[q as int] == page_at(l2, q) by {
                lemma_redo(s.disk, l2, q);
            }
            // WHY: lemma_redo does not state the length of the rebuilt buf; a call inside the
            // by block above would prove it only there, since block facts do not escape
            lemma_redo_len(s.disk, l2);
        },
    }
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety.
proof fn inv_safe(s: Wal)
    requires
        inv(s),
    ensures
        safety(s),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every state of a behavior (calls the obligations only).
proof fn inv_at(bh: Seq<Wal>, steps: Seq<Step>, k: int)
    requires
        is_behavior(bh, steps),
        0 <= k < bh.len(),
    ensures
        inv(bh[k]),
    decreases k,
{
    if k == 0 {
        init_inv(bh[0]);
    } else {
        inv_at(bh, steps, k - 1);
        step_preserves(bh[k - 1], bh[k], steps[k - 1]);
    }
}

/* SKELETON · behavior_safe
  The milestones and three helper lemmas of your own, from the bottom up; behavior_safe
  itself is then one assert forall.
  1. lemma_redo_len(d, log): redo_spec(d, log).len() == d.len(). Induction on the log: the
     lemma calls itself on log.drop_last().                                              R1
  2. lemma_redo, by two inductions over a prefix log.take(k) of the log (decreases k), each
     unfolding redo_spec on the prefix with one =~= step:                                R2
       a. lemma_skip: for k <= d[p].0, replaying log.take(k) leaves page p as d[p] (every
          record there has lsn <= d[p].0, so the pageLSN test skips it);
       b. lemma_apply: for d[p].0 <= k <= log.len(), replaying log.take(k) gives page p as
          page_at(log.take(k), p), with a pageLSN <= k (so record k, lsn k + 1, passes the
          test). Its base case k == d[p].0 is lemma_skip.
     Both also carry the length (redo_spec(d, log.take(k)).len() == d.len()) in their
     ensures. lemma_redo is then lemma_apply at k = log.len(), plus one =~= that turns
     log.take(log.len()) into log.                                                   R5 W1
  3. lemma_page_at_take(log, p, k): page_at(log.take(k), p) == page_at(log, p) for every k
     with page_at(log, p).0 <= k <= log.len() (no record for p sits at a position >= k).
     Induction on the log, as in 1, in three steps: if k == log.len(), a =~= turning
     log.take(k) into log; else if the last record is not for p, a =~= between the two
     prefixes of length k, then the call on log.drop_last(). No other branch and no lsn
     assert: the lsn forall in the requires fires on log.last() by itself, so a last record
     for p would make page_at(log, p).0 == log.len() > k, and the verifier rules that case
     out on its own.                                                                R1 R4 R5
  4. step_preserves: `match step` gives one arm per step, each knowing the step's struct
     update.                                                                             R7
       Update(p, v): 5b on disk sees the longer log, so one assert forall over the pages q
         whose body asserts that a prefix of the pushed log is the same prefix of the old one
         (R4); then safety for the other pages needs the pushed log's drop_last =~= the old
         log (R3).                                                                   R3 R4 R6
       FlushLog: nothing.
       FlushPage(p): lemma_page_at_take at k = buf[p].0: the copied page is 5b for p.
       Crash: let l2 be the durable prefix. One assert forall over q: a prefix of l2 is the
         same prefix of the log (R4), so 5b holds over l2. A second assert forall over q
         that calls lemma_redo (R6). lemma_redo says nothing about lengths, so then
         lemma_redo_len, outside both: what a by block proves stays inside it.       R4 R6
  5. init_inv and inv_safe: empty bodies, once inv is right.
  6. inv_at(bh, steps, k): induction on k. k == 0: init_inv on bh[0]. k > 0: inv_at at
     k - 1, then step_preserves on bh[k - 1], bh[k] and steps[k - 1]. behavior_safe: an
     assert forall over k whose by block calls inv_at at k, then inv_safe on bh[k].     W2
  Checkpoints, each a step deleted from the solution. lemma_redo_len without its recursive
  call: "postcondition not satisfied" on its ensures. lemma_skip or lemma_apply without the
  =~= step, or without the recursive call: "postcondition not satisfied" on its
  `[p as int]` ensures and on its length ensures. lemma_redo without the final =~=, or
  without the lemma_apply call: "postcondition not satisfied" on its ensures. Any one of
  lemma_page_at_take's three steps: the same on its ensures. In the Update arm, without the
  =~= in the assert forall: "assertion failed" on the assert forall; without the drop_last
  =~=: "postcondition not satisfied" on `ensures inv(s2)`, ✘ under safety. FlushPage
  without lemma_page_at_take: the same, ✘ on 5b. In the Crash arm, without the =~= in the first assert
  forall: "assertion failed" on that assert forall; without the lemma_redo call in the
  second: "assertion failed" on the second; without lemma_redo_len: "postcondition not
  satisfied" on `ensures inv(s2)`, ✘ on buf's length, and "note: recommendation not met" at
  s2.buf[q as int]. inv_at without the call at k - 1: "precondition not
  satisfied" at the step_preserves call, on `inv(s)`; without the step_preserves call:
  "postcondition not satisfied" on `ensures inv(bh[k])`. The by block without inv_at:
  "precondition not satisfied" at the inv_safe call. (The init_inv and inv_safe calls can
  go: inv is a plain spec fn, so the verifier unfolds it there by itself. Keep them; they
  name the obligations.) With the WAL guard `s.buf[p as int].0 <= s.flushed` deleted from
  next (a frozen line: only on a copy, to see why the rule is there): "postcondition not
  satisfied" on `ensures inv(s2)`, and "precondition not satisfied" at the
  lemma_page_at_take call.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn behavior_safe(bh: Seq<Wal>, steps: Seq<Step>)
    requires
        is_behavior(bh, steps),
    ensures
        forall|k: int| 0 <= k < bh.len() ==> safety(#[trigger] bh[k]),
// END SPEC
{
    assert forall|k: int| 0 <= k < bh.len() implies safety(#[trigger] bh[k]) by {
        inv_at(bh, steps, k);
        inv_safe(bh[k]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The disk is the only state a Crash keeps besides the durable log, so inv must say what a
    disk page is in terms of the log: what the log described for that page after as many
    records as its pageLSN, a pageLSN inside the durable prefix (the WAL rule's guard keeps
    that). The redo lemma then has two phases: records up to the disk pageLSN are skipped,
    later ones for p are applied (R2, W1).
H2. inv: lengths; flushed <= log.len(); lsn == position + 1; safety; for every page,
    disk pageLSN <= flushed and disk page == page_at(prefix of that length, p). Helpers:
    redo keeps the length (R1); lemma_skip and lemma_apply by induction on k over log.take(k)
    (R2); lemma_page_at_take by induction on the log (R1, R4, R5). step_preserves: match
    (R7); the Crash arm calls lemma_redo inside an assert forall (R6).
H3. inv's disk conjuncts:
        forall|p: nat| p < 4 ==> (#[trigger] s.disk[p as int]).0 <= s.flushed
        forall|p: nat| p < 4 ==> #[trigger] s.disk[p as int] == page_at(s.log.take(s.disk[p as int].0 as int), p)
    lemma_skip / lemma_apply step: assert(log.take(k).drop_last() =~= log.take(k - 1)); then
        the call at k - 1 (lemma_apply's base: if k == d[p as int].0 { lemma_skip(d, log, p, k); })
    lemma_page_at_take: if k == log.len() { assert(log.take(k) =~= log); }
        else if log.last().1 != p { assert(log.drop_last().take(k) =~= log.take(k));
        lemma_page_at_take(log.drop_last(), p, k); }
    Crash arm: let l2 = s.log.take(s.flushed as int);
        assert forall|q: nat| q < 4 implies #[trigger] s.disk[q as int] == page_at(l2.take(s.disk[q as int].0 as int), q)
            by { assert(l2.take(s.disk[q as int].0 as int) =~= s.log.take(s.disk[q as int].0 as int)); }
        assert forall|q: nat| q < 4 implies #[trigger] s2.buf[q as int] == page_at(l2, q)
            by { lemma_redo(s.disk, l2, q); }
        lemma_redo_len(s.disk, l2);
*/
