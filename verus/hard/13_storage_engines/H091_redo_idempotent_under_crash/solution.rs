// H091 | Redo is idempotent under a crash during recovery | 1-2 h | redo log, pageLSN test, crash during recovery, induction over a recursive Seq spec, composition over concatenation, per-page frame lemma, assert forall, take/skip, =~=, milestones
// GOAL
//   Crash recovery replays a redo log against the pages on disk. A page is a pair (pageLSN,
//   value); an LSN (log sequence number) numbers an update, and a page's pageLSN is the LSN of the
//   last update written into it. A log record (lsn, pid, value) says "update lsn set page pid to
//   value". redo_spec(s, log) replays log from the pages s in order and applies a record only
//   when pid is a page and lsn > that page's pageLSN (the ARIES pageLSN test); otherwise it skips
//   the record. recover(d, log) = redo_spec(d, log). Recovery itself can crash: it has replayed
//   the first i records, log.take(i), into memory, and each page reached disk or not on its own.
//   crash(disk, buf, flushed) is the disk after that crash: page p is buf[p] where flushed[p]
//   (the theorem's mask), and disk[p] otherwise (8 pages). Prove that recovering from that disk
//   ends exactly where an uninterrupted recovery does. With i = log.len() and every page flushed this is plain
//   idempotence, recover(recover(s, log), log) == recover(s, log). No order on the LSNs is
//   assumed. a + b is the sequence a followed by b; log.take(i) is its first i records and
//   log.skip(i) the rest.
//
// GUIDE
//   Entries R1–R7 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used, milestones
//   first.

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

spec fn recover(disk: Seq<(nat, int)>, log: Seq<(nat, nat, int)>) -> Seq<(nat, int)> {
    redo_spec(disk, log)
}

spec fn crash(disk: Seq<(nat, int)>, buf: Seq<(nat, int)>, flushed: Seq<bool>) -> Seq<(nat, int)> {
    Seq::new(8, |p: int| if flushed[p] { buf[p] } else { disk[p] })
}
// END SPEC

/* SKELETON · redo_restart
  The milestones below the proof fn come first. Each is an induction on a log (R1): add
  `decreases log.len(),`, make the body `if log.len() > 0 { … }` with the recursive call on
  log.drop_last(), and add the steps listed. lemma_redo_compose inducts on b instead:
  `decreases b.len(),`, `if b.len() > 0 { … }`, the call on b.drop_last().
  1. lemma_redo_len: replay keeps the number of pages. The recursive call alone.             R1
  2. lemma_redo_compose: replaying a + b is replaying a, then b. Recurse on b.drop_last(), and
     unfold redo_spec(s, a + b) one record: (a + b) without its last record is
     a + b.drop_last() (R3).                                                                  R3
  3. lemma_redo_page: page p after a replay depends only on page p before it, so two starts
     that agree on p end agreeing on p. Besides the recursive call, both runs' lengths at
     log.drop_last() (lemma_redo_len), or the record's page test cannot be read.              R2
  4. lemma_redo_newest: after a replay, page p's pageLSN is at least where it started and at
     least every lsn of a record for p. The recursive call and the length; the call's forall
     speaks about log.drop_last()[j] and the goal's about log[j], so bridge the two.          R4
  5. lemma_redo_dominated: a page whose pageLSN is at least every lsn of a record for it is
     left alone. The recursive call alone: its requires for the shorter log follows.         R1
  6. redo_restart. Name a = log.take(i), r = redo_spec(s, a) (memory at the crash) and
     c = crash(s, r, mask) (the disk after it). The key fact: replaying a again from c gives
     back r, so redo_spec(c, a) == r. First the lengths of both replays of a (R2). Then one
     `assert forall|p: int| 0 <= p < 8 implies … by { … }` (R5), with a case split on mask[p]:
       a flushed page, c[p] == r[p]:   from c as from r (milestone 3); r[p] is at least every
                                       lsn of a for p (4, from s); so a leaves it alone (5)
       an unflushed page, c[p] == s[p]: from c as from s (milestone 3)
  7. Turn the pointwise fact into redo_spec(c, a) == r with one =~= assert, so later steps can
     substitute it (R6).                                                                      R6
  8. Split the log at i, log == a + log.skip(i) (R7), and compose on both sides (milestone 2,
     once from c and once from s).                                                            R7
  Checkpoints. In redo_restart: without lemma_redo_len(s, a), "precondition not satisfied" at
  the milestone 3 call from c and r (s1.len() == s2.len()) and at the milestone 5 call
  (0 <= p < s.len()). Without lemma_redo_len(c, a), "assertion failed" at the step 7 assert.
  Without the milestone 4 call, "precondition not satisfied" at the milestone 5 call (its
  forall). Without the milestone 5 call, or either milestone 3 call, "assertion failed" on
  the step 6 forall's redo_spec(c, a)[p] == r[p]. Without the step 7 assert, the step 8
  assert or either compose call, "postcondition not satisfied" at
  recover(crash(…), log) == recover(s, log). In lemma_redo_compose without the R3 assert,
  in lemma_redo_page without one length call ("note: recommendation not met" beside it), and
  in lemma_redo_newest without the R4 bridge (on its forall clause): "postcondition not
  satisfied".
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn redo_restart(s: Seq<(nat, int)>, log: Seq<(nat, nat, int)>, i: int, mask: Seq<bool>)
    requires
        s.len() == 8,
        mask.len() == 8,
        0 <= i <= log.len(),
    ensures
        recover(crash(s, recover(s, log.take(i)), mask), log) == recover(s, log),
// END SPEC
{
    let a = log.take(i);
    let r = redo_spec(s, a);
    let c = crash(s, r, mask);
    lemma_redo_len(s, a);
    lemma_redo_len(c, a);
    // WHY: replaying the prefix again from the crashed disk gives back the memory r, page by page.
    assert forall|p: int| 0 <= p < 8 implies #[trigger] redo_spec(c, a)[p] == r[p] by {
        if mask[p] {
            lemma_redo_page(c, r, a, p);
            lemma_redo_newest(s, a, p);
            lemma_redo_dominated(r, a, p);
        } else {
            lemma_redo_page(c, s, a, p);
        }
    }
    // WHY: a pointwise forall is not an equation the compose calls can rewrite with; =~= makes it one.
    assert(redo_spec(c, a) =~= r);
    assert(log =~= a + log.skip(i));
    lemma_redo_compose(c, a, log.skip(i));
    lemma_redo_compose(s, a, log.skip(i));
}

// MILESTONE (optional: change or delete)
proof fn lemma_redo_len(s: Seq<(nat, int)>, log: Seq<(nat, nat, int)>)
    ensures
        redo_spec(s, log).len() == s.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_redo_len(s, log.drop_last());
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_redo_compose(s: Seq<(nat, int)>, a: Seq<(nat, nat, int)>, b: Seq<(nat, nat, int)>)
    ensures
        redo_spec(s, a + b) == redo_spec(redo_spec(s, a), b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_redo_compose(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_redo_page(s1: Seq<(nat, int)>, s2: Seq<(nat, int)>, log: Seq<(nat, nat, int)>, p: int)
    requires
        s1.len() == s2.len(),
        0 <= p < s1.len(),
        s1[p] == s2[p],
    ensures
        redo_spec(s1, log)[p] == redo_spec(s2, log)[p],
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_redo_page(s1, s2, log.drop_last(), p);
        lemma_redo_len(s1, log.drop_last());
        lemma_redo_len(s2, log.drop_last());
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_redo_newest(s: Seq<(nat, int)>, log: Seq<(nat, nat, int)>, p: int)
    requires
        0 <= p < s.len(),
    ensures
        redo_spec(s, log)[p].0 >= s[p].0,
        forall|j: int| 0 <= j < log.len() && log[j].1 == p ==> redo_spec(s, log)[p].0 >= #[trigger] log[j].0,
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_redo_newest(s, log.drop_last(), p);
        lemma_redo_len(s, log.drop_last());
        // WHY: the call's forall fires on log.drop_last()[j], the goal's on log[j]; mention both.
        assert forall|j: int| 0 <= j < log.len() - 1 implies #[trigger] log[j] == log.drop_last()[j] by {}
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_redo_dominated(s: Seq<(nat, int)>, log: Seq<(nat, nat, int)>, p: int)
    requires
        0 <= p < s.len(),
        forall|j: int| 0 <= j < log.len() && log[j].1 == p ==> s[p].0 >= #[trigger] log[j].0,
    ensures
        redo_spec(s, log)[p] == s[p],
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_redo_dominated(s, log.drop_last(), p);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every milestone is an induction on the log (R1). The theorem does not need idempotence of
    the whole log. Name a = log.take(i), r = redo_spec(s, a) and c = crash(s, r, mask); prove
    "replaying the prefix a again from the crashed disk gives back the memory r",
    redo_spec(c, a) == r; then split log == a + log.skip(i) (R7) and compose (milestone 2).
H2. After the lengths lemma_redo_len(s, a) and lemma_redo_len(c, a) (R2), prove
    redo_spec(c, a)[p] == r[p] in an assert forall over 0 <= p < 8 (R5) with a case split on
    mask[p], then =~= (R6). Flushed: c[p] == r[p], so lemma_redo_page(c, r, a, p); r[p] is at
    least every lsn of a for p by lemma_redo_newest(s, a, p); so lemma_redo_dominated(r, a, p).
    Unflushed: c[p] == s[p], so lemma_redo_page(c, s, a, p). In the milestones: compose
    recurses on b.drop_last() and needs R3; page needs both lengths at log.drop_last(); newest
    needs that length and the forall bridge (R4); len and dominated need only the call.
H3. compose: decreases b.len(); if b.len() > 0 { lemma_redo_compose(s, a, b.drop_last());
            assert((a + b).drop_last() =~= a + b.drop_last()); }
    newest: after the call and lemma_redo_len(s, log.drop_last()):
            assert forall|j: int| 0 <= j < log.len() - 1 implies #[trigger] log[j] == log.drop_last()[j] by {}
    redo_restart: lemma_redo_len(s, a); lemma_redo_len(c, a);
      assert forall|p: int| 0 <= p < 8 implies #[trigger] redo_spec(c, a)[p] == r[p] by {
          if mask[p] { lemma_redo_page(c, r, a, p); lemma_redo_newest(s, a, p);
                       lemma_redo_dominated(r, a, p); }
          else { lemma_redo_page(c, s, a, p); } }
      assert(redo_spec(c, a) =~= r); assert(log =~= a + log.skip(i));
      lemma_redo_compose(c, a, log.skip(i)); lemma_redo_compose(s, a, log.skip(i));
*/
