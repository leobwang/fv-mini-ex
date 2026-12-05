// M213 | DRAM bank timing checker | 15-20 min | Ghost<Seq> command log, recursive most-recent spec fns returning Option, cached fields equal to spec fns of the log, push then drop_last extensionality, lemma call in a proof block, iff bool result, Option match, &mut self
// GOAL
//   A DRAM bank has rows; at most one row is open at a time. The memory controller sends the bank
//   four commands: ACT(row) opens (activates) a row, RD and WR read and write the open row, and
//   PRE (precharge) closes it. Named subset of the JEDEC rules (JEDEC is the standards body that
//   publishes the DRAM timing specifications): one bank; commands ACT, RD, WR, PRE; timing
//   parameters tRCD, tRAS, tRP, tWR only, as frozen minimum gaps in cycles:
//     tRCD = 14   ACT to the next RD or WR        tRP = 14   PRE to the next ACT
//     tRAS = 33   ACT to the next PRE             tWR = 16   WR to the next PRE
//   Simplification: JEDEC counts tWR (write recovery) from the end of the write data burst; here
//   it is measured from the WR command. No refresh, no bank groups, no other timings. Time is a
//   u64 cycle counter.
//   A Bank keeps a ghost log: every accepted (command, cycle) pair, oldest first. From it:
//     open_row(log)      the open row: the row of the latest ACT, or None after a PRE or at start
//     last_time(log, k)  the cycle of the latest command of kind k (Kind::Act, ::Rd, ::Wr, ::Pre),
//                        or None when there is none yet
//     gap_ok(prev, g, t) t >= p + g when prev is Some(p); true when prev is None (no constraint)
//     legal_next(log, cmd, t)  ACT needs a closed bank and tRP after the last PRE; RD and WR need
//                        an open row and tRCD after the last ACT; PRE needs an open row, tRAS
//                        after the last ACT and tWR after the last WR. (That last WR may be to an
//                        earlier row; then it precedes the last ACT, and tRAS = 33 > 16 already
//                        covers it when commands come in time order.)
//   The checker must be O(1), so a Bank caches what legal_next reads: open, act, pre, wr.
//   well_formed says each cache field equals its spec fn of the log (open == open_row(log),
//   act == last_time(log, Kind::Act), ...) and every cached cycle is below 2^62 (in_range).
//   Notation: `o matches Some(p) ==> P(p)` and `o is None` test an Option; old(self)/final(self)
//   are self on entry/on return.
//   1. ready(prev, gap, now): gap_ok for one cached cycle, in exec code.
//   2. lemma_push: open_row and last_time of log.push((c, t)), in terms of log.
//   3. try_issue(cmd, now): return legal_next(old log, cmd, now), and append (cmd, now) to the log
//      (updating the cache) iff it returns true. The bus issues commands in time order (now is at
//      least the last logged cycle; the proof does not need this) and now < 2^62.
//
// GUIDE
//   Entries R1–R5 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Cmd {
    Act(u64),
    Rd,
    Wr,
    Pre,
}

pub enum Kind {
    Act,
    Rd,
    Wr,
    Pre,
}

pub open spec fn kind_of(c: Cmd) -> Kind {
    match c {
        Cmd::Act(_) => Kind::Act,
        Cmd::Rd => Kind::Rd,
        Cmd::Wr => Kind::Wr,
        Cmd::Pre => Kind::Pre,
    }
}

pub open spec fn last_time(log: Seq<(Cmd, u64)>, k: Kind) -> Option<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        None
    } else if kind_of(log.last().0) == k {
        Some(log.last().1)
    } else {
        last_time(log.drop_last(), k)
    }
}

pub open spec fn open_row(log: Seq<(Cmd, u64)>) -> Option<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        None
    } else {
        match log.last().0 {
            Cmd::Act(row) => Some(row),
            Cmd::Pre => None,
            _ => open_row(log.drop_last()),
        }
    }
}

pub open spec fn gap_ok(prev: Option<u64>, gap: u64, t: u64) -> bool {
    match prev {
        Some(p) => t >= p + gap,
        None => true,
    }
}

pub open spec fn legal_next(log: Seq<(Cmd, u64)>, cmd: Cmd, t: u64) -> bool {
    match cmd {
        Cmd::Act(_) => open_row(log) is None && gap_ok(last_time(log, Kind::Pre), 14, t),
        Cmd::Rd => open_row(log) is Some && gap_ok(last_time(log, Kind::Act), 14, t),
        Cmd::Wr => open_row(log) is Some && gap_ok(last_time(log, Kind::Act), 14, t),
        Cmd::Pre => open_row(log) is Some && gap_ok(last_time(log, Kind::Act), 33, t)
            && gap_ok(last_time(log, Kind::Wr), 16, t),
    }
}

pub open spec fn in_range(o: Option<u64>) -> bool {
    o matches Some(p) ==> p < 0x4000_0000_0000_0000
}

pub struct Bank {
    pub open: Option<u64>,
    pub act: Option<u64>,
    pub pre: Option<u64>,
    pub wr: Option<u64>,
    pub log: Ghost<Seq<(Cmd, u64)>>,
}
// END SPEC

/* SKELETON · ready
  Given (frozen, nothing to write): Cmd, Kind, kind_of, last_time, open_row, gap_ok, legal_next,
  in_range, Bank, and below it well_formed and new.
  1. match prev, one arm per variant; each arm returns, in exec code, what gap_ok's arm says.  R1
     The Some arm adds two u64s, so it has an overflow goal (the sum is below 2^64). Its
     context: in_range(prev) gives p < 2^62 once the arm has bound p, and gap <= 64.          R1
  Checkpoints. With `Some(p) => true`: "postcondition not satisfied" on
  `b == gap_ok(prev, gap, now)`. With `requires true, gap <= 64` in a copy (no in_range):
  "possible arithmetic underflow/overflow" on `p + gap`. Try them on a copy:
  tools/check-file <copy>.rs.
*/
// BEGIN SPEC
fn ready(prev: Option<u64>, gap: u64, now: u64) -> (b: bool)
    requires
        in_range(prev),
        gap <= 64,
    ensures
        b == gap_ok(prev, gap, now),
// END SPEC
{
    match prev {
        // WHY: in_range(prev) bounds p below 2^62, so this exec + cannot overflow.
        Some(p) => now >= p + gap,
        None => true,
    }
}

/* SKELETON · lemma_push
  Write x for (c, t) and L for log.push(x).
  1. Both spec fns unfold one level on L by themselves, because L.len() > 0 and L.last() == x.
     So the cases that stop at x need nothing: open_row with c an ACT or a PRE, and last_time
     with kind_of(c) == k.                                                                   R2
  2. The other cases recurse on L.drop_last(), and the verifier does not know that this is log.
     One assert gives it, with =~= (extensionality: compare element by element). It serves
     both ensures, the forall over every k included.                                          R2
  Checkpoints. Without the step-2 assert: "postcondition not satisfied" on both ensures, the
  open_row(log.push((c, t))) clause and the forall clause.
*/
// BEGIN SPEC
proof fn lemma_push(log: Seq<(Cmd, u64)>, c: Cmd, t: u64)
    ensures
        open_row(log.push((c, t))) == match c {
            Cmd::Act(row) => Some(row),
            Cmd::Pre => None,
            _ => open_row(log),
        },
        forall|k: Kind| #[trigger] last_time(log.push((c, t)), k)
            == if kind_of(c) == k { Some(t) } else { last_time(log, k) },
// END SPEC
{
    // WHY: last_time and open_row recurse on drop_last; the verifier needs this to step back to log.
    assert(log.push((c, t)).drop_last() =~= log);
}

impl Bank {
    // BEGIN SPEC
    pub open spec fn well_formed(&self) -> bool {
        &&& self.open == open_row(self.log@)
        &&& self.act == last_time(self.log@, Kind::Act)
        &&& self.pre == last_time(self.log@, Kind::Pre)
        &&& self.wr == last_time(self.log@, Kind::Wr)
        &&& in_range(self.act) && in_range(self.pre) && in_range(self.wr)
    }

    /// Given: a closed bank with an empty log.
    fn new() -> (b: Bank)
        ensures
            b.well_formed(),
            b.log@ == Seq::<(Cmd, u64)>::empty(),
    {
        Bank { open: None, act: None, pre: None, wr: None, log: Ghost(Seq::empty()) }
    }
    // END SPEC

    /* SKELETON · try_issue
      1. let ok = match cmd { … }: legal_next's arms, one per command, read from the cache only
         (the log is ghost). Replace each open_row(log) test by the same test on the cache field
         well_formed equates with open_row, and each gap_ok(last_time(log, k), g, now) by ready
         on the field well_formed equates with last_time(log, k), with the same g.            R3
      2. if !ok { return false; }  Nothing changed, and r == legal_next holds because !ok is
         !legal_next. Below this line ok is true.                                            R3
      3. proof { lemma_push(self.log@, cmd, now); } before the log changes: its ensures, about
         self.log@.push((cmd, now)), are what well_formed needs for the new log.              R4
      4. match cmd, and in each arm set every cache field that the command changes to its spec
         fn of the pushed log; leave the other fields alone. lemma_push's ensures say which
         change and to what: open_row changes on ACT and PRE only, and last_time(·, k) only for
         k == kind_of(cmd).                                                                   R5
         The in_range part needs nothing more: the new cycle is now < 2^62.
      5. self.log = Ghost(self.log@.push((cmd, now))); then return true.                     R4
      Checkpoints. Without step 3: "postcondition not satisfied" on final(self).well_formed() (the
      tree marks `open == open_row(…)` ✘ and then `act == last_time(…, Act)` ✘). Without the WR
      update in step 4: the same error, with `wr == last_time(…, Wr)` ✘. Without step 5:
      "postcondition not satisfied" on final(self).well_formed() and on
      `r ==> final(self).log@ == old(self).log@.push((cmd, now))`. Without step 2:
      "postcondition not satisfied" on `r == legal_next(old(self).log@, cmd, now)`.
    */
    // BEGIN SPEC
    fn try_issue(&mut self, cmd: Cmd, now: u64) -> (r: bool)
        requires
            old(self).well_formed(),
            now < 0x4000_0000_0000_0000,
            old(self).log@.len() > 0 ==> old(self).log@.last().1 <= now,
        ensures
            final(self).well_formed(),
            r == legal_next(old(self).log@, cmd, now),
            r ==> final(self).log@ == old(self).log@.push((cmd, now)),
            !r ==> final(self).log@ == old(self).log@,
    // END SPEC
    {
        let ok = match cmd {
            Cmd::Act(_) => self.open.is_none() && ready(self.pre, 14, now),
            Cmd::Rd | Cmd::Wr => self.open.is_some() && ready(self.act, 14, now),
            Cmd::Pre => self.open.is_some() && ready(self.act, 33, now) && ready(self.wr, 16, now),
        };
        if !ok {
            return false;
        }
        // WHY: called before the push, so self.log@ is still the old log.
        proof {
            lemma_push(self.log@, cmd, now);
        }
        match cmd {
            Cmd::Act(row) => {
                self.open = Some(row);
                self.act = Some(now);
            },
            Cmd::Rd => {},
            Cmd::Wr => {
                self.wr = Some(now);
            },
            Cmd::Pre => {
                self.open = None;
                self.pre = Some(now);
            },
        }
        self.log = Ghost(self.log@.push((cmd, now)));
        true
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ready is a match on prev (R1). lemma_push needs one fact the verifier lacks: what
    log.push((c, t)).drop_last() is (R2). try_issue checks with the cache (R3), then calls
    lemma_push on the old log, pushes onto the ghost log (R4) and updates the cache (R5): W1 is
    the same shape on a door log.
H2. try_issue in order: ok from self.open and ready on self.pre / self.act / self.wr; return
    false when !ok; lemma_push(self.log@, cmd, now) in a proof block; a match on cmd that sets
    the fields the new command changes (ACT: open, act; PRE: open, pre; WR: wr; RD: none); then
    the Ghost push and true.
H3. ready: match prev { Some(p) => now >= p + gap, None => true }
    lemma_push: assert(log.push((c, t)).drop_last() =~= log);
    try_issue, after `if !ok { return false; }`:
        proof { lemma_push(self.log@, cmd, now); }
        match cmd {
            Cmd::Act(row) => { self.open = Some(row); self.act = Some(now); }
            Cmd::Rd => {}
            Cmd::Wr => { self.wr = Some(now); }
            Cmd::Pre => { self.open = None; self.pre = Some(now); }
        }
        self.log = Ghost(self.log@.push((cmd, now)));
        true
*/
