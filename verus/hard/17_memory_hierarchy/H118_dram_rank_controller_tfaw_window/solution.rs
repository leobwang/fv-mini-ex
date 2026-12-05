// H118 | DRAM rank controller and the tFAW window | 1-2 h | Ghost<Seq> command log filtered per bank, learner-written well_formed over a Vec of Copy structs, explicit #![trigger] on a per-bank forall, push lemma with a forall over banks, last-four window kept by push and remove(0), induction with a two-index ensures, counting spec fn over a sorted Seq, milestones
// GOAL
//   A DRAM rank is a group of banks behind one command bus. Each bank has rows, at most one open
//   at a time: ACT(row) opens (activates) a row, RD and WR read and write the open row, PRE
//   (precharge) closes it. Named JEDEC subset: one rank of 8 banks (ids 0..7); commands ACT, RD,
//   WR, PRE; only these timing parameters, as frozen cycle counts:
//     per bank:  tRCD = 14  ACT to the next RD or WR     tRP = 14  PRE to the next ACT
//                tRAS = 33  ACT to the next PRE          tWR = 16  WR to the next PRE
//     rank-wide, between ACTs of any banks:
//                tRRD = 4   an ACT at least 4 cycles after the previous ACT
//                tFAW = 24  an ACT at least 24 cycles after the ACT four before it
//                tFAW > 4 * tRRD: under tRRD and the bank rules alone, ACTs to six banks at
//                cycles 0, 4, ..., 20 would all fall in 24 cycles. tFAW caps that at four.
//   No tCCD, no refresh, no bank groups. Time is a u64 cycle counter.
//   The ghost log holds every accepted (bank, command, cycle), oldest first. From it:
//     bank_log(log, b)   the (command, cycle) pairs of bank b, oldest first
//     open_row(l)        the row of l's latest ACT; None after a PRE, or when there is none
//     last_time(l, k)    the cycle of l's latest command of kind k (Kind::Act, ::Rd, ::Wr, ::Pre),
//                        or None when there is none yet
//     gap_ok(prev, g, t) t >= p + g when prev is Some(p); true when prev is None
//     bank_ok(l, cmd, t) one bank's rules: ACT needs a closed bank and tRP after the last PRE;
//                        RD and WR need an open row and tRCD after the last ACT; PRE needs an
//                        open row, tRAS after the last ACT and tWR after the last WR
//     acts(log)          the cycles of all ACTs, of every bank, oldest first
//     rank_ok(a, t)      tRRD after a.last() and tFAW after a[a.len() - 4], each when it exists
//     legal_next(log, b, cmd, t)  bank_ok on bank b's log, and for an ACT also rank_ok on acts(log)
//     legal_log(log)     every entry was legal_next for the entries before it
//     count_in(s, lo, hi)  how many entries of s lie in [lo, hi)
//   A Rank caches what legal_next reads: banks (8 BankCache values: open, act, pre, wr) and
//   recent (the latest ACT cycles of acts(log), at most 4, oldest first). in_range(o) says a
//   cached cycle is below 2^62. `o matches Some(p) ==> P(p)`, `c is Act` test a variant;
//   old(self)/final(self) are self on entry/on return.
//   1. well_formed (yours to write, outside the spec): the invariant tying the caches to the log.
//   2. new(): a Rank with an empty log.
//   3. try_issue(bank, cmd, now): return legal_next(old log, bank, cmd, now), and append
//      (bank, cmd, now) iff it returns true, reading only the caches. now is at least the last
//      logged cycle (the proof does not need this) and below 2^62.
//   4. window_bound: in every legal log, at most 4 ACTs fall in any 24-cycle window [t, t + 24).
//
// GUIDE
//   Entries R1–R6 and worked combination W1, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   well_formed and the three functions below have SKELETONs: the order in which those entries
//   are used. The four milestones at the end of the file carry the push facts and the window
//   theorem.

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

pub open spec fn last_time(l: Seq<(Cmd, u64)>, k: Kind) -> Option<u64>
    decreases l.len(),
{
    if l.len() == 0 {
        None
    } else if kind_of(l.last().0) == k {
        Some(l.last().1)
    } else {
        last_time(l.drop_last(), k)
    }
}

pub open spec fn open_row(l: Seq<(Cmd, u64)>) -> Option<u64>
    decreases l.len(),
{
    if l.len() == 0 {
        None
    } else {
        match l.last().0 {
            Cmd::Act(row) => Some(row),
            Cmd::Pre => None,
            _ => open_row(l.drop_last()),
        }
    }
}

pub open spec fn gap_ok(prev: Option<u64>, gap: u64, t: u64) -> bool {
    match prev {
        Some(p) => t >= p + gap,
        None => true,
    }
}

pub open spec fn bank_ok(l: Seq<(Cmd, u64)>, cmd: Cmd, t: u64) -> bool {
    match cmd {
        Cmd::Act(_) => open_row(l) is None && gap_ok(last_time(l, Kind::Pre), 14, t),
        Cmd::Rd => open_row(l) is Some && gap_ok(last_time(l, Kind::Act), 14, t),
        Cmd::Wr => open_row(l) is Some && gap_ok(last_time(l, Kind::Act), 14, t),
        Cmd::Pre => open_row(l) is Some && gap_ok(last_time(l, Kind::Act), 33, t)
            && gap_ok(last_time(l, Kind::Wr), 16, t),
    }
}

pub open spec fn bank_log(log: Seq<(usize, Cmd, u64)>, b: usize) -> Seq<(Cmd, u64)>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else if log.last().0 == b {
        bank_log(log.drop_last(), b).push((log.last().1, log.last().2))
    } else {
        bank_log(log.drop_last(), b)
    }
}

pub open spec fn acts(log: Seq<(usize, Cmd, u64)>) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else if log.last().1 is Act {
        acts(log.drop_last()).push(log.last().2)
    } else {
        acts(log.drop_last())
    }
}

pub open spec fn rank_ok(a: Seq<u64>, t: u64) -> bool {
    &&& a.len() >= 1 ==> a.last() + 4 <= t
    &&& a.len() >= 4 ==> a[a.len() - 4] + 24 <= t
}

pub open spec fn legal_next(log: Seq<(usize, Cmd, u64)>, b: usize, cmd: Cmd, t: u64) -> bool {
    &&& bank_ok(bank_log(log, b), cmd, t)
    &&& cmd is Act ==> rank_ok(acts(log), t)
}

pub open spec fn legal_log(log: Seq<(usize, Cmd, u64)>) -> bool
    decreases log.len(),
{
    log.len() == 0 || (legal_log(log.drop_last())
        && legal_next(log.drop_last(), log.last().0, log.last().1, log.last().2))
}

pub open spec fn count_in(s: Seq<u64>, lo: int, hi: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_in(s.drop_last(), lo, hi) + if lo <= s.last() < hi { 1nat } else { 0nat }
    }
}

pub open spec fn in_range(o: Option<u64>) -> bool {
    o matches Some(p) ==> p < 0x4000_0000_0000_0000
}

#[derive(Clone, Copy)]
pub struct BankCache {
    pub open: Option<u64>,
    pub act: Option<u64>,
    pub pre: Option<u64>,
    pub wr: Option<u64>,
}

pub struct Rank {
    pub banks: Vec<BankCache>,
    pub recent: Vec<u64>,
    pub log: Ghost<Seq<(usize, Cmd, u64)>>,
}

/// Given: gap_ok for one cached cycle, in exec code.
fn ready(prev: Option<u64>, gap: u64, now: u64) -> (b: bool)
    requires
        in_range(prev),
        gap <= 64,
    ensures
        b == gap_ok(prev, gap, now),
{
    match prev {
        Some(p) => now >= p + gap,
        None => true,
    }
}
// END SPEC

/* SKELETON · well_formed
  Not frozen: the invariant is yours, and new and try_issue are proved against it. Its
  conjuncts, by role (H3 has the formulas):
  1. banks has 8 entries.
  2. Per bank, one forall over b: usize with b < 8. Name c = self.banks@[b as int] and
     l = bank_log(self.log@, b) with lets inside the body; then each field of c is its spec fn
     of l (open == open_row(l), and act, pre, wr == last_time(l, ·) of that kind), and act, pre,
     wr are in_range (ready's requires). A body with lets has no automatic trigger, so write
     #![trigger self.banks@[b as int]] right after forall|b: usize|: try_issue reads
     self.banks[bank], and that read is the mention that fires the forall at bank.             R1
  3. recent.len() is acts(log).len() below 4 ACTs, else 4.
  4. Per index, one forall over i: int with 0 <= i < recent.len(): recent@[i] is entry
     a.len() - recent.len() + i of a = acts(log) (a let), and recent@[i] < 2^62 (the bound
     try_issue's + needs). Trigger: recent@[i].                                                R2
  Checkpoints. With no trigger: "Could not automatically infer triggers for this quantifier".
  With #![trigger bank_log(self.log@, b)] instead: "precondition not satisfied" at try_issue's
  first ready call (in_range ✘). Without the bound in conjunct 4: two "possible arithmetic
  underflow/overflow" errors, whose source lines are the tRRD + 4 and the tFAW + 24 reads of
  recent; the ✔/✘ tree is printed under the first only (tmp% + 4 ✘). Try them on a copy of
  your finished file: tools/check-file <copy>.rs.
*/
impl Rank {
    pub open spec fn well_formed(&self) -> bool {
        let a = acts(self.log@);
        &&& self.banks.len() == 8
        // WHY: the body has lets, so no trigger is inferred; this one fires on try_issue's read.
        &&& forall|b: usize| #![trigger self.banks@[b as int]] b < 8 ==> {
                let c = self.banks@[b as int];
                let l = bank_log(self.log@, b);
                &&& c.open == open_row(l)
                &&& c.act == last_time(l, Kind::Act)
                &&& c.pre == last_time(l, Kind::Pre)
                &&& c.wr == last_time(l, Kind::Wr)
                &&& in_range(c.act) && in_range(c.pre) && in_range(c.wr)
            }
        &&& self.recent.len() == if a.len() < 4 { a.len() } else { 4 }
        &&& forall|i: int| 0 <= i < self.recent.len() ==> #[trigger] self.recent@[i]
                == a[a.len() - self.recent.len() + i] && self.recent@[i] < 0x4000_0000_0000_0000
    }
}

impl Rank {
    /* SKELETON · new
      1. One BankCache c with all four fields None; banks = vec![c; 8] (eight copies of a Copy
         struct), recent = Vec::new(), log = Ghost(Seq::empty()). bank_log and acts of the
         empty log unfold to the empty Seq by themselves, so the foralls need nothing.        R3
      Checkpoints. With vec![c; 7]: "postcondition not satisfied" on r.well_formed() (the
      tree marks spec_vec_len(r.banks) == 8 ✘).
    */
    // BEGIN SPEC
    fn new() -> (r: Rank)
        ensures
            r.well_formed(),
            r.log@ == Seq::<(usize, Cmd, u64)>::empty(),
    // END SPEC
    {
        let c = BankCache { open: None, act: None, pre: None, wr: None };
        Rank { banks: vec![c; 8], recent: Vec::new(), log: Ghost(Seq::empty()) }
    }

    /* SKELETON · try_issue
      1. let c = self.banks[bank]; a copy of the bank's cache. With well_formed's trigger, this
         read gives conjunct 2 at bank: c's fields are the spec fns of bank_log(old log, bank).
         let n = self.recent.len();                                                           R3 R1
      2. let ok = match cmd { … }: legal_next arm by arm, from the caches only. The bank part
         is bank_ok, with ready for each gap_ok and is_none() / is_some() on c.open (R3). An
         ACT also checks rank_ok(a, now), a = acts(old log), from recent alone: work out from
         conjuncts 3 and 4 which entry of recent is a.last() and which is a[a.len() - 4], and
         for which n each exists. Conjunct 4's bound keeps both + below 2^64.
      3. if !ok { return false; }  Nothing changed. Below this line ok is true.
      4. proof { lemma_issue_push(self.log@, bank, cmd, now); } while self.log@ is still the old
         log (milestone 1). Its ensures say what bank_log and acts of the pushed log are, for
         every bank, and what open_row and last_time of the pushed bank log are.              R4
      5. let c2 = match cmd { … }: the BankCache for the pushed bank log. Per arm, change the
         fields that step 4's open_row and last_time ensures change for that kind, with struct
         update syntax (BankCache { f: …, ..c }) keeping the rest. Then self.banks.set(bank, c2).
         The other banks need no line: their slots are unchanged and step 4's forall says their
         bank_log is too.                                                                      R3
      6. An ACT also records now in recent: self.recent.push(now), then, if recent had 4
         entries (n == 4), self.recent.remove(0) drops the oldest.                             R2
      7. self.log = Ghost(self.log@.push((bank, cmd, now))); then true.
      Checkpoints. Without step 4: "postcondition not satisfied" on final(self).well_formed().
      Without the set in step 5: the same. Without the remove(0) in step 6: two "postcondition
      not satisfied" errors, on final(self).well_formed() and on final(self).recent.len() <= 4;
      the tree is printed under the first only (the recent.len() conjunct ✘). Without
      step 7: "postcondition not satisfied" on final(self).well_formed() and on
      r ==> final(self).log@ == old(self).log@.push((bank, cmd, now)). Without step 3:
      "postcondition not satisfied" on r == legal_next(old(self).log@, bank, cmd, now).
    */
    // BEGIN SPEC
    fn try_issue(&mut self, bank: usize, cmd: Cmd, now: u64) -> (r: bool)
        requires
            old(self).well_formed(),
            bank < 8,
            now < 0x4000_0000_0000_0000,
            old(self).log@.len() > 0 ==> old(self).log@.last().2 <= now,
        ensures
            final(self).well_formed(),
            r == legal_next(old(self).log@, bank, cmd, now),
            r ==> final(self).log@ == old(self).log@.push((bank, cmd, now)),
            !r ==> final(self).log@ == old(self).log@,
            final(self).recent.len() <= 4,
    // END SPEC
    {
        let c = self.banks[bank];
        let n = self.recent.len();
        let ok = match cmd {
            Cmd::Act(_) => c.open.is_none() && ready(c.pre, 14, now)
                && (n == 0 || now >= self.recent[n - 1] + 4)
                && (n < 4 || now >= self.recent[0] + 24),
            Cmd::Rd | Cmd::Wr => c.open.is_some() && ready(c.act, 14, now),
            Cmd::Pre => c.open.is_some() && ready(c.act, 33, now) && ready(c.wr, 16, now),
        };
        if !ok {
            return false;
        }
        // WHY: called before the push, so self.log@ is still the old log.
        proof {
            lemma_issue_push(self.log@, bank, cmd, now);
        }
        let c2 = match cmd {
            Cmd::Act(row) => BankCache { open: Some(row), act: Some(now), ..c },
            Cmd::Rd => c,
            Cmd::Wr => BankCache { wr: Some(now), ..c },
            Cmd::Pre => BankCache { open: None, pre: Some(now), ..c },
        };
        self.banks.set(bank, c2);
        match cmd {
            Cmd::Act(_) => {
                self.recent.push(now);
                if n == 4 {
                    self.recent.remove(0);
                }
            },
            _ => {},
        }
        self.log = Ghost(self.log@.push((bank, cmd, now)));
        true
    }
}

/* SKELETON · window_bound
  The window theorem, from milestones 2-4 (write their bodies first).
  1. lemma_acts_sorted(log): induction on log, one recursive call on log.drop_last() when
     log.len() > 0. Its two ensures are two-index foralls (every i <= j, every i + 4 <= j), so
     the induction hypothesis covers pairs that are not neighbours. For a new ACT at t,
     legal_log(log) gives rank_ok(acts(log.drop_last()), t), and the hypothesis carries
     a.last() + 4 <= t and a[a.len() - 4] + 24 <= t back to every earlier index. When the last
     entry is an ACT, also assert acts(log) == acts(log.drop_last()).push(log.last().2): the
     unfolding of acts, named, so the solver reads acts(log)[j] as an entry of that push.       R5
  2. lemma_count_after(s, lo, hi, m): "if the first m entries are below lo, at most
     s.len() - m entries lie in [lo, hi)". Induction peeling the last entry: one recursive call
     on s.drop_last(), with an m that meets its requires on the shorter Seq.                   R6
  3. lemma_window(s, t): induction on s, with n = s.len() and r = s.drop_last(); the recursive
     call on r covers a last entry outside [t, t + 24). When it is inside, count_in(r) <= 3 is
     needed: one lemma_count_after call on r, with m the number of leading entries of r known
     to lie below t. The tFAW forall (i + 4 <= j) applied with j = n - 1 says which entry that
     is, and sortedness extends it to all earlier ones; a short s, where that entry does not
     exist, is a second case with its own m.                                                   W1
  4. window_bound: lemma_acts_sorted(log), then lemma_window(acts(log), t).
  Checkpoints. Without step 4's first call: "precondition not satisfied" at the
  lemma_window call. Without its second call: "postcondition not satisfied" on
  count_in(acts(log), t, t + 24) <= 4. In lemma_window, without either lemma_count_after call
  or without the recursive call: "postcondition not satisfied" on its ensures. In
  lemma_acts_sorted, without the recursive call: "postcondition not satisfied" on both
  ensures, and the same without the acts assert. In lemma_count_after, without the recursive
  call: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn window_bound(log: Seq<(usize, Cmd, u64)>, t: int)
    requires
        legal_log(log),
    ensures
        count_in(acts(log), t, t + 24) <= 4,
// END SPEC
{
    lemma_acts_sorted(log);
    lemma_window(acts(log), t);
}

// MILESTONE (optional: change or delete)
proof fn lemma_issue_push(log: Seq<(usize, Cmd, u64)>, b: usize, c: Cmd, t: u64)
    ensures
        forall|b2: usize| #[trigger] bank_log(log.push((b, c, t)), b2)
            == if b2 == b { bank_log(log, b2).push((c, t)) } else { bank_log(log, b2) },
        acts(log.push((b, c, t))) == if c is Act { acts(log).push(t) } else { acts(log) },
        open_row(bank_log(log, b).push((c, t))) == match c {
            Cmd::Act(row) => Some(row),
            Cmd::Pre => None,
            _ => open_row(bank_log(log, b)),
        },
        forall|k: Kind| #[trigger] last_time(bank_log(log, b).push((c, t)), k)
            == if kind_of(c) == k { Some(t) } else { last_time(bank_log(log, b), k) },
{
    // WHY: bank_log, acts, open_row and last_time all recurse on drop_last.
    assert(log.push((b, c, t)).drop_last() =~= log);
    assert(bank_log(log, b).push((c, t)).drop_last() =~= bank_log(log, b));
}

// MILESTONE (optional: change or delete)
proof fn lemma_acts_sorted(log: Seq<(usize, Cmd, u64)>)
    requires
        legal_log(log),
    ensures
        forall|i: int, j: int| 0 <= i <= j < acts(log).len() ==> acts(log)[i] <= acts(log)[j],
        forall|i: int, j: int| 0 <= i && i + 4 <= j < acts(log).len()
            ==> acts(log)[i] + 24 <= acts(log)[j],
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_acts_sorted(log.drop_last());
        if log.last().1 is Act {
            // WHY: names the new entry's place; without it the solver gives up on the foralls.
            assert(acts(log) == acts(log.drop_last()).push(log.last().2));
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_count_after(s: Seq<u64>, lo: int, hi: int, m: int)
    requires
        0 <= m <= s.len(),
        forall|k: int| 0 <= k < m ==> s[k] < lo,
    ensures
        count_in(s, lo, hi) <= s.len() - m,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_after(s.drop_last(), lo, hi, if m == s.len() { m - 1 } else { m });
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_window(s: Seq<u64>, t: int)
    requires
        forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j],
        forall|i: int, j: int| 0 <= i && i + 4 <= j < s.len() ==> s[i] + 24 <= s[j],
    ensures
        count_in(s, t, t + 24) <= 4,
    decreases s.len(),
{
    if s.len() > 0 {
        let n = s.len() as int;
        let r = s.drop_last();
        lemma_window(r, t);
        if t <= s.last() < t + 24 {
            // WHY: s[n - 5] + 24 <= s.last() < t + 24, so the first n - 4 entries are below t.
            if n >= 5 {
                lemma_count_after(r, t, t + 24, n - 4);
            } else {
                lemma_count_after(r, t, t + 24, 0);
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. well_formed is the bank checker's cache invariant once per bank, plus the tFAW ring's
    window clause for recent (R1, R2). try_issue reads a copy of the bank's cache (R3), checks,
    calls milestone 1 on the old log (R4), writes the new cache back with set (R3), slides the
    window (R2) and pushes the log. The window theorem is three inductions (R5, R6, W1).
H2. Per-bank forall: #![trigger self.banks@[b as int]], with lets c and l in the body.
    lemma_issue_push: two drop_last asserts, one on the rank log and one on bank b's log.
    lemma_acts_sorted: its recursive call, plus (last entry an ACT) an assert that acts(log) is
    acts(log.drop_last()) pushed with that cycle. lemma_count_after: its recursive call at m or
    m - 1. lemma_window: the
    recursive call on s.drop_last(), and when s.last() is in the window, lemma_count_after at
    m = n - 4 (n >= 5) or m = 0.
H3. well_formed:
        let a = acts(self.log@);
        &&& self.banks.len() == 8
        &&& forall|b: usize| #![trigger self.banks@[b as int]] b < 8 ==> {
                let c = self.banks@[b as int];
                let l = bank_log(self.log@, b);
                &&& c.open == open_row(l)
                &&& c.act == last_time(l, Kind::Act)
                &&& c.pre == last_time(l, Kind::Pre)
                &&& c.wr == last_time(l, Kind::Wr)
                &&& in_range(c.act) && in_range(c.pre) && in_range(c.wr)
            }
        &&& self.recent.len() == if a.len() < 4 { a.len() } else { 4 }
        &&& forall|i: int| 0 <= i < self.recent.len() ==> #[trigger] self.recent@[i]
                == a[a.len() - self.recent.len() + i] && self.recent@[i] < 0x4000_0000_0000_0000
    lemma_issue_push: assert(log.push((b, c, t)).drop_last() =~= log);
                      assert(bank_log(log, b).push((c, t)).drop_last() =~= bank_log(log, b));
    lemma_acts_sorted: if log.len() > 0 { lemma_acts_sorted(log.drop_last());
        if log.last().1 is Act {
            assert(acts(log) == acts(log.drop_last()).push(log.last().2)); } }
    lemma_count_after: if s.len() > 0 {
        lemma_count_after(s.drop_last(), lo, hi, if m == s.len() { m - 1 } else { m }); }
    lemma_window: if s.len() > 0 { let n = s.len() as int; let r = s.drop_last();
        lemma_window(r, t);
        if t <= s.last() < t + 24 {
            if n >= 5 { lemma_count_after(r, t, t + 24, n - 4); }
            else { lemma_count_after(r, t, t + 24, 0); } } }
*/
