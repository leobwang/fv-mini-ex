// M216 | FR-FCFS with a row-hit cap | 15-20 min | recursive first-match spec, search loop, induction over an event trace, Vec::remove on parallel Vecs, struct == with a Seq field, DRAM scheduling fairness
// GOAL
//   Named subset: one DRAM bank with one request queue; no timing parameters, no refresh. The
//   bank keeps one row open in its row buffer, and a request to the open row (a row hit) is
//   served without opening a new row. FR-FCFS (first-ready, first-come first-served) serves the
//   OLDEST row hit ahead of older requests to other rows. To stop it starving the oldest request
//   (the head, q[0]), a cap of 4 limits how many picks in a row may pass over the head.
//   Spec state BankState: q, the queue of (request id, row) pairs, oldest first; open, the open
//   row; streak, the picks in a row that passed over the head.
//     first_hit(q, row, i)  the first index k >= i with q[k].1 == row, or q.len() when none
//     choice(s)             first_hit(s.q, s.open, 0) when s.streak < 4 and that index is
//                           < s.q.len() (some request hits), else 0 (the head)
//     pick(s)               removes q[choice(s)], opens its row, and sets streak to streak + 1
//                           when choice(s) > 0, else to 0
//   A trace evs: Seq<Ev> has events Arrive(id, row) (append a request) and Pick (serve one).
//   bypasses(s, evs) counts the Picks that pass over the head before the Pick that serves it
//   (choice == 0); it is 0 when the queue is empty (there is no head). The given lemma
//   head_stays proves that a Pick with choice > 0 and an Arrive both keep the same request at
//   q[0], so every bypass counted is against one request. Seq notation, on q: q.push(x) appends
//   x, q.remove(i) drops entry i (later entries move down one), q.drop_first() drops q[0].
//   1. bounded_bypass: from a state with streak <= 4, every trace passes over the head at most
//      4 - streak more times (with head_stays: the head request waits at most 4 - streak picks).
//   2. find_hit: a search loop that returns first_hit(view().q, open_row, 0).
//   3. serve: the exec pick on BankQueue, whose parallel Vecs ids[k], rows[k] are request k
//      (view().q[k] == (ids[k], rows[k])). It returns choice(old view) and leaves the view at
//      pick(old view).
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct BankState {
    pub q: Seq<(u64, u64)>,
    pub open: u64,
    pub streak: nat,
}

pub enum Ev {
    Arrive(u64, u64),
    Pick,
}

pub open spec fn first_hit(q: Seq<(u64, u64)>, row: u64, i: nat) -> nat
    decreases q.len() - i,
{
    if i >= q.len() {
        q.len()
    } else if q[i as int].1 == row {
        i
    } else {
        first_hit(q, row, i + 1)
    }
}

pub open spec fn choice(s: BankState) -> nat {
    if s.streak < 4 && first_hit(s.q, s.open, 0) < s.q.len() {
        first_hit(s.q, s.open, 0)
    } else {
        0
    }
}

pub open spec fn pick(s: BankState) -> BankState {
    BankState {
        q: s.q.remove(choice(s) as int),
        open: s.q[choice(s) as int].1,
        streak: if choice(s) > 0 { s.streak + 1 } else { 0 },
    }
}

pub open spec fn arrive(s: BankState, id: u64, row: u64) -> BankState {
    BankState { q: s.q.push((id, row)), open: s.open, streak: s.streak }
}

pub open spec fn bypasses(s: BankState, evs: Seq<Ev>) -> nat
    decreases evs.len(),
{
    if evs.len() == 0 || s.q.len() == 0 {
        0
    } else {
        match evs[0] {
            Ev::Arrive(id, row) => bypasses(arrive(s, id, row), evs.drop_first()),
            Ev::Pick => if choice(s) == 0 {
                0
            } else {
                1 + bypasses(pick(s), evs.drop_first())
            },
        }
    }
}

// Given (proved here, nothing to write): the head does not move until it is served.
proof fn head_stays(s: BankState, id: u64, row: u64)
    requires
        s.q.len() > 0,
    ensures
        arrive(s, id, row).q[0] == s.q[0],
        choice(s) > 0 ==> pick(s).q.len() > 0 && pick(s).q[0] == s.q[0],
{
}
// END SPEC

/* SKELETON · bounded_bypass
  By induction on the trace (`decreases evs.len()` is given). bypasses peels off evs[0], so the
  proof does too: one recursive call per arm, at the state bypasses recurses on.
  1. evs empty or s.q empty (bypasses' first branch): bypasses is 0, which is <= 4 - streak.
     Nothing to write; put the rest under if evs.len() > 0 (adding && s.q.len() > 0 is
     allowed, not needed: bypasses is 0 there and the bound holds either way).
  2. Otherwise match evs[0]:                                                                 R1
       Arrive(id, row)  call bounded_bypass(arrive(s, id, row), evs.drop_first()).            R1
                        arrive keeps streak, so the call's requires holds.
       Pick             when choice(s) > 0: call bounded_bypass(pick(s), evs.drop_first()).   W1
                        choice(s) > 0 only in choice's first branch, where s.streak < 4, so
                        pick(s).streak == s.streak + 1 <= 4 and 1 + (4 - (streak + 1)) is the
                        bound. When choice(s) == 0, bypasses is 0: nothing to write.
  Checkpoints (try them on a copy with tools/check-file <copy>). Without the Arrive call, or
  without the Pick call: "postcondition not satisfied" on the one ensures clause.
*/
// BEGIN SPEC
proof fn bounded_bypass(s: BankState, evs: Seq<Ev>)
    requires
        s.streak <= 4,
    ensures
        bypasses(s, evs) <= 4 - s.streak,
    decreases evs.len(),
// END SPEC
{
    if evs.len() > 0 && s.q.len() > 0 {
        match evs[0] {
            Ev::Arrive(id, row) => {
                bounded_bypass(arrive(s, id, row), evs.drop_first());
            },
            Ev::Pick => {
                if choice(s) > 0 {
                    bounded_bypass(pick(s), evs.drop_first());
                }
            },
        }
    }
}

// BEGIN SPEC
pub struct BankQueue {
    pub ids: Vec<u64>,
    pub rows: Vec<u64>,
    pub open_row: u64,
    pub streak: u32,
}

impl BankQueue {
    pub open spec fn well_formed(&self) -> bool {
        &&& self.ids.len() == self.rows.len()
        &&& self.streak <= 4
    }

    pub open spec fn view(&self) -> BankState {
        BankState {
            q: Seq::new(self.rows.len() as nat, |k: int| (self.ids[k], self.rows[k])),
            open: self.open_row,
            streak: self.streak as nat,
        }
    }
}
// END SPEC

impl BankQueue {
    /* SKELETON · find_hit
      Write q for self.view().q. Its length is self.rows.len(), and q[k].1 == self.rows[k] for
      every k below it, with no step (R4).
      1. let mut i: usize = 0; and while i < self.rows.len(), with
         decreases self.rows.len() - i.                                                      R3
      2. Invariants:
           i <= self.rows.len()                        at the exit, with the guard: i == len   R3
           first_hit(q, self.open_row, i as nat) == first_hit(q, self.open_row, 0)
                                                       the answer from i is the answer from 0  R3
      3. Body: if self.rows[i] == self.open_row, return i (the invariant's first_hit at i
         unfolds to i); otherwise i = i + 1 (it unfolds to first_hit at i + 1).               R2
      4. After the loop, return i: first_hit at len is len.
      Checkpoints (try them on a copy with tools/check-file <copy>). Without the first_hit
      invariant: "postcondition not satisfied" at `return i` and at the final `i`. Without
      i <= self.rows.len(): "postcondition not satisfied" at the final `i` only.
    */
// BEGIN SPEC
    fn find_hit(&self) -> (r: usize)
        ensures
            r == first_hit(self.view().q, self.open_row, 0),
// END SPEC
    {
        let mut i: usize = 0;
        while i < self.rows.len()
            invariant
                i <= self.rows.len(),
                first_hit(self.view().q, self.open_row, i as nat) == first_hit(self.view().q, self.open_row, 0),
            decreases self.rows.len() - i,
        {
            if self.rows[i] == self.open_row {
                return i;
            }
            i = i + 1;
        }
        i
    }

    /* SKELETON · serve
      1. let mut c: usize = 0; then, only if self.streak < 4: let h = self.find_hit(); and if
         h < self.rows.len(), c = h. Nothing has changed yet, so find_hit's ensures is about
         old(self): c is now choice(old(self).view()).
      2. Remove entry c from BOTH Vecs: self.ids.remove(c); let row = self.rows.remove(c);
         c < ids.len() comes from well_formed (ids.len() == rows.len()).                   R5
      3. self.open_row = row; then self.streak = self.streak + 1 if c > 0, else 0. No overflow:
         c > 0 only when streak < 4.
      4. The ensures' view == pick(old view) is == between two structs holding a Seq: assert
         self.view().q =~= old(self).view().q.remove(c as int) first.                    R6 W2
      5. Return c.
      Checkpoints (try them on a copy with tools/check-file <copy>). Without step 4:
      "postcondition not satisfied" on the view clause. Without the ids remove: "postcondition
      not satisfied" on the well_formed clause, and "assertion failed" on the step-4 assert.
      Without the streak < 4 test (find_hit called always): "postcondition not satisfied" on the
      well_formed clause (✘ on streak <= 4) and on the c == choice(..) clause.
    */
// BEGIN SPEC
    fn serve(&mut self) -> (c: usize)
        requires
            old(self).well_formed(),
            old(self).rows.len() > 0,
        ensures
            final(self).well_formed(),
            c == choice(old(self).view()),
            final(self).view() == pick(old(self).view()),
// END SPEC
    {
        let mut c: usize = 0;
        if self.streak < 4 {
            let h = self.find_hit();
            if h < self.rows.len() {
                c = h;
            }
        }
        self.ids.remove(c);
        let row = self.rows.remove(c);
        self.open_row = row;
        if c > 0 {
            self.streak = self.streak + 1;
        } else {
            self.streak = 0;
        }
        // WHY: == between structs does not compare their Seq fields entry by entry.
        assert(self.view().q =~= old(self).view().q.remove(c as int));
        c
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. bounded_bypass is an induction on the trace that follows bypasses' own recursion: match
    evs[0], one recursive call per arm (R1; W1 is the same proof for a retry budget). find_hit is
    R3's search loop with the view's q in place of a Vec (R4). serve picks c, removes it from
    both Vecs (R5) and needs one =~= for the struct == (R6, W2).
H2. In the Pick arm, call the lemma only when choice(s) > 0: then streak < 4, so pick(s) keeps
    streak <= 4. find_hit's invariant says the answer from i is the answer from 0 (R3). In serve,
    call find_hit only when streak < 4, and use its result only when it is < rows.len().
H3. bounded_bypass: if evs.len() > 0 && s.q.len() > 0 { match evs[0] {
        Ev::Arrive(id, row) => { bounded_bypass(arrive(s, id, row), evs.drop_first()); },
        Ev::Pick => { if choice(s) > 0 { bounded_bypass(pick(s), evs.drop_first()); } } } }
    find_hit: invariant i <= self.rows.len(),
        first_hit(self.view().q, self.open_row, i as nat) == first_hit(self.view().q, self.open_row, 0),
    serve, after the removes and field updates:
        assert(self.view().q =~= old(self).view().q.remove(c as int));
*/
