/* Guide for H135 (A/B arbitration with a reorder window).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/20_trading_systems/H135_ab_arbitration_reorder_window/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H135` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no feeds, no sequence numbers,
no window of received packets).
Assumed: Verus basics (fn, requires/ensures, while loops with invariant and decreases, u64, Vec
and v@, struct, enum, spec fn, proof fn, proof blocks), `&mut self` methods with old/final and a
wf predicate, Ghost<Set<int>> fields and set_int_range (M242), and M242's contains witness,
choose and assert forall.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A game's score table: plays counts the games, best maps a player id to that player's best
// score (spec-only state).
struct Scores {
    plays: u64,
    best: Ghost<Map<int, u64>>,
}

// A trip counter that never passes its cap, which is at most 1000000 km.
struct Odometer {
    km: u64,
    cap: u64,
}

impl Odometer {
    spec fn wf(&self) -> bool {
        self.km <= self.cap && self.cap <= 1_000_000
    }
}

// Days of a calendar: every day below upto has been marked done (a ghost set of day numbers).
struct Marks {
    upto: u64,
    done: Ghost<Set<int>>,
}

// ==== Part R ==================================================================================

// R1 · a `Ghost<Map<int, u64>>` field changes the CONTEXT when it is assigned a new Ghost value:
// after `self.m = Ghost(self.m@.insert(k as int, v));`, self.m@.dom().contains(k) and
// self.m@[k] == v are known, and every other key keeps its old entry. `m.dom().contains(k)`
// asks whether k has an entry; `m[k]` reads it (spec code only).
impl Scores {
    fn record(&mut self, player: u64, pts: u64)
        requires
            old(self).plays < 1000,
        ensures
            final(self).plays == old(self).plays + 1,
            final(self).best@ == old(self).best@.insert(player as int, pts),
    {
        self.plays = self.plays + 1;
        self.best = Ghost(self.best@.insert(player as int, pts));  // ◀ R1
        // ? assert(self.best@[player as int] == pts);
        // ? assert(self.best@.dom().contains(player as int + 1));
    }
}

// R2 · `%` by a literal changes the CONTEXT with no lemma: `k % 8` lies in [0, 8), and two
// ints less than 8 apart have different remainders. So `(k % 8) as usize` indexes a Vec of 8
// cells once its length is known (a goal: the index must be in bounds).
fn cell_of(cells: &Vec<Option<u64>>, k: u64) -> (r: Option<u64>)
    requires
        cells.len() == 8,  // ◀ R2
    ensures
        r == cells@[(k % 8) as int],
{
    cells[(k % 8) as usize]
}

proof fn r2_distinct(lo: int, s: int, t: int)
    requires
        lo <= s < t < lo + 8,
{
    // ? assert(s % 8 != t % 8);
    // ? assert(s % 4 != t % 4);
}

// R3 · a `Vec<Option<u64>>` of cells: `let c = v[i];` copies the Option out (CONTEXT: c ==
// v@[i]), `v.set(i, None)` empties the cell, and `match c { Some(x) => …, None => … }` knows in
// each arm which variant c is. `v[i].is_some()` is `v@[i] is Some` in exec code.
fn claim(hooks: &mut Vec<Option<u64>>, i: usize) -> (r: u64)
    requires
        i < old(hooks).len(),
    ensures
        final(hooks)@ == old(hooks)@.update(i as int, None),
        r == match old(hooks)@[i as int] {
            Some(coat) => coat,
            None => 0,
        },
{
    let c = hooks[i];
    // ? assert(c is Some);
    hooks.set(i, None);  // ◀ R3
    match c {
        Some(coat) => coat,
        None => 0,
    }
}

// R4 · a loop around a `&mut self` call changes the GOAL LIST: at each call the method's
// `requires` are goals, and inside the loop only the invariant is known about self (loop
// isolation). So the invariant carries wf and every bound the call needs, here `t <= self.cap`
// for `km < cap`.
impl Odometer {
    fn tick(&mut self)
        requires
            old(self).wf(),
            old(self).km < old(self).cap,
        ensures
            final(self).wf(),
            final(self).km == old(self).km + 1,
            final(self).cap == old(self).cap,
    {
        self.km = self.km + 1;
    }

    fn drive_to(&mut self, t: u64)
        requires
            old(self).wf(),
            old(self).km <= t <= old(self).cap,
        ensures
            final(self).wf(),
            final(self).km == t,
    {
        while self.km < t
            invariant
                self.wf(),  // ◀ R4
                self.km <= t,
                t <= self.cap,  // ◀ R4
            decreases t - self.km,
        {
            self.tick();
        }
    }
}

// R5 · an equality with a ghost field's view on one side (`self.f@ == …`) is not proved
// element by element, in a loop invariant, an ensures or an assert: the verifier treats the
// two sets as opaque values (a simple case, such as re-inserting a held element, can still
// go through, unreliably). Write `=~=` (extensional equality) in the invariant: it is then a
// GOAL proved by comparing membership, before the loop and after each pass. `a.difference(b)`
// holds what a holds and b does not; membership is known by default (CONTEXT).
impl Marks {
    fn fill(&mut self, n: u64)
        requires
            n <= 1000,
        ensures
            final(self).done@ == old(self).done@.union(vstd::set_lib::set_int_range(0, n as int)),
    {
        let mut i: u64 = 0;
        while i < n
            invariant
                i <= n,
                self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(0, i as int)),  // ◀ R5
                // ? self.done@ == old(self).done@.union(vstd::set_lib::set_int_range(0, i as int)),
            decreases n - i,
        {
            self.done = Ghost(self.done@.insert(i as int));
            i = i + 1;
        }
        // ? assert(vstd::set_lib::set_int_range(0, 3).difference(set![1int]).contains(2));
    }
}

// R6 · a `forall` in the context is used only where its trigger appears. When one side of its
// body has arithmetic (`cells[j - lo]`), the trigger is the other term (`m.dom().contains(j)`),
// so a fact about the cell alone fires nothing. `assert(m.dom().contains(k));` mentions the
// trigger: a GOAL, proved by the forall at k, and then the other forall with the same trigger
// fires too (CONTEXT).
proof fn r6_mention(cells: Seq<Option<u64>>, m: Map<int, u64>, lo: int, k: int)
    requires
        forall|j: int| lo <= j < lo + 4 ==> (cells[j - lo] is Some <==> m.dom().contains(j)),
        forall|j: int| m.dom().contains(j) ==> j < 1000,
        lo <= k < lo + 4,
        cells[k - lo] is Some,
    ensures
        k < 1000,
{
    // ? assert(cells[k - lo] is Some);
    assert(m.dom().contains(k));  // ◀ R6
}

// R7 · `assert(a =~= b);` changes the GOAL: it proves a == b by comparing membership, and then
// a == b is known (CONTEXT). An ensures `self.f@ == …` (a ghost field's view, R5) whose two sides
// are built differently (here two ranges that are both empty when goal <= upto) needs it before
// the return.
impl Marks {
    fn jump(&mut self, goal: u64)
        requires
            old(self).upto <= 1000,
            goal <= 1000,
        ensures
            final(self).done@ == old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)),
    {
        let t = if goal > self.upto { goal } else { self.upto };
        self.done = Ghost(self.done@.union(vstd::set_lib::set_int_range(self.upto as int, t as int)));
        self.upto = t;
        assert(self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)));  // ◀ R7
    }
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 + R7: mark days one at a time up to a target, by a loop around a `&mut self` call.
// The invariant carries the bound the call needs (R4) and what done is so far, with =~= (R5);
// after the loop, the ensures' differently written range needs one =~= assert (R7).
impl Marks {
    fn mark(&mut self)
        requires
            old(self).upto < 1000,
        ensures
            final(self).upto == old(self).upto + 1,
            final(self).done@ == old(self).done@.insert(old(self).upto as int),
    {
        self.done = Ghost(self.done@.insert(self.upto as int));
        self.upto = self.upto + 1;
    }

    fn w1_catch_up(&mut self, goal: u64)
        requires
            old(self).upto <= 1000,
            goal <= 1000,
        ensures
            final(self).done@ == old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)),
    {
        let t = if goal > self.upto { goal } else { self.upto };
        while self.upto < t
            invariant
                old(self).upto <= self.upto <= t <= 1000,
                self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, self.upto as int)),  // ◀ W1
            decreases t - self.upto,
        {
            self.mark();
        }
        assert(self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)));  // ◀ W1
    }
}

} // verus!
