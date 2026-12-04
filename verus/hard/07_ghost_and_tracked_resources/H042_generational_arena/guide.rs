/* Guide for H042 (Generational arena with stale-handle safety).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/07_ghost_and_tracked_resources/H042_generational_arena/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H042` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Arena, no handles, no free
stack, no view of live keys).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec and
v@, spec fn, proof { } blocks, assert forall … implies … by { }), M090 (pcell_maybe_uninit cells
and their PointsTo permissions, a tracked map of permissions in a Tracked field:
tracked_remove/tracked_insert, tracked_borrow), M087 (`.borrow_mut()` on a Tracked field behind
&mut) and E071/E097 (tracked maps).
*/
use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A small hotel. Each entry below has its own little struct, so a step toggled in one entry
// changes nothing in another. Rooms are numbered from 0. A room's lock has a code (a u32), and
// the front desk re-codes the lock for every new guest, so an old guest's key card (room, code)
// stops opening the door. ok() is each struct's well-formedness predicate.

// ==== Part R ==================================================================================

// R1 · an exec copy of a permission's state changes the CONTEXT. p.is_init() is spec: exec code
// cannot branch on it. A bool field that ok() keeps equal to it can be tested in exec code, and
// in each branch the verifier then knows the permission's state. Every change to the cell must
// update the bool in the same function, or ok() fails at the return.
// The room safe: box_ is the cell, perm its permission, locked the exec copy of perm@.is_init().
struct Safe {
    box_: PCell<u64>,
    perm: Tracked<PointsTo<u64>>,
    locked: bool,
}

impl Safe {
    spec fn ok(&self) -> bool {
        &&& self.perm@.id() == self.box_.id()
        &&& self.locked == self.perm@.is_init()  // ◀ R1
    }

    fn r1_empty(&mut self) -> (r: Option<u64>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).perm@.is_uninit(),
            r == if old(self).perm@.is_init() { Some(old(self).perm@.value()) } else { None },
    {
        if self.locked {
            // ? assert(self.perm@.is_init());
            let x = self.box_.take(Tracked(self.perm.borrow_mut()));
            self.locked = false;  // ◀ R1
            Some(x)
        } else {
            // ? assert(self.perm@.is_uninit());
            None
        }
    }
}

// R2 · a named per-item predicate as the trigger of ok()'s forall changes the CONTEXT. The forall
// `forall|i: nat| i < n ==> #[trigger] self.room_ok(i)` says nothing about room i until a line
// mentions self.room_ok(i): `assert(self.room_ok(i as nat));` "fires" it, and room_ok's body at
// i is known afterwards. After a change to self, ok() is a goal about the new self, while the
// known forall is about old(self): prove it with `assert forall|q: nat| q < n implies
// #[trigger] self.room_ok(q) by { assert(old(self).room_ok(q)); }`, which fires the old fact at q.
// A floor of rooms: codes[i] is room i's code, booked[i] whether it has a guest; room_ok(i) says a
// booked room has a code (code 0 means "never set").
struct Floor {
    codes: Vec<u32>,
    booked: Vec<bool>,
}

impl Floor {
    spec fn room_ok(&self, i: nat) -> bool {
        self.booked@[i as int] ==> self.codes@[i as int] > 0
    }

    spec fn ok(&self) -> bool {
        &&& self.codes.len() == self.booked.len()
        &&& forall|i: nat| i < self.codes.len() ==> #[trigger] self.room_ok(i)
    }

    fn r2_code_of(&self, i: usize) -> (c: u32)
        requires
            self.ok(),
            i < self.codes.len(),
            self.booked@[i as int],
        ensures
            c > 0,
    {
        // ? assert(self.codes@[i as int] > 0);
        assert(self.room_ok(i as nat));  // ◀ R2
        self.codes[i]
    }

    fn r2_book(&mut self, i: usize, c: u32)
        requires
            old(self).ok(),
            i < old(self).codes.len(),
            c > 0,
        ensures
            final(self).ok(),
    {
        self.codes.set(i, c);
        self.booked.set(i, true);
        // ? assert(self.room_ok(i as nat));
        assert forall|q: nat| q < self.codes.len() implies #[trigger] self.room_ok(q) by {
            assert(old(self).room_ok(q));  // ◀ R2
        }
    }
}

// R3 · a ghost set of everything ever issued, with a bound, changes the GOAL LIST. A Ghost<Set<…>>
// field is spec-only state: `self.cards = Ghost(self.cards@.insert(k));` adds k, and the ensures
// about the set become goals about that expression. Freshness, `!old(..).contains(new key)`,
// needs a fact about every member: here each card's code is at most the room's current code, so
// the code one above it is on no card. The current code itself may well be on a card.
// The desk: codes as in R2, cards the set of (room, code) pairs on every card ever made.
struct Desk {
    codes: Vec<u32>,
    cards: Ghost<Set<(nat, nat)>>,
}

impl Desk {
    spec fn card_ok(&self, c: (nat, nat)) -> bool {
        &&& c.0 < self.codes.len()
        &&& c.1 <= self.codes@[c.0 as int]  // ◀ R3
    }

    spec fn ok(&self) -> bool {
        forall|c: (nat, nat)| #[trigger] self.cards@.contains(c) ==> self.card_ok(c)
    }

    fn r3_recode(&mut self, i: usize) -> (c: u32)
        requires
            old(self).ok(),
            i < old(self).codes.len(),
            old(self).codes@[i as int] < u32::MAX,
        ensures
            final(self).ok(),
            !old(self).cards@.contains((i as nat, c as nat)),
            final(self).cards@ == old(self).cards@.insert((i as nat, c as nat)),
    {
        // ? assert(!self.cards@.contains((i as nat, self.codes@[i as int] as nat)));
        let c = self.codes[i] + 1;
        self.codes.set(i, c);
        self.cards = Ghost(self.cards@.insert((i as nat, c as nat)));  // ◀ R3
        c
    }
}

// R4 · a stack with no repeats changes the CONTEXT. `forall|j: int, l: int| 0 <= j < l < len ==>
// #[trigger] s[j] != #[trigger] s[l]` (two triggers: one per bound variable) says no entry is
// there twice. After `let x = s.pop().unwrap();` the rest are all different from x, so a change
// made to x's room leaves every other stacked room as it was. Pushing x keeps the stack free of
// repeats only if x is known not to be on it: here because x is booked and every stacked room is
// vacant.
// vacant is a stack of vacant room numbers; booked as in R2.
fn r4_check_in(vacant: &mut Vec<usize>, booked: &mut Vec<bool>) -> (r: usize)
    requires
        old(vacant).len() > 0,
        forall|j: int| 0 <= j < old(vacant).len()
            ==> #[trigger] old(vacant)@[j] < old(booked).len() && !old(booked)@[old(vacant)@[j] as int],
        forall|j: int, l: int| 0 <= j < l < old(vacant).len() ==> #[trigger] old(vacant)@[j] != #[trigger] old(vacant)@[l],  // ◀ R4
    ensures
        forall|j: int| 0 <= j < final(vacant).len() ==> !final(booked)@[#[trigger] final(vacant)@[j] as int],
{
    let r = vacant.pop().unwrap();
    // ? assert(!vacant@.contains(r));
    booked.set(r, true);
    r
}

fn r4_check_out(vacant: &mut Vec<usize>, booked: &Vec<bool>, i: usize)
    requires
        i < booked.len(),
        booked@[i as int],  // ◀ R4
        forall|j: int| 0 <= j < old(vacant).len() ==> !booked@[#[trigger] old(vacant)@[j] as int],
        forall|j: int, l: int| 0 <= j < l < old(vacant).len() ==> #[trigger] old(vacant)@[j] != #[trigger] old(vacant)@[l],
    ensures
        forall|j: int, l: int| 0 <= j < l < final(vacant).len() ==> #[trigger] final(vacant)@[j] != #[trigger] final(vacant)@[l],
{
    vacant.push(i);
}

// R5 · a view built as `Map::new(S.filter(|k| P(k)), |k| f(k))` changes the GOAL: its keys are
// the members of S with P, and its value at a key k is f(k). The verifier unfolds both whenever a
// line mentions view.contains_key(k) or view[k], with no step. So an exec lookup that tests P in
// exec code matches the view only if every k that passes the test is also in S: that is a fact
// the requires (or ok()) must give.
// The lobby board: vals[k] is the message for room k, shown[k] whether it is up, and names the
// rooms whose names are known; board() shows a message for a named room whose message is up.
struct Board {
    vals: Vec<u64>,
    shown: Vec<bool>,
    names: Ghost<Set<nat>>,
}

impl Board {
    spec fn board(&self) -> Map<nat, u64> {
        Map::new(
            self.names@.filter(|k: nat| k < self.vals.len() && self.shown@[k as int]),
            |k: nat| self.vals@[k as int],
        )
    }

    fn r5_lookup(&self, k: usize) -> (r: Option<u64>)
        requires
            self.shown.len() == self.vals.len(),
            forall|i: int| 0 <= i < self.vals.len() && #[trigger] self.shown@[i] ==> self.names@.contains(i as nat),  // ◀ R5
        ensures
            r == if self.board().contains_key(k as nat) { Some(self.board()[k as nat]) } else { None },
    {
        // ? assert(self.board().contains_key(k as nat) <==> self.names@.contains(k as nat) && k < self.vals.len() && self.shown@[k as int]);
        if k < self.vals.len() && self.shown[k] {
            Some(self.vals[k])
        } else {
            None
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R2: check a guest into room i. The lock gets a new code, one above the old one; the
// guest's card (i, new code) goes into cards; and ok() holds again: a booked room's current code
// is on a card (a per-room fact, R2), and every card's code is at most its room's (R3), which is
// what makes the new card fresh.
struct Hotel {
    codes: Vec<u32>,
    booked: Vec<bool>,
    cards: Ghost<Set<(nat, nat)>>,
}

impl Hotel {
    spec fn room_ok(&self, i: nat) -> bool {
        self.booked@[i as int] ==> self.cards@.contains((i, self.codes@[i as int] as nat))
    }

    spec fn ok(&self) -> bool {
        &&& self.codes.len() == self.booked.len()
        &&& forall|i: nat| i < self.codes.len() ==> #[trigger] self.room_ok(i)
        &&& forall|k: (nat, nat)| #[trigger] self.cards@.contains(k)
            ==> k.0 < self.codes.len() && k.1 <= self.codes@[k.0 as int]
    }

    fn w1_check_in(&mut self, i: usize) -> (c: u32)
        requires
            old(self).ok(),
            i < old(self).codes.len(),
            old(self).codes@[i as int] < u32::MAX,
        ensures
            final(self).ok(),
            final(self).booked@[i as int],
            !old(self).cards@.contains((i as nat, c as nat)),
    {
        let c = self.codes[i] + 1;
        self.codes.set(i, c);  // ◀ W1
        self.booked.set(i, true);
        self.cards = Ghost(self.cards@.insert((i as nat, c as nat)));  // ◀ W1
        assert forall|q: nat| q < self.codes.len() implies #[trigger] self.room_ok(q) by {
            assert(old(self).room_ok(q));  // ◀ W1
        }
        c
    }
}

} // verus!
