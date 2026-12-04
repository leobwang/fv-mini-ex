/* Guide for H142 (Process table: fork, exit, wait, reparent to init).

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
  - From a terminal: `tools/check-file verus/hard/21_kernel_services/H142_process_table_reparenting/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H142` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.rs or solution.rs anywhere and
    run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (hotel rooms stand for process
slots: Vacant, Booked and Left for Free, Running and Zombie, a room's host room for the parent,
its nights for the exit code; R5's water tank stands for the table and its invariant).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, Vec and
v@, Option, Result, an enum, spec fn) and M253's entries (`&mut` with old/final, `v.set`, a loop
that modifies a Vec, the "every slot scanned so far is in use" search invariant).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A hotel of ROOMS rooms. A room is Vacant, Booked, or Left (the guests have gone but the bill is
// still open). host is the room of the group leader who booked it, nights the nights it was
// booked for. CAP is the longest stay the hotel accepts.
pub const ROOMS: usize = 10;

pub const CAP: u32 = 30;

#[derive(Clone, Copy)]
pub enum Kind {
    Vacant,
    Booked,
    Left,
}

#[derive(Clone, Copy)]
pub struct Room {
    pub kind: Kind,
    pub host: usize,
    pub nights: u32,
}

pub struct Hotel {
    pub rooms: Vec<Room>,
}

// room j of t is booked for longer than CAP
pub open spec fn too_long(t: Seq<Room>, j: int) -> bool {
    t[j].kind == Kind::Booked && t[j].nights > CAP
}

// ==== Part R ==================================================================================

// R1 · `match r.kind { Kind::Vacant => …, _ => … }` changes the CONTEXT. Kind derives no
// PartialEq, so exec code has no `==` on it and tells its variants apart with a match. Inside an
// arm the verifier knows which variant it is; in a `_` arm it knows only that it is none of the
// variants listed above it. In spec code (ensures, invariants, assert) `==` on an enum is
// mathematical equality and needs nothing.
fn r1_is_vacant(r: Room) -> (b: bool)
    ensures
        b == (r.kind == Kind::Vacant),
{
    match r.kind {
        Kind::Vacant => {
            // ? assert(r.kind == Kind::Vacant);
            true
        },
        _ => {
            // ? assert(r.kind != Kind::Vacant);
            // ? assert(r.kind == Kind::Booked);
            false
        },
    }
}

// R2 · `Room { host: 0, ..r }` (struct update) changes the CONTEXT: the new value has host 0
// and every other field of r. It means the same in exec code and in spec code, so an ensures or
// an invariant can say "r with one field changed" in the words the code uses.
fn r2_rehost(r: Room) -> (s: Room)
    ensures
        s == (Room { host: 0, ..r }),
{
    let s = Room { host: 0, ..r };
    // ? assert(s.nights == r.nights);
    // ? assert(s == r);
    s
}

// R3 · a loop that rewrites some entries of a `&mut` Vec in place keeps a TWO-PART invariant,
// which changes the GOAL LIST. The entries before i are done: v[j] is old(v)[j] rewritten when
// the condition holds and old(v)[j] otherwise, the ensures with the bound replaced by i. The
// entries from i on are still the old ones. The second part is what lets the body read v[i] as
// the OLD entry i: a loop that modifies v forgets everything about v but its invariant.
fn r3_cap(v: &mut Vec<u32>)
    requires
        old(v).len() == ROOMS,
    ensures
        final(v).len() == ROOMS,
        forall|j: int| 0 <= j < ROOMS ==> #[trigger] final(v)[j] == if old(v)[j] > CAP { CAP } else { old(v)[j] },
{
    for i in 0..ROOMS
        invariant
            v.len() == ROOMS,
            forall|j: int| 0 <= j < i ==> #[trigger] v[j] == if old(v)[j] > CAP { CAP } else { old(v)[j] },  // ◀ R3
            forall|j: int| i <= j < ROOMS ==> #[trigger] v[j] == old(v)[j],  // ◀ R3
    {
        if v[i] > CAP {
            v.set(i, CAP);
        }
    }
}

// R4 · a flag kept with the invariant `found <==> exists|j: int| 0 <= j < i && P(j)` changes the
// GOAL LIST. Where the body sets found = true, the `exists` at i + 1 needs a witness: a term P(i)
// that the verifier can match. When P is a spec fn, nothing in the body mentions P(i) by itself;
// `assert(P(i));` names it, and the exists follows. Where the flag stays false, the verifier
// proves !P(i) from the test alone.
fn r4_any_too_long(v: &Vec<Room>) -> (found: bool)
    requires
        v.len() == ROOMS,
    ensures
        found <==> exists|j: int| 0 <= j < ROOMS && too_long(v@, j),
{
    let mut found = false;
    for i in 0..ROOMS
        invariant
            v.len() == ROOMS,
            found <==> exists|j: int| 0 <= j < i && too_long(v@, j),
    {
        let r = v[i];
        match r.kind {
            Kind::Booked => {
                if r.nights > CAP {
                    assert(too_long(v@, i as int));  // ◀ R4
                    found = true;
                }
            },
            _ => {},
        }
    }
    found
}

// R5 · an invariant STRONGER than the safety property changes the GOAL LIST. With
// `requires old(self).ok()` and `ensures final(self).ok()`, each operation must prove ok again
// from ok alone, for every state ok allows, reachable or not. If ok is only the safety property,
// the verifier fails on such an unreachable state (a counterexample to induction): here low ==
// 100 and high == 1, which fill and pour never reach, since fill starts with low + high == 100
// and pour keeps the sum. A conjunct that rules that state out (here the sum) makes ok
// inductive, and safe follows from it. When ok has several conjuncts, the ✘ lines under a
// failing `final(self).ok()` name the one that broke (the exercise's tree does).
pub struct Tank {
    pub low: u32,
    pub high: u32,
}

impl Tank {
    // the safety property: the low chamber never holds more than 100 units
    pub open spec fn safe(&self) -> bool {
        self.low <= 100
    }

    // the inductive invariant: safe, plus the fact that pour needs
    pub open spec fn ok(&self) -> bool {
        &&& self.safe()
        &&& self.low + self.high <= 100  // ◀ R5
    }

    fn r5_fill() -> (t: Tank)
        ensures
            t.ok(),
            t.safe(),
    {
        Tank { low: 0, high: 100 }
    }

    // move one unit from the high chamber down to the low one
    fn r5_pour(&mut self)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).safe(),
    {
        if self.high > 0 {
            self.high = self.high - 1;
            self.low = self.low + 1;
        }
    }
}

// ==== Part W ==================================================================================

impl Hotel {
    // W1 · R1 + R2 + R3: shorten every Booked stay longer than CAP to CAP, in place. The loop
    //   reads room i, tests its kind with a match (R1), writes it back with one field changed
    //   (R2), and keeps R3's two-part invariant, stated with the same struct update.
    fn w1_cap_booked(&mut self)
        requires
            old(self).rooms.len() == ROOMS,
        ensures
            final(self).rooms.len() == ROOMS,
            forall|j: int| 0 <= j < ROOMS ==> #[trigger] final(self).rooms[j]
                == if too_long(old(self).rooms@, j) {
                    Room { nights: CAP, ..old(self).rooms[j] }
                } else {
                    old(self).rooms[j]
                },
    {
        for i in 0..ROOMS
            invariant
                self.rooms.len() == ROOMS,
                forall|j: int| 0 <= j < i ==> #[trigger] self.rooms[j]
                    == if too_long(old(self).rooms@, j) {
                        Room { nights: CAP, ..old(self).rooms[j] }
                    } else {
                        old(self).rooms[j]
                    },
                forall|j: int| i <= j < ROOMS ==> #[trigger] self.rooms[j] == old(self).rooms[j],  // ◀ W1
        {
            let r = self.rooms[i];
            match r.kind {
                Kind::Booked => {
                    if r.nights > CAP {
                        self.rooms.set(i, Room { nights: CAP, ..r });
                    }
                },
                _ => {},
            }
        }
    }

    // W2 · R1 + R4: the lowest Left room with no nights (a no-show, to refund first), or None and
    //   whether some room stays too long. One scan, a match with three arms (R1): Booked may set
    //   the flag (R4, with its witness), Left with 0 nights returns at once. The early return
    //   needs the flag only up to i, so it can return any bool.
    fn w2_first_no_show(&self) -> (r: (Option<usize>, bool))
        requires
            self.rooms.len() == ROOMS,
        ensures
            match r.0 {
                Some(i) => i < ROOMS && self.rooms[i as int].kind == Kind::Left && self.rooms[i as int].nights == 0,
                None => r.1 <==> exists|j: int| 0 <= j < ROOMS && too_long(self.rooms@, j),
            },
    {
        let mut found = false;
        for i in 0..ROOMS
            invariant
                self.rooms.len() == ROOMS,
                found <==> exists|j: int| 0 <= j < i && too_long(self.rooms@, j),  // ◀ W2
        {
            let r = self.rooms[i];
            match r.kind {
                Kind::Vacant => {},
                Kind::Booked => {
                    if r.nights > CAP {
                        assert(too_long(self.rooms@, i as int));  // ◀ W2
                        found = true;
                    }
                },
                Kind::Left => {
                    if r.nights == 0 {
                        return (Some(i), found);
                    }
                },
            }
        }
        (None, found)
    }
}

} // verus!
