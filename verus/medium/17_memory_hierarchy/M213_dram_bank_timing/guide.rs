/* Guide for M213 (DRAM bank timing checker).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M213_dram_bank_timing/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M213` runs every experiment and prints what it says.
    To try a step of the exercise, copy problem.rs, edit the copy and run
    `tools/check-file <copy>.rs`.
Part R: one entry per construct the exercise needs, on the guide's own objects: a lab door with
a badge reader and its ghost event log (no DRAM, no rows, no timing table).
Part W: the entries combined, on the same door.
Assumed: Verus basics (fn, requires/ensures, u32/u64, enums and match, Option, structs with
&mut self and old/final, spec fn, proof fn, recursive spec fns with decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lab door with a badge reader. Its ghost log lists (event, second) pairs, oldest first.
// Badge(id) opens the door for badge id, Shut closes it, Ping is a heartbeat that changes nothing.
#[derive(Clone, Copy)]
pub enum Ev {
    Badge(u32),
    Shut,
    Ping,
}

// holder(log): who opened the door, None while it is shut. It looks at the LAST event only and
// steps back (drop_last) past heartbeats.
pub open spec fn holder(log: Seq<(Ev, u64)>) -> Option<u32>
    decreases log.len(),
{
    if log.len() == 0 {
        None
    } else {
        match log.last().0 {
            Ev::Badge(id) => Some(id),
            Ev::Shut => None,
            Ev::Ping => holder(log.drop_last()),
        }
    }
}

// last_shut(log): the second of the latest Shut, None if the door was never shut.
pub open spec fn last_shut(log: Seq<(Ev, u64)>) -> Option<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        None
    } else if log.last().0 is Shut {
        Some(log.last().1)
    } else {
        last_shut(log.drop_last())
    }
}

// may_badge(log, t): the door is shut, and the reader has re-armed (5 s after the latest Shut).
pub open spec fn may_badge(log: Seq<(Ev, u64)>, t: u64) -> bool {
    holder(log) is None && (last_shut(log) matches Some(p) ==> t >= p + 5)
}

// The door caches holder and last_shut, so its methods never read the (ghost) log.
pub struct Door {
    pub holder: Option<u32>,
    pub shut_at: Option<u64>,
    pub log: Ghost<Seq<(Ev, u64)>>,
}

impl Door {
    pub open spec fn well_formed(self) -> bool {
        &&& self.holder == holder(self.log@)
        &&& self.shut_at == last_shut(self.log@)
        &&& self.shut_at matches Some(p) ==> p < 1_000_000_000
    }
}

// ==== Part R ==================================================================================

// R1 · a payload bound `o matches Some(p) ==> p < K` in `requires` changes the CONTEXT. It is
// used once the code has a p: in the Some arm of `match o { Some(p) => …, None => … }` the
// verifier knows o == Some(p), so the bound is known about p, and it is what keeps the exec
// `p + gap` below the type's limit (the OVERFLOW goal). In spec code (ensures) `p + gap` is an int.
fn r1_after(prev: Option<u32>, gap: u32, t: u32) -> (b: bool)
    requires
        prev matches Some(p) ==> p < 0x1000_0000,  // ◀ R1
        gap <= 100,
    ensures
        b == match prev {
            Some(p) => t >= p + gap,
            None => true,
        },
{
    match prev {
        Some(p) => {
            // ? assert(p < 0x1000_0000);
            t >= p + gap
        },
        None => true,
    }
}

// R2 · `assert(log.push(x).drop_last() =~= log);` changes the CONTEXT. A spec fn that looks at
// log.last() unfolds ONE level on log.push(x) by itself: the push has a last entry, and it is x.
// So a case that stops at x needs nothing. A case that steps back recurses on
// log.push(x).drop_last(), and the verifier does not know that this sequence is log; `=~=`
// makes it compare them element by element (extensionality).
proof fn r2_push(log: Seq<(Ev, u64)>, e: Ev, t: u64)
    ensures
        holder(log.push((e, t))) == match e {
            Ev::Badge(id) => Some(id),
            Ev::Shut => None,
            Ev::Ping => holder(log),
        },
        last_shut(log.push((e, t))) == if e is Shut { Some(t) } else { last_shut(log) },
{
    // ? assert(log.push((e, t)).last() == (e, t));
    // ? assert(last_shut(log.push((Ev::Shut, t))) == Some(t));
    // ? assert(last_shut(log.push((Ev::Ping, t))) == last_shut(log));
    assert(log.push((e, t)).drop_last() =~= log);  // ◀ R2
}

impl Door {
    // R3 · `ensures r == P` on a bool result puts both directions in the GOAL LIST at every
    // return: `return false` needs !P (a reason the request is refused) and `true` needs P. An
    // early `if bad { return false; }` is the refusal; below it the code knows !bad.
    fn r3_can_badge(&self, now: u64) -> (r: bool)
        requires
            self.well_formed(),
        ensures
            r == may_badge(self.log@, now),
    {
        if self.holder.is_some() { return false; }  // ◀ R3
        // ? if self.holder.is_none() { return false; }
        match self.shut_at {
            Some(p) => now >= p + 5,
            None => true,
        }
    }

    // R4 · a ghost log field changes the GOAL LIST of every method that records an event: the
    // exec line `self.log = Ghost(self.log@.push(x));` appends (exec code cannot write
    // `self.log@ = …`), and a lemma about log.push(x), called in a `proof { }` block while
    // self.log@ is still the old log, puts its ensures in the CONTEXT for well_formed.
    fn r4_ping(&mut self, now: u64)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).log@ == old(self).log@.push((Ev::Ping, now)),
    {
        proof { r2_push(self.log@, Ev::Ping, now); }  // ◀ R4
        self.log = Ghost(self.log@.push((Ev::Ping, now)));  // ◀ R4
        // ? assert(self.log@.drop_last() == old(self).log@);
    }

    // R5 · a cache field kept equal to a spec fn of the log (in well_formed) adds one GOAL per
    // field whenever the log grows: each field must become exactly that spec fn of the pushed
    // log. Fields the new event does not change need no line; the ones it does need one each.
    fn r5_shut(&mut self, now: u64)
        requires
            old(self).well_formed(),
            now < 1_000_000_000,
        ensures
            final(self).well_formed(),
            final(self).log@ == old(self).log@.push((Ev::Shut, now)),
    {
        proof { r2_push(self.log@, Ev::Shut, now); }
        self.holder = None;  // ◀ R5
        self.shut_at = Some(now);  // ◀ R5
        // ? self.shut_at = Some(now + 1);
        self.log = Ghost(self.log@.push((Ev::Shut, now)));
    }
}

// ==== Part W ==================================================================================

impl Door {
    // W1 · R3 + R4 + R5 (+ R1 inside the check): badge in iff may_badge holds. The check reads
    // only the cache; a refusal returns false with nothing changed; an accepted badge calls the
    // push lemma on the old log, updates the one field Badge changes, and records the event.
    fn w1_try_badge(&mut self, id: u32, now: u64) -> (r: bool)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            r == may_badge(old(self).log@, now),
            r ==> final(self).log@ == old(self).log@.push((Ev::Badge(id), now)),
            !r ==> final(self).log@ == old(self).log@ && final(self).holder == old(self).holder,
    {
        let ok = self.holder.is_none() && match self.shut_at {
            Some(p) => now >= p + 5,
            None => true,
        };
        if !ok { return false; }  // ◀ W1
        proof { r2_push(self.log@, Ev::Badge(id), now); }  // ◀ W1
        self.holder = Some(id);  // ◀ W1
        self.log = Ghost(self.log@.push((Ev::Badge(id), now)));  // ◀ W1
        true
    }
}

} // verus!
