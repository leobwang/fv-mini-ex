/* Guide for E115 (Bump frame allocator).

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
  - From a terminal: `tools/check-file verus/easy/E115_bump_frame_allocator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E115` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no frames, no bump allocator).
Assumed: Verus basics (fn, requires/ensures, structs and impl, u32/u64, if/return, Option, spec fn,
proof blocks, Set).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Meter counts events: count of them so far, at most limit. marks is ghost state, the set of
// event numbers recorded so far. It exists only for proofs and is erased from the compiled code.
struct Meter {
    count: u32,
    limit: u32,
    marks: Ghost<Set<nat>>,
}

impl Meter {
    // ok(): the exec fields and the ghost set agree. The recorded numbers are exactly 0 .. count.
    spec fn ok(&self) -> bool {
        &&& self.count <= self.limit
        &&& forall|k: nat| self.marks@.contains(k) <==> k < self.count
    }
}

// A Stock holds left items.
struct Stock {
    left: u32,
}

// ==== Part R ==================================================================================

impl Meter {
    // R1 · `&mut self` and a field assignment `self.count = e;` change the CONTEXT: afterwards
    // self.count == e, and every other field keeps its value. In the ensures, old(self) is self at
    // the call and final(self) is self at the return; in the body, old(self) is still the value
    // at the call.
    fn r1_tick(&mut self)
        requires
            old(self).count < old(self).limit,
        ensures
            final(self).count == old(self).count + 1,
            final(self).limit == old(self).limit,
    {
        self.count = self.count + 1;  // ◀ R1
        // ? assert(self.limit == old(self).limit);
    }

    // R2 · a `Ghost<Set<nat>>` field changes the CONTEXT only through ghost code: in a `proof { }`
    // block, `self.marks@ = self.marks@.insert(x);` gives the field a new spec value, and
    // afterwards self.marks@ is the old set with x added. Exec code never reads or writes it.
    fn r2_mark(&mut self, x: u32)
        ensures
            final(self).marks@ == old(self).marks@.insert(x as nat),
            final(self).count == old(self).count,
    {
        // ? assert(self.marks@ == old(self).marks@.insert(x as nat));
        proof { self.marks@ = self.marks@.insert(x as nat); }  // ◀ R2
        // ? assert(self.marks@.contains(x as nat));
    }

    // R3 · a well-formedness predicate in `requires old(self).ok()` changes the CONTEXT: the link
    // between count and marks is known at the start. As `ensures final(self).ok()` it is a GOAL at
    // every return, so the next call can rely on it again. "Not recorded before" is read off it:
    // count itself is not < count, so it is not in marks.
    fn r3_record(&mut self) -> (k: u32)
        requires
            old(self).ok(),  // ◀ R3
            old(self).count < old(self).limit,
        ensures
            final(self).ok(),
            !old(self).marks@.contains(k as nat),
            final(self).marks@ == old(self).marks@.insert(k as nat),
    {
        // ? assert(!self.marks@.contains(self.count as nat));
        let k = self.count;
        self.count = k + 1;
        proof { self.marks@ = self.marks@.insert(k as nat); }
        k
    }
}

impl Stock {
    // R4 · an `Option` result with `ensures match r { Some(x) => A, None => B }` changes the GOAL
    // LIST: each return proves only the arm for the value it returns. B says when failing is
    // allowed and that nothing changed (`*final(self) == *old(self)`: the whole struct, so
    // `final` and `old` are dereferenced). The test that sends the empty case to `None` also
    // keeps the subtraction in range.
    fn r4_take(&mut self) -> (r: Option<u32>)
        ensures
            match r {
                Some(x) => x == final(self).left && final(self).left == old(self).left - 1,
                None => old(self).left == 0 && *final(self) == *old(self),
            },
    {
        // ? return None;
        if self.left == 0 {
            return None;  // ◀ R4
        }
        self.left = self.left - 1;
        Some(self.left)
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: a pool that hands numbers out from the top down. free is the ghost set
// of numbers still free, exactly 0 .. low. A take removes low - 1 from it, or fails when it is
// empty.
struct Pool {
    low: u32,
    free: Ghost<Set<nat>>,
}

impl Pool {
    spec fn ok(&self) -> bool {
        forall|k: nat| self.free@.contains(k) <==> k < self.low
    }

    fn w1_take(&mut self) -> (r: Option<u32>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            match r {
                Some(k) => old(self).free@.contains(k as nat) && final(self).free@ == old(self).free@.remove(k as nat),
                None => old(self).low == 0 && *final(self) == *old(self),
            },
    {
        if self.low == 0 {
            return None;  // ◀ W1
        }
        let k = self.low - 1;
        self.low = k;  // ◀ W1
        // ? assert(old(self).free@.contains(k as nat));
        proof { self.free@ = self.free@.remove(k as nat); }  // ◀ W1
        Some(k)
    }
}

} // verus!
