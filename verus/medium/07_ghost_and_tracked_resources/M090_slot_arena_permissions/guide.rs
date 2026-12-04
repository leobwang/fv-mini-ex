/* Guide for M090 (Slot arena with per-slot permissions).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M090_slot_arena_permissions/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M090` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Arena, no slots, no view).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec and
v@, spec fn, proof { } blocks), E098 (a pcell cell and its PointsTo, the id link, read/write),
E097 and E071 (tracked_remove/tracked_insert on a tracked map) and M087 (`.borrow_mut()` on a
Tracked field behind &mut).
*/
use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A coat check. hooks is a row of cells from vstd::cell::pcell_maybe_uninit: a hook holds a coat
// (a u64 tag) or is empty (the cell is uninitialized). Tickets are the cells' permissions
// (PointsTo<u64>), and they are numbered from 1: ticket t is for hooks[t - 1]. The desk keeps the
// tickets it holds in a tracked map, keyed by ticket number. ok() says every ticket the desk holds
// is for a hook that exists, and is that hook's permission.
struct Coats {
    hooks: Vec<PCell<u64>>,
    tickets: Tracked<Map<nat, PointsTo<u64>>>,
}

impl Coats {
    spec fn ok(&self) -> bool {
        forall|t: nat| #[trigger] self.tickets@.contains_key(t)
            ==> 1 <= t <= self.hooks.len() && self.tickets@[t].id() == self.hooks@[t - 1].id()
    }
}

// ==== Part R ==================================================================================

// R1 · a maybe-uninit cell changes the CONTEXT through its permission p, which says whether the
// cell holds a value (p.is_init(), p.is_uninit()) and which one (p.value(): the value itself, not
// a reference). PCell::empty() makes an empty cell and its permission. c.put(Tracked(&mut p), v)
// needs an EMPTY cell (and p.id() == c.id()), and afterwards p.is_init() and p.value() == v.
// c.take(Tracked(&mut p)) needs a FULL cell, returns p.value() and leaves the cell empty.
// c.read(Tracked(&p)) needs a FULL cell and returns p.value(); p stays as it was.
fn r1_hang_and_fetch(v: u64) -> (r: u64)
    ensures
        r == v,
{
    let (c, Tracked(mut p)) = PCell::empty();
    // ? assert(p.is_uninit());
    // ? let x = c.take(Tracked(&mut p));
    c.put(Tracked(&mut p), v);  // ◀ R1
    // ? c.put(Tracked(&mut p), v);
    // ? assert(p.value() == v);
    let r = c.take(Tracked(&mut p));
    // ? assert(p.is_init());
    r
}

// R2 · what a well-formedness predicate such as ok() must say, one key at a time, changes the
// CONTEXT of every function that has it in `requires`. To use the permission for ticket t on its
// hook, two facts are goals: the index is in range (exec code indexes hooks[t - 1]) and the
// permission is that hook's (p.id() == the cell's id). Here they are two separate `requires`.
fn r2_peek_loose(hooks: &Vec<PCell<u64>>, Tracked(p): Tracked<&PointsTo<u64>>, t: usize) -> (r: u64)
    requires
        p.is_init(),
        1 <= t <= hooks.len(),  // ◀ R2
        p.id() == hooks@[t - 1].id(),  // ◀ R2
    ensures
        r == p.value(),
{
    hooks[t - 1].read(Tracked(p))
}

impl Coats {
    // R2 (continued) · ok() states both facts for every key of the map with one forall. It
    // fires on `self.tickets@.contains_key(k)`, so each key that a line mentions gets its two
    // facts, and a number that is NOT a key (a fresh ticket number) is known not to be one when
    // the bound rules it out.
    fn r2_what_ok_gives(&self, t: usize)
        requires
            self.ok(),
            self.tickets@.contains_key(t as nat),
    {
        // ? assert(1 <= t <= self.hooks.len());
        // ? assert(self.tickets@[t as nat].id() == self.hooks@[t - 1].id());
        // ? assert(!self.tickets@.contains_key((self.hooks.len() + 1) as nat));
        // ? assert(!self.tickets@.contains_key(0));
    }

    // R3 · a round trip through a tracked map held in a Tracked field behind &mut changes the
    // CONTEXT. `let tracked mut p = self.tickets.borrow_mut().tracked_remove(t as nat);` moves the
    // permission out (it needs t to be a key), a cell call then uses it as Tracked(&mut p), and
    // `proof { self.tickets.borrow_mut().tracked_insert(t as nat, p); }` puts it back. While p is
    // out, the map lacks t. If it is never put back, p is dropped without any error, and only the
    // ensures about the map notice.
    fn r3_retag(&mut self, t: usize, v: u64) -> (r: u64)
        requires
            old(self).ok(),
            old(self).tickets@.contains_key(t as nat),
            old(self).tickets@[t as nat].is_init(),
        ensures
            final(self).ok(),
            final(self).tickets@.dom() == old(self).tickets@.dom(),
            final(self).tickets@[t as nat].value() == v,
            r == old(self).tickets@[t as nat].value(),
    {
        // ? let tracked mut q = self.tickets.borrow_mut().tracked_remove((t + 1) as nat);
        let tracked mut p = self.tickets.borrow_mut().tracked_remove(t as nat);
        // ? assert(!self.tickets@.contains_key(t as nat));
        let r = self.hooks[t - 1].take(Tracked(&mut p));
        self.hooks[t - 1].put(Tracked(&mut p), v);
        proof { self.tickets.borrow_mut().tracked_insert(t as nat, p); }  // ◀ R3
        r
    }

    // R4 · `let tracked p = self.tickets.borrow().tracked_borrow(t as nat);` in a fn with &self
    // changes the CONTEXT: p is a shared borrow (&PointsTo<u64>) of the permission at key t (it
    // needs t to be a key), and p == self.tickets@[t] is known. Nothing leaves the map, so there
    // is nothing to put back: c.read(Tracked(p)) reads the cell, and needs a FULL cell.
    fn r4_peek(&self, t: usize) -> (r: u64)
        requires
            self.ok(),
            self.tickets@.contains_key(t as nat),
            self.tickets@[t as nat].is_init(),  // ◀ R4
        ensures
            r == self.tickets@[t as nat].value(),
    {
        let tracked p = self.tickets.borrow().tracked_borrow(t as nat);
        // ? assert(p.id() == self.hooks@[t - 1].id());
        self.hooks[t - 1].read(Tracked(p))
    }
}

// ==== Part W ==================================================================================

impl Coats {
    // W1 · R1 + R3 + R2: check a coat in on a new hook. The new cell holds the coat from the
    // start (PCell::new), it goes at the end of hooks, and the desk keeps its ticket under the
    // next ticket number, which is the new length. ok() still holds: push leaves the old hooks
    // as they were, so the old tickets keep their links. The new number is not a key yet: ok()
    // bounds every key by the old length.
    fn w1_check_in(&mut self, v: u64) -> (t: usize)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            !old(self).tickets@.contains_key(t as nat),
            final(self).tickets@.dom() == old(self).tickets@.dom().insert(t as nat),
            final(self).tickets@[t as nat].value() == v,
    {
        let (c, Tracked(p)) = PCell::new(v);
        self.hooks.push(c);  // ◀ W1
        let t = self.hooks.len();
        proof { self.tickets.borrow_mut().tracked_insert(t as nat, p); }  // ◀ W1
        t
    }
}

} // verus!
