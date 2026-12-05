/* Guide for M208 (Inclusive L2 with back-invalidation).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M208_inclusive_l2_back_invalidation/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M208` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no caches, no lines).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, spec fn),
Option, structs with &mut self and old(self)/final(self). E135 (Spend a send credit) met
&mut self.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A key server holds 8 key slots: keys[s] == Some(k) means key k is current, kept in slot k % 8.
// Clients cache keys they were handed: a client copy is only safe while its key is current.
// Client has ONE client copy, Desk has 16 (desk j's copy is copies[j]).
pub struct Client {
    pub keys: Vec<Option<u64>>,
    pub mine: Option<u64>,
}

pub struct Desk {
    pub keys: Vec<Option<u64>>,
    pub copies: Vec<Option<u64>>,
}

impl Client {
    // fresh: the client's copy, if any, is the current key of its slot.
    pub open spec fn fresh(&self) -> bool {
        &&& self.keys.len() == 8
        &&& self.mine is Some ==> self.keys@[(self.mine->0 % 8) as int] == self.mine
    }
}

// revoke(o, k): what a copy o becomes when key k is withdrawn.
pub open spec fn revoke(o: Option<u64>, k: u64) -> Option<u64> {
    if o == Some(k) { None } else { o }
}

// ==== Part R ==================================================================================

// R1 · `(a % 16) as usize` changes the GOAL: reduce first, then cast. A cast from u64 to usize is
// narrowing (usize may be 32 bits), so `a as usize` is a truncated value the verifier knows
// nothing about, and `a as usize % 16` is not known to be `a % 16`. The read stays in bounds
// either way: only the postcondition fails. `%` by a LITERAL needs no lemma: from a % 16 the
// verifier gets a % 4 by itself (4 divides 16), and it works out (4 * b + r) % 4 for r < 4.
fn r1_index(v: &Vec<u8>, a: u64) -> (r: u8)
    requires
        v.len() == 16,
    ensures
        r == v@[(a % 16) as int],
{
    // ? assert(a as usize % 16 == a % 16);
    // ? assert(a % 16 % 4 == a % 4);
    // ? return v[a as usize % 16];
    v[(a % 16) as usize]
}

// R2 · `o == Some(k)` and `match o { Some(y) => …, None => … }` on an Option<u64> change the
// CONTEXT. Exec `==` on Option<u64> returns the spec equality, so a bool result equals the spec
// `v@[i] == Some(k)`. In the arm `Some(y) =>`, `o == Some(y)` is known.
fn r2_option(v: &Vec<Option<u64>>, k: u64) -> (r: bool)
    requires
        v.len() == 4,
    ensures
        r == (v@[2] == Some(k)),
{
    // ? return v[2] == Some(k);
    match v[2] {
        Some(y) => {
            // ? assert(v@[2] == Some(y));
            y == k
        },
        None => false,
    }
}

// R3 · `self.f.set(i, x)` in a `&mut self` method changes the CONTEXT: afterwards
// self.f@ == old(self).f@.update(i, x), and every other field of self is unchanged.
impl Client {
    fn r3_set(&mut self, s: usize, k: u64)
        requires
            old(self).keys.len() == 8,
            s < 8,
        ensures
            final(self).keys@ == old(self).keys@.update(s as int, Some(k)),
            final(self).mine == old(self).mine,
    {
        self.keys.set(s, Some(k));  // ◀ R3
        // ? assert(self.keys@[s as int] == Some(k));
    }
}

// R4 · a loop inside a `&mut self` method changes the GOAL LIST like any loop: the `requires`
// (old(self).f.len() == n) is not known inside it. Restate the length as `self.f.len() == n` in the
// invariant, or every read and set in the body fails its bound, and so does the code after it.
impl Desk {
    fn r4_clear(&mut self)
        requires
            old(self).copies.len() == 16,
        ensures
            final(self).copies.len() == 16,
    {
        for i in 0..16
            invariant
                self.copies.len() == 16,  // ◀ R4
        {
            self.copies.set(i, None);
        }
    }
}

// R5 · loop isolation also forgets what an `if let` (or a match) found: inside the loop,
// `o == Some(k)` is not known. Restate it in the invariant, or write `Some(k)` instead of `o` in
// the other invariants.
fn r5_fill(o: Option<u64>) -> (w: Vec<Option<u64>>)
    requires
        o is Some,
    ensures
        w.len() == 4,
        forall|j: int| 0 <= j < 4 ==> w@[j] == o,
{
    let mut w: Vec<Option<u64>> = Vec::new();
    if let Some(k) = o {
        for i in 0..4
            invariant
                o == Some(k),  // ◀ R5
                w.len() == i,
                forall|j: int| 0 <= j < i ==> w@[j] == o,
        {
            w.push(Some(k));
        }
    }
    w
}

// R6 · a loop that edits a Vec in place keeps TWO invariants (GOAL LIST): the part done so far is
// the new value, written with old(self) (self at the start of the FUNCTION, not of the loop), and
// the part not reached yet is still old(self)'s. Each pass moves one index from the second to the
// first; without the second, the verifier does not know what the next index holds.
impl Desk {
    fn r6_revoke_all(&mut self, k: u64)
        requires
            old(self).copies.len() == 16,
        ensures
            final(self).copies.len() == 16,
            forall|j: int| 0 <= j < 16 ==> final(self).copies@[j] == revoke(old(self).copies@[j], k),
    {
        for i in 0..16
            invariant
                self.copies.len() == 16,
                forall|j: int| 0 <= j < i ==> self.copies@[j] == revoke(old(self).copies@[j], k),  // ◀ R6
                forall|j: int| i <= j < 16 ==> self.copies@[j] == old(self).copies@[j],  // ◀ R6
        {
            if self.copies[i] == Some(k) {
                self.copies.set(i, None);
            }
        }
    }
}

// R7 · a CROSS-STRUCTURE invariant (every client copy is a current key) changes the GOAL LIST of
// every method that edits either side: replacing the key in slot k % 8 breaks fresh for a copy
// of the old key, so that copy must be dropped first. The verifier proves the new fresh from the
// old one plus what changed; the step is the drop.
impl Client {
    fn r7_rotate(&mut self, k: u64)
        requires
            old(self).fresh(),
        ensures
            final(self).fresh(),
            final(self).keys@[(k % 8) as int] == Some(k),
    {
        let s = (k % 8) as usize;
        if self.mine == self.keys[s] { self.mine = None; }  // ◀ R7
        self.keys.set(s, Some(k));
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R7: install key n in slot n % 8 and return the key it replaces. The old key is
// read before the set, taken apart with `if let` (R2), and the client's copy of it is dropped
// (R7) before the set (R3).
impl Client {
    fn w1_replace(&mut self, n: u64) -> (gone: Option<u64>)
        requires
            old(self).fresh(),
        ensures
            final(self).fresh(),
            final(self).keys@[(n % 8) as int] == Some(n),
            gone == old(self).keys@[(n % 8) as int],
    {
        let s = (n % 8) as usize;
        let gone = self.keys[s];
        if let Some(k) = gone {
            if self.mine == Some(k) {
                self.mine = None;  // ◀ W1
            }
        }
        // ? assert(gone is Some ==> self.mine != gone);
        self.keys.set(s, Some(n));  // ◀ W1
        gone
    }
}

} // verus!
