/* Guide for M211 (MSI snooping on a shared bus).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M211_msi_snooping_bus/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M211` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no cores, no cache line).
Assumed: Verus basics (fn, requires/ensures, structs and impl, &mut self with old/final, Vec and
v@, Vec::set, for loops with invariants, spec fn, forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Row is n lamps on one dimmer. lit[k] says lamp k is on and glow[k] is its brightness. spare
// is the brightness the dimmer remembers, and the ghost field dial (proof-only) is the
// brightness last chosen on the dial.
pub struct Row {
    pub lit: Vec<bool>,
    pub glow: Vec<u64>,
    pub spare: u64,
    pub dial: Ghost<u64>,
}

impl Row {
    // dark(): no lamp is on.
    pub open spec fn dark(&self) -> bool {
        forall|k: int| 0 <= k < self.lit.len() ==> !self.lit[k]
    }

    // ok(): every lamp that is on glows at dial, and when the whole row is dark the dimmer
    // remembers dial.
    pub open spec fn ok(&self) -> bool {
        &&& self.glow.len() == self.lit.len()
        &&& forall|k: int| 0 <= k < self.lit.len() && self.lit[k] ==> self.glow[k] == self.dial@
        &&& self.dark() ==> self.spare == self.dial@
    }
}

// ==== Part R ==================================================================================

impl Row {
    // R1 · an early `return e;` in a `&mut self` fn changes the GOAL LIST: the ensures is a goal
    // at that return, with final(self) equal to old(self) when nothing has been written yet. In
    // the branch, the condition is known, so ok()'s forall applies at lamp i.
    fn r1_peek(&mut self, i: usize) -> (r: u64)
        requires
            old(self).ok(),
            i < old(self).lit.len(),
            old(self).lit[i as int] || old(self).dark(),
        ensures
            final(self).ok(),
            r == old(self).dial@,
    {
        if self.lit[i] {
            // ? assert(self.glow[i as int] == self.dial@);
            return self.glow[i];  // ◀ R1
        }
        self.spare
    }

    // R2 · a search loop with a SENTINEL changes the GOAL LIST. at = n stands for "nothing found
    // yet". Three invariants, one role each: at is n or a real index; a real at is a hit; while at
    // is n, no index below k is a hit. After the loop (k = n) the last one says "no hit at all".
    fn r2_find_lit(&self) -> (r: usize)
        ensures
            r <= self.lit.len(),
            r < self.lit.len() ==> self.lit[r as int],
            r == self.lit.len() ==> self.dark(),
    {
        let n = self.lit.len();
        let mut at: usize = n;
        for k in 0..n
            invariant
                n == self.lit.len(),
                at <= n,  // ◀ R2
                at < n ==> self.lit[at as int],  // ◀ R2
                at == n ==> forall|j: int| 0 <= j < k ==> !self.lit[j],  // ◀ R2
        {
            if self.lit[k] {
                at = k;
            }
        }
        at
    }

    // R3 · loop isolation changes the CONTEXT inside a loop: what was known before it, even
    // n == self.lit.len() from the `let`, is not known in the body. Restate it as an invariant,
    // or every self.lit[k] read fails its bounds check.
    fn r3_count_lit(&self) -> (c: usize)
        ensures
            c <= self.lit.len(),
    {
        let n = self.lit.len();
        let mut c: usize = 0;
        for k in 0..n
            invariant
                n == self.lit.len(),  // ◀ R3
                c <= k,
        {
            if self.lit[k] {
                c = c + 1;
            }
        }
        c
    }

    // R4 · a field assignment `self.spare = e;` and `self.lit.set(i, x)` change the CONTEXT:
    // afterwards that field (or that one entry) has its new value and every other field keeps its
    // old one. Here lamp i is the only lamp on: switching it off makes the row dark, so the
    // dimmer must first remember i's brightness (a write-back).
    fn r4_switch_off(&mut self, i: usize)
        requires
            old(self).ok(),
            i < old(self).lit.len(),
            old(self).lit[i as int],
            forall|k: int| 0 <= k < old(self).lit.len() && k != i ==> !old(self).lit[k],
        ensures
            final(self).ok(),
            final(self).dark(),
    {
        self.spare = self.glow[i];  // ◀ R4
        self.lit.set(i, false);  // ◀ R4
        // ? assert(self.glow@ == old(self).glow@);
    }

    // R5 · a loop that writes a Vec field changes the GOAL LIST: the loop modifies self.lit, so
    // inside and after it only the invariants describe self.lit, even its length. Keep the length
    // and "every visited entry is done".
    fn r5_all_off(&mut self)
        ensures
            final(self).lit.len() == old(self).lit.len(),
            final(self).dark(),
    {
        let n = self.lit.len();
        for k in 0..n
            invariant
                n == self.lit.len(),  // ◀ R5
                forall|j: int| 0 <= j < k ==> !self.lit[j],  // ◀ R5
        {
            self.lit.set(k, false);
        }
    }

    // R6 · `self.dial = Ghost(b);` changes the CONTEXT: a Ghost field gets a new spec value, and
    // afterwards self.dial@ == b. It is erased from the compiled code, so exec code may assign it
    // but never read it.
    fn r6_set_dial(&mut self, b: u64)
        requires
            old(self).ok(),
            old(self).dark(),
        ensures
            final(self).ok(),
            final(self).dial@ == b,
    {
        self.spare = b;
        self.dial = Ghost(b);  // ◀ R6
    }

    // R7 · a forall on the LEFT of ==> (here dark() in ok()'s last clause) changes the GOAL: to
    // prove `dark() ==> P` when the row is not dark, the verifier must refute dark(), and it uses
    // that forall only at entries some line mentions. Naming the lamp that is on supplies one.
    fn r7_light(&mut self, i: usize, b: u64)
        requires
            old(self).ok(),
            i < old(self).lit.len(),
            old(self).dark(),
        ensures
            final(self).ok(),
            final(self).dial@ == b,
    {
        self.glow.set(i, b);
        self.lit.set(i, true);
        self.dial = Ghost(b);
        // ? assert(!self.dark());
        assert(self.lit[i as int]);  // ◀ R7
    }
}

// ==== Part W ==================================================================================

impl Row {
    // W1 · R2 + R3 + R4: at most one lamp is on; find it with a sentinel search (R2, R3) and, if
    // there is one, switch it off with a write-back (R4). If there is none, the not-found
    // invariant says the row was dark already, so spare is right.
    fn w1_off_if_any(&mut self)
        requires
            old(self).ok(),
            forall|j: int, k: int|
                0 <= j < old(self).lit.len() && 0 <= k < old(self).lit.len() && old(self).lit[j]
                    && old(self).lit[k] ==> j == k,
        ensures
            final(self).ok(),
            final(self).dark(),
    {
        let n = self.lit.len();
        let mut at: usize = n;
        for k in 0..n
            invariant
                n == self.lit.len(),
                at <= n,
                at < n ==> self.lit[at as int],  // ◀ W1
                at == n ==> forall|j: int| 0 <= j < k ==> !self.lit[j],  // ◀ W1
        {
            if self.lit[k] {
                at = k;
            }
        }
        if at < n {
            self.spare = self.glow[at];  // ◀ W1
            self.lit.set(at, false);
        }
    }
}

} // verus!
