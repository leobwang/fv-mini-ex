/* Guide for M052 (Mutating a type-invariant struct).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M052_mixer_levels_rebuild/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M052` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no mixer, no channels, no levels).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u8/u16 and overflow
checks, Vec and v@, proof { } blocks, &mut self with old/final), Rust modules (`mod m { pub ... }`,
private fields), impl View (E088), use_type_invariant (E089) and writing inv (E090).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A row of egg cartons: `eggs[i]` is the number of eggs in carton i, in a private Vec field of
// `mod pantry`. A carton holds at most 12 eggs: that is the type invariant, a fact about every
// cell of the Vec. The view is the Seq of counts.
mod pantry {
    use vstd::prelude::*;

    pub struct Cartons {
        eggs: Vec<u8>,
    }

    impl View for Cartons {
        type V = Seq<u8>;

        closed spec fn view(&self) -> Self::V {
            self.eggs@
        }
    }

    impl Cartons {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            forall|i: int| 0 <= i < self.eggs.len() ==> self.eggs[i] <= 12
        }

        // ==== Part R ==============================================================================

        // R1 · `std::mem::swap(&mut self.eggs, &mut v);` takes the Vec out of the field and changes
        // the CONTEXT: afterwards v@ is the old self.eggs@ and self.eggs is empty, which satisfies
        // inv, so the swap itself passes. The local v carries no invariant: set and push on it
        // are ordinary Vec calls. Changing the field in place is refused (the two probes, placed
        // after use_type_invariant, so every cell is known to be <= 12): an IndexMut write is
        // checked BEFORE the new value is stored, and a `&mut` method call on a field (set, push,
        // pop) is rejected outright, because it is not marked no_unwind.
        pub fn r1_fill(&mut self, i: usize)
            requires
                i < old(self)@.len(),
            ensures
                final(self)@ == old(self)@.update(i as int, 12),
        {
            proof { use_type_invariant(&*self); }
            // ? self.eggs[i] = 12;
            // ? self.eggs.set(i, 12);
            let mut v: Vec<u8> = Vec::new();
            std::mem::swap(&mut self.eggs, &mut v);  // ◀ R1
            v.set(i, 12);
            self.eggs = v;
        }

        // R2 · `self.eggs = v;` puts the Vec back and adds a GOAL right after the line: inv of the
        // struct with the new Vec, every cell of it, the cells you never touched included. Those
        // are known to be <= 12 only through `use_type_invariant(&*self)` before the take-out:
        // its facts are about the old self.eggs, which the swap handed to v. Without the
        // put-back, self keeps the empty Vec of the swap.
        pub fn r2_add_carton(&mut self)
            ensures
                final(self)@ == old(self)@.push(0),
        {
            // ? self.eggs.push(0);
            // ? let mut t: Vec<u8> = Vec::new(); std::mem::swap(&mut self.eggs, &mut t); self.eggs = t;
            proof { use_type_invariant(&*self); }
            let mut v: Vec<u8> = Vec::new();
            std::mem::swap(&mut self.eggs, &mut v);
            v.push(0);
            // ? v.push(13);
            self.eggs = v;  // ◀ R2
        }

        // R3 · the same move for the whole struct: `std::mem::swap(self, &mut tmp);` with a valid
        // placeholder tmp (an empty row), then `let Cartons { mut eggs } = tmp;` to take the
        // fields apart, change the locals, and `*self = Cartons { eggs };`. The rebuild is a
        // literal, so it adds the GOAL inv of its fields, checked once, as R2's put-back is. With
        // several fields that inv ties together, this avoids R2's check after each field.
        pub fn r3_empty_carton(&mut self, i: usize)
            requires
                i < old(self)@.len(),
            ensures
                final(self)@ == old(self)@.update(i as int, 0),
        {
            proof { use_type_invariant(&*self); }
            let mut tmp = Cartons { eggs: Vec::new() };
            std::mem::swap(self, &mut tmp);
            // ? assert(self@.len() == 0);
            let Cartons { mut eggs } = tmp;
            eggs.set(i, 0);
            *self = Cartons { eggs };  // ◀ R3
        }

        // R4 · a while loop over the taken-out Vec changes every cell, so its invariant has three
        // lines: the length is unchanged; every cell before j holds its new value; every cell
        // from j on still holds its old value, old(self)@[k] (the swap made v@ equal old(self)@).
        // The last line changes the CONTEXT of each pass: it is the only thing that says which
        // value cell j starts from. Inside the loop body only the invariant is known, not the
        // facts of use_type_invariant (the probe). After the loop, j == v.len() and the second
        // line covers every cell.
        pub fn r4_eat_one(&mut self)
            ensures
                old(self)@.len() == final(self)@.len(),
                forall|k: int| 0 <= k < old(self)@.len() ==>
                    final(self)@[k] == if old(self)@[k] > 0 { old(self)@[k] - 1 } else { 0 },
        {
            proof { use_type_invariant(&*self); }
            let mut v: Vec<u8> = Vec::new();
            std::mem::swap(&mut self.eggs, &mut v);
            let mut j: usize = 0;
            while j < v.len()
                invariant
                    v.len() == old(self)@.len(),
                    forall|k: int| 0 <= k < j ==>
                        v[k] == if old(self)@[k] > 0 { old(self)@[k] - 1 } else { 0 },
                    forall|k: int| j <= k < v.len() ==> v[k] == old(self)@[k],  // ◀ R4
                decreases v.len() - j,
            {
                // ? assert(v[j as int] <= 12);
                let e = v[j];
                v.set(j, if e > 0 { e - 1 } else { 0 });
                j = j + 1;
            }
            self.eggs = v;
        }

        // ==== Part W ==============================================================================

        // W1 · R1 + R2 with a capped sum: carton i gets k more eggs, but never more than 12. The
        // sum of two u8 values stays in u8 and can overflow, so widen both to u16 first; the
        // capped result fits in u8 again.
        pub fn w1_top_up(&mut self, i: usize, k: u8)
            requires
                i < old(self)@.len(),
            ensures
                old(self)@.len() == final(self)@.len(),
                final(self)@[i as int] == if old(self)@[i as int] + k < 12 { old(self)@[i as int] + k } else { 12 },
        {
            proof { use_type_invariant(&*self); }
            let mut v: Vec<u8> = Vec::new();
            std::mem::swap(&mut self.eggs, &mut v);
            // ? let bad: u8 = v[i] + k;
            let s = v[i] as u16 + k as u16;
            let c = if s < 12 { s as u8 } else { 12 };
            v.set(i, c);  // ◀ W1
            self.eggs = v;
        }
    }
}

} // verus!
