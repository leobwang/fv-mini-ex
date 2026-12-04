/* Guide for M190 (Capsicum rights only shrink).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M190_capsicum_rights_only_shrink/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M190` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (flags that only grow, not rights
that only shrink).
Assumed: Verus basics (fn, requires/ensures, u32/u64, proof fn, proof blocks), a struct with
private fields and pub closed spec fn observers, #[verifier::type_invariant] with
use_type_invariant (E064, E090).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Sticky is a word of u32 status flags that can only be SET, never cleared (think of an audit
// log's "events seen" bits). `pinned` is ghost: the flags it started with, which must stay set.
// A set of flags is a u32 mask; "every flag of a is in b" is a & !b == 0 (no bit of a outside b).
// Its fields are private; specs see them through the observers flags() and pinned().
pub struct Sticky {
    flags: u32,
    pinned: Ghost<u32>,
}

impl Sticky {
    // The type invariant: every pinned flag is set. The probe inside it is for R2.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.pinned@ & !self.flags == 0
        // ? &&& self.flags == self.pinned@
    }

    pub closed spec fn flags(self) -> u32 {
        self.flags
    }

    pub closed spec fn pinned(self) -> u32 {
        self.pinned@
    }
}

// ==== Part R ==================================================================================

impl Sticky {
    // R1 · `proof { use_type_invariant(self); }` on &self changes the CONTEXT: from that line on,
    // inv of the value you are handed is known. Before it nothing is known about the fields, even
    // though every Sticky satisfies inv. A pub fn can export it to clients through its ensures.
    pub fn r1_pinned_set(&self)
        ensures
            self.pinned() & !self.flags() == 0,
    {
        // ? assert(self.pinned@ & !self.flags == 0);
        proof { use_type_invariant(self); }  // ◀ R1
    }

    // R2 · a struct literal `Sticky { flags: f, pinned: Ghost(p) }` adds a GOAL: inv of the new
    // value, proved from what is known at the literal. `Ghost(p)` stores the spec value p in the
    // ghost field; self.pinned@ reads it back, in specs and proofs only. Here inv of the literal is
    // a bit fact, so a lemma call (R3) must come first. The probe inside inv makes it too strong.
    // R2 has probes instead of a toggled step: the first probe builds the literal ABOVE the lemma
    // call, which is what commenting the call out does, and fails the same way.
    pub fn r2_new(base: u32, extra: u32) -> (s: Sticky)
        ensures
            s.flags() == base | extra,
            s.pinned() == base,
    {
        // ? let early = Sticky { flags: base | extra, pinned: Ghost(base) };
        proof { r3_in_union(base, extra); }
        Sticky { flags: base | extra, pinned: Ghost(base) }
    }
}

// R3 · `assert(F) by (bit_vector);` changes the GOAL: &, | and ! on machine words mean nothing to
// the default solver, so a plain assert of a true bit fact fails. by (bit_vector) proves F on the
// 32-bit words themselves; afterwards F is known. A fact with no case split, written as a lemma on
// plain words, can then be called on any values.
proof fn r3_in_union(x: u32, y: u32)
    ensures
        x & !(x | y) == 0,
{
    // ? assert(x & !(x | y) == 0);
    assert(x & !(x | y) == 0) by (bit_vector);  // ◀ R3
}

// R4 · `assert(F) by (bit_vector) requires A;` changes the GOAL: the bit-vector solver sees only F
// and the assert's own `requires`, never the function's `requires` or earlier facts. So a fact
// that needs a hypothesis repeats it there; Verus first checks A is known at that point.
proof fn r4_still_inside(a: u32, b: u32, c: u32)
    requires
        a & !b == 0,
    ensures
        a & !(b | c) == 0,
{
    // ? assert(a & !(b | c) == 0) by (bit_vector);
    assert(a & !(b | c) == 0) by (bit_vector) requires a & !b == 0;  // ◀ R4
}

impl Sticky {
    // R5 · on &mut self, `use_type_invariant(&*self)` gives inv of the OLD value, and a field write
    // `self.flags = e;` adds a GOAL: inv of the value after the write ("value may fail to meet its
    // declared type invariant after assignment"). After the write, final(self) has the new field
    // and the other fields unchanged; old(self) is self at entry. So prove the new inv BEFORE the
    // write, from the old one, with lemmas on plain words: bit_vector rejects a field (self.flags)
    // or a ghost view (self.pinned@) inside its formula, so pass them to the lemma as arguments.
    pub fn r5_set(&mut self, m: u32)
        ensures
            final(self).flags() == old(self).flags() | m,
            final(self).pinned() == old(self).pinned(),
    {
        // ? proof { use_type_invariant(self); }
        proof { use_type_invariant(&*self); }  // ◀ R5
        // ? proof { assert(self.flags & !(self.flags | m) == 0) by (bit_vector); }
        // ? self.flags = self.flags | m;
        proof { r4_still_inside(self.pinned@, self.flags, m); }
        self.flags = self.flags | m;  // ◀ R5
        // ? let g = self.pinned@;
    }
}

// R6 · `proof { if b { lemma(…); } }` changes the CONTEXT only on the branch where b holds. When
// an ensures is an implication `b ==> P` and the lemma for P needs a fact that holds only when b
// does, call it under `if b`: on that branch its requires is known, and afterwards the verifier
// knows b ==> P. Also: an exec bit test `q & x == 0` has the same meaning as the spec one, so
// `b == (q & x == 0)` needs no proof.
proof fn r6_disjoint(q: u32, x: u32, p: u32)
    requires
        q & x == 0,
        p & !x == 0,
    ensures
        q & p == 0,
{
    assert(q & p == 0) by (bit_vector) requires q & x == 0, p & !x == 0;
}

impl Sticky {
    pub fn r6_avoids(&self, q: u32) -> (b: bool)
        ensures
            b == (q & self.flags() == 0),
            b ==> q & self.pinned() == 0,
    {
        proof { use_type_invariant(self); }
        let b = q & self.flags == 0;
        // ? assert(b == (q & self.flags == 0));
        // ? proof { r6_disjoint(q, self.flags, self.pinned@); }
        proof { if b { r6_disjoint(q, self.flags, self.pinned@); } }  // ◀ R6
        b
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: a copy of a Sticky with more flags set, keeping the pinned flags.
// Old inv first (R1), then the lemmas on the fields (R3 for "old flags inside new flags", R4 for
// the new inv), then the literal with the parent's ghost value copied (R2). The exercise's identity
// differs: there rights shrink with &, here flags grow with |.
impl Sticky {
    pub fn w1_with(&self, m: u32) -> (s: Sticky)
        ensures
            s.flags() == self.flags() | m,
            s.pinned() == self.pinned(),
            self.flags() & !s.flags() == 0,
    {
        proof {
            use_type_invariant(self);  // ◀ W1
            r3_in_union(self.flags, m);  // ◀ W1
            r4_still_inside(self.pinned@, self.flags, m);
        }
        Sticky { flags: self.flags | m, pinned: Ghost(self.pinned@) }
    }
}

} // verus!
