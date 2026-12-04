/* Guide for H065 (LSB-first bit writer).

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
  - From a terminal: `tools/check-file verus/hard/10_bits_bytes_encodings/H065_bit_writer/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H065` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (32-bit words; a word that
appends false bits by clearing, a Vec whose elements are doubled, a word masked and padded).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u32/u64, Vec and v@, spec fn,
proof fn, struct methods with &mut self and old/final), and `assert(F) by (bit_vector) requires A;`
with a forall inside (M121).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bit32(x, i) is bit i of the 32-bit word x, where bit 0 is the least significant bit. The
// exercise's `bit` is the same definition on u64.
pub open spec fn bit32(x: u32, i: u32) -> bool {
    (x >> i) & 1 == 1
}

// low32(x, k) is the k lowest bits of x as a sequence, bit 0 first.
pub open spec fn low32(x: u32, k: nat) -> Seq<bool> {
    Seq::new(k, |i: int| bit32(x, i as u32))
}

// twice(s) is s with every element written two times. Like most recursive spec fns on sequences
// it peels off the LAST element.
pub open spec fn twice(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else { twice(s.drop_last()) + seq![s.last(), s.last()] }
}

// ==== Part R ==================================================================================

// R1 · a fact about a shift of CONSTANTS changes the CONTEXT only through bit_vector. The ordinary
// solver gives `>>` no arithmetic meaning, so even 0 >> 5 == 0 is unknown to it. One bit_vector
// assert with no requires proves it, and afterwards the fact is known.
fn r1_zero_word() -> (r: u32)
    ensures
        r >> 5u32 == 0,
{
    // ? assert(0u32 >> 5u32 == 0);
    assert(0u32 >> 5u32 == 0) by (bit_vector);  // ◀ R1
    0
}

// R2 · a bit_vector assert inside a `&mut self` method speaks about LOCALS. It cannot mention a
// field (self.word is "unsupported for bit-vector"), so copy the fields into locals first, and
// restate every `let` in its requires (the GOAL LIST: one requires per line). A bool enters as a
// 0/1 word, bb == (if b { 1u32 } else { 0u32 }). After the assert, the ordinary solver links the
// locals back to the fields by itself.
struct Flags {
    word: u32,
}

impl Flags {
    fn r2_put(&mut self, k: u32, b: bool)
        requires
            k < 32,
        ensures
            bit32(final(self).word, k) == b,
            forall|j: u32| j < 32 && j != k ==> bit32(final(self).word, j) == bit32(old(self).word, j),
    {
        let w = self.word;
        let bb: u32 = if b { 1 } else { 0 };
        let r = (w & !(1u32 << k)) | (bb << k);
        assert(bit32(r, k) == b && forall|j: u32| j < 32 && j != k ==> bit32(r, j) == bit32(w, j)) by (bit_vector)
            requires
                r == (w & !(1u32 << k)) | (bb << k),  // ◀ R2
                bb == (if b { 1u32 } else { 0u32 }),  // ◀ R2
                k < 32,  // ◀ R2
                ;
        self.word = r;
    }
}

// R3 · a bit_vector `forall` changes the CONTEXT of an `==` between Seq::new sequences. An `==`
// between sequences written in an ensures is proved entry by entry; each entry of low32(r, …) is
// a bit32(r, i) term, which fires the forall through its #[trigger]. Put the forall in
// parentheses when other facts follow it with &&.
fn r3_clear_next(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        low32(r, (k + 1) as nat) == low32(x, k as nat).push(false),
{
    let r = x & !(1u32 << k);
    // ? assert(!bit32(r, k));
    assert((forall|j: u32| j < k ==> #[trigger] bit32(r, j) == bit32(x, j)) && !bit32(r, k)) by (bit_vector) requires r == x & !(1u32 << k);  // ◀ R3
    r
}

// R4 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT. twice(s.push(x)) unfolds one
// level by itself, to twice(s.push(x).drop_last()) + …, but the verifier does not see that
// s.push(x).drop_last() is s until `=~=` compares them element by element.
proof fn r4_twice_push(s: Seq<u8>, x: u8)
    ensures
        twice(s.push(x)) == twice(s) + seq![x, x],
{
    assert(s.push(x).drop_last() =~= s);  // ◀ R4
}

// R5 · a proof fn that calls itself on s.drop_last() changes the CONTEXT: the call puts the
// ensures at the shorter sequence, the induction hypothesis, into the context. `decreases
// s.len()` adds the goal that the argument is shorter; a call on s itself fails it.
proof fn r5_twice_len(s: Seq<u8>)
    ensures
        twice(s).len() == 2 * s.len(),
    decreases s.len(),
{
    // ? r5_twice_len(s);
    if s.len() > 0 {
        r5_twice_len(s.drop_last());  // ◀ R5
    }
}

// R6 · a loop in a `&mut self` method changes the GOAL LIST like any loop, and inside it the
// function's requires are not known. Restate them: the struct invariant wf, which each call
// requires, and any bound. `old(self)` in an invariant is self at the start of the FUNCTION, so
// "what the loop added so far" is old(self).v@ followed by the first i items.
struct Tally {
    v: Vec<u8>,
    n: usize,
}

impl Tally {
    spec fn wf(&self) -> bool {
        self.n == self.v.len()
    }

    fn add(&mut self, x: u8)
        requires
            old(self).wf(),
            old(self).v.len() < 1000,
        ensures
            final(self).wf(),
            final(self).v@ == old(self).v@.push(x),
    {
        self.v.push(x);
        self.n = self.n + 1;
    }

    fn r6_add_n(&mut self, x: u8, k: u32)
        requires
            old(self).wf(),
            old(self).v.len() + k <= 1000,
        ensures
            final(self).wf(),
            final(self).v@ == old(self).v@ + Seq::new(k as nat, |_i: int| x),
    {
        for i in 0..k
            invariant
                old(self).v.len() + k <= 1000,  // ◀ R6
                self.wf(),  // ◀ R6
                self.v@ == old(self).v@ + Seq::new(i as nat, |_i: int| x),  // ◀ R6
        {
            self.add(x);
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: a word whose low n bits are a sequence of bits; append a false bit by CLEARING
// bit n. The fields go into locals (R2), and one bit_vector assert gives the bits below n and
// bit n, which proves the sequence == (R3).
struct Zeros {
    word: u32,
    n: u32,
}

impl Zeros {
    spec fn wf(&self) -> bool {
        self.n < 32
    }

    spec fn bits(&self) -> Seq<bool> {
        low32(self.word, self.n as nat)
    }

    fn w1_push_false(&mut self)
        requires
            old(self).wf(),
            old(self).n < 31,
        ensures
            final(self).wf(),
            final(self).bits() == old(self).bits().push(false),
    {
        let w = self.word;
        let n = self.n;
        let r = w & !(1u32 << n);
        assert((forall|j: u32| j < n ==> #[trigger] bit32(r, j) == bit32(w, j)) && !bit32(r, n)) by (bit_vector) requires r == w & !(1u32 << n);  // ◀ W1
        self.word = r;
        self.n = n + 1;
    }
}

// W2 · R4 + R5: take ownership of a Vec, push one element, and state the result through twice,
// together with its length. The push needs R4's lemma; the length needs R5's.
fn w2_close(v: Vec<u8>, x: u8) -> (r: Vec<u8>)
    ensures
        twice(r@) == twice(v@) + seq![x, x],
        twice(r@).len() == 2 * v.len() + 2,
{
    proof {
        r4_twice_push(v@, x);  // ◀ W2
        r5_twice_len(v@);  // ◀ W2
    }
    let mut r = v;
    r.push(x);
    r
}

// W3 · R3 with a mask: keep the low n bits of x, so the whole word reads as those n bits
// followed by zeros. The forall says bit j of r is bit j of x below n and false from n on; the
// sequence == with a Seq::new of falses then follows entry by entry.
fn w3_pad(x: u32, n: u32) -> (r: u32)
    requires
        n < 32,
    ensures
        low32(r, 32) == low32(x, n as nat) + Seq::new((32 - n) as nat, |_i: int| false),
{
    assert(1u32 << n >= 1) by (bit_vector) requires n < 32;
    let r = x & ((1u32 << n) - 1);
    assert(forall|j: u32| j < 32 ==> #[trigger] bit32(r, j) == (j < n && bit32(x, j))) by (bit_vector) requires r == x & sub(1u32 << n, 1), n < 32;  // ◀ W3
    r
}

} // verus!
