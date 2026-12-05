/* Guide for M218 (R_Key decode and stale-key rejection).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M218_rkey_decode_and_rebind/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M218` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (32-bit timestamp words with a
20-bit day above a 12-bit tick, an 8-bit odometer digit, a row of jars, a row of dials).
Assumed: Verus basics (fn, requires/ensures, u8/u32/u64, Vec and v@, &mut self with old/final,
spec fn, Ghost values, enum results with `is`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A timestamp word w: u32 packs a day number in its high 20 bits and a tick in its low 12 bits:
// w == (day << 12) | tick, so day is w >> 12 and tick is w & 0xFFF (0xFFF = 2^12 - 1,
// 0x1000 = 2^12, 0x10_0000 = 2^20). The other objects are defined at the entries that use them.

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` with F relating >> and & to / and % changes the CONTEXT. The
// ordinary solver knows nothing about what `w >> 12` or `w & 0xFFF` compute; the bit-vector
// solver proves "the shift is division by 2^12, the mask is the remainder mod 2^12" for every
// u32 w, and afterwards the ordinary solver can use it.
fn r1_split(w: u32) -> (r: (u32, u32))
    ensures
        r.0 == w / 0x1000,
        r.1 == w % 0x1000,
{
    // ? assert(w >> 12 == w / 0x1000);
    proof {
        assert(w >> 12 == w / 0x1000) by (bit_vector);  // ◀ R1
        assert(w & 0xFFF == w % 0x1000) by (bit_vector);  // ◀ R1
    }
    (w >> 12, w & 0xFFF)
}

// R2 · an overflow-safe range test in an `is Pass <==>` result changes the GOAL LIST. Exec
// `s + m <= row0 + width` adds two overflow goals that nothing guarantees. Test s < row0, then
// m > width; after them `s - row0` and `width - m` cannot underflow, and comparing them says
// the same as the sum test over the integers. Each return proves both directions of the <==>.
// Seats [s, s + m) of a party must lie in a row [row0, row0 + width).
enum Answer {
    Pass,
    Fail,
}

fn r2_seats(row0: u64, width: u64, s: u64, m: u64) -> (a: Answer)
    ensures
        a is Pass <==> (row0 <= s && s + m <= row0 + width),
{
    // ? if s < row0 || s + m > row0 + width { return Answer::Fail; }
    if s < row0 || m > width || s - row0 > width - m { return Answer::Fail; }  // ◀ R2
    Answer::Pass
}

// R3 · a narrowing cast `x as u8` changes the CONTEXT only where x is known to fit: then the result
// equals x. The fact can come from anywhere, here a requires saying x is a remainder mod 256.
// Without it the cast's value is unknown (it is not known to be x % 256).
fn r3_narrow(x: u32, Ghost(t): Ghost<nat>) -> (b: u8)
    requires
        x == t % 256,  // ◀ R3
    ensures
        b == x,
{
    // ? assert(x < 256);
    x as u8
}

// R4 · `d.wrapping_add(1)` on a u8 next to a ghost nat changes the CONTEXT: the result is
// (d + 1) % 256, with no overflow goal, and the verifier links it to the ghost count by itself:
// from d == n % 256 it gets (d + 1) % 256 == (n + 1) % 256. The 8-bit digit d of an odometer shows
// the true distance n mod 256; the ghost field n is updated by assigning a new Ghost value.
struct Odo {
    d: u8,
    n: Ghost<nat>,
}

impl Odo {
    spec fn shows(&self) -> bool {
        self.d == self.n@ % 256
    }

    fn r4_bump(&mut self)
        requires
            old(self).shows(),
        ensures
            final(self).shows(),
            final(self).n@ == old(self).n@ + 1,
    {
        // ? self.d = self.d + 1;
        self.d = self.d.wrapping_add(1);  // ◀ R4
        self.n = Ghost(self.n@ + 1);  // ◀ R4
        // ? assert(self.d == (old(self).d + 1) % 256);
    }
}

// R5 · `assert(F) by (bit_vector) requires A;` changes the GOAL LIST: each A is first a goal for the
// ordinary solver, then the bit-vector solver proves F from A ALONE. It sees neither the
// function's requires nor what a `let` variable was bound to, so A must carry both: the bounds
// (a day of 2^20 or more, or a tick of 2^12 or more, would not survive the packing) and the equation for w.
fn r5_pack(day: u32, tick: u32) -> (w: u32)
    requires
        day < 0x10_0000,
        tick < 0x1000,
    ensures
        w >> 12 == day,
        w & 0xFFF == tick,
{
    let w = (day << 12) | tick;
    proof {
        // ? assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector);
        // ? assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector) requires w == (day << 12) | tick;
        assert(w >> 12 == day && w & 0xFFF == tick) by (bit_vector) requires day < 0x10_0000, tick < 0x1000, w == (day << 12) | tick;  // ◀ R5
    }
    w
}

// R6 · `self.v.set(j, S { .. })` and `self.g = Ghost(self.g@.update(j, ..))` change the CONTEXT:
// afterwards entry j of the Vec field and of the ghost Seq field hold the new values and every
// other entry is unchanged. So a well-formedness `forall` over the entries is kept at every i != j
// by itself, and only entry j needs its new values to agree. A row of jars, each with its fill in
// ml, has a ghost record ns of the fills.
struct Jar {
    ml: u64,
    sealed: bool,
}

struct Shelf {
    jars: Vec<Jar>,
    ns: Ghost<Seq<nat>>,
}

impl Shelf {
    spec fn agrees(&self) -> bool {
        &&& self.ns@.len() == self.jars.len()
        &&& forall|i: int| 0 <= i < self.jars.len() ==> (#[trigger] self.jars[i]).ml == self.ns@[i]
    }

    fn r6_refill(&mut self, j: usize, v: u64, sealed: bool)
        requires
            old(self).agrees(),
            j < old(self).jars.len(),
        ensures
            final(self).agrees(),
            final(self).ns@ == old(self).ns@.update(j as int, v as nat),
    {
        self.jars.set(j, Jar { ml: v, sealed });  // ◀ R6
        self.ns = Ghost(self.ns@.update(j as int, v as nat));  // ◀ R6
        // ? assert(self.jars[j as int].ml == v);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R5: advance the tick of a timestamp word, wrapping at 2^12, and keep its day.
//   decode with >> and & and bridge both to / and % (R1, with requires naming the let
//   variables, as R5 does); step the tick in arithmetic; pack again and prove the new word's
//   fields (R5). The second assert's requires say what day is rather than bound it: the
//   bit-vector solver derives day < 2^20 from day == w >> 12 by itself.
fn w1_next_tick(w: u32) -> (w2: u32)
    ensures
        w2 / 0x1000 == w / 0x1000,
        w2 % 0x1000 == (w % 0x1000 + 1) % 0x1000,
{
    let day = w >> 12;
    let t = w & 0xFFF;
    proof {
        assert(day == w / 0x1000 && t == w % 0x1000) by (bit_vector) requires day == w >> 12, t == w & 0xFFF;  // ◀ W1
    }
    let t2 = (t + 1) % 0x1000;
    let w2 = (day << 12) | t2;
    proof {
        assert(w2 / 0x1000 == day && w2 % 0x1000 == t2) by (bit_vector) requires day == w >> 12, t2 < 0x1000, w2 == (day << 12) | t2;  // ◀ W1
    }
    w2
}

// W2 · R4 + R6: a row of 8-bit dials, dial i showing the ghost count ns[i] mod 256; turn dial j
// one step. The dial wraps (R4); the Vec and the ghost Seq change at j only (R6).
struct Dials {
    ds: Vec<u8>,
    ns: Ghost<Seq<nat>>,
}

impl Dials {
    spec fn show(&self) -> bool {
        &&& self.ns@.len() == self.ds.len()
        &&& forall|i: int| 0 <= i < self.ds.len() ==> #[trigger] self.ds[i] == self.ns@[i] % 256
    }

    fn w2_turn(&mut self, j: usize)
        requires
            old(self).show(),
            j < old(self).ds.len(),
        ensures
            final(self).show(),
            final(self).ns@ == old(self).ns@.update(j as int, old(self).ns@[j as int] + 1),
    {
        let d = self.ds[j];
        self.ds.set(j, d.wrapping_add(1));  // ◀ W2
        self.ns = Ghost(self.ns@.update(j as int, self.ns@[j as int] + 1));  // ◀ W2
    }
}

} // verus!
