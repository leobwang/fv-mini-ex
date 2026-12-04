/* Guide for M254 (preempt_count across nested interrupts).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M254_preempt_count_nesting/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M254` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a garage's gate log and a plain
car counter instead of nested interrupts and preempt_count).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, u64, Vec
and v@, spec fn, proof fn), M037's unfolding of a last-element spec fn on a prefix, and E107 R2's
`assert(F) by (bit_vector) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A garage's status word g: u64 packs three fields. tickets(g) is bits 0-31 (a ticket counter),
// cars(g) is bits 32-34 (how many cars are parked; the garage has 7 spaces), and flags(g) is
// bits 35-63. ONE_CAR = 1 << 32 is one car in the cars field.
pub const ONE_CAR: u64 = 0x1_0000_0000;

pub open spec fn tickets(g: u64) -> u64 {
    g & 0xffff_ffff
}

pub open spec fn cars(g: u64) -> u64 {
    (g >> 32) & 0x7
}

pub open spec fn flags(g: u64) -> u64 {
    g >> 35
}

// The gate log of a day: true = a car drives in, false = a car drives out. net(log) is the
// number of ins minus the number of outs. It peels off the LAST entry.
pub open spec fn net(log: Seq<bool>) -> int
    decreases log.len(),
{
    if log.len() == 0 { 0 } else { net(log.drop_last()) + if log.last() { 1int } else { -1int } }
}

// ==== Part R ==================================================================================

// R1 · a field bound rules out overflow, through a bit-vector assert, and changes the CONTEXT.
// Exec `g + ONE_CAR` adds the goal g + 2^32 < 2^64. cars(g) < 7 implies it (bits 32-34 are not
// all 1, so the add cannot carry out of the word), but the ordinary solver does not know `>>` or
// `&`. A bit_vector assert whose `requires` is the bound proves the needed fact before the add.
fn r1_room(g: u64) -> (h: u64)
    requires
        cars(g) < 7,
    ensures
        h == g + ONE_CAR,
{
    // ? assert(g < 0xffff_ffff_0000_0000);
    // ? assert(g < 0xffff_ffff_0000_0000) by (bit_vector);
    assert(g < 0xffff_ffff_0000_0000) by (bit_vector) requires cars(g) < 7;  // ◀ R1
    g + ONE_CAR
}

// R2 · field facts after an add change the CONTEXT: one bit_vector assert proves "the field is
// one higher and the other fields are unchanged". Its `requires` says what h is and restates the
// field bound. Without the bound the statement is false: at cars(g) == 7 the add carries out of
// the 3-bit field into flags.
proof fn r2_fields(g: u64, h: u64)
    requires
        cars(g) < 7,
        h == g + ONE_CAR,
    ensures
        cars(h) == cars(g) + 1,
        tickets(h) == tickets(g),
        flags(h) == flags(g),
{
    // ? assert(cars(h) == cars(g) + 1);
    // ? assert(flags(h) == flags(g)) by (bit_vector) requires h == g + ONE_CAR;
    assert(cars(h) == cars(g) + 1 && tickets(h) == tickets(g) && flags(h) == flags(g)) by (bit_vector) requires h == g + ONE_CAR, cars(g) < 7;  // ◀ R2
}

// R3 · a mask test `m != 0` with m = g & MASK changes the GOAL LIST of a `<==>` ensures: both
// directions, "m != 0 implies some field is nonzero" and back. MASK is the union of the fields'
// bits (here 0x7_ffff_ffff, bits 0-34). A bit_vector assert with `requires m == g & MASK` proves
// the <==>. Leaving a field out of the claim (or a bit out of MASK) makes it false. The ordinary
// solver treats `>>` and `&` as unknown functions: it relates two bit expressions only when they
// are the same expression (the second probe), never g & MASK to the field terms.
fn r3_in_use(g: u64) -> (b: bool)
    ensures
        b == ((g & 0x7_ffff_ffff) != 0),
        b <==> tickets(g) != 0 || cars(g) != 0,
{
    let m = g & 0x7_ffff_ffff;
    // ? assert(m != 0 <==> tickets(g) != 0 || cars(g) != 0);
    // ? assert(((g & 0xffff_ffff) != 0 || ((g >> 32) & 0x7) != 0) <==> tickets(g) != 0 || cars(g) != 0);
    // ? assert(m != 0 <==> tickets(g) != 0 || cars(g) != 0) by (bit_vector);
    // ? assert(m != 0 <==> tickets(g) != 0) by (bit_vector) requires m == g & 0x7_ffff_ffff;
    assert(m != 0 <==> tickets(g) != 0 || cars(g) != 0) by (bit_vector) requires m == g & 0x7_ffff_ffff;  // ◀ R3
    m != 0
}

// R4 · `assert(log.subrange(0, i + 1).drop_last() =~= log.subrange(0, i));` changes the CONTEXT
// (M037's unfolding step): net peels off the last entry, and after this step the verifier sees
// that the prefix of length i + 1 is the prefix of length i plus log[i].
proof fn r4_unfold(log: Seq<bool>, i: int)
    requires
        0 <= i < log.len(),
    ensures
        net(log.subrange(0, i + 1)) == net(log.subrange(0, i)) + if log[i] { 1int } else { -1int },
{
    assert(log.subrange(0, i + 1).drop_last() =~= log.subrange(0, i));  // ◀ R4
}

// R5 · mentioning a trigger term changes the CONTEXT. A known forall with
// `#[trigger] net(log.subrange(0, j))` is used only at the j for which that term appears. Here
// the goal mentions net(log.subrange(0, i)), so the bound at j = i fires by itself, but the
// one at j = i + 1 is needed. An assert that mentions net(log.subrange(0, i + 1)) fires it.
proof fn r5_fire(log: Seq<bool>, i: int)
    requires
        0 <= i < log.len(),
        log[i],
        forall|j: int| 0 <= j <= log.len() ==> #[trigger] net(log.subrange(0, j)) <= 7,
    ensures
        net(log.subrange(0, i)) < 7,
{
    assert(log.subrange(0, i + 1).drop_last() =~= log.subrange(0, i));
    // ? assert(net(log.subrange(0, i)) < 7);
    assert(net(log.subrange(0, i + 1)) <= 7);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 + a restated forall: replay the gate log on a plain counter c, starting at c0.
//   `requires` bounds the count after every prefix of the log. Loop isolation hides it, so the
//   invariant restates it. In the body: unfold net one entry (R4) and mention the bound at
//   i + 1 (R5); that is what makes `c - 1` safe. After the loop the prefix is the whole log.
fn w1_replay(c0: u64, log: &Vec<bool>) -> (c: u64)
    requires
        forall|j: int| 0 <= j <= log.len() ==> 0 <= c0 + #[trigger] net(log@.subrange(0, j)) <= 7,
    ensures
        c == c0 + net(log@),
{
    let mut c = c0;
    for i in 0..log.len()
        invariant
            forall|j: int| 0 <= j <= log.len() ==> 0 <= c0 + #[trigger] net(log@.subrange(0, j)) <= 7,  // ◀ W1
            c == c0 + net(log@.subrange(0, i as int)),  // ◀ W1
    {
        assert(log@.subrange(0, i + 1).drop_last() =~= log@.subrange(0, i as int));  // ◀ W1
        assert(0 <= c0 + net(log@.subrange(0, i + 1)) <= 7);  // ◀ W1
        if log[i] {
            c = c + 1;
        } else {
            c = c - 1;
        }
    }
    assert(log@.subrange(0, log.len() as int) =~= log@);  // ◀ W1
    c
}

} // verus!
