/* Guide for H076 (Verify libgcc's __mulsi3 on the ISA model).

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
  - From a terminal: `tools/check-file verus/hard/11_hardware_arithmetic_and_isa_models/H076_mulsi3_on_the_isa/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H076` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lift run by a script of
commands, 8-bit words; no instructions, no registers, no multiplier).
Assumed: Verus basics (proof fn, requires/ensures, structs and enums, match, Seq, spec fn,
decreases), E111 (`assert(..) by (bit_vector) requires ..;`), M132's R1, R4 and R5 (induction by
a recursive proof fn; `by (nonlinear_arith) requires ..`; the value of a factor) and M136 (a
run(s, k) model, R1's bridges, R3's product written in the goal's shape). R2 and R6 restate
M136 R1 and M132 R5 on this exercise's shapes.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lift run by a script of commands. at is the index of the next command, floor the floor.
// Up goes up one floor; Back { top, to } jumps to command `to` while floor < top and otherwise
// goes on to the next command; Stop (also past the script's end) leaves the lift as it is.
// moves(p, l, k) is the lift after k commands: the k-th is applied to the lift after k - 1.
pub enum Cmd {
    Up,
    Back { top: int, to: int },
    Stop,
}

pub struct Lift {
    pub floor: int,
    pub at: int,
}

pub open spec fn cmd(p: Seq<Cmd>, at: int) -> Cmd {
    if 0 <= at < p.len() { p[at] } else { Cmd::Stop }
}

pub open spec fn go(p: Seq<Cmd>, l: Lift) -> Lift {
    match cmd(p, l.at) {
        Cmd::Up => Lift { floor: l.floor + 1, at: l.at + 1 },
        Cmd::Back { top, to } => Lift { floor: l.floor, at: if l.floor < top { to } else { l.at + 1 } },
        Cmd::Stop => l,
    }
}

pub open spec fn moves(p: Seq<Cmd>, l: Lift, k: nat) -> Lift
    decreases k,
{
    if k == 0 { l } else { go(p, moves(p, l, (k - 1) as nat)) }
}

// Climb one floor at a time up to floor 10, then stop: two commands per floor.
pub open spec fn climb() -> Seq<Cmd> {
    seq![Cmd::Up, Cmd::Back { top: 10, to: 0 }, Cmd::Stop]
}

// low8(x) is x mod 256 as a u8.
pub open spec fn low8(x: int) -> u8 {
    (x % 256) as u8
}

// pow3(n) is 3^n.
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · tracing a run, one count at a time, changes the CONTEXT. moves(p, l, k) unfolds ONE level
// per mention: to go(p, moves(p, l, k - 1)), and that inner term stays folded until a line
// mentions it. So state the lift after 0 commands, then after 1, after 2, ..., each as an
// explicit struct: every assert unfolds one more level, and the solver computes one command from
// the state the previous assert gave. The command at an index of a seq! literal is known.
proof fn r1_trace(l: Lift)
    requires
        l.at == 0,
        l.floor < 9,
    ensures
        moves(climb(), l, 3) == (Lift { floor: l.floor + 2, at: 1 }),
{
    // ? assert(cmd(climb(), 1) == Cmd::Back { top: 10, to: 0 });
    assert(moves(climb(), l, 0) == l);  // ◀ R1
    assert(moves(climb(), l, 1) == Lift { floor: l.floor + 1, at: 1 });  // ◀ R1
    assert(moves(climb(), l, 2) == Lift { floor: l.floor + 1, at: 0 });  // ◀ R1
}

// R2 · one bit_vector fact with three BRIDGES changes the CONTEXT: x & 1 is x % 2, x >> 1 is
// x / 2, and x << 1 is low8(2 * x), the doubled value mod 256 (the top bit is lost). Outside
// bit_vector the three operators mean nothing (E111). State the shift with low8, not with a cast
// `(2 * x) as u8`: bit_vector proves both, but only the low8 form means "mod 256" outside it.
proof fn r2_bridges(x: u8)
    ensures
        x & 1u8 == x % 2,
        x >> 1u8 == x / 2,
        x << 1u8 == low8(2 * x),
{
    // ? assert(x >> 1u8 == x / 2);
    // ? assert(x << 1u8 == 2 * x) by (bit_vector);
    assert(x & 1u8 == x % 2 && x >> 1u8 == x / 2 && x << 1u8 == low8(2 * x)) by (bit_vector);  // ◀ R2
}

// R3 · induction on the count changes the CONTEXT: here, a run of k + 1 commands is the first
// command, then k more. moves peels off the LAST command, so the lemma for k - 1 (a recursive
// call) gives the inner run, and one unfolding at each end closes the step.
proof fn r3_peel(p: Seq<Cmd>, l: Lift, k: nat)
    ensures
        moves(p, l, k + 1) == moves(p, go(p, l), k),
    decreases k,
{
    if k > 0 {
        // ? assert(moves(p, l, k) == moves(p, go(p, l), (k - 1) as nat));
        r3_peel(p, l, (k - 1) as nat);  // ◀ R3
    } else {
        assert(moves(p, l, 0) == l);  // ◀ R3
    }
}

// R4 · a FIXED POINT absorbs any number of extra commands: a lift on Stop is left as it is, so
// after k more commands it is the same lift. One command is known by itself; any k needs the
// lemma for k - 1.
proof fn r4_parked(p: Seq<Cmd>, l: Lift, k: nat)
    requires
        cmd(p, l.at) == Cmd::Stop,
    ensures
        moves(p, l, k) == l,
    decreases k,
{
    if k > 0 {
        // ? assert(go(p, l) == l);
        r4_parked(p, l, (k - 1) as nat);  // ◀ R4
    }
}

// R5 · a product with a WRAPPED factor changes the GOAL: the solver does not see that
// low8(y) * z and y * z agree mod 256. Write low8(y) as y - 256 * q (q = y / 256, known for a
// literal modulus) and multiply out with nonlinear_arith. The multiple of 256 that is left
// over then vanishes by itself, and so does a wrapped summand.
proof fn r5_wrapped_factor(y: int, z: int)
    ensures
        low8(low8(y) * z) == low8(y * z),
{
    // ? assert(low8(low8(y) + z) == low8(y + z));
    // ? assert((y * z - 256 * (z * y)) % 256 == (y * z) % 256);
    let q = y / 256;
    assert(low8(y) * z == y * z - 256 * (q * z)) by (nonlinear_arith) requires low8(y) == y - 256 * q;  // ◀ R5
}

// R6 · a recursive spec fn at a small argument changes the CONTEXT only one level down:
// pow3(1) unfolds to 3 * pow3(0), and pow3(0) stays folded until a line mentions it. So the
// case j == 1 of a measure `x < pow3(j)` needs the base value stated.
proof fn r6_base(x: nat, j: nat)
    requires
        1 <= j,
        x < pow3(j),
        x >= 3,
    ensures
        2 <= j,
{
    // ? assert(pow3(1) == 3 * pow3(0));
    assert(pow3(0) == 1);  // ◀ R6
}

// R7 · `assert(F) by (compute);` changes the GOAL: Verus evaluates the closed term pow3(21) to a
// number itself, to any depth, instead of unfolding it one level for the solver.
proof fn r7_compute(x: u32)
    ensures
        x < pow3(21),
{
    // ? assert(pow3(21) == 10460353203);
    assert(pow3(21) == 10460353203) by (compute);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: from command 0 below floor 10, EVERY count k >= 2 * (10 - floor) ends
// parked at floor 10, command 2. The exact count does not matter: the spare commands after the
// last round are absorbed by the Stop (R4). Induction on the floors left (decreases), not on k.
//   one round is two commands: peel them off the run (R3, twice; R1 for what they do);
//   then either the lift reached floor 10 (parked: R4) or the lemma for one floor higher.
proof fn w1_climb(l: Lift, k: nat)
    requires
        l.at == 0,
        l.floor < 10,
        k >= 2 * (10 - l.floor),
    ensures
        moves(climb(), l, k) == (Lift { floor: 10, at: 2 }),
    decreases 10 - l.floor,
{
    let p = climb();
    let l1 = Lift { floor: l.floor + 1, at: 1 };
    r3_peel(p, l, (k - 1) as nat);  // ◀ W1
    r3_peel(p, l1, (k - 2) as nat);  // ◀ W1
    if l.floor + 1 < 10 {
        w1_climb(Lift { floor: l.floor + 1, at: 0 }, (k - 2) as nat);  // ◀ W1
    } else {
        r4_parked(p, Lift { floor: 10, at: 2 }, (k - 2) as nat);  // ◀ W1
    }
}

// W2 · R2 + R5: a register doubled by a left shift, times a count, is 2 * y * z mod 256.
//   bridge the shift to low8 (R2), then multiply out the wrapped factor (R5).
proof fn w2_doubled_times(y: u8, z: int)
    ensures
        low8((y << 1u8) * z) == low8(2 * y * z),
{
    let q = (2 * y) / 256;
    assert(y << 1u8 == low8(2 * y)) by (bit_vector);  // ◀ W2
    assert(low8(2 * y) * z == (2 * y) * z - 256 * (q * z)) by (nonlinear_arith) requires low8(2 * y) == 2 * y - 256 * q;  // ◀ W2
}

} // verus!
