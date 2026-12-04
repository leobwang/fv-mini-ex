/* Guide for H074 (Multicycle RV32M unit with a start/done handshake).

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
  - From a terminal: `tools/check-file verus/hard/11_hardware_arithmetic_and_isa_models/H074_multicycle_muldiv_unit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H074` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (8- and 16-bit registers, a
unit that counts up by 3 or 5, a unit that only shifts; no multiplier, no divider).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs and enums, Seq, recursive
proof fns with decreases), E111 (`assert(..) by (bit_vector) requires ..;`), M134 Traps (no
struct field inside bit_vector), and M136/M138 (the cycle/run model, register shapes,
nonlinear_arith).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Eng: a unit with a go/ready handshake. When not busy it samples a request Req: go latches the
// mode and a byte n, sets w = n and k = 0, and raises busy. Each busy clock adds 3 (mode Add3)
// or 5 (mode Add5) to w and 1 to k; the clock that brings k to 4 clears busy, raises ready and
// copies w into out. ready and out then hold until the next go.
pub enum Mode {
    Add3,
    Add5,
}

pub struct Req {
    pub go: bool,
    pub mode: Mode,
    pub n: u8,
}

pub struct Eng {
    pub busy: bool,
    pub ready: bool,
    pub mode: Mode,
    pub n: u8,
    pub k: nat,
    pub w: u16,
    pub out: u16,
}

// What a finished request should give.
pub open spec fn want(mode: Mode, n: u8) -> int {
    match mode {
        Mode::Add3 => n + 12,
        Mode::Add5 => n + 20,
    }
}

pub open spec fn work(s: Eng) -> Eng {
    Eng { w: (s.w + if s.mode is Add3 { 3int } else { 5int }) as u16, k: s.k + 1, ..s }
}

pub open spec fn etick(s: Eng, r: Req) -> Eng {
    if s.busy {
        let t = work(s);
        if t.k == 4 { Eng { busy: false, ready: true, out: t.w, ..t } } else { t }
    } else if r.go {
        Eng { busy: true, ready: false, mode: r.mode, n: r.n, k: 0, w: r.n as u16, ..s }
    } else {
        s
    }
}

// Rg: a register y, a factor p and a byte z that empties as k grows (z is x shifted right k).
pub struct Rg {
    pub y: u16,
    pub p: u16,
    pub z: u8,
    pub k: nat,
}

// y plus the part still pending, p * z, is v.
pub open spec fn pend(c: Rg, x: u8, v: int) -> bool {
    &&& c.z == x >> (c.k as u8)
    &&& c.y + c.p * c.z == v
}

// Sh: a shifter with the same handshake. go loads w = n; each busy clock shifts w left one
// place; after 4 clocks out = w. Its invariant sh_inv and one-clock lemmas are given below.
pub struct Cmd {
    pub go: bool,
    pub n: u8,
}

pub struct Sh {
    pub busy: bool,
    pub ready: bool,
    pub n: u8,
    pub k: nat,
    pub w: u16,
    pub out: u16,
}

pub open spec fn stick(s: Sh, c: Cmd) -> Sh {
    if s.busy {
        let t = Sh { w: s.w << 1u16, k: s.k + 1, ..s };
        if t.k == 4 { Sh { busy: false, ready: true, out: t.w, ..t } } else { t }
    } else if c.go {
        Sh { busy: true, ready: false, n: c.n, k: 0, w: c.n as u16, ..s }
    } else {
        s
    }
}

pub open spec fn sh0() -> Sh {
    Sh { busy: false, ready: false, n: 0, k: 0, w: 0, out: 0 }
}

// The state after the commands cs, one per clock, from sh0(): the LAST command is the last clock.
pub open spec fn srun(cs: Seq<Cmd>) -> Sh
    decreases cs.len(),
{
    if cs.len() == 0 { sh0() } else { stick(srun(cs.drop_last()), cs.last()) }
}

pub open spec fn sh_inv(s: Sh) -> bool {
    &&& s.busy ==> !s.ready && s.k < 4
    &&& s.busy ==> s.w == (s.n as u16) << (s.k as u16)
    &&& s.ready ==> s.out == (s.n as u16) << 4u16
}

// A busy clock keeps sh_inv (a register-shape fact, M136 R2).
proof fn sh_busy(s: Sh, c: Cmd)
    requires
        sh_inv(s),
        s.busy,
    ensures
        sh_inv(stick(s, c)),
{
    let (x, w) = (s.n as u16, s.w);
    let k = s.k as u16;
    assert(w << 1u16 == x << ((k + 1) as u16)) by (bit_vector)
        requires w == x << k, k < 4, x < 256;
}

// A go when not busy gives a state satisfying sh_inv (a shift by 0, M136 Traps).
proof fn sh_load(s: Sh, c: Cmd)
    requires
        !s.busy,
        c.go,
    ensures
        sh_inv(stick(s, c)),
{
    let x = c.n as u16;
    assert(x << 0u16 == x) by (bit_vector);
}

// ==== Part R ==================================================================================

// R1 · an INDUCTIVE INVARIANT of a handshake unit has one conjunct per ROLE, and each changes
// the GOAL LIST of some obligation: control (busy excludes ready; the counter stays small),
// one datapath conjunct per mode guarded by `s.busy && s.mode is ..`, and the latched output
// (ready ==> out is the answer). Drop one and the obligation that needed it fails.
pub open spec fn r1_inv(s: Eng) -> bool {
    &&& s.busy ==> !s.ready  // ◀ R1
    &&& s.busy ==> s.k < 4  // ◀ R1
    &&& s.busy && s.mode is Add3 ==> s.w == s.n + 3 * s.k  // ◀ R1
    &&& s.busy && s.mode is Add5 ==> s.w == s.n + 5 * s.k  // ◀ R1
    &&& s.ready ==> s.out == want(s.mode, s.n)  // ◀ R1
}

// The step lemma: every clock keeps r1_inv.
proof fn r1_step(s: Eng, r: Req)
    requires
        r1_inv(s),
    ensures
        r1_inv(etick(s, r)),
{
}

// What a ready unit promises: its output is the answer, and with go low it keeps its state.
proof fn r1_ready(s: Eng, r: Req)
    requires
        r1_inv(s),
        s.ready,
    ensures
        s.out == want(s.mode, s.n),
        !r.go ==> etick(s, r) == s,
{
}

// R2 · a product with a factor KNOWN to be 0 may not be known to be 0. The ordinary solver treats
// p * z as an opaque term: when z == 0 is derived during the proof (here from a shift), it may
// not multiply it out. `assert(p * z == 0) by (nonlinear_arith) requires z == 0;` changes the
// CONTEXT: the product is 0, and the sum it sits in simplifies. It is situational: add the step
// where a postcondition over such a product fails, not at every product with a zero factor.
proof fn r2_zero(c: Rg, x: u8)
    requires
        pend(c, x, 5000),
        c.k == 8,
    ensures
        c.y == 5000,
{
    assert(x >> 8u8 == 0u8) by (bit_vector);
    // ? assert(c.z == 0);
    // ? assert(c.p * c.z == 0);
    assert(c.p * c.z == 0) by (nonlinear_arith) requires c.z == 0;  // ◀ R2
}

// R3 · the HALVES of a word, `w & 0xFFu16` (low byte) and `w >> 8u16` (high byte), mean nothing
// outside bit_vector. Two bridges change the CONTEXT: the mask is `% 256`, the shift is `/ 256`.
// Then the casts `as u8` fit, and the verifier knows their values.
proof fn r3_halves(w: u16)
    ensures
        (w & 0xFFu16) as u8 == w % 256,
        (w >> 8u16) as u8 == w / 256,
{
    assert(w & 0xFFu16 == w % 256) by (bit_vector);  // ◀ R3
    assert(w >> 8u16 == w / 256) by (bit_vector);  // ◀ R3
}

// R4 · a lemma call inside one branch of an `if` changes the CONTEXT of that branch only. A step
// lemma branches the way the tick does and calls, in each branch, the lemma for that case.
proof fn r4_step(s: Sh, c: Cmd)
    requires
        sh_inv(s),
    ensures
        sh_inv(stick(s, c)),
{
    // ? assert(sh_inv(stick(s, c)));
    if s.busy {
        sh_busy(s, c);  // ◀ R4
    } else if c.go {
        sh_load(s, c);  // ◀ R4
    }
}

// R5 · INDUCTION over an input sequence. srun peels the LAST command, so the proof does too:
// the call on cs.drop_last() puts the invariant of the state before the last clock in the
// CONTEXT, and the step lemma moves it across the last clock.
proof fn r5_run(cs: Seq<Cmd>)
    ensures
        sh_inv(srun(cs)),
    decreases cs.len(),
{
    if cs.len() > 0 {
        r5_run(cs.drop_last());  // ◀ R5
        r4_step(srun(cs.drop_last()), cs.last());  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: when the pending part has run out (k == 8), y is v, and its low and high bytes
// are v % 256 and v / 256.
proof fn w1_bytes(c: Rg, x: u8, v: u16)
    requires
        pend(c, x, v as int),
        c.k == 8,
    ensures
        (c.y & 0xFFu16) as u8 == v % 256,
        (c.y >> 8u16) as u8 == v / 256,
{
    let y = c.y;
    assert(x >> 8u8 == 0u8) by (bit_vector);
    assert(c.p * c.z == 0) by (nonlinear_arith) requires c.z == 0;  // ◀ W1
    assert(y & 0xFFu16 == y % 256 && y >> 8u16 == y / 256) by (bit_vector);  // ◀ W1
}

// W2 · R5 + R1: what every reachable Sh state promises. One call puts sh_inv(srun(cs)) in the
// context; the invariant's control and latched-output conjuncts give the rest.
proof fn w2_reachable(cs: Seq<Cmd>, c: Cmd)
    ensures
        srun(cs).ready ==> srun(cs).out == (srun(cs).n as u16) << 4u16,
        srun(cs).ready && !c.go ==> stick(srun(cs), c) == srun(cs),
{
    r5_run(cs);  // ◀ W2
}

} // verus!
