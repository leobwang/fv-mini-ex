# Verus 11 · Hardware arithmetic and ISA models

Catalog section for `verus/medium|hard/11_hardware_arithmetic_and_isa_models/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E110, E111, E112, M132. The learner solved M132 in 1 verifier run with no hints, in about 10 min. It then tested 3 checkpoints on scratch copies, R1 off, R3 off and R4 off, and all 3 matched.)

- **Model shape:** so far there is no state machine and no channel, crash or leakage model. Every problem is a bare spec fn or proof fn, or an exec fn with no state. Later datapath units follow the Modeling rules: a frozen `cycle(s) -> s` with `run(s, k: nat)` and `init(..)`, and exec code is specified as `== run(init(..), N).field`. Do not use `state_machine!`.
- **Frozen names. Copy them verbatim inside BEGIN SPEC:**
  - `spec fn b2n(x: bool) -> nat { if x { 1 } else { 0 } }`.
  - `val(s: Seq<bool>) -> nat`, LSB first, with `decreases s.len()`: `if s.len() == 0 { 0 } else { b2n(s[0]) + 2 * val(s.drop_first()) }`.
  - `pow2(n: nat) -> nat` is local and recursive (`decreases n`, `2 * pow2((n - 1) as nat)`). The pilot chose it over vstd's pow2. Word-level problems that need the vstd `lemma_u32_shl_is_mul` family should use vstd's `pow2` instead. Never define both in one file.
  - `full_add(a, b, c) -> (bool, bool)` is `(a ^ b ^ c, (a && b) || (c && (a ^ b)))`, in (sum, carry) order. E110's exec fn is named `full_adder`; spec code uses `full_add`.
  - `ripple(a, b, cin) -> (Seq<bool>, bool)`: base `(Seq::empty(), cin)`, step `(seq![s] + rest, cout)`, built from the tuple lets `let (s, c)` and `let (rest, cout)`.
  - `wrap(x: int) -> u32 { (x % 0x1_0000_0000) as u32 }`.
  - `signed(x: u32) -> int { if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 } }`.
  - Problem spec fns are plain `spec fn`, not `pub`. Shift amounts carry their type (`<< 1u32`). Literals inside an `if` in an ensures need a suffix: `4096int`, `0int`.
- **Layout:**
  - Header: `// ID | Title | time | constructs`, plus ` [Rnn]` for shared rows (M132 is `[R33]`). All four times match the catalog.
  - The GOAL names the ISA subset (`RV32I ... RISC-V Unprivileged ISA 20191213; I-type format only`).
  - The only import is `use vstd::prelude::*;`.
  - `/* SKELETON · <fn>` goes directly above `// BEGIN SPEC`. HINTS H1-H3 go after `} // verus!`, and H3 is a near-solution.
  - Stubs: `(false, false) // TODO` for exec fns, an empty `{}` for proof fns. Solutions carry `// WHY:` comments.
  - The ANNOTATION_EFFECTS link is `../../` from easy folders and `../../../` from medium/hard folders.
  - M132's GUIDE line reads "Entries R1–R5: one per construct" and leaves out W1–W2. Later files should list the W entries, as the easies do.
- **SKELETON phrasing:**
  - Numbered steps with right-aligned entry tags (the easies do this; M132 has the tags inline).
  - Then `Checkpoints.` written as `Without step k: "<msg>" on <clause>` and `With <wrong form>: ...`. Say how many clauses fail ("on both clauses").
  - Strings used so far: "postcondition not satisfied", "bitvector assertion not satisfied", "requires not satisfied", "assertion failed".
  - Scratch checkpoints may cite `tools/check-file <copy>`, which runs with `-v` since d70f225.
  - The learner found M132 to be "mostly transcription": the SKELETON spells out the exact lets, and the cheatsheet's last table quotes exercise code (`ripple(a.drop_first(), ...)`, `pow2(a.len() as nat) == 1`). Later SKELETONs should keep to strategy, and cheatsheet table rows should use guide placeholders only.
  - Learner gap: M132 writes `m = a.len() - 1` in prose. Write Verus syntax, `(a.len() - 1) as nat`, wherever the SKELETON names a term.
- **Guide placeholders:** never the exercise's nouns.
  - E110: `bit(x) -> int` and a half subtractor.
  - E111: u16 words, `wrap16`, two carry-save rounds.
  - E112: u16 halfwords with `s16`, `asr4`, and `sext12`, a low-12-bit sign extension.
  - M132: `ones`, `pow3` and `flip(s) -> (Seq<bool>, nat)`.
  - E111's carry-save and E112's `sext12` overlap M135 and M141, so those two must not reuse them as guide objects. Pick non-arithmetic objects or other widths, such as u8 or u16 for u32.
  - Guide spec fns are mixed: `spec fn` in E110/E111, `pub open spec fn` in E112/M132. Use `pub open spec fn` from now on.
  - Cross-references: E111 cites E029 for plain bit_vector, and E112 cites E107 for bit_vector with `requires`. Within this topic, cite E111.
- **Measured facts. Cite these, don't re-probe:**
  - An equation over `b2n` of bools needs no proof: the SMT solver splits all 8 full-adder cases by itself.
  - A fn's `requires` and `let` names never reach `by (bit_vector)`. Restate every wire back to the inputs.
  - A 32-bit Kogge-Stone network with 11 wires in one bv assert verifies in under 1 s.
  - A typo in a restated wire gives "requires not satisfied" on that wire, plus "bitvector assertion not satisfied".
  - bv proves a fact with `(e) as u32` and with `wrap(e)` alike, but outside bv the two are not equal. State facts with `wrap`.
  - A cast that does not fit (`w as i32` with w >= 2^31) is unknown outside bv. The fitting case needs nothing.
  - Guard one-case facts as `A ==> F`. Write sign-fill bits with `+`, not `|`. Spec `+` is int even inside bv.
  - A cast `as u32` in a bridge fact needs a range fact `(w >> 20u32) < 0x1000u32`, proved by bv.
  - Seq induction: `(seq![x] + s).drop_first() =~= s` is needed before `val` unfolds on the result.
  - nonlinear_arith sees only its own `requires`. The carry-out product is regrouped as `b2n(cout) * pow2(n) == 2 * (b2n(cout) * pow2(m))` with `requires pow2(n) == 2 * pow2(m)`.
  - Shape matters: with the base case first, the base needs nothing. With the step first, the base needs `assert(pow2(n) == 1)`, written exactly as the factor appears in the product. The learner did not test this.
  - Recursive spec fns unfold one level automatically (`pow3(n)` for n > 0).
  - How the ✔/✘ tree prints things: `clip(nat, x)`, `old(x)`, `A || B` as `!(A) ==> B`, and `x << 1u32` as `x << 1`.


**Scope:** Hardware arithmetic units and instruction-set semantics, modelled at the spec level. Adders: ripple, carry-lookahead algebra, parallel prefix, carry-save, bit-serial. Multipliers: shift-and-add, Booth. Dividers: restoring, non-restoring. Also a square-root unit, NZCV flags and condition codes, and the semantics of RV32I/RV32M, built up to an interpreter, a machine-code program proof and a forwarding pipeline. Boundaries with neighbouring topics: library overflow/wrapping arithmetic and Montgomery/Barrett belong to 02; popcount, CRC and plain byte marshalling belong to 10; caches, DRAM timing and ECC belong to 17.

**Libraries and features:** vstd::prelude; vstd::arithmetic::power2 (pow2, lemma_pow2_unfold, lemma2_to64, lemma_pow2_pos, lemma_pow2_adds); vstd::arithmetic::div_mod (lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_add_mod_noop); vstd::arithmetic::mul (lemma_mul_is_distributive_add, lemma_mul_inequality); vstd::bits (lemma_u32_shl_is_mul, lemma_u32_shr_is_div, lemma_u64_shl_is_mul, lemma_u64_shr_is_div, lemma_u32_pow2_no_overflow). Language features: by (bit_vector) with requires, by (nonlinear_arith), reveal_with_fuel, #[verifier::type_invariant] + use_type_invariant, #[verifier::truncate] casts, Ghost parameters, exec i32 / and % (truncating). This topic does not need state-machine macros, atomics, PPtr or cells, so they were not probed.

**Modeling rules** (every problem in this topic states these):

- Widths are fixed in the spec. Words are u32 (registers, instruction words, operands) and products are u64. General-width results use Seq<bool>, least significant bit first, with the frozen value function val(s) = b2n(s[0]) + 2*val(s.drop_first()), val(empty) = 0, and b2n(true) = 1.
- Signed meaning comes only from the frozen spec fn signed(x: u32) -> int (x if x < 2^31, else x - 2^32). Modular results use the frozen wrap(x: int) -> u32 = (x % 0x1_0000_0000) as u32. Exec code may cast u32 <-> i32 (marked #[verifier::truncate]), but outside bit_vector the arithmetic value of an out-of-range cast is unknown. Proofs therefore bridge with conditional bit_vector facts stated in u32 that carry the range bounds the linear side needs.
- Bit-level facts use by (bit_vector). Wires and intermediate values go in as `requires` of the bv assert, because let-bound names are opaque inside it. Sums are widened to u64 so nothing wraps inside a bv fact except an explicit mask. Bridge to arithmetic with x & 0xFFFF_FFFF == x % 0x1_0000_0000.
- A datapath unit (serial adder, multiplier, divider, sqrt, the multicycle M unit) is a frozen spec-level cycle function cycle(s) -> s with run(s, k: nat) for k cycles. Time is the integer cycle count. Theorems are about run(init(..), N) for a fixed N. An exec implementation is specified as `result == run(init(..), N).field`, never as the arithmetic answer, so `a * b` or `a / b` cannot short-circuit the proof.
- The ISA is a named subset of RV32I/RV32M from the RISC-V Unprivileged ISA 20191213, frozen per problem. There are 32 registers: x0 reads 0 and writes to it are dropped. pc is a u32 byte address with 4-byte instruction alignment. Illegal instructions and misaligned targets or accesses give an explicit Trap with the state unchanged (precise traps). There are no CSRs, interrupts, privilege modes, FENCE or ECALL; termination is a frozen HALT instruction that steps to itself.
- Memory is byte-addressed little-endian: a Seq<u8> (exec Vec<u8>) of fixed size MEM = 4096. A word access traps iff it is misaligned or out of range. Address checks are written to avoid u32 overflow (a <= MEM - 4).
- Flags follow AArch32 NZCV semantics after ADDS/SUBS/CMP, and condition codes are EQ..LE without AL. Real specs are reduced to the named subset that the GOAL states.
- Safety only: correctness at a fixed cycle or step count, inductive invariants, and refinement with stutter. There is no liveness. 'Halts' is stated as 'at HALT after the fixed BOUND steps', with HALT a fixed point. Values are integers, never floats.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E110 | Full adder from gates | easy | 1-2 min |  |
| E111 | 32-bit Kogge-Stone in one bit_vector call | easy | 2-3 min |  |
| E112 | Sign-extend the I-type immediate | easy | 2-3 min |  |
| M132 | Ripple-carry adder at any width | medium | 10-15 min |  |
| M133 | Group generate and propagate | medium | 15-20 min |  |
| M134 | Bit-serial adder as a clocked circuit | medium | 15-20 min |  |
| M135 | Carry-save accumulation | medium | 15-20 min |  |
| M136 | Shift-and-add multiplier | medium | 15-20 min |  |
| M137 | Booth radix-2 signed multiplier | medium | 15-20 min |  |
| M138 | Restoring divider | medium | 15-20 min |  |
| M139 | Arithmetic shift right is floor division | medium | 10-15 min |  |
| M140 | NZCV flags and condition codes | medium | 10-15 min |  |
| M141 | RISC-V B- and J-type immediates | medium | 15-20 min |  |
| M142 | RV32M DIV and REM corner cases | medium | 15-20 min |  |
| M143 | RV32I ALU step with x0 hardwired | medium | 15-20 min |  |
| M144 | Little-endian loads and stores with traps | medium | 15-20 min |  |
| H071 | Kogge-Stone adder at any width | hard | 1-2 h |  |
| H072 | Non-restoring divider | hard | 40-75 min |  |
| H073 | Digit-by-digit square-root unit | hard | 40-75 min |  |
| H074 | Multicycle RV32M unit with a start/done handshake | hard | 1-2 h |  |
| H075 | RV32I interpreter refines the ISA spec | hard | 1-2 h |  |
| H076 | Verify libgcc's __mulsi3 on the ISA model | hard | 1-2 h |  |
| H077 | Pipelined datapath with forwarding refines the ISA | hard | 1.5-2 h |  |

#### E110 · Full adder from gates

`full_adder_gates` · easy · 1-2 min

- **Spec:** Frozen spec fn b2n(b: bool) -> nat (1 for true, 0 for false). Implement fn full_adder(a: bool, b: bool, cin: bool) -> (r: (bool, bool)) with ensures b2n(a) + b2n(b) + b2n(cin) == b2n(r.0) + 2 * b2n(r.1), where r.0 is the sum bit and r.1 the carry out. The ensures fixes (sum, carry) uniquely, so any body that passes is a full adder.
- **Constructs:** exec bool gates ^, &&, ||; the b2n bit-to-number convention; tuple return
- **Notes:** Probed: the gate body verifies with no proof and the (false, false) stub fails. SMT does the case split itself, so this is a warm-up only. It fixes the b2n and sum/carry convention that the Seq<bool> adder problems reuse.

#### E111 · 32-bit Kogge-Stone in one bit_vector call

`kogge_stone_word` · easy · 2-3 min

- **Spec:** Frozen proof fn ks32(a, b, g0, p0, g1, p1, g2, p2, g3, p3, g4, p4, g5: u32). Its requires are the wire equations of a 32-bit Kogge-Stone prefix network: g0 == a & b, p0 == a ^ b, and for k = 0..4, g(k+1) == gk | (pk & (gk << 2^k)) and p(k+1) == pk & (pk << 2^k). Its ensures is (a ^ b) ^ (g5 << 1u32) == (a + b) as u32. The learner closes it with one assert(..) by (bit_vector) requires ..; that restates the wires.
- **Constructs:** assert(..) by (bit_vector) requires ..; wires passed as hypotheses; let-bound names are opaque inside bit_vector
- **Notes:** Re-probed by the reviewer: the empty body fails, and one bv assert that restates the wires as requires verifies in under 1 s. A bv assert over let-bound names fails ('bitvector assertion not satisfied'), and so does one containing let blocks; that trap is the lesson. The width is fixed at 32 because bit_vector proves this word-level network instantly; the general-width network is the hard parallel_prefix_adder. Distinct from E29 (bit_vector on a single identity): the lesson here is passing intermediate wires as requires.

#### E112 · Sign-extend the I-type immediate

`i_immediate_sign_extension` · easy · 2-3 min

- **Spec:** Frozen spec fn signed(x: u32) -> int, the two's-complement value (x if x < 2^31, else x - 2^32), and frozen spec fn i_imm_hw(w: u32) -> u32 { (((w as i32) >> 20u32) as u32) }, the decoder's arithmetic-shift trick for RV32I I-type imm[11:0] = inst[31:20]. Prove proof fn i_imm_meaning(w: u32) ensures signed(i_imm_hw(w)) == (w >> 20u32) as int - (if w >= 0x8000_0000 { 4096 } else { 0 }).
- **Constructs:** the topic's signed(x: u32) -> int convention; u32/i32 casts are known only inside bit_vector; conditional bv facts that carry range bounds
- **Notes:** Probed: the empty body fails. Two bv asserts verify it: (w < 2^31 ==> r == w >> 20 && r < 2048) and (w >= 2^31 ==> r == ((w >> 20) + 0xFFFF_F000) as u32 && 2048 <= w >> 20 < 4096). Trap: without the range conjuncts the linear side cannot evaluate the `as u32` cast. Outside bit_vector, (a as i32) as int for a >= 2^31 is unknown even with #[verifier::truncate] (probed). Differs from E44 (narrowing casts that fit): here the cast deliberately does not fit.

#### M132 · Ripple-carry adder at any width

`ripple_carry_any_width` · medium · 10-15 min

- **Spec:** Bits are Seq<bool>, least significant bit first, with frozen val(s) -> nat (val(empty) = 0, val(s) = b2n(s[0]) + 2*val(s.drop_first())). Frozen spec fn ripple(a: Seq<bool>, b: Seq<bool>, cin: bool) -> (Seq<bool>, bool) returns (empty, cin) on empty input and otherwise puts the full-adder sum of a[0], b[0], cin in front of the result of rippling the tails with that full adder's carry. Prove proof fn ripple_correct(a, b, cin) requires a.len() == b.len() ensures ripple(a,b,cin).0.len() == a.len() and val(ripple(a,b,cin).0) + b2n(ripple(a,b,cin).1) * pow2(a.len() as nat) == val(a) + val(b) + b2n(cin).
- **Constructs:** induction over Seq<bool> via drop_first; pow2 unfolding; spec tuples; drop_first of a pushed-front result (=~=)
- **Notes:** val and ripple both recurse on drop_first, so the induction follows the definition. The carry-out term rules out 'sum mod 2^n only' answers. Not a duplicate of M43 (MSB-first bits to number by a loop): this is an inductive circuit-correctness proof. The topic pilot decides between vstd power2::pow2 with lemma_pow2_unfold (probed fine) and a local pow2, as existing problems use.

#### M133 · Group generate and propagate

`group_generate_propagate` · medium · 15-20 min

- **Spec:** Frozen struct GP { g: bool, p: bool } and comb(hi, lo) = GP { g: hi.g || (hi.p && lo.g), p: hi.p && lo.p }. Frozen group(a, b: Seq<bool>) -> GP, LSB first: empty gives GP { g: false, p: true }, otherwise comb(group(a.drop_first(), b.drop_first()), GP { g: a[0] && b[0], p: a[0] ^ b[0] }). Frozen ripple_cout(a, b, cin) is ripple(a, b, cin).1 from the ripple adder (restated). Prove (1) for a.len() == b.len(), ripple_cout(a, b, cin) == (group(a,b).g || (group(a,b).p && cin)), and (2) group(a1 + a2, b1 + b2) == comb(group(a2, b2), group(a1, b1)) when a1.len() == b1.len() and a2.len() == b2.len().
- **Constructs:** induction on Seq with concatenation; (a1 + a2).drop_first() =~= a1.drop_first() + a2; carry-lookahead algebra (block carry-out = G | P*cin, block merge)
- **Notes:** This is the real carry-lookahead content behind every lookahead and prefix adder. comb associativity is proved automatically (probed), so it is not a hole; lemma (2) needs it in the inductive step. Trap: lemma (2) needs the drop_first-of-concatenation extensional equality when a1 is nonempty.

#### M134 · Bit-serial adder as a clocked circuit

`bit_serial_adder` · medium · 15-20 min

- **Spec:** Frozen hardware model: struct SerAdd { a: u32, b: u32, s: u32, c: u32, i: u32 }, holding the operands, the sum register, a carry flip-flop c in {0, 1} and a cycle counter i. Frozen spec fn cycle(st) -> SerAdd runs one full adder on bit i of a and b with carry c, ORs the sum bit into s at position i, stores the carry and increments i. Also frozen: run(st, k: nat) for k cycles and init(a, b) with s = c = i = 0. Prove proof fn serial_add_correct(a: u32, b: u32) ensures run(init(a,b), 32).s == wrap(a + b) and run(init(a,b), 32).c == (if a + b >= 0x1_0000_0000 { 1 } else { 0 }).
- **Constructs:** the cycle-function model run(s, k) and its unfolding lemma run(s, k+1) == cycle(run(s, k)); induction over cycles; a bit_vector step lemma with a variable shift, widened to u64; the mask/mod bridge
- **Notes:** First problem with the topic's run(s, k) pattern (put it before the multiplier). The invariant after k cycles is s == (lo_k(a) + lo_k(b)) & mask_k and c == (lo_k(a) + lo_k(b)) >> k, where lo_k(x) = x & ((1 << k) - 1) in u64. Probed: this step lemma verifies in bit_vector. At k = 32 bridge with x & 0xFFFF_FFFF == x % 2^32 (probed). Differs from ripple_carry_any_width: fixed-width word state and a time-indexed invariant instead of structural induction.

#### M135 · Carry-save accumulation

`carry_save_accumulator` · medium · 15-20 min

- **Spec:** Frozen spec fn csa(x, y, z: u32) -> (u32, u32) = (x ^ y ^ z, ((x & y) | (x & z) | (y & z)) << 1), a 3:2 compressor whose shifted carry is truncated to 32 bits. Frozen spec fn csa_fold(v: Seq<u32>) -> (u32, u32): (0, 0) for empty v, otherwise csa(s, c, v.last()) where (s, c) = csa_fold(v.drop_last()). Frozen recursive sum(v) -> int. Prove proof fn csa_fold_correct(v) ensures wrap(csa_fold(v).0 + csa_fold(v).1) == wrap(sum(v)). Implement fn accumulate(v: &Vec<u32>) -> (r: (u32, u32)) ensures r == csa_fold(v@), with a loop.
- **Constructs:** 3:2 compressor identity by bit_vector (widened to u64); modular sum invariant with vstd lemma_add_mod_noop; exec loop refining a spec fold (invariant (s, c) == csa_fold(v@.subrange(0, i)))
- **Notes:** Wallace/Dadda multipliers and MAC units keep partial sums in this redundant form. Core bv fact, re-probed by the reviewer (u64, x, y, z < 2^32): (x^y^z) + (maj << 1) == x + y + z; reducing mod 2^32 then drops the truncated carry bit. The exec ensures is csa_fold, not the sum, so an exec that returns (sum, 0) does not pass.

#### M136 · Shift-and-add multiplier

`shift_add_multiplier` · medium · 15-20 min

- **Spec:** Frozen datapath: state { acc: u64, mcand: u64, mplier: u32, i: u32 }. cycle: if mplier & 1 == 1 { acc = (acc + mcand) as u64 }; mcand = mcand << 1; mplier = mplier >> 1; i += 1. Also frozen: run and init(a, b) with acc = 0, mcand = a, mplier = b, i = 0. (1) Prove proof fn mul_correct(a: u32, b: u32) ensures run(init(a,b), 32).acc as int == a as int * b as int. (2) Implement exec fn multiply(a: u32, b: u32) -> (p: u64) ensures p == run(init(a,b), 32).acc, a loop that runs the datapath 32 times.
- **Constructs:** nonlinear invariant acc + mcand * mplier == a * b (by (nonlinear_arith)); bit_vector bridges x & 1 == x % 2, x >> 1 == x / 2, x << 1 == 2x; exec loop invariant st == run(init, i); u64 overflow bounds
- **Notes:** Ensures (2) names run, not a*b, so `a as u64 * b as u64` cannot pass. The invariant needs mcand == a * 2^i and acc <= a * (b % 2^i) so the frozen `as u64` casts are exact. Probed: an exec u32 x u32 product in u64 already needs a nonlinear bound. If the pilot measures over 20 min, drop part (2) (the exec refinement pattern is also taught by carry_save_accumulator) and log it.

#### M137 · Booth radix-2 signed multiplier

`booth_radix2_multiplier` · medium · 15-20 min

- **Spec:** Frozen Booth datapath over two's-complement u32 operands x, y: state { acc: int, i: nat, prev: bool }. Step i reads y_i = bit i of y (((y >> i) & 1) == 1), adds (b2n(prev) - b2n(y_i)) * signed(x) * pow2(i) to acc, then sets prev = y_i and increments i. Also frozen: run and init(x, y) with acc = 0, i = 0, prev = false. Prove proof fn booth_correct(x: u32, y: u32) ensures run(init(x, y), 32).acc == signed(x) * signed(y).
- **Constructs:** Booth recoding (digits -1, 0, +1) as a telescoping sum; invariant acc == signed(x) * (lo_i(y) - b2n(prev) * 2^i) with lo_i(y) = y % pow2(i); signed(y) == lo_32(y) - y_31 * 2^32; pow2 lemmas; nonlinear_arith
- **Notes:** Reviewer checked the invariant: sum_{j<i} (y_{j-1} - y_j) 2^j = lo_i(y) - y_{i-1} 2^i, and at i = 32 that is signed(y). Key lemma: lo_{i+1}(y) == lo_i(y) + y_i * 2^i. Bridge (y >> i) & 1 to (y / pow2(i)) % 2 with vstd lemma_u32_shr_is_div. acc is an int so the problem is about recoding, not datapath overflow (that belongs to topic 02).

#### M138 · Restoring divider

`restoring_divider` · medium · 15-20 min

- **Spec:** Frozen 32-cycle restoring divider: state { r: u64, q: u32, i: nat }, where i counts bits consumed, most significant first. cycle: r = 2r + bit(n, 31 - i); if r >= d { r = r - d; q = 2q + 1 } else { q = 2q }; i += 1. Prove proof fn divu_correct(n: u32, d: u32) ensures: (d != 0 ==> run(init(n,d), 32).q == n / d && run(init(n,d), 32).r == (n % d) as u64), and (d == 0 ==> run(init(n,d), 32).q == 0xFFFF_FFFF && run(init(n,d), 32).r == n as u64).
- **Constructs:** invariant q*d + r == n >> (32 - i) with r < d (and the separate d == 0 shape); bit_vector fact n >> (k-1) == 2*(n >> k) + ((n >> (k-1)) & 1) (probed); vstd lemma_fundamental_div_mod_converse; bound q < 2^i
- **Notes:** The d == 0 clause rules out proving only the useful case. It is exactly the RV32M DIVU/REMU divide-by-zero result, which this hardware produces naturally (r >= 0 always, so every quotient bit is 1 and r accumulates n). Trap: without q < 2^i in the invariant, 2q + 1 might wrap. Shift amounts are taken in u64 so n >> 32 at i = 0 is legal. Not a duplicate of E11 (remainder by repeated subtraction): this is the bit-serial long-division recurrence.

#### M139 · Arithmetic shift right is floor division

`arithmetic_shift_floors` · medium · 10-15 min

- **Spec:** Frozen signed(x: u32) -> int and spec fn sra(x: u32, k: u32) -> u32 { (((x as i32) >> k) as u32) }, which is RV32I SRA/SRAI with shamt k < 32. Prove proof fn sra_floor(x: u32, k: u32) requires k < 32 ensures signed(sra(x, k)) == signed(x) / (pow2(k as nat) as int), using Verus spec `/` on int, which floors.
- **Constructs:** case split on the sign bit; bit_vector facts x < 2^31 ==> sra == x >> k and x >= 2^31 ==> sra == !((!x) >> k) (both probed); !x == 2^32 - 1 - x; lemma_u32_shr_is_div; floor of a negative quotient via lemma_fundamental_div_mod_converse
- **Notes:** Reviewer re-probed: the empty body fails. Negative case: signed(x) = -(1 + y) with y = !x, and floor(-(1+y)/2^k) = -1 - floor(y/2^k); the learner proves this small division fact with the div_mod converse. This is a shifter's meaning, which E37/E44 (cast and division basics) do not cover. Weakest medium if one must go.

#### M140 · NZCV flags and condition codes

`nzcv_flags_and_conditions` · medium · 10-15 min

- **Spec:** Named subset: AArch32 ADDS and SUBS/CMP flags, and the condition field EQ, NE, CS/HS, CC/LO, MI, PL, VS, VC, HI, LS, GE, LT, GT, LE (AL excluded). Frozen arithmetic specs adds_flags(a, b) and subs_flags(a, b) -> Flags { n, z, c, v } over r = wrap(a + b) resp. wrap(a - b): N = signed(r) < 0, Z = r == 0, C is the unsigned carry out (for SUBS, NOT borrow, i.e. a >= b), and V says signed(a) +/- signed(b) is outside [-2^31, 2^31). Implement exec fn adds(a, b) -> (f: Flags) ensures f == adds_flags(a, b) and fn subs likewise, with frozen hardware formulas in the body: v = ((a ^ r) & (b ^ r)) >> 31 == 1 for ADDS, v = ((a ^ b) & (a ^ r)) >> 31 == 1 for SUBS, c = r < a for ADDS. Implement fn cond_passed(c: &Cond, f: &Flags, Ghost(a): Ghost<u32>, Ghost(b): Ghost<u32>) -> (r: bool) requires *f == subs_flags(a, b) ensures r == holds(*c, a, b), where holds states EQ..LE as comparisons of a and b (unsigned for HS/LO/HI/LS, signed() for GE/LT/GT/LE) and the body may read only f.
- **Constructs:** signed() bridging by case split on sign bits; bit_vector facts for the V formula; enum match over condition codes; Ghost parameters
- **Notes:** Reviewer re-ran p9b.rs: with flags given by the arithmetic spec, cond_passed verifies from the ARM table alone (GE = N == V, HI = C && !Z, ...), so that part is cheap domain content; the exec adds/subs with the hardware V formula fail without proof and verify with three bv bridging asserts, so the proof work is there. Reshaped from a separate proof fn to exec adds/subs whose bodies carry the frozen formulas (probed shape). MI/PL are signed(wrap(a - b)) < 0 / >= 0 and VS/VC are the overflow predicate. Freeze the bodies' hardware formulas by putting adds/subs's flag expressions in a spec region and only proofs outside, or state the formulas as frozen spec fns v_add_hw/v_sub_hw and require the exec body to return them.

#### M141 · RISC-V B- and J-type immediates

`rv32_b_j_immediates` · medium · 15-20 min

- **Spec:** Branch and jump immediates of RV32I (Unprivileged ISA 20191213). Frozen bit(w, i) = ((w >> i) & 1) as int, field(w, lo, len) = ((w >> lo) & (2^len - 1)) as int, and the int-valued immediates b_imm(w) = -4096*bit(w,31) + 2048*bit(w,7) + 32*field(w,25,6) + 2*field(w,8,4) and j_imm(w) = -2^20*bit(w,31) + 2^12*field(w,12,8) + 2^11*bit(w,20) + 2*field(w,21,10). Implement fn decode_b(w: u32) -> (imm: u32) ensures signed(imm) == b_imm(w), and fn encode_b(imm: u32) -> (w: u32) requires -4096 <= signed(imm) < 4096, imm % 2 == 0, ensures b_imm(w) == signed(imm) && w & 0x01FF_F07F == 0 (opcode, funct3, rs1 and rs2 fields zero). The same pair for J-type: encode_j requires -2^20 <= signed(imm) < 2^20 and imm even, ensures j_imm(w) == signed(imm) && w & 0x0000_0FFF == 0 (opcode and rd zero).
- **Constructs:** multi-field bit_vector facts with requires (the B-type scramble round trip is probed); bridging bit fields to int weights; signed()
- **Notes:** The scrambled layouts imm[12|10:5|4:1|11] (inst[31|30:25|11:8|7]) and imm[20|10:1|11|19:12] (inst[31|30:21|20|19:12]) are the real content; plain field extraction would be easy. Reviewer checked the weights and both zero masks against the manual's figures and froze them (the draft left the masks to the builder). The zero-mask clause stops encode from smuggling data into other fields. Literal int weights avoid pow2.

#### M142 · RV32M DIV and REM corner cases

`rv32m_signed_div_rem` · medium · 15-20 min

- **Spec:** Frozen RV32M semantics for DIV and REM on u32 registers, with sa = signed(a) and sb = signed(b): if b == 0, DIV = 0xFFFF_FFFF and REM = a; if a == 0x8000_0000 && b == 0xFFFF_FFFF, DIV = a and REM = 0; otherwise DIV = wrap(tdiv(sa, sb)) and REM = wrap(sa - sb * tdiv(sa, sb)). The frozen tdiv(x, y) = sgn * (|x| / |y|) with sgn = 1 if x and y have the same sign (x >= 0 == y > 0) and -1 otherwise, using int `/` on the non-negative magnitudes. Implement fn div(a: u32, b: u32) -> (r: u32) and fn rem(a: u32, b: u32) -> (r: u32) matching it.
- **Constructs:** sign/magnitude reduction to u32 / and % (or exec i32 / with the overflow case excluded); truncation vs floor; signed() and wrap() bridging through negation by wrapping_sub; case analysis over the ISA's corner-case table
- **Notes:** Reviewer probed: exec i32 `/` truncates and verifies with requires b != 0 && !(a == MIN && b == -1); per-sign-case truncation facts verify, but the four-case formula in one ensures does not, so the learner must split cases; the u32 magnitude 0.wrapping_sub(x) matches |signed(x)| automatically. This teaches the ISA's division table; restoring_divider covers the algorithm; E37 covers only exec-vs-spec division. Traps: |INT_MIN| = 2^31 does not fit i32, and Rust's i32 `/` has an INT_MIN / -1 overflow precondition. The spec pins every case, so no trivial implementation passes.

#### M143 · RV32I ALU step with x0 hardwired

`rv32i_alu_step_x0` · medium · 15-20 min

- **Spec:** Frozen enum AluOp { ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND } and spec fn alu(op, a: u32, b: u32) -> u32 as in the RV32I manual: shift amount b & 31, SLT via signed(a) < signed(b), SLTU via a < b, ADD/SUB via wrap, SRA via the cast expression. Frozen enum Instr { R { op, rd, rs1, rs2 }, I { op, rd, rs1, imm: u32 } (imm already sign-extended; SUB not allowed in I), Lui { rd, imm20 } } with frozen wf(i) (register indices < 32, imm20 < 2^20, no I-form SUB), and spec fn isa_step(regs: Seq<u32>, i: Instr) -> Seq<u32>, which reads x0 as 0 and drops writes to x0. struct Cpu { regs: [u32; 32] } has #[verifier::type_invariant] regs[0] == 0 and a closed view. Implement fn exec(&mut self, i: &Instr) requires wf(*i) ensures final(self)@ == isa_step(old(self)@, *i).
- **Constructs:** #[verifier::type_invariant] + use_type_invariant on a fixed-array register file; SLT by casts or sign-flip bridged with bit_vector; shift-amount masking (b & 31 < 32 needs a bv fact); match over an instruction enum
- **Notes:** Probed: [u32; 32] with type_invariant works when the method calls use_type_invariant(&*self), copies the array, writes a[i] = v and rebuilds the struct. Reviewer re-confirmed that a Vec field mutated with .set is rejected: the error is about the callee Vec::set needing no_unwind, so marking exec no_unwind cannot help. Fallback, also probed: spec fn wf + Vec (use it if topic 04 owns type_invariant). wrapping_add/sub match wrap(a +/- b) automatically; SLT needs the xor-0x8000_0000 bridge (probed). Traps: x0 reads must come from the invariant, and the write to rd == 0 must be skipped.

#### M144 · Little-endian loads and stores with traps

`rv32i_byte_memory` · medium · 15-20 min

- **Spec:** Frozen byte memory Seq<u8> of size MEM = 4096, with frozen int-level specs: lw_spec(m, a) = m[a] + 2^8*m[a+1] + 2^16*m[a+2] + 2^24*m[a+3]; lb_spec(m, a): the register value r with signed(r) == (m[a] if m[a] < 128 else m[a] - 256); lbu_spec(m, a) = m[a]; and sw_spec(m, a, v), four little-endian byte updates with byte j = (v >> 8j) & 0xFF. Trap rule: a word access traps iff a % 4 != 0 or a > MEM - 4; a byte access traps iff a >= MEM. Implement exec lw, lb, lbu (m: &Vec<u8>, a: u32) -> Result<u32, Trap> and sw(m: &mut Vec<u8>, a: u32, v: u32) -> Result<(), Trap>, each Err exactly when the trap rule says, matching its spec otherwise, and sw leaving memory unchanged on a trap. Prove proof fn sw_lw_same (lw_spec(sw_spec(m, a, v), a) == v for a legal word address) and proof fn sw_frame (a store leaves every other aligned word unchanged).
- **Constructs:** byte assembly by shift/or bridged to the int spec (bit_vector on u32); Seq update frame reasoning; Result return for precise traps; alignment via % 4; overflow-safe range checks
- **Notes:** Topic 10 covers plain u32/byte marshalling. This problem's lesson is alignment traps that leave state unchanged, sign- vs zero-extending sub-word loads, and the frame property. If topic 10's codec turns out identical, drop sw_lw_same and keep the traps, the frame property and LB/LBU. Trap: writing a + 4 > MEM in u32 can overflow; compare a > MEM - 4. If the pilot measures over 20 min, drop lbu (one line, no lesson).

#### H071 · Kogge-Stone adder at any width

`parallel_prefix_adder` · hard · 1-2 h

- **Spec:** Reuses GP/comb (as in group_generate_propagate) and val/ripple (as in ripple_carry_any_width), restated in this file. Frozen pg(a, b): Seq<GP> is the per-bit GP { g: a[i] && b[i], p: a[i] ^ b[i] }. Frozen ks(x: Seq<GP>, k: nat): ks(x, 0) = x, and at level k >= 1 node i of ks(x, k-1) is combined as comb(node i, node i - 2^(k-1)) when i >= 2^(k-1) and kept otherwise. Frozen ks_sum(a, b, L): sum bit i = (a[i] ^ b[i]) ^ (i > 0 && ks(pg(a,b), L)[i-1].g). Prove proof fn ks_adder_correct(a, b, L: nat) requires a.len() == b.len(), pow2(L) >= a.len() ensures ks_sum(a, b, L) == ripple(a, b, false).0, and the corollary val(ks_sum(a, b, L)) == (val(a) + val(b)) % pow2(a.len()).
- **Constructs:** span invariant over prefix-network levels; induction on k with pow2 offsets; carry = generate of the prefix group; Seq::new extensionality (=~=); the CLA merge rule
- **Milestones:**
  1. ks_len: ks(x, k).len() == x.len()
  2. window_merge: fold_comb(x, lo, hi) == comb(fold_comb(x, mid, hi), fold_comb(x, lo, mid)) for lo <= mid <= hi, where fold_comb combines the window [lo, hi) and is GP { g: false, p: true } when lo == hi
  3. ks_span: for every k and i < x.len(), ks(x, k)[i] == fold_comb(x, max(0, i - 2^k + 1), i + 1)
  4. carry_is_prefix_generate: the ripple carry into bit i (cin = false) equals fold_comb(pg(a,b), 0, i).g
  5. final assembly: when 2^L >= len, every level-L window starts at 0, so the sum bits equal ripple's
- **Notes:** Solution path: define fold_comb recursively from hi. Prove window_merge by induction on hi - lo (comb associativity is automatic, probed). Prove ks_span by induction on k, applying window_merge at i - 2^(k-1). The carries come from the block-carry lemma of group_generate_propagate. Probed: the ks level spec with Seq::new and pow2 offsets is definable and ks_len verifies. The 32-bit word-level network is the easy warm-up (bit_vector proves it instantly), so this problem must stay general-width over Seq.

#### H072 · Non-restoring divider

`nonrestoring_divider` · hard · 40-75 min

- **Spec:** Frozen 32-cycle non-restoring divider with an int partial remainder: state { r: int, q: nat, i: nat }, init(n, d) = { r: 0, q: 0, i: 0 }. cycle: b = bit(n, 31 - i); if r >= 0 { r = 2r + b - d } else { r = 2r + b + d }; then q = 2q + (if new r >= 0 { 1 } else { 0 }); i += 1. A frozen correction after 32 cycles sets r = r + d if r < 0. For d >= 1, prove that run(init(n, d), 32).q == n / d and the corrected remainder == n % d. Also implement exec fn divide(n: u32, d: u32) -> (r: (u32, u32)) requires d >= 1 on an i64 remainder, with ensures equal to the spec run plus correction, proving the i64 never overflows.
- **Constructs:** virtual (restored) remainder abstraction R = (r >= 0 ? r : r + d); invariant q*d + R == n >> (32 - i), 0 <= R < d, -d <= r < d; exec i64 overflow bounds; lemma_fundamental_div_mod_converse
- **Milestones:**
  1. nr_step: inv(s) ==> inv(cycle(s)); in both branches r' = 2R + b - d, so R follows the restoring recurrence
  2. nr_inv_run: inv(run(init(n, d), k)) for k <= 32
  3. nr_correction: inv at k = 32 ==> the corrected remainder == R and q == n / d
  4. exec_matches_run: loop invariant st == run(init, i) together with -d <= r < d < 2^32
- **Notes:** Reviewer checked the key identity: if r >= 0 then R = r and r' = 2R + b - d; if r < 0 then R = r + d and r' = 2(R - d) + b + d = 2R + b - d; the quotient bit (r' >= 0) equals the restoring bit (2R + b >= d), so q needs no correction. Solution path: the step lemma by the two-case calculation, then induction over cycles, then the div_mod converse. The bit-extraction bridge is probed in bit_vector. Differs from restoring_divider because the invariant goes through a signed, non-canonical representation; time trimmed to 40-75 min since the restoring invariant is reused.

#### H073 · Digit-by-digit square-root unit

`digit_by_digit_sqrt` · hard · 40-75 min

- **Spec:** Frozen 16-cycle radix-2 square-root datapath on n: u32: state { root: u32, rem: u32, i: nat }, init(n) = { 0, 0, 0 }. cycle: rem = (rem << 2) | ((n >> (30 - 2i)) & 3); trial = (root << 2) | 1; if rem >= trial { rem = rem - trial; root = 2*root + 1 } else { root = 2*root }; i += 1. Prove proof fn isqrt_correct(n: u32): with root = run(init(n), 16).root, root*root <= n < (root+1)*(root+1). Implement fn isqrt(n: u32) -> (r: u16) ensures r as u32 == run(init(n), 16).root.
- **Constructs:** nonlinear invariant root^2 + rem == top(n, i) with rem <= 2*root (by (nonlinear_arith)); bit_vector bridge for two-bit extraction and append; no-overflow bounds (rem < 2^18, root < 2^16); exec loop refining run
- **Milestones:**
  1. top_step: top(n, i + 1) == 4*top(n, i) + ((n >> (30 - 2i)) & 3) for i < 16, where top(n, i) = (n as u64) >> (32 - 2i) (u64 so i = 0 gives a legal shift by 32)
  2. sqrt_step: inv(s) ==> inv(cycle(s)), using (2r+1)^2 = 4r^2 + 4r + 1
  3. inv_run: inv(run(init(n), k)) for k <= 16
  4. sqrt_final: root^2 + rem == n and rem <= 2*root ==> root^2 <= n < (root + 1)^2
- **Notes:** Reviewer checked the step: with R' = 4 rem + b, top' - (2root+1)^2 = R' - trial; taken branch gives rem' <= 4root + 2 = 2 root', untaken gives rem' < 4root + 1 so rem' <= 2 root'. The bv fact (rem << 2) | bits == 4*rem + bits with rem < 2^18 was re-probed. Fixed the draft's top(n, i) = n >> (32 - 2i), which is an illegal u32 shift at i = 0. The existing M10 (R12) integer sqrt uses search, so this is not a duplicate: it is the FPU/hardware recurrence.

#### H074 · Multicycle RV32M unit with a start/done handshake

`multicycle_muldiv_unit` · hard · 1-2 h

- **Spec:** Frozen cycle-level FSM for an iterative RV32M unit serving MUL, MULHU, DIVU and REMU. Inputs (start, op, a, b) are sampled only when idle or done. State: { busy, done, op, a, b, count: nat (cycle counter), datapath registers (acc/mcand/mplier or r/q), result: u32 }. tick(s, inp) advances one cycle: a shift-add step for MUL/MULHU or a restoring step for DIVU/REMU, for 32 busy cycles; then the unit is done and holds the result until the next start. Frozen m_spec(op, a, b) gives RV32M results: MUL = wrap(a*b), MULHU = (a*b) / 2^32, DIVU/REMU with the divide-by-zero values 0xFFFF_FFFF and a. The learner writes spec fn inv(s) -> bool (signature frozen, body a hole) and proves: inv(init()); inv(s) ==> inv(tick(s, inp)); inv(s) && s.done ==> s.result == m_spec(s.op, s.a, s.b); and inv(s) && s.done && !inp.start ==> tick(s, inp) == s (the output is stable).
- **Constructs:** a learner-written inductive invariant; per-op datapath invariants as a match on op; cycle counter tied to bits consumed; handshake safety; MULHU from the high half of a 64-bit accumulator
- **Milestones:**
  1. inv_init: inv(init())
  2. mul_path: one busy tick preserves the MUL/MULHU datapath invariant
  3. div_path: one busy tick preserves the DIVU/REMU datapath invariant, including d == 0
  4. done_correct: inv(s) && s.done ==> s.result == m_spec(s.op, s.a, s.b)
- **Notes:** Solution path: inv = control consistency (busy ==> count < 32, done ==> count == 32 and !busy, !busy && !done only at reset) and a match on op giving the shift-add or restoring invariant at bit count. Prove one lemma per op group, then combine. Rlimit risk: four ops in one obligation; split by op with helper lemmas, or use spinoff_prover. It reuses the shift_add_multiplier and restoring_divider invariants but adds the FSM and handshake. Safety only: 'done after 32 busy cycles' is stated as an invariant on count.

#### H075 · RV32I interpreter refines the ISA spec

`rv32i_interpreter_refinement` · hard · 1-2 h

- **Spec:** Frozen spec isa_step(s: IsaState, w: u32) -> Result<IsaState, Trap> for raw instruction words of the RV32I subset: OP (ADD SUB SLL SLT SLTU XOR SRL SRA OR AND), OP-IMM (ADDI SLTI SLTIU XORI ORI ANDI SLLI SRLI SRAI), LUI, AUIPC, JAL, JALR and BRANCH (BEQ BNE BLT BGE BLTU BGEU). It is defined with frozen field extractors and int-valued immediates. Any other word (including an unknown funct3/funct7 combination) is Trap::Illegal; a taken branch or jump whose target is not 4-aligned is Trap::Misaligned; traps leave the state unchanged. Implement fn step(&mut self, w: u32) -> (r: Result<(), Trap>) on Cpu { regs, pc } and prove that r and final(self)@ match isa_step(old(self)@, w), and that x0 stays 0.
- **Constructs:** decode by match on opcode/funct3/funct7; I/B/U/J immediates bridged to int specs; pc arithmetic mod 2^32 via wrap(); JALR target (rs1 + imm) & !1; link register pc + 4; precise traps; register-file invariant
- **Milestones:**
  1. imm lemmas: exec I/B/U/J immediate extraction equals the frozen int-valued spec via signed()
  2. alu lemma: the exec ALU equals alu_spec for every OP/OP-IMM funct3/funct7 combination
  3. branch lemma: the exec branch condition equals the spec comparison (signed for BLT/BGE)
  4. next-pc lemma: the exec target computation and alignment check match the spec, including JALR's cleared bit 0
- **Notes:** Solution path: one exec helper per instruction format, each with its own small proof, then a top-level match. Every bit fact is a bit_vector one-liner of the kind probed (field decode, B-immediate scramble, SLT bridge, SRA). Loads and stores are excluded to keep the frozen spec readable; rv32i_byte_memory covers them. Traps the spec must state: SRLI vs SRAI by funct7 bit 30, and a shift-immediate with imm[11:5] other than 0x00/0x20 is Illegal. Register file: spec fn wf + Vec<u32> or the [u32; 32] type-invariant form from rv32i_alu_step_x0 (both probed).

#### H076 · Verify libgcc's __mulsi3 on the ISA model

`mulsi3_on_the_isa` · hard · 1-2 h

- **Spec:** Frozen spec-level ISA over a decoded Instr enum: ADDI, ADD, ANDI, SLLI, SRLI, BEQ, BNE, and a frozen HALT that steps to itself, with x0 = 0, pc as an instruction index, and step(p, s) / run(p, s, k). Frozen program in the layout of RISC-V libgcc __mulsi3 (a0 = x10, a1 = x11, a2 = x12, a3 = x13): mv a2, a0; li a0, 0; L1: andi a3, a1, 1; beqz a3, L2; add a0, a0, a2; L2: srli a1, a1, 1; slli a2, a2, 1; bnez a1, L1; HALT (replacing ret). Prove proof fn mulsi3_correct(s0) requires s0.pc == 0, s0.regs.len() == 32, s0.regs[0] == 0 ensures run(p, s0, BOUND).pc == HALT_PC && run(p, s0, BOUND).regs[10] == wrap(s0.regs[10] * s0.regs[11]), where BOUND is frozen as 2 + 32*6 + 1.
- **Constructs:** program verification over machine semantics; run composition run(s, a + b) == run(run(s, a), b); HALT fixed point to absorb data-dependent step counts; modular nonlinear loop invariant (a0 + a2*a1) % 2^32 == (A*B) % 2^32; bit-length measure a1 < 2^j
- **Milestones:**
  1. run_add: run(p, s, a + b) == run(p, run(p, s, a), b)
  2. halt_fixed: s.pc == HALT_PC ==> run(p, s, k) == s
  3. one_iteration: at L1 the iteration takes 6 steps if bit 0 of a1 is 1 and 5 otherwise, and yields a0' = wrap(a0 + bit*a2), a2' = wrap(2*a2), a1' = a1 / 2, landing at L1 if a1' != 0 and at HALT_PC otherwise
  4. loop_lemma: from L1 with a1 < 2^j and j >= 1, for every K >= 6*j, run(p, s, K) is at HALT_PC with a0 == wrap(a0 + a2*a1)
- **Notes:** Solution path: probed that a 3-instruction iteration unfolds with reveal_with_fuel(run, 4) and that run_add verifies by induction (re-run by the reviewer). The remaining work is the modular invariant (vstd mod/mul lemmas or an int-level (x % m) form) and quantifying the loop lemma over all K >= bound, so the variable 5/6-step iterations compose with halt_fixed. Reviewer checked the program against libgcc's RISC-V __mulsi3 (a do-while loop: a1 = 0 still runs one 5-step iteration) and the bound (2 + 32*6 reaches HALT; +1 is slack absorbed by the fixed point). Safety only: a fixed step count, no liveness.

#### H077 · Pipelined datapath with forwarding refines the ISA

`pipeline_forwarding_refinement` · hard · 1.5-2 h

- **Spec:** Frozen ISA: a decoded RV32I subset {ADD, SUB, AND, OR, XOR, ADDI, LW} over regs: Seq<u32> (x0 = 0) and a read-only, word-indexed data memory dmem: Seq<u32> (LW reads dmem[wrap(x[rs1] + imm) / 4], 0 when out of range); the program is a Seq<Instr> with no branches, isa_step executes p[pc] and is the identity when pc >= p.len(). Frozen four-stage pipeline (fetch/decode, EX, MEM, WB) with latches ID/EX, EX/MEM and MEM/WB, each an Option of an in-flight instruction plus its pc and computed value; operands are read in EX with forwarding priority EX/MEM, then MEM/WB, then the register file, where register 0 always reads 0; a one-cycle load-use interlock holds ID/EX, inserts a bubble and does not fetch when EX/MEM holds a LW whose rd != 0 matches a source of ID/EX. Frozen abstraction flush(ps) = isa_run(p, IsaState { regs: ps.rf, pc: oldest in-flight pc (or the fetch pc if empty) }, number of in-flight instructions). The learner writes spec fn inv(ps) and proves: inv(empty pipeline); inv(ps) ==> inv(pipe_step(ps)); on a stall cycle or when no instruction is fetched, flush(pipe_step(ps)) == flush(ps) (stutter); otherwise flush(pipe_step(ps)) == isa_step(flush(ps)) (the Burch-Dill commuting diagram).
- **Constructs:** refinement by flushing (Burch-Dill); a learner-written inductive invariant over the latches; forwarding-priority lemma; stall as stutter; x0 exclusion
- **Milestones:**
  1. forward_read: under inv, the EX-stage operand read through the bypass network equals the register value in the ISA state after the older in-flight instructions
  2. flush_retire: retiring the MEM/WB latch into the register file leaves flush unchanged
  3. stall_stutter: a load-use bubble cycle leaves flush and the fetch pointer unchanged
  4. inv_inductive: inv(ps) ==> inv(pipe_step(ps))
  5. commute: inv(ps) && !stalled(ps) && fetch_pc < p.len() ==> flush(pipe_step(ps)) == isa_step(flush(ps))
- **Notes:** Solution path: inv says the latches hold p[pc-1], p[pc-2], p[pc-3] (or bubbles) in program order, and each stored value equals what the ISA computes after running its predecessors from rf. forward_read is then a case split over the two forwarding latches, and commute follows. Reviewer changes: flush is frozen as ISA re-execution from the committed register file (unambiguous, independent of latch values), the pipeline is honestly four stages (the draft named five but had three latches), end-of-program fetch is a stutter, and the LW address rule is frozen. Branches are excluded (no control hazards) to fit 2 h. Classic traps: forwarding priority (the newest result wins) and forwarding a write to x0. If the pilot finds 2 h too tight, drop LW and the interlock (ALU only) and log the reshape.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| bit_vector step lemma with a variable shift (ripple/serial adder step on u64, i < 32) | yes | assert((s \| ((((a >> i) & 1) ^ ((b >> i) & 1) ^ c) << i)) == (((a & (((1u64 << ((i + 1) as u64)) - 1) as u64)) + (b & ...)) as u64) & ...) by (bit_vector) requires i < 32, c <= 1, a < 0x1_0000_0000, ..., s == ..., c == ...; verified (p1.rs) |
| let-bound names inside a by (bit_vector) assert | **no** | let g0 = a & b; assert((a ^ b) ^ (g0 << 1u32) == (a ^ b) ^ ((a & b) << 1u32)) by (bit_vector); -> 'bitvector assertion not satisfied'. A bv assert containing ({ let .. }) blocks also fails. The values must be passed via `requires` (p13.rs, p5.rs) |
| 32-bit word-level Kogge-Stone equals + in one bv call; the empty-body stub fails (reviewer re-check) | yes | r2.rs: proof fn ks32(a, b, g0, p0, ..., g5: u32) requires g0 == a & b, p0 == a ^ b, g1 == g0 \| (p0 & (g0 << 1u32)), p1 == p0 & (p0 << 1u32), ..., g5 == g4 \| (p4 & (g4 << 16u32)) ensures (a ^ b) ^ (g5 << 1u32) == (a + b) as u32. Empty body -> postcondition not satisfied; body `assert(..) by (bit_vector) requires <same wires>;` -> verified. 2 verified, 1 error (the stub) |
| spec `(x + y) as u32` interpreted as mod 2^32 outside bit_vector (reviewer re-check) | **no** | r4.rs: proof fn cast_mod(x: u32, y: u32) ensures ((x + y) as u32) as int == (x as int + y as int) % 0x1_0000_0000 {} -> postcondition not satisfied, with note 'value may be out of range of the target type' |
| arithmetic value of an out-of-range u32 -> i32 or i32 -> u32 cast outside bit_vector (with or without #[verifier::truncate]) | **no** | fn cast_signed(a: u32) -> (r: i32) ensures r as int == if a < 0x8000_0000 { a as int } else { a as int - 0x1_0000_0000 } { #[verifier::truncate] (a as i32) } -> postcondition not satisfied; the spec-mode version also fails (p3.rs) |
| signed semantics bridged through conditional u32 bit_vector facts (sext12, SLT, SRA by 1) | yes | spec fn signed(x: u32) -> int; SLT: assert(r == ((a ^ 0x8000_0000u32) < (b ^ 0x8000_0000u32))) by (bit_vector) requires r == ((a as i32) < (b as i32)); plus a < 0x8000_0000 ==> (a ^ 0x8000_0000u32) == (a + 0x8000_0000u32) as u32 by (bit_vector). 12 verified, 0 errors (p4.rs) |
| I-immediate sign-extension warm-up: the stub fails, two range-carrying bv facts prove it | yes | spec fn i_imm_hw(w: u32) -> u32 { (((w as i32) >> 20u32) as u32) }; empty body -> postcondition not satisfied; with assert(w >= 0x8000_0000 ==> r == ((w >> 20u32) + 0xFFFF_F000u32) as u32 && (w >> 20u32) >= 2048 && (w >> 20u32) < 4096) by (bit_vector) requires r == ... (and the w < 2^31 case) -> verified. Without the `< 4096` conjunct it fails (p15.rs) |
| SRA-is-floor-division stub fails with an empty body (reviewer re-check) | yes | r4.rs: spec fn sra(x: u32, k: u32) -> u32 { (((x as i32) >> k) as u32) } proof fn sra_floor(x: u32, k: u32) requires k < 32 ensures signed(sra(x, k)) == signed(x) / (pow2(k as nat) as int) {} -> postcondition not satisfied (local pow2) |
| wrapping_add / wrapping_sub specs equal wrap(a +/- b); u32 magnitude by 0.wrapping_sub(x) | yes | fn sub(a: u32, b: u32) -> (r: u32) ensures r == wrap(a - b) { a.wrapping_sub(b) } verified; same for wrapping_add (p12.rs). Reviewer r5.rs: fn mag(x: u32) -> (m: u32) ensures m as int == if signed(x) >= 0 { signed(x) } else { -signed(x) } { if x >= 0x8000_0000 { 0u32.wrapping_sub(x) } else { x } } verified with no proof |
| exec i32 `/` semantics (truncating) for the RV32M DIV/REM problem (reviewer probe) | yes | r3.rs/r5.rs: fn d3(a: i32, b: i32) -> i32 requires b != 0, !(a == i32::MIN && b == -1) { a / b } verified (no overflow error under that precondition); fn d5() ensures r == -3 { -7i32 / 2 } verified (truncation, not floor); d6 with requires b > 0, a < 0 ensures r as int == -((-(a as int)) / (b as int)) verified. The general sign-case formula with all four sign combinations in one ensures FAILS without a case split, and ensures r as int == (a as int) / (b as int) fails (spec / floors). So exec i32 division is usable, and the medium still needs real proof work |
| bv bridge from u64 mask to mod | yes | assert(x & 0xFFFF_FFFF == x % 0x1_0000_0000) by (bit_vector); with x: u64 verified (p7.rs) |
| divider bit-extraction fact in bv | yes | assert((n as u64 >> ((i - 1) as u64)) == 2 * (n as u64 >> (i as u64)) + ((n as u64 >> ((i - 1) as u64)) & 1)) by (bit_vector) requires 0 < i <= 32; verified (p7.rs) |
| sqrt-unit two-bit append and carry-save 3:2 identity in bv (reviewer probe) | yes | r4.rs: assert(((rem << 2u32) \| ((n >> s) & 3u32)) == 4 * rem + ((n >> s) & 3u32)) by (bit_vector) requires rem < 0x4_0000; verified. assert((x ^ y ^ z) + (((x & y) \| (x & z) \| (y & z)) << 1u64) == x + y + z) by (bit_vector) requires x, y, z < 0x1_0000_0000 (u64); verified |
| vstd::bits lemma names | yes | use vstd::bits::{lemma_u32_shl_is_mul, lemma_u32_shr_is_div, lemma_u64_shr_is_div, lemma_u64_shl_is_mul, lemma_u32_pow2_no_overflow}; resolve. lemma_u32_shr_is_div(x, n) with n < 32 verified. lemma_u64_shl_is_mul / lemma_u32_shl_is_mul have a no-overflow precondition (failed precondition when it was not met) (p7.rs, p1.rs) |
| vstd::arithmetic::power2 / div_mod / mul names | yes | use vstd::arithmetic::power2::{pow2, lemma_pow2_unfold, lemma2_to64, lemma_pow2_pos, lemma_pow2_adds}; use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod_converse, lemma_fundamental_div_mod, lemma_add_mod_noop}; use vstd::arithmetic::mul::{lemma_mul_is_distributive_add, lemma_mul_inequality}; all calls verified (p7.rs) |
| LSB-first val over Seq<bool> with a pow2 bound by induction | yes | spec fn val(s: Seq<bool>) -> nat decreases s.len() { if s.len() == 0 { 0 } else { b2n(s[0]) + 2 * val(s.drop_first()) } }  proof fn val_bound(s) ensures val(s) < pow2(s.len() as nat) { ... lemma_pow2_unfold(s.len() as nat); ... lemma2_to64(); } verified (p7.rs) |
| #[verifier::type_invariant] on a [u32; 32] register file | yes | struct Regs { r: [u32; 32] } #[verifier::type_invariant] spec fn inv(&self) -> bool { self.r@[0] == 0 }; read uses proof { use_type_invariant(self); }; write: proof { use_type_invariant(&*self); } if i != 0 { let mut a = self.r; a[i] = v; *self = Regs { r: a }; } -> 4 verified (p8.rs) |
| type_invariant struct with a Vec field mutated in place (self.r.set(i, v)) (reviewer re-check) | **no** | r1.rs: `fn write(&mut self, i: usize, v: u32) requires i < 32 no_unwind { proof { use_type_invariant(&*self); } if i != 0 { self.regs.set(i, v); } }` -> 'this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind'. The error is about the callee Vec::set, so marking the caller no_unwind cannot clear it. (`no_unwind` placed before `requires` is a parse error: 'expected curly braces'.) Use an array with copy-and-rebuild, or a plain spec fn wf + Vec |
| plain spec fn wf(&self) + Vec<u32> registers with .set | yes | spec fn wf(&self) -> bool { self.regs@.len() == 32 && self.regs@[0] == 0 }  fn write(&mut self, i: usize, v: u32) requires old(self).wf(), i < 32 ensures final(self).wf(), ... { if i != 0 { self.regs.set(i, v); } } verified (p8.rs) |
| std::mem::take in exec | **no** | error: `core::mem::take` is not supported (p7.rs) |
| bool gates in exec (full adder), stub fails | yes | fn full_adder(a: bool, b: bool, cin: bool) -> (r: (bool, bool)) ensures b2n(a)+b2n(b)+b2n(cin) == b2n(r.0) + 2*b2n(r.1) { (a ^ b ^ cin, (a && b) \|\| (cin && (a ^ b))) } verified; the (false, false) stub fails (p13.rs) |
| NZCV: hardware V formula needs proof; condition-code table is automatic (reviewer re-ran p9b.rs) | yes | p9b.rs re-run: 1 verified, 2 errors. The verified function is cond_passed(c: &Cond, f: &Flags, Ghost(a), Ghost(b)) requires *f == subs_flags(a, b) ensures r == holds(*c, a, b), with only the ARM table as body. The two errors are exec adds()/subs() whose v = ((a ^ r) & (b ^ r)) >> 31u32 == 1 (resp. ((a ^ b) & (a ^ r)) >> 31) has no proof; with three bv bridging asserts adds verifies (p9.rs) |
| RISC-V R-type field decode and B-type immediate scramble round trip in bv | yes | assert(w & 0x7f == op && (w >> 7u32) & 0x1f == rd && ... && w >> 25u32 == f7) by (bit_vector) requires ... w == (f7 << 25u32) \| ... ; assert(d == imm) by (bit_vector) requires imm < 8192, imm & 1 == 0, w == B-encode, d == B-decode; verified (p10.rs) |
| SRA negative case with a variable shift amount | yes | assert(x >= 0x8000_0000 ==> r == !((!x) >> k)) by (bit_vector) requires k < 32, r == (((x as i32) >> k) as u32); and assert(!x == (0xFFFF_FFFFu32 - x) as u32) by (bit_vector); verified (p10.rs) |
| exec u32 x u32 product in u64, and shift by (b & 31), without proof | **no** | let p = (a as u64) * (b as u64); -> possible arithmetic underflow/overflow (needs a nonlinear bound). a << (b & 31) -> possible bit shift underflow/overflow (needs a bv fact b & 31 < 32) (p12.rs) |
| spec-level ISA: enum Instr, Seq<u32> regs with x0 rule, step/run, run composition, fuel (reviewer re-ran p11.rs) | yes | p11.rs re-run: 3 verified, 0 errors. spec fn run(p: Seq<Instr>, s: St, k: nat) -> St decreases k; proof fn run_add(p, s, a, b) ensures run(p, s, a + b) == run(p, run(p, s, a), b) decreases a { if a > 0 { run_add(p, step(p, s), (a - 1) as nat, b); } }; one loop iteration via assert(run(p, s, 3) == s3) by { reveal_with_fuel(run, 4); } |
| general-width Kogge-Stone level spec over Seq<GP> with pow2 offsets; comb associativity | yes | spec fn ks(x: Seq<GP>, k: nat) -> Seq<GP> decreases k { ... Seq::new(prev.len(), \|i: int\| if i >= d { comb(prev[i], prev[i - d]) } else { prev[i] }) } with d = pow2((k - 1) as nat) as int; ks_len by induction verified; comb_assoc verified with an empty body (p14.rs) |

**Open questions for the topic pilot:**

- Pattern for hardware algorithms: this catalog freezes a spec-level cycle function and states exec implementations as `result == run(init, N).field`, so a*b or a/b cannot short-circuit. The alternative is a frozen exec algorithm split into spec regions with an editable invariant gap (DESIGN §5). That gap could hold exec code after a proof block is closed, so it is weaker. The topic pilot should confirm run-based specs as the topic convention.
- nzcv_flags_and_conditions: how to freeze the hardware V/C formulas inside an exec body. The options are frozen spec fns v_add_hw/v_sub_hw that the exec must return, or a spec region around the flag expressions with only proof blocks editable. Pick one in the pilot.
- pow2 source: vstd::arithmetic::power2::pow2 with lemma_pow2_unfold/lemma2_to64 works at the pin (probed), but the existing problems define their own pow2. Pick one for the whole topic in the pilot, and keep guides free of the vstd lemma names if a local pow2 is chosen.
- Register file representation for rv32i_alu_step_x0 and the interpreter: #[verifier::type_invariant] on [u32; 32] works with copy-and-rebuild. On a Vec field, .set is rejected; reviewer confirmed this is about the callee Vec::set, so no annotation on the caller fixes it. If topic 04 owns type_invariant, use spec fn wf + Vec here (probed) and avoid teaching type_invariant twice.
- rv32i_byte_memory may overlap topic 10's u32/byte marshalling round trip. Decide when topic 10 is built; the fallback keeps traps, frame and LB/LBU only.
- pipeline_forwarding_refinement scope (three latches + load-use interlock + LW) is estimated at 1.5-2 h. The pilot should time it and, if needed, reshape to ALU-only forwarding.
- multicycle_muldiv_unit may hit rlimit 5 (the solution limit) with four ops in one inductive step. Plan to split it by op and possibly use spinoff_prover; re-measure in the pilot.
- Count: 3 easy, 13 medium, 7 hard (target about 12 medium). If one medium must go, the weakest candidates are arithmetic_shift_floors (closest to existing cast/division problems) and rv32i_byte_memory (topic 10 overlap).

<details><summary>Reviewer's changes to the draft</summary>

- Re-verified 9 feature claims with fresh probes in the scratch dir (r1-r5.rs, plus re-runs of p9b.rs and p11.rs). Kogge-Stone word: the stub fails and the bv form verifies. The cast_mod failure is confirmed. The type_invariant Vec .set rejection is confirmed: no_unwind on the caller cannot fix it, because the error is about the callee Vec::set, and putting no_unwind before requires is a parse error. sra_floor fails with an empty body. The CSA and sqrt bv facts were new probes and both verify. cond_passed is automatic while exec adds/subs need proof (confirmed). run_add verifies. Exec i32 division truncates: a new probe whose result went into features_checked.
- rv32m_signed_div_rem: added evidence that exec i32 / truncates and is usable, but that the combined four-sign-case ensures does not verify without a case split, so the medium is honest. tdiv is frozen precisely as sgn * (|x| / |y|).
- nzcv_flags_and_conditions: reshaped the separate hw_flags_correct proof fn into exec adds/subs whose bodies carry the frozen hardware formulas. This is the shape the probe actually checked. The question of how to freeze those formulas is added as an open question.
- rv32_b_j_immediates: froze the zero masks (B 0x01FF_F07F, J 0x0000_0FFF), the J range and the bit/field definitions; the draft left the masks to the builder. Weights were checked against the manual's bit layouts.
- digit_by_digit_sqrt: fixed top(n, i) = n >> (32 - 2i), which is an illegal u32 shift at i = 0, to a u64 shift. Checked the step invariant algebra. Time changed to 40-75 min.
- nonrestoring_divider: checked the virtual-remainder identity and that q needs no correction. Made init explicit. Time changed to 40-75 min, since the restoring invariant is reused.
- pipeline_forwarding_refinement: renamed it and made it four stages (the draft said five-stage but had three latches). Froze flush as ISA re-execution from the committed register file and oldest pc. Froze the LW address rule and the end-of-program behaviour (isa_step is the identity past the program, no-fetch is a stutter). The interlock is restricted to rd != 0. The commute milestone carries the fetch-in-range condition.
- mulsi3_on_the_isa: named the ABI registers (x10-x13), noted the do-while a1 = 0 case, required regs[0] == 0, and corrected loop_lemma to j >= 1 with K >= 6*j.
- Precision fixes: ripple base case (empty -> (empty, cin)); csa_fold recursion made explicit; Booth invariant written with prev and checked; restoring divider shifts in u64; alu_step got a frozen wf(Instr) precondition; byte memory lb_spec defined via signed(); multicycle stability stated as tick(s, inp) == s and inputs sampled when idle or done.
- Reordered the mediums into teaching order: bit_serial_adder (the first run(s, k) problem) now comes before carry_save and the multiplier. Added notes on fallbacks (shift_add exec part, lbu) if pilot timing exceeds 20 min.
- Duplicate check against verus/INDEX.md: no duplicates. M10 (search isqrt), M43 (MSB-first bits), E11/E37/E44 (division and casts), E29 and H08 (bit tricks) are distinct lessons; the notes now say so where it was close. No existing problems are absorbed. Counts unchanged: 3 easy, 13 medium, 7 hard.

</details>
