# H074 · Multicycle RV32M unit with a start/done handshake: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 is
`r1_inv` with its obligations `r1_step` and `r1_ready`), and entries **W1**, **W2** are
`w1_bytes` and `w2_reachable`. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, structs and enums,
`Seq` with `drop_last`/`last`, recursive proof fns with `decreases`. E111 (`assert(..) by
(bit_vector) requires ..;`, `let` names opaque inside it) and M134's Traps (a struct field
cannot appear inside bit_vector: name it with a `let`). M136 (the shift-and-add multiplier:
register shapes, the product invariant, the no-wrap bound, the shift by 0 in the base case) and
M138 (the restoring divider: the division-so-far invariant, `lemma2_to64`, u64 shift names for a
nat count, `lemma_fundamental_div_mod_converse`). The SKELETON restates both invariants at
`s.count` and lists the facts their one-cycle proofs need; the vstd lemmas are in Traps. **New here:** a control FSM with a start/done handshake around two datapaths;
writing its inductive invariant yourself, one conjunct per role; enum tests `op is Mul`;
latching a result and proving it at the latching clock; the halves of a 64-bit register; a
product whose factor is derived to be 0; induction over a sequence of inputs.

**The model in one table** (all frozen in the spec):

| Name | Meaning |
|---|---|
| `Op` | `Mul`, `Mulhu`, `Divu`, `Remu`; `is_mul(op)` is `op is Mul \|\| op is Mulhu` |
| `m_spec(op, a, b)` | the ISA result: `wrap(a * b)`, `(a * b) / 2^32`, `a / b` (all ones if `b == 0`), `a % b` (`a` if `b == 0`) |
| `Inp { start, op, a, b }` | the input wires, read every clock, sampled only when not busy |
| `busy`, `done` | control: working, or finished with `result` valid |
| `count: nat` | datapath cycles since the start |
| `acc`, `mcand`, `mplier` | M136's multiplier registers (u64, u64, u32) |
| `r`, `q` | M138's divider registers (u64, u32) |
| `step(s)` | one datapath cycle for the op's group, and `count + 1` |
| `out(s)` | what gets latched: `acc & 0xFFFF_FFFF`, `acc >> 32`, `q` or `r`, each `as u32` |
| `tick(s, inp)` | busy: `step`, and at count 32 clear busy, raise done, `result = out(..)`; not busy with start: latch `op`, `a`, `b`, load the registers, count 0, busy; else unchanged |
| `run(inps)` | the state after the inputs `inps` from `init()` (idle, not done, all zero); peels the LAST input |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H074` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a step lemma's `inv(tick(s, inp))` | some tick, from a state satisfying `inv`, reaches one that does not; the ✘ in the tree names the conjunct that broke | at the latching clock: the fact that gives the result (R2, R3); in the start branch: the shapes at count 0; otherwise a conjunct `inv` is missing (R1) |
| postcondition not satisfied on a theorem about `run(inps)` | nothing put `inv(run(inps))` in the context, or `inv` does not imply the clause | call the induction lemma (W2), or add the conjunct the clause needs (R1) |
| precondition not satisfied at a lemma call | the caller does not know that lemma's `requires`: in a path lemma, a part of `inv` that is missing; in the induction, the recursive call | supply the fact first: the conjunct, or the recursive call (R5) |
| requires not satisfied (on a `by (bit_vector)` or `by (nonlinear_arith)` `requires`) | that hypothesis is not known at that point | prove it first (for the zero factor: the shift by 32) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from its own `requires` | restate the missing wire or bound in its `requires` (E111) |
| assertion failed | the asserted fact is not known there | the step that supplies it |
| `unsupported for bit-vector: expression conversion … Field` | a struct field such as `t.acc` inside a bit_vector assert; not a verification failure, the file does not verify at all | name it first: `let acc = t.acc;` (M134 Traps; or a lemma over plain words, M134 R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts: they name the conjunct of `inv` that broke |

In the trees Verus writes `x as u16` as `clip(u16, x)` and `3 * k` for a nat as `clip(nat, 3 * k)`,
a typed shift `x << 4u16` as `x << 4`, a parameter `s` as `old(s)`, and a value it already
computed (the argument of a call) as `tmp%`. A struct equality that fails is split field by field.

---

## Part 1 · `inv`

Statement: write `inv(s)` so that the milestones (one busy tick per op group, the step lemma, the
induction over `run`) and both theorems verify. The SKELETON names the four roles.

### One conjunct per role

**R1 · an inductive invariant of a handshake unit** changes the **goal list**: each obligation
(the step lemma, what a ready unit promises) is proved from it, and each conjunct is there because
one obligation needs it. Control: busy excludes ready (so a ready unit is idle and a tick with go
low changes nothing), and the counter stays below its limit (so the datapath arithmetic stays in
range). Datapath: one conjunct per mode, guarded by `s.busy && s.mode is ..`, saying what the
registers hold after `s.k` clocks. Latched output: `ready ==> out` is the answer. The datapath
conjunct is what lets the step lemma establish the latched output at the clock that sets ready.
Placeholders: `Eng` (a go/ready unit that adds 3 or 5 per clock for 4 clocks), `Req`, `want`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& s.busy ==> !s.ready` | ✗ postcondition `!r.go ==> etick(s, r) == s` · ✘ `etick(old(s), old(r)) == old(s)` |
| off R1 `&&& s.busy ==> s.k < 4` | ✗ postcondition `r1_inv(etick(s, r))` · ✘ `etick(old(s), old(r)).w == etick(old(s), old(r)).n + clip(nat, 3 * etick(old(s), old(r)).k)` |
| off R1 `&&& s.busy && s.mode is Add3 ==> s.w == s.n + 3 * s.k` | ✗ postcondition `r1_inv(etick(s, r))` · ✘ `etick(old(s), old(r)).out == want(etick(old(s), old(r)).mode, etick(old(s), old(r)).n)` |
| off R1 `&&& s.busy && s.mode is Add5 ==> s.w == s.n + 5 * s.k` | ✗ postcondition `r1_inv(etick(s, r))` · ✘ `etick(old(s), old(r)).out == want(etick(old(s), old(r)).mode, etick(old(s), old(r)).n)` |
| off R1 `&&& s.ready ==> s.out == want(s.mode, s.n)` | ✗ postcondition `s.out == want(s.mode, s.n)` · ✘ `old(s).out == want(old(s).mode, old(s).n)` |

Read the ✘, not the line you removed: without the counter bound it is a datapath conjunct that
breaks (the frozen `as u16` is exact only while `k` is small), and without a datapath conjunct it
is the latched output.

**In the exercise.** The roles are the same, with two datapaths: the multiply group's conjunct is
M136's invariant and the divide group's M138's, both restated at `s.count` (a `nat`) in the
SKELETON. `true` is inductive (every milestone passes with it) but says nothing, so the theorems
fail: start from the latched output and add what each failure asks for.

## Part 2 · `unit_correct` (with the milestones `mul_path`, `div_path`, `step_inv`, `run_inv`)

Statement: in every state that `run` reaches, `busy ==> count < 32`, and when `done`,
`result == m_spec(op, a, b)`.

### The latching clock

**R2 · a product with a factor known to be 0** may not be known to be 0. The ordinary solver
treats `p * z` as an opaque term: when `z == 0` is *derived* in the proof (here from a shift), it
may not multiply it out, even though it can prove `z == 0` (the probes below). `assert(p * z == 0)
by (nonlinear_arith) requires z == 0;` changes the **context**: the product is 0, and the sum it
sits in simplifies. The rule is situational, not universal: add the step where a postcondition
over such a product fails, not at every product with a zero factor.
Placeholders: `Rg` (a register `y`, a factor `p`, a byte `z` that is `x >> k`), `pend`.

| Experiment | Verifier |
|---|---|
| probe `assert(c.z == 0);` | ✓ known |
| probe `assert(c.p * c.z == 0);` | ✗ unknown |
| off R2 `assert(c.p * c.z == 0) by (nonlinear_arith) requires c.z == 0;` | ✗ postcondition `c.y == 5000` |

**R3 · the halves of a word.** `w & 0xFFu16` (the low byte) and `w >> 8u16` (the high byte) mean
nothing outside bit_vector. Two bit_vector bridges change the **context**: the mask is `% 256`,
the shift is `/ 256`. Then the casts `as u8` fit, and the verifier knows their values. No range
fact is needed for the casts: the linear solver bounds `w % 256` and `w / 256` itself.
Placeholders: `w: u16`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(w & 0xFFu16 == w % 256) by (bit_vector);` | ✗ postcondition `(w & 0xFFu16) as u8 == w % 256` · ✘ `clip(u8, old(w) & 255) == old(w) % 256` |
| off R3 `assert(w >> 8u16 == w / 256) by (bit_vector);` | ✗ postcondition `(w >> 8u16) as u8 == w / 256` · ✘ `clip(u8, old(w) >> 8) == old(w) / 256` |

**W1 · R2 + R3:** when the pending part has run out (`k == 8`), `y` is `v`, and its bytes are
`v % 256` and `v / 256`. The shift by 8 gives `z == 0`, the zero factor gives `y == v`, and one
bit_vector assert on the `let` name `y` gives both bridges.

| Experiment | Verifier |
|---|---|
| off W1 `assert(c.p * c.z == 0) by (nonlinear_arith) requires c.z == 0;` | ✗ postcondition `(c.y & 0xFFu16) as u8 == v % 256` · ✗ postcondition `(c.y >> 8u16) as u8 == v / 256` · ✘ `clip(u8, old(c).y & 255) == old(v) % 256` |
| off W1 `assert(y & 0xFFu16 == y % 256 && y >> 8u16 == y / 256) by (bit_vector);` | ✗ postcondition `(c.y & 0xFFu16) as u8 == v % 256` · ✗ postcondition `(c.y >> 8u16) as u8 == v / 256` · ✘ `clip(u8, old(c).y >> 8) == old(v) / 256` |

**In the exercise.** At the clock that brings `count` to 32, the multiplier's `mplier` is
`b >> 32u32`, which is 0; the product still to add is 0 only after R2; then `acc` is `a * b`, and
MUL and MULHU read its halves as R3 does at 32 bits (W1 is the whole pattern). The divider's latch
is M138's last step. Two other products with a zero factor need no R2 step (measured on the
solution, stable over 8 solver seeds): in the start branch the loaded `q` is the literal 0 in
`q * b`, and in REMU's `b == 0` case `b == 0` is the branch's own condition in `q * b + r`.

### The step lemma and the induction

**R4 · a lemma call inside one branch** of an `if` changes the **context** of that branch only.
A step lemma branches the way the tick does (busy, or not busy with go) and calls, in each branch,
the lemma for that case. Before the `if`, nothing is known about the next state. Placeholders:
`Sh` (a go/ready unit that shifts left for 4 clocks), its invariant `sh_inv` and the one-case
lemmas `sh_busy`, `sh_load`, all given in the guide.

| Experiment | Verifier |
|---|---|
| probe `assert(sh_inv(stick(s, c)));` | ✗ unknown |
| off R4 `sh_busy(s, c);` | ✗ postcondition `sh_inv(stick(s, c))` · ✘ `stick(old(s), old(c)).w == clip(u16, stick(old(s), old(c)).n) << clip(u16, stick(old(s), old(c)).k)` · ✘ `stick(old(s), old(c)).out == clip(u16, stick(old(s), old(c)).n) << 4` |
| off R4 `sh_load(s, c);` | ✗ postcondition `sh_inv(stick(s, c))` · ✘ `stick(old(s), old(c)).w == clip(u16, stick(old(s), old(c)).n) << clip(u16, stick(old(s), old(c)).k)` |

**R5 · induction over an input sequence.** `srun` peels the **last** command, so the proof does
too: `decreases cs.len()`, the call on `cs.drop_last()` puts the invariant of the state before the
last clock in the **context**, and the step lemma moves it across that clock. The base case
`cs.len() == 0` is the reset state, which Verus checks by unfolding. Placeholders: `srun`,
`Cmd`, the R4 step lemma.

| Experiment | Verifier |
|---|---|
| off R5 `r5_run(cs.drop_last());` | ✗ precondition `r4_step(srun(cs.drop_last()), cs.last());` · ✘ `tmp%.w == clip(u16, tmp%.n) << clip(u16, tmp%.k)` |
| off R5 `r4_step(srun(cs.drop_last()), cs.last());` | ✗ postcondition `sh_inv(srun(cs))` · ✘ `srun(old(cs)).w == clip(u16, srun(old(cs)).n) << clip(u16, srun(old(cs)).k)` |

**W2 · R5 + R1:** what every reachable `Sh` state promises. One call to the induction lemma puts
`sh_inv(srun(cs))` in the context; the control conjunct gives the stability clause (a ready unit
is not busy, so a tick with go low returns it unchanged) and the latched-output conjunct the other.

| Experiment | Verifier |
|---|---|
| off W2 `r5_run(cs);` | ✗ postcondition `srun(cs).ready ==> srun(cs).out == (srun(cs).n as u16) << 4u16` · ✗ postcondition `srun(cs).ready && !c.go ==> stick(srun(cs), c) == srun(cs)` · ✘ `stick(srun(old(cs)), old(c)) == srun(old(cs))` |

**In the exercise.** `step_inv` is R4 with three cases: busy and `is_mul(s.op)`, busy and not, and
start when not busy. The start branch has no lemma to call unless you write one: it needs the
loaded registers to be the datapaths at count 0 (shifts by 0 and by 32, and `lemma2_to64`).
`run_inv` is R5, and `unit_correct` is W2's one call.

## Part 3 · `output_stable`

Statement: a done unit whose start input is low keeps its whole state: `tick(run(inps), inp)`
equals `run(inps)`, field by field. This is W2's stability clause: one call to `run_inv`, and
the control conjunct (done excludes busy) does the rest.

## Traps

- **`true` is an inductive invariant.** Every milestone verifies with it, and only the theorems
  fail. A milestone that passes says nothing until `inv` is strong enough for the theorems.
- **Guard the datapath conjuncts by the op group** (`is_mul(s.op)` or not, R1), and keep them
  about the busy unit: the registers of the other group are whatever the last start loaded.
- **The counter bound is needed twice:** the one-cycle lemmas need `count < 32` (the bit facts
  are about the next bit) and `unit_correct` states it.
- **A zero factor derived in the proof may not be multiplied out** (R2). `mplier == 0` at count 32
  is provable, yet `acc + mcand * mplier == a * b` does not give `acc == a * b` without the
  nonlinear_arith step. Not every zero factor needs it: the start branch's loaded `q` (the
  literal 0) and REMU's `b == 0` case verify without it.
- **The divide-by-zero conjunct is about the quotient, not the remainder.** With `b == 0` every
  trial subtraction succeeds, so every quotient bit so far is 1 (M138's `b == 0` conjunct), and
  that is what makes DIVU latch all ones. The remainder needs no extra fact: the division-so-far
  conjunct already pins it. Dropping the quotient fact, or writing a remainder fact in its place,
  gives "postcondition not satisfied" on div_path's `inv(tick(s, inp))`, with the `✘` on the
  latched-output part.
- **No struct field inside bit_vector** (M134 Traps): `t.acc` there is "unsupported for
  bit-vector". Name it with a `let`, and restate every relation it needs in the assert's
  `requires` (E111).
- **A `by (nonlinear_arith) requires P` whose P holds in one branch only** goes inside that
  branch: before the `if`, P is not known, and the assert fails with "requires not satisfied".
  The multiplier's two regroupings each take one shape of `mplier` (low bit 1 or 0).
- **`count` is a nat**, which bit_vector rejects. Cast it to a `let` of type u64 or u32 before a
  shift amount uses it, as M138 does with `(31 - s.i) as u64`.
- **The start branch is a base case.** The loaded registers satisfy the datapath conjuncts at
  count 0 only through bit_vector facts (a shift by 0, the divider's `>> 32u64` of the empty
  prefix) and `lemma2_to64` for `pow2(0)` (M136 Traps, M138 R1).
- **MULHU is `(a * b) / 0x1_0000_0000` in `m_spec`, `acc >> 32u64` in `out`.** The bridge from
  the shift to the division is what joins them (R3); the cast `as u32` then fits by itself.
- **The vstd lemmas, by full path** (no `use` needed): `vstd::arithmetic::power2::pow2(n)`;
  `vstd::arithmetic::power2::lemma2_to64()` gives `pow2(0)` to `pow2(32)`, and `pow2(64)`, as
  literals, which is all the bound on `q` needs across a cycle. vstd's `pow2` never unfolds by
  itself, but the count stays at most 32, so the solver matches `pow2` at the count and at the
  count plus 1 against those equations, value by value: no unfolding or monotonicity lemma is
  needed; `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x,
  d, q, r)` turns `x == q * d + r` and `0 <= r < d` into `q == x / d` and `r == x % d`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant conjunct per mode | `&&& s.busy && s.mode is Add3 ==> s.w == s.n + 3 * s.k` | R1 |
| a ready unit holds still | `&&& s.busy ==> !s.ready` | R1 |
| a latched output is right | `&&& s.ready ==> s.out == want(s.mode, s.n)` | R1 |
| a product with a derived zero factor | `assert(c.p * c.z == 0) by (nonlinear_arith) requires c.z == 0;` | R2 |
| the low half of a word | `assert(w & 0xFFu16 == w % 256) by (bit_vector);` | R3 |
| the high half of a word | `assert(w >> 8u16 == w / 256) by (bit_vector);` | R3 |
| a step lemma by cases | `if s.busy { sh_busy(s, c); } else if c.go { sh_load(s, c); }` | R4 |
| induction over the inputs | `decreases cs.len()`, then `r5_run(cs.drop_last()); r4_step(srun(cs.drop_last()), cs.last());` | R5 |
| a theorem about every reachable state | `r5_run(cs);` first | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
