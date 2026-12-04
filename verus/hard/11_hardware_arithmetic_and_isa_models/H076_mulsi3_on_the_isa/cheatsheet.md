# H076 · Verify libgcc's __mulsi3 on the ISA model: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn`, `requires`/`ensures`, structs, `enum` and `match`, `Seq`,
`spec fn`, `decreases`. E111 (`assert(..) by (bit_vector) requires ..;`, `let` names opaque inside
it), M132's R1, R4 and R5 (induction by a recursive `proof fn`; `by (nonlinear_arith) requires ..`;
stating the value of a factor) and M136 (a `run(s, k)` model; R1's bit_vector bridges; R3's product
written in the shape the goal uses). R2 here is M136 R1 again, all three bridges in one fact, and
R6 is M132 R5 again, on a measure. **New here:** proving a machine-code program on a spec ISA:
tracing a run one step count at a time, splitting a run (`run(s, a + b)`), a fixed point that
absorbs a data-dependent step count, a loop lemma that holds for every count above a bound, a
product with a factor reduced mod `2^32`, and `by (compute)`.

**The model.** The ISA is a named subset of RV32I (RISC-V Unprivileged ISA 20191213): ADDI, ADD,
ANDI, SLLI, SRLI, BEQ and BNE, already decoded into `enum Instr`, plus `Halt`, which steps to
itself and stands for `ret`. A state `St` holds `regs`, 32 `u32` words (`regs[r]` is register
`xr`), and `pc`, the **index** of the next instruction (not a byte address, so a branch offset
counts instructions). **x0 is hardwired**: `reg(regs, 0)` is 0 and `set_reg(regs, 0, v)` drops the
write. `wrap(x)` is `x mod 2^32` as a `u32`; `x << k` and `x >> k` shift left or right by `k`
places, losing the bits pushed past either end; `&` is bitwise AND. `step(p, s)` runs the
instruction `fetch(p, s.pc)` (Halt past the end of `p`), and `run(p, s, k)` runs `k` of them: the
`k`-th step is applied to the state after `k - 1`. `mulsi3()` is the
code of libgcc's `__mulsi3` with `a0..a3` = `x10..x13`:

| Index | Instruction | Meaning |
|---|---|---|
| 0 | `mv a2, a0` | a2 = a0 |
| 1 | `li a0, 0` | a0 = 0 |
| 2 | `L1: andi a3, a1, 1` | a3 = low bit of a1 |
| 3 | `beqz a3, L2` | if a3 == 0, go to 5 |
| 4 | `add a0, a0, a2` | a0 = a0 + a2 (mod 2^32) |
| 5 | `L2: srli a1, a1, 1` | a1 = a1 >> 1 |
| 6 | `slli a2, a2, 1` | a2 = a2 << 1 |
| 7 | `bnez a1, L1` | if a1 != 0, go to 2 |
| 8 | `ret` | Halt |

A round of the loop (indices 2..7) takes 6 steps when the low bit of `a1` is 1 and 5 when it is 0.
It is a do-while loop, so even `a1 == 0` runs one round. Each round halves `a1`, so there are at
most 32, and `bound() = 2 + 32 * 6 + 1` steps from index 0 always reach Halt, where the machine
then stays. The invariant is the shift-and-add one: `a0 + a2 * a1` stays `A * B` mod `2^32`, where
`A`, `B` are the starting `a0`, `a1`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H076` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: a lemma call (R3, R4), a product multiplied out (R5), a bridge (R2) |
| assertion failed, on a traced state `assert(run(..) == St { .. })` | the state after the previous count is not known, or one register in your struct is wrong | assert the previous count first (R1); check the register against the instruction table above |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from its own `requires`, or the fact is false at that width (`x << 1u8 == 2 * x`) | state the shift with the wrapped value (R2), or add the missing `requires` |
| precondition not satisfied (at a lemma call) | the caller does not know that lemma's `requires` for these arguments; the tree marks the one that fails | supply it: a base value (R6), a computed bound (R7), an earlier lemma's `ensures` |
| Resource limit (rlimit) exceeded | the solver gave up, for example after `reveal_with_fuel(run, 7)` on a whole round with no case split | trace the round one count at a time (R1), or split on the low bit first |
| struct literals are not allowed here; try surrounding the struct literal with parentheses | a struct literal right after `==` in an `ensures` clause (an `assert` takes it as is) | write `== (Lift { .. })` |
| mismatched types: expected `int`, found `nat` (before verification) | a sum of bare literals such as `low8(0 + 0)` is typed `nat`, and `low8` takes an `int` | give a literal its type: `low8(0int)` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `e as nat` as `clip(nat, e)`, a typed shift `x << 1u8` as `x << 1`, and
`old(a)` for a parameter `a` (a proof fn's parameters never change, so `old(a)` is just `a`).
`tmp%` stands for an argument of the call that failed. A failed equality of two structs is split
into one line per field.

---

## Part 1 · `mulsi3_correct`

Statement: from `pc == 0` with 32 registers, `bound()` steps of `mulsi3()` end at index 8 (Halt)
with `regs[10] == wrap(A * B)`, where `A`, `B` are the starting `regs[10]`, `regs[11]`. The five
milestones above it carry the proof: `run_add` and `halt_fixed` (facts about any run),
`one_iteration` (one round), `mac_step` (the invariant mod `2^32`) and `loop_lemma` (all rounds).

### Tracing the machine

**R1 · tracing a run one count at a time** changes the **context**. A recursive spec fn unfolds
one level per mention: `moves(p, l, k)` becomes `go(p, moves(p, l, k - 1))`, and that inner term
stays folded until a line mentions it. So assert the state after 0 steps, then the state after 1,
after 2, and so on, each as an explicit struct. Every assert unfolds one more level, and the solver
computes one command from the state the previous assert gave. The command at a literal index of a
`seq!` literal is known by itself (the probe). Placeholders: the guide's lift script `climb()` (Up,
then Back to command 0 while below floor 10, then Stop), a lift `l` at command 0 below floor 9.

| Experiment | Verifier |
|---|---|
| probe `assert(cmd(climb(), 1) == Cmd::Back { top: 10, to: 0 });` | ✓ known |
| off R1 `assert(moves(climb(), l, 0) == l);` | ✗ assertion `assert(moves(climb(), l, 1) == Lift { floor: l.floor + 1, at: 1 });` · ✘ `moves(climb(), l, 1).floor == l.floor + 1` |
| off R1 `assert(moves(climb(), l, 1) == Lift { floor: l.floor + 1, at: 1 });` | ✗ assertion `assert(moves(climb(), l, 2) == Lift { floor: l.floor + 1, at: 0 });` · ✘ `moves(climb(), l, 2).at == 0` |
| off R1 `assert(moves(climb(), l, 2) == Lift { floor: l.floor + 1, at: 0 });` | ✗ postcondition `moves(climb(), l, 3) == (Lift { floor: l.floor + 2, at: 1 }),` · ✘ `moves(climb(), old(l), 3).floor == old(l).floor + 2` |

Each missing count breaks the assert for the next one, and the last count before the
postcondition's breaks the postcondition: the chain has no gaps. The postcondition's own count
needs no assert, since it unfolds one level from the last one. In the exercise a state has a `Seq`
field. Write it as the starting sequence with one `.update(r, v)` per register written so far, in
the same form `set_reg` produces, so the solver compares like with like.
`reveal_with_fuel(run, 7)` on the whole round instead (7 levels for a round of up to 6 steps)
unfolds every level at once. With no case split, every level goes through every branch of the step
function, and the solver runs out of resources. After a split on the low bit, fuel 7 verifies too.
The trace is still the route that names every state, so an error points at the one wrong count.

### Bit operations

**R2 · one bit_vector fact with three bridges** changes the **context**: `x & 1` is `x % 2`,
`x >> 1` is `x / 2`, and `x << 1` is the doubled value reduced mod `2^8` (the top bit is lost).
Outside bit_vector the three operators mean nothing (first probe). The left shift does not double
(second probe: false at 8 bits), so state it with the wrapped value. A non-recursive spec fn such
as `low8` may appear inside a bit_vector fact. Write `low8(2 * x)` and not a cast
`(2 * x) as u8`: bit_vector proves both, but only the `low8` form says "mod 256" outside it.
Placeholders: `x: u8`, `low8(e)` = `e mod 256` as a `u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(x >> 1u8 == x / 2);` | ✗ unknown |
| probe `assert(x << 1u8 == 2 * x) by (bit_vector);` | ✗ unknown |
| off R2 `assert(x & 1u8 == x % 2 && x >> 1u8 == x / 2 && x << 1u8 == low8(2 * x)) by (bit_vector);` | ✗ postcondition `x & 1u8 == x % 2,` · ✗ postcondition `x >> 1u8 == x / 2,` · ✘ `old(x) << 1 == low8(2 * old(x))` |

The second probe fails with "bitvector assertion not satisfied". In the exercise one such fact, on
the round's three registers, serves every traced state.

### Facts about runs

**R3 · induction on the step count** changes the **context**. Here the lemma is "a run of `k + 1`
commands is the first command, then `k` more". `moves` peels off the **last** command, so the
lemma for `k - 1` (the recursive call) gives the inner run, and one unfolding at each end closes the
step (the probe, before the call, is what the call supplies). The base case is R1 again:
`moves(p, l, 1)` unfolds to `go(p, moves(p, l, 0))`, and the run of 0 must be mentioned. Which
count to induct on depends on which end the definition peels: a lemma that splits a run after
`a` steps, then `b` more, inducts on `b`. Placeholders: any script `p`, lift `l`, count `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(moves(p, l, k) == moves(p, go(p, l), (k - 1) as nat));` | ✗ unknown |
| off R3 `r3_peel(p, l, (k - 1) as nat);` | ✗ postcondition `moves(p, l, k + 1) == moves(p, go(p, l), k),` · ✘ `moves(old(p), old(l), clip(nat, old(k) + 1)).floor == moves(old(p), go(old(p), old(l)), old(k)).floor` |
| off R3 `assert(moves(p, l, 0) == l);` | ✗ postcondition `moves(p, l, k + 1) == moves(p, go(p, l), k),` |

**R4 · a fixed point** changes the **context**: a lift on Stop is left as it is, so after any
number of further commands it is the same lift. One command is known by itself (the probe); `k` of
them need the lemma for `k - 1`. This is what absorbs a data-dependent step count: once a run
reaches the fixed point, any spare steps change nothing. Placeholders: a script `p` and a lift `l`
whose next command is Stop.

| Experiment | Verifier |
|---|---|
| probe `assert(go(p, l) == l);` | ✓ known |
| off R4 `r4_parked(p, l, (k - 1) as nat);` | ✗ postcondition `moves(p, l, k) == l,` · ✘ `moves(old(p), old(l), old(k)).floor == old(l).floor` |

### Arithmetic modulo 2^32

**R5 · a product with a wrapped factor** changes the **goal**. The solver does not see that
`low8(y) * z` and `y * z` agree mod 256. Write `low8(y)` as `y - 256 * q` with `q = y / 256` (for a
literal modulus the solver knows `y == 256 * (y / 256) + y % 256`) and multiply out with
`nonlinear_arith`. The multiple of 256 left over then vanishes by itself (second probe), and so does
a wrapped summand (first probe). Placeholders: `y z: int`, `low8` as in R2.

| Experiment | Verifier |
|---|---|
| probe `assert(low8(low8(y) + z) == low8(y + z));` | ✓ known |
| probe `assert((y * z - 256 * (z * y)) % 256 == (y * z) % 256);` | ✓ known |
| off R5 `assert(low8(y) * z == y * z - 256 * (q * z)) by (nonlinear_arith) requires low8(y) == y - 256 * q;` | ✗ postcondition `low8(low8(y) * z) == low8(y * z),` |

In the exercise the wrapped factor is the shifted register, and the rest of the invariant is a
product written in the shape the left side has (M136 R3), once per value of the low bit.

### The measure

**R6 · a recursive spec fn at a small argument** changes the **context** only one level down:
`pow3(1)` unfolds to `3 * pow3(0)` (the probe), and `pow3(0)` stays folded until a line mentions
it. So the case `j == 1` of a measure `x < pow3(j)` needs the base value stated. Placeholders:
`pow3(n)` = `3^n`, `x j: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(1) == 3 * pow3(0));` | ✓ known |
| off R6 `assert(pow3(0) == 1);` | ✗ postcondition `2 <= j,` |

**R7 · `assert(F) by (compute);`** changes the **goal**: Verus evaluates the closed term itself, to
any depth, instead of unfolding it one level for the solver (the probe). Afterwards `F` is known.
Placeholders: `pow3(21)`, a `u32` `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(21) == 10460353203);` | ✗ unknown |
| off R7 `assert(pow3(21) == 10460353203) by (compute);` | ✗ postcondition `x < pow3(21),` |

### Worked combinations

**W1 · R1 + R3 + R4:** from command 0 below floor 10, **every** count
`k >= 2 * (10 - floor)` ends parked at floor 10, command 2. The lemma takes `k` as a parameter with
a lower bound, so the exact count never has to be known: spare commands after the last round are
absorbed by Stop (R4). It is an induction on the floors left (`decreases 10 - l.floor`), not on `k`.
One round is two commands, peeled off the run with R3 twice (R1 says what they do). Then either
the lift reached floor 10 (parked, R4) or the lemma for one floor higher finishes.

| Experiment | Verifier |
|---|---|
| off W1 `r3_peel(p, l, (k - 1) as nat);` | ✗ postcondition `moves(climb(), l, k) == (Lift { floor: 10, at: 2 }),` · ✘ `moves(climb(), old(l), old(k)).floor == 10` |
| off W1 `r3_peel(p, l1, (k - 2) as nat);` | ✗ postcondition `moves(climb(), l, k) == (Lift { floor: 10, at: 2 }),` |
| off W1 `w1_climb(Lift { floor: l.floor + 1, at: 0 }, (k - 2) as nat);` | ✗ postcondition `moves(climb(), l, k) == (Lift { floor: 10, at: 2 }),` |
| off W1 `r4_parked(p, Lift { floor: 10, at: 2 }, (k - 2) as nat);` | ✗ postcondition `moves(climb(), l, k) == (Lift { floor: 10, at: 2 }),` · ✘ `moves(climb(), old(l), old(k)).at == 2` |

The exercise's loop lemma has the same plan, with three differences: a round is traced in its own
lemma, its length depends on a bit (so split the run with a lemma that splits at any count), and
the measure is a bound `a1 < pow2(j)` (R6) instead of a distance.

**W2 · R2 + R5:** a word doubled by a left shift, times a count, is `2 * y * z` mod 256. Bridge
the shift to `low8` (R2), then multiply out the wrapped factor (R5).

| Experiment | Verifier |
|---|---|
| off W2 `assert(y << 1u8 == low8(2 * y)) by (bit_vector);` | ✗ postcondition `low8((y << 1u8) * z) == low8(2 * y * z),` |
| off W2 `assert(low8(2 * y) * z == (2 * y) * z - 256 * (q * z)) by (nonlinear_arith) requires low8(2 * y) == 2 * y - 256 * q;` | ✗ postcondition `low8((y << 1u8) * z) == low8(2 * y * z),` |

## Traps

- **The run of 0 steps must be mentioned.** `run` peels off the last step, so the trace starts with
  the state after 0 steps (R1), and so does any base case that unfolds `run` at 1 (R3).
- **Fuel on a whole round needs the case split.** `reveal_with_fuel(run, 7)` with no split on the
  low bit runs out of resources. With the split it verifies; the trace, one assert per count,
  also verifies quickly and shows which count is wrong when one is (R1).
- **Split on the low bit before tracing.** When it is 0, the BEQ is taken and the ADD is skipped:
  the two cases have different states from count 2 on, and different lengths (6 and 5).
- **Induct on the count that `run` peels.** A lemma about `run(p, s, a + b)` inducts on `b` (R3).
- **The loop lemma must hold for every large enough count.** Rounds take 5 or 6 steps, so no
  formula gives the exact count. Take `k` with `k >= 6 * j` and let Halt absorb the rest (R4, W1).
- **x0 reads as 0 through `reg`.** `li a0, 0` reads x0, and both branches compare with x0; no fact
  about `regs[0]` is needed.
- **State the shifted register with `wrap`, not a cast.** Both verify inside bit_vector, but only
  `wrap(2 * a2)` means "mod 2^32" outside it (R2).
- **A product with a wrapped factor needs `nonlinear_arith`** (R5). A wrapped summand does not.
- **The base value of the measure.** At `j == 1` the bound `a1 < pow2(1)` unfolds to
  `2 * pow2(0)`, and `pow2(0)` must be mentioned for the recursive call's `1 <= j` (R6).
- **`pow2(32)` is a number only by `compute`** (R7). Ordinary unfolding goes one level per mention.
- **A struct literal after `==` in an `ensures` needs parentheses**: `== (St { .. })`. In an
  `assert` it does not.
- **Literals passed to `wrap` may need a suffix.** `wrap(0 + 0)` is a type error (`nat` for
  `int`); write `wrap(0int)`.
- **Not needed:** a fact that the round's count `(5 + a1 % 2) as nat` is 6 or 5 in a branch, or
  simplifying `wrap(0 + ..)` after `li a0, 0`: the solver does each by itself. Nor a fact
  `j >= 2` before the recursive call: once `pow2(0) == 1` is mentioned (the trap above), it
  follows from `a1 < pow2(j)` and `a1 / 2 != 0`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a run, one count at a time | `assert(moves(p, l, 0) == l);` then `assert(moves(p, l, 1) == Lift { .. });` … | R1 |
| the command at a literal index | nothing: `cmd(climb(), 1)` is known | R1 |
| `& 1`, `>> 1`, `<< 1` as arithmetic | `assert(x & 1u8 == x % 2 && x >> 1u8 == x / 2 && x << 1u8 == low8(2 * x)) by (bit_vector);` | R2 |
| a fact about every count | `decreases k` and, where `k > 0`, `lemma(.., (k - 1) as nat);` | R3 |
| the base case of such a lemma | mention the run of 0: `assert(moves(p, l, 0) == l);` | R3 |
| spare steps change nothing | a lemma: a state on Stop is fixed for any count | R4 |
| a product with a wrapped factor | `assert(low8(y) * z == y * z - 256 * (q * z)) by (nonlinear_arith) requires low8(y) == y - 256 * q;` | R5 |
| a measure's base value | `assert(pow3(0) == 1);` | R6 |
| a closed recursive term as a number | `assert(pow3(21) == 10460353203) by (compute);` | R7 |
| every count above a bound | parameter `k` with `requires k >= c * d`, `decreases d` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
