# M136 · Shift-and-add multiplier: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn`, `requires`/`ensures`, structs, `u16`/`u32`/`u64`,
`spec fn`. E111 (`assert(..) by (bit_vector) requires ..;`, `let` names opaque inside it), M132's
R1 and R4 (induction by a recursive `proof fn`; `by (nonlinear_arith) requires ..`) and M134's R1
and R2 (the clocked model `run(st, k)` with induction over cycles; bit_vector facts with a
variable shift amount). R2 and R5 below recall those two on this problem's shapes. **New here:**
bridging `&`, `>>`, `<<` to `+` and `*`, a register shape that one more shift carries forward, an
invariant with a product (`acc` plus the product still to add), and the bound that makes a
narrowing `as u64` in the model exact.

**The model (as in M134).** The datapath is a struct of registers and a spec fn
`cycle(s) -> s`, one clock, both given in the spec and not to be changed. `run(s, k)` is the
state after `k` clocks, built as `cycle(run(s, k - 1))`, and `init(..)` the state before the
first. The theorem is about `run(init(..), 32)`.

Here the registers of `struct Mul` are `acc: u64` (the running sum), `mcand: u64` (the
multiplicand `a`, widened), `mplier: u32` (the multiplier `b`) and `i: u32` (the cycle count). One
clock adds `mcand` to `acc` when the low bit of `mplier` is 1 (`mplier & 1u32 == 1u32`), then shifts
`mcand` left one place (`<<`: every bit moves up one, the top bit is lost), shifts `mplier` right
one place (`>>`: every bit moves down one, the low bit is lost) and adds 1 to `i`. After `k`
clocks, `mcand` is `a` times `2^k` and `mplier` is `b` with its `k` low bits gone, so the product
still to add, `mcand * mplier`, plus `acc` stays `a * b`. After 32 clocks `mplier` is 0. The cast in
`(s.acc + s.mcand) as u64` is not truncation: in spec code, a cast whose value does not fit is some
unknown `u64` (R4), so the model says nothing about a sum past `2^64 - 1`. The sum never gets
there, and proving that is part of the work.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M136` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: a bridge (R1, R2), a product (R3), a bound (R4), an induction call (R5) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a bound or a wire is missing, or the fact is false at that width (`x << 1u16 == 2 * x` with the top bit set) | restate the missing `requires`, or guard the fact (R1, R2) |
| requires not satisfied (on a `by (bit_vector)` or `by (nonlinear_arith)` `requires`) | that hypothesis is not known at that point | prove it first: for `mp == 2 * h + 1`, the low-bit bridge (R1) |
| precondition not satisfied (at a lemma call) | the caller does not know the lemma's `requires` for those arguments | call the lemma that supplies them first: in an induction step, the lemma itself at `k - 1` (R5) |
| assertion failed | the asserted fact is not known there; outside bit_vector, `>>`, `&` and `<<` mean nothing | state the fact by bit_vector (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as u64` as `clip(u64, x)` and `x as nat` as `clip(nat, x)`, a typed
shift `x << 1u64` as `x << 1`, and `old(a)` for a parameter `a` (a proof fn's parameters never
change, so `old(a)` is just `a`). A spec fn such as `regs(..)` is expanded into its `&&&` parts, each
with its own mark.

---

## Part 1 · `mul_correct`

Statement: for all 32-bit `a`, `b`, the accumulator after 32 clocks from `init(a, b)` is `a * b`.

### Bit operations as arithmetic

**R1 · a bit_vector bridge** changes the **context**. Outside bit_vector, `x >> 1u16`, `x & 1u16`
and `x << 1u16` have no arithmetic meaning: not even `x >> 0u16 == x` is known (R2's probe). A
bit_vector fact that relates them to `+` and `*` hands their meaning to the ordinary solver. A fact
that holds in one case only is guarded, `A ==> F`, and can then be stated before the case split.
Placeholders: `x: u16`, odd (`x & 1u16 == 1u16`).

| Experiment | Verifier |
|---|---|
| probe `assert(x == 2 * (x >> 1u16) + 1);` | ✗ unknown |
| probe `assert(x << 1u16 == 2 * x) by (bit_vector);` | ✗ unknown |
| probe `assert(x < 0x8000 ==> x << 1u16 == 2 * x) by (bit_vector);` | ✓ known |
| off R1 `assert(x & 1u16 == 1u16 ==> x == 2 * (x >> 1u16) + 1) by (bit_vector);` | ✗ postcondition `x == 2 * (x >> 1u16) + 1,` |

The first probe goes to the ordinary solver ("assertion failed"). The second is false at 16 bits,
"bitvector assertion not satisfied": a left shift loses the top bit, so it doubles only below
`2^15`, as the third probe says. Spec `2 * x` is an `int`, even inside bit_vector.

**R2 · a bit_vector fact with a variable shift amount** changes the **context**: it says what a
register looks like after `k` clocks, for every `k` at once. The bound on `k` goes in the
`requires` (E111): at `k == 0xFFFF`, `(k + 1) as u16` wraps to 0 and the fact is false. A cast
inside the fact is fine. Placeholders: `x: u16`, `k: u16` with `k < 16`.

| Experiment | Verifier |
|---|---|
| probe `assert((x >> k) >> 1u16 == x >> ((k + 1) as u16)) by (bit_vector);` | ✗ unknown |
| probe `assert(x >> 0u16 == x);` | ✗ unknown |
| probe `assert(((x as u32) << (k as u32)) < 0x8000_0000u32) by (bit_vector) requires k < 16;` | ✓ known |
| off R2 `assert((x >> k) >> 1u16 == x >> ((k + 1) as u16)) by (bit_vector) requires k < 16;` | ✗ postcondition `(x >> k) >> 1u16 == x >> ((k + 1) as u16),` |

The third probe is a bound that comes from a shape: a 16-bit word shifted left fewer than 16 places
into 32 bits keeps its top bit clear, so one more left shift doubles it (R1). The exercise needs the
same pair, one bit_vector assert for the doubling and the new shape together.

### Products

**R3 · `by (nonlinear_arith) requires ..`** changes the **context**: it multiplies out a product
from its own `requires` (M132 R4), and the result is known afterwards. The ordinary solver does not, and it does not even regroup a constant
factor: `2 * (p * h)` and `(2 * p) * h` are different terms to it (second probe). So write the fact
in the shape the goal uses. Placeholders: `p q h: nat` with `q == 3 * h + 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * q == 2 * p + (3 * p) * h);` | ✗ unknown |
| probe `assert(2 * (p * h) == (2 * p) * h);` | ✗ unknown |
| off R3 `assert(p * q == 2 * p + (3 * p) * h) by (nonlinear_arith) requires q == 3 * h + 2;` | ✗ postcondition `p * q == 2 * p + (3 * p) * h,` |

**R4 · a bound for a narrowing cast** changes the **context**. In spec code `(e) as u32` equals `e`
only where `e` is known to fit; otherwise its value is unknown. For a product of machine integers,
`by (nonlinear_arith)` with no `requires` proves the bound, because it knows each machine-typed
variable's range (`x: u16` gives `x < 2^16`). The ordinary solver does not multiply bounds.
Placeholders: `x y: u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * y <= 0xFFFF_FFFF);` | ✗ unknown |
| off R4 `assert(x * y <= 0xFFFF_FFFF) by (nonlinear_arith);` | ✗ postcondition `(x * y) as u32 == x * y,` |

In the exercise the cast is the `as u64` in `cycle`, `(s.acc + s.mcand) as u64`: the bound on `a * b`, with the
invariant, shows the sum fits whenever the addition happens.

### Induction over clock cycles

**R5 · a lemma that calls itself at `k - 1`** changes the **context**. `steps(c, k)` unfolds one
level by itself: it is `tick(steps(c, k - 1))` (first probe). What `steps(c, k - 1)` is needs the
lemma for `k - 1` (second probe, before the call). `decreases k` makes the call legal.
Placeholders: the guide's counter `Clk { t, d }`, `tick` adds 1 to `t` and 3 to `d`, `steps(c, k)`
and `zero()` play the roles of `run` and `init`.

| Experiment | Verifier |
|---|---|
| probe `assert(steps(zero(), k) == tick(steps(zero(), (k - 1) as nat)));` | ✓ known |
| probe `assert(steps(zero(), (k - 1) as nat).d == 3 * (k - 1));` | ✗ unknown |
| off R5 `r5_count((k - 1) as nat);` | ✗ postcondition `steps(zero(), k).t == k,` · ✗ postcondition `steps(zero(), k).d == 3 * k,` · ✘ `steps(zero(), old(k)).t == old(k)` · ✘ `steps(zero(), old(k)).d == clip(nat, 3 * old(k))` |

In the exercise the step is two calls: the lemma at `k - 1`, then the one-cycle lemma on the state
after `k - 1` cycles. The induction lemma must also say that the state's `i` is `k`, or the
one-cycle lemma's `s.i < 32` cannot be shown.

### Worked combinations

**W1 · R5 + R2:** a 16-bit register that only shifts right. Its shape after `k` clocks,
`x == x0 >> n` with `n == k`, by induction on `k`. Step: the hypothesis for `k - 1` (R5), then one
bit_vector fact that carries the shape one clock further (R2), guarded (R1) because `n < 16` comes
from the hypothesis. Base: `x0 >> 0u16 == x0`, which also needs bit_vector.

| Experiment | Verifier |
|---|---|
| off W1 `w1_shifter(x0, m);` | ✗ postcondition `shifts(start(x0), k).n == k,` · ✗ postcondition `shifts(start(x0), k).x == x0 >> shifts(start(x0), k).n,` · ✘ `shifts(start(old(x0)), old(k)).n == old(k)` |
| off W1 `assert(n < 16 ==> (x0 >> n) >> 1u16 == x0 >> ((n + 1) as u16)) by (bit_vector);` | ✗ postcondition `shifts(start(x0), k).x == x0 >> shifts(start(x0), k).n,` |
| off W1 `assert(x0 >> 0u16 == x0) by (bit_vector);` | ✗ postcondition `shifts(start(x0), k).x == x0 >> shifts(start(x0), k).n,` |

**W2 · R1 + R3 + R4:** for an odd `x: u16`, `2 * ((x >> 1) * y) + y` is `x * y` and fits a `u32`.
Bridge the low bit (R1), multiply out (R3; here the bridged form `2 * h + 1` is written in the fact
itself, so it needs no `requires`), bound the product (R4).

| Experiment | Verifier |
|---|---|
| off W2 `assert(x & 1u16 == 1u16 ==> x == 2 * h + 1) by (bit_vector) requires h == x >> 1u16;` | ✗ postcondition `(2 * ((x >> 1u16) * y) + y) as u32 == x * y,` |
| off W2 `assert((2 * h + 1) * y == 2 * (h * y) + y) by (nonlinear_arith);` | ✗ postcondition `(2 * ((x >> 1u16) * y) + y) as u32 == x * y,` |
| off W2 `assert(x * y <= 0xFFFF_FFFF) by (nonlinear_arith);` | ✗ postcondition `(2 * ((x >> 1u16) * y) + y) as u32 == x * y,` |

The exercise's one-cycle lemma is W2's three moves on the multiplier's low bit, for both values of
that bit, plus W1's shape facts for both shifting registers. The induction lemma is W1's shape.

## Traps

- **Write the product in the new state's shape** (R3). The next state's product is the new
  `mcand`, twice the old, times `h`. Multiplied out as `old + 2 * (old * h)`, the fact verifies,
  but the regs clause at `cycle(s)` still fails: the ordinary solver does not turn
  `2 * (p * h)` into `(2 * p) * h`.
- **A shift by 0 means nothing outside bit_vector.** The base case's shapes (`(a as u64) << 0u64`,
  `b >> 0u32`) need a bit_vector assert, like W1's base.
- **The shape bounds the doubling.** `mcand << 1u64` doubles only below `2^63`. That bound is not
  a separate invariant: from the shape and `i < 32`, the bit-vector solver proves it in the same
  assert as the doubling (R1, R2).
- **The no-wrap fact is the one-cycle lemma's job.** Without `a * b <= u64::MAX` the verifier
  cannot read `(s.acc + s.mcand) as u64` as the plain sum (R4), and the regs clause at `cycle(s)`
  fails.
- **`b >> 32u32` is fine in spec code.** An exec `b >> 32u32` fails ("possible bit shift
  underflow/overflow"), but in spec code the bit-vector solver proves `b >> 32u32 == 0u32`, which is
  the last step of `mul_correct`.
- **The induction lemma must give `run(init(a, b), k).i == k`.** The shapes are stated with the
  register `i`, and the one-cycle lemma requires `s.i < 32`.
- **The bit-vector solver sees only its own `requires`** (E111). Registers named with `let` must be
  restated there back to `a`, `b` and `i`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bridge the low bit and a right shift | `assert(x & 1u16 == 1u16 ==> x == 2 * (x >> 1u16) + 1) by (bit_vector);` | R1 |
| a left shift that doubles | `assert(x < 0x8000 ==> x << 1u16 == 2 * x) by (bit_vector);` | R1 |
| a register's shape one clock later | `assert((x >> k) >> 1u16 == x >> ((k + 1) as u16)) by (bit_vector) requires k < 16;` | R2 |
| a shifted, widened word stays in range | `assert(((x as u32) << (k as u32)) < 0x8000_0000u32) by (bit_vector) requires k < 16;` | R2 |
| multiply out a product, in the goal's shape | `assert(p * q == 2 * p + (3 * p) * h) by (nonlinear_arith) requires q == 3 * h + 2;` | R3 |
| a product of machine integers fits | `assert(x * y <= 0xFFFF_FFFF) by (nonlinear_arith);` | R4 |
| induction over clock cycles | `decreases k` and, where `k > 0`, `lemma((k - 1) as nat);` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
