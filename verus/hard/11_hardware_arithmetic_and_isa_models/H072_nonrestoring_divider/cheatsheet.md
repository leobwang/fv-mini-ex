# H072 · Non-restoring divider: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R7 and R8
share `r7_r8_lazy`). Toggle its step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn`, `requires`/`ensures`, `while` loops with invariants
and `decreases`, structs, `spec fn`, `u16`/`u32`/`i64` and casts. Loop isolation (M037 R3: the
`requires` are not known inside a loop), E111 (`assert(..) by (bit_vector) requires ..;`, `let`
names opaque inside it) and M138 (a clocked datapath proved by an invariant, a one-cycle lemma and
an induction over `run`). **New here:** an invariant stated through a corrected value instead of
the register itself, a register that is a signed, non-canonical representation, a zero product
that the solver does not see, and an exec loop on an `i64` register that follows a spec machine
over `int`.

**The model (this topic's convention for a datapath).** A datapath is a frozen struct of
registers and a frozen spec fn `cycle(s) -> s`, one clock. `run(s, k)` is the state after `k`
clocks, built as `cycle(run(s, k - 1))`, and `init(..)` the state before the first. Theorems are
about `run(init(..), N)` for a fixed `N`; an exec implementation is specified as
`== run(init(..), N).field`, never as the arithmetic answer.

Here `struct NrDiv` holds the dividend `n` and divisor `d` (`u32`, never changed), the partial
remainder `r` (an `int`), the quotient `q` (a `nat`) and the cycle count `i`. A restoring divider
(M138) computes `2 * r + bit`, subtracts `d`, and adds `d` back when the result is negative, so its
remainder always lies in `[0, d)`. A non-restoring divider skips the add-back: it keeps the
negative value and makes up for it on the next cycle by adding `d` instead of subtracting it.
Its `r` therefore lies in `[-d, d)`, and a negative `r` stands for `r + d`. One fix-up after the
last cycle (`corrected`) adds that `d`. The quotient bit is the sign of the new `r`, and it equals
the restoring divider's bit. Spoken as hardware: one adder/subtractor per cycle, chosen by the
sign bit, and no restore cycle.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H072` checks that.
To try a SKELETON checkpoint, copy `problem.rs` or your solution and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: a bridge (R2), a product (R3), a lemma call (R5, R6, R8) |
| postcondition not satisfied, with every part ✔ in the tree | the parts were proved one by one, but not the whole: usually a product hidden in it, such as `0 * x` (W2) | assert the hidden fact by itself |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a relation between the names is missing | restate it in the `requires` (R2) |
| precondition not satisfied (at a lemma call) | the caller does not know the lemma's `requires` for those arguments | call the lemma that supplies them first (W2, W3), or restate the fact in the loop invariant |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound from a lemma called in a `proof { }` block before it (R8) |
| invariant not satisfied at end of loop body | one pass of the body does not give the invariant back | the companion invariant that pins the other registers (R7) |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose value is unknown, because nothing bounds its argument | a bound before the cast (R8, after the loop) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as u16` as `clip(u16, x)`, a typed shift `x >> 1u16` as `x >> 1`, and
`old(a)` for a parameter `a` (a proof fn's parameters never change, so `old(a)` is just `a`).
`tmp%` and `tmp%%` are Verus's names for subterms. A spec fn such as `linv(..)` is expanded into
its `&&&` parts, each with its own mark.

---

## Part 1 · `nr_correct`

Statement: for every dividend `n` and divisor `d != 0`, after 32 cycles from `init(n, d)` the
quotient register is `n / d` and the corrected remainder is `n % d`. The milestones `inv`, `nr_step`
and `nr_run` carry the proof.

### Powers of two, bits and products

**R1 · `vstd::arithmetic::power2::lemma2_to64();`** changes the **context**. vstd's `pow2(e)` is
`2^e`, but the verifier knows nothing about it by default, not even `pow2(0) == 1`. The call adds
the literal values `pow2(0) == 1`, …, `pow2(32)`, and `pow2(64)` (33..63 are in
`lemma2_to64_rest`). For a bounded exponent the verifier then gets
`pow2(t + 1) == 2 * pow2(t)` and bounds on `pow2(t)` by trying the values of `t`, one per
literal. With `t < 32` that is 32 cases, and it verifies in under a second: no general lemma
about `pow2` is needed. Write `pow2` by its full path: the problem imports only the prelude.
Placeholders: `t: nat` with `t < 32`.

| Experiment | Verifier |
|---|---|
| probe `assert(vstd::arithmetic::power2::pow2(0) == 1);` | ✗ unknown |
| off R1 `vstd::arithmetic::power2::lemma2_to64();` | ✗ postcondition `vstd::arithmetic::power2::pow2(t) <= 0x8000_0000` · ✗ postcondition `vstd::arithmetic::power2::pow2(t + 1) == 2 * vstd::arithmetic::power2::pow2(t)` · ✘ `pow2(old(t)) <= 2147483648` |

**R2 · machine-integer names for a nat shift amount** change the **goal**. `by (bit_vector)` takes
only fixed-width integers, so a `nat` such as `t` cannot appear in the fact. Name each shift amount
(`let a = t as u16;`), and give the relation between the names in the assert's `requires`: the
bit-vector solver sees nothing else (E111). The fact is proved about `a` and `b`, and is then known
about the casts in the `ensures`. Outside bit_vector a shift means nothing, not even a shift by 0
(first probe) or by 1 (third probe: `>> 1` is not `/ 2`). So state the fact in the **arithmetic
form** the proof will use: bit_vector accepts spec `2 * (..) + ..` on the shifted values, and the
result is then usable by the ordinary arithmetic directly. No bound on `x` is needed in the
`requires`: with `b >= 1`, `2 * (x >> b) + 1` fits the width. The shift-only form
`(x >> a) >> 1u16 == x >> b` verifies too, but it leaves `>> 1` to be bridged by another
bit_vector fact. Placeholders: `x: u16`, `t: nat` with `t < 15`.

| Experiment | Verifier |
|---|---|
| probe `assert(x >> 0u16 == x);` | ✗ unknown |
| probe `assert(x >> 0u16 == x) by (bit_vector);` | ✓ known |
| probe `assert((x >> a) >> 1u16 == (x >> a) / 2);` | ✗ unknown |
| probe `assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u16) && (x >> a) & 1u16 <= 1) by (bit_vector);` | ✗ unknown |
| off R2 `assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u16) && (x >> a) & 1u16 <= 1) by (bit_vector) requires b == a + 1, a < 15;` | ✗ postcondition `(x >> (t as u16)) & 1u16 <= 1` · ✗ postcondition `x >> (t as u16) == 2 * (x >> ((t + 1) as u16)) + ((x >> (t as u16)) & 1u16)` · ✘ `old(x) >> clip(u16, old(t)) & 1 <= 1` |

The fourth probe is the same fact with no `requires`: "bitvector assertion not satisfied", since
nothing tells the bit-vector solver that `b` is `a + 1`.

**R3 · `assert(F) by (nonlinear_arith);`** changes the **goal**: `F` is proved by a solver that
multiplies out products. The ordinary arithmetic does not distribute a product of two unknowns.
Placeholders: `k w: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert((k + 3) * w == k * w + 3 * w);` | ✗ unknown |
| off R3 `assert((k + 3) * w == k * w + 3 * w) by (nonlinear_arith);` | ✗ postcondition `(k + 3) * w == k * w + 3 * w` |

### A register that stands for another value

**R4 · a bound on the reading**, `0 <= norm(v, m) < m`, changes the **context**. A lazy-wrap
register `v` lies in `[-m, m)` and stands for its reading `norm(v, m)`: `v + m` when `v` is
negative, else `v`. The bound on the reading bounds the register on both sides, `-m <= v < m`,
because the verifier splits `norm`'s `if` by itself. The reading also makes a sign-dependent
update uniform: "add `a`, and subtract `m` only when `v` was nonnegative" is the reading plus
`a - m` in both branches (second probe, which needs no bound). So an invariant about such a
register is stated through its reading: the register itself follows no simple law.
Placeholders: `v m a: int`.

| Experiment | Verifier |
|---|---|
| off R4 `0 <= norm(v, m) < m,` | ✗ postcondition `-m <= v < m` |
| probe `assert(0 <= v);` | ✗ unknown |
| probe `assert((if v >= 0 { v + a - m } else { v + a }) == norm(v, m) + a - m);` | ✓ known |

### Induction over clock cycles

**R5 · a lemma that calls itself at `k - 1`** changes the **context**. `lrun(s, k)` unfolds one
level by itself, to `ltick(lrun(s, k - 1))` (first probe), but what `lrun(s, k - 1)` is needs the
lemma for `k - 1` (second probe, before the call). `decreases k` makes the call legal.
Placeholders: the guide's lazy-wrap tick counter `Lz { m, a, v, w, c }`: each tick adds `a` to
`v` and subtracts `m` when the old `v` was nonnegative; `w` counts the ticks after which `v` is
nonnegative, `c` all ticks. `ltick`, `lrun` and `lstart` play the roles of `cycle`, `run` and
`init`.

| Experiment | Verifier |
|---|---|
| probe `assert(lrun(lstart(m, a), k) == ltick(lrun(lstart(m, a), (k - 1) as nat)));` | ✓ known |
| probe `assert(lrun(lstart(m, a), (k - 1) as nat).c == k - 1);` | ✗ unknown |
| off R5 `r5_count(m, a, (k - 1) as nat);` | ✗ postcondition `lrun(lstart(m, a), k).m == m` · ✗ postcondition `lrun(lstart(m, a), k).w <= k` · ✘ `lrun(lstart(old(m), old(a)), old(k)).c == old(k)` |

The lemma also says that `m` and `a` are unchanged and that `c == k`. In the exercise the same
holds for `n`, `d` and `i`: the one-cycle lemma's `s.i < 32` and the exec loop (R8) need them.

### Reading off a quotient and a remainder

**R6 · `lemma_fundamental_div_mod_converse(x, d, q, r)`** (in `vstd::arithmetic::div_mod`)
changes the **context**. Division by a variable is nearly unknown to the verifier. The lemma
requires `d != 0`, `0 <= r < d` and `x == q * d + r`, and ensures `q == x / d` and `r == x % d`.
Placeholders: an address `x` that is page `p` of a memory with pages of `size` bytes, at offset
`off < size`.

| Experiment | Verifier |
|---|---|
| probe `assert(x / size == p);` | ✗ unknown |
| off R6 `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x as int, size as int, p as int, off as int);` | ✗ postcondition `x % size == off` · ✗ postcondition `x / size == p` · ✘ `old(x) / old(size) == old(p)` |

### Worked combinations

The lazy-wrap tick counter divides too: after `k` ticks it has added `k * a`, `w` counts the
whole `m`s taken out, and the reading is what is left. Its invariant `linv(s)` (a guide object)
says so: `w * m + norm(v, m) == c * a`, and the reading lies in `[0, m)`.

**W1 · R4 + R3:** one tick keeps `linv`. In both branches the new `v` is the reading plus `a - m`
(R4), so the verifier finds the new reading and the new `w` by itself. It cannot do the two
products the tick creates, `(w + 1) * m` and `(c + 1) * a`: multiply them out (R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert((s.w + 1) * s.m == s.w * s.m + s.m) by (nonlinear_arith);` | ✗ postcondition `linv(ltick(s))` · ✘ `ltick(old(s)).w * ltick(old(s)).m + norm(ltick(old(s)).v, ltick(old(s)).m) == ltick(old(s)).c * ltick(old(s)).a` |
| off W1 `assert((s.c + 1) * s.a == s.c * s.a + s.a) by (nonlinear_arith);` | ✗ postcondition `linv(ltick(s))` · ✘ `ltick(old(s)).w * ltick(old(s)).m + norm(ltick(old(s)).v, ltick(old(s)).m) == ltick(old(s)).c * ltick(old(s)).a` |

**W2 · R5 + W1:** `linv` after `k` ticks. Step: the lemma at `k - 1`, then the one-tick lemma on
the state after `k - 1` ticks. Base: `w` is 0 at `lstart(m, a)`, but `w * m` is a product of two
terms, which the solver leaves alone even when one is 0 (R3). Assert that it is 0. Without it
the tree marks every part of `linv` ✔ and the whole ✘.

| Experiment | Verifier |
|---|---|
| off W2 `assert(lstart(m, a).w * lstart(m, a).m == 0);` | ✗ postcondition `linv(lrun(lstart(m, a), k))` |
| off W2 `w2_run(m, a, (k - 1) as nat);` | ✗ precondition `w1_tick(lrun(lstart(m, a), (k - 1) as nat));` · ✗ postcondition `lrun(lstart(m, a), k).m == m` · ✘ `linv(tmp%)` |
| off W2 `w1_tick(lrun(lstart(m, a), (k - 1) as nat));` | ✗ postcondition `linv(lrun(lstart(m, a), k))` · ✘ `linv(lrun(lstart(old(m), old(a)), old(k)))` |

**W3 · W2 + R6:** after `k` ticks, `w == (k * a) / m` and the reading is `(k * a) % m`. The
remainder is the reading, not `v`. `linv` at `k` gives the converse's three `requires`.

| Experiment | Verifier |
|---|---|
| off W3 `w2_run(m, a, k);` | ✗ precondition `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((k * a) as int, m as int, s.w as int, norm(s.v, m as int));` · ✘ `tmp% == tmp% * m + tmp%` |
| off W3 `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((k * a) as int, m as int, s.w as int, norm(s.v, m as int));` | ✗ postcondition `lrun(lstart(m, a), k).w == (k * a) / (m as int)` · ✗ postcondition `norm(lrun(lstart(m, a), k).v, m as int) == (k * a) % (m as int)` · ✘ `lrun(lstart(old(m), old(a)), old(k)).w == old(k) * old(a) / old(m)` |

The exercise is W1–W3 on the divider. The register `r` plays `v`, and `corrected` plays the
reading. Each cycle doubles before it adds, so the bits of `n` read so far play `c * a`, and the
one-cycle lemma also needs R2's bit fact and R1's powers of two.

## Part 2 · `divide`

Statement: an exec fn whose results are the quotient register and the corrected remainder after
32 cycles from `init(n, d)`, computed on an `i64` remainder register, with no overflow.

**R7 · an exec loop that follows the spec machine, field by field**, changes the **goal list**.
The exec register `v` is an `i64` and the spec's `v` an `int`, so `st == lrun(..)` cannot be
written. `v == lrun(..).v` can, and Verus compares the two as integers. One pass of the body must
then compute what one tick computes, and after the loop the negated guard fixes the count.
Without one of the two field invariants that register is unknown inside the loop: its overflow
check fails, and so does every invariant or result computed from it. Placeholders: the guide's exec counter `r7_r8_lazy(m, a, k)` with
`a < m`, `k <= 1000`, registers `v: i64`, `w: u32`, `c: u32`.

| Experiment | Verifier |
|---|---|
| off R7 `v == lrun(lstart(m, a), c as nat).v,` | ✗ overflow `let v1 = if v >= 0 { v + a as i64 - m as i64 } else { v + a as i64 };` · ✗ invariant maintained `w == lrun(lstart(m, a), c as nat).w,` · ✗ postcondition `res.1 == norm(lrun(lstart(m, a), k as nat).v, m as int)` · ✘ `v + clip(i64, a) < 9223372036854775808` |
| off R7 `w == lrun(lstart(m, a), c as nat).w,` | ✗ overflow `w = if v1 >= 0 { w + 1 } else { w };` · ✗ postcondition `res.0 == lrun(lstart(m, a), k as nat).w` · ✘ `w + 1 < 4294967296` |
| probe `assert(-(m as int) <= v < m);` | ✗ unknown |

**R8 · the lemma called in a `proof { }` block** changes the **context**. The invariant says only
that the registers are the machine's (the probe above). The lemma at `c` says which values those
are: `-m <= v < m` (R4) and `w <= c` for the exec overflow goals, and that `m` and `a` are still
the machine's, without which the tick's code and `ltick` differ. Called once more after the loop,
it bounds the reading, so the cast `as u16` keeps its value.

| Experiment | Verifier |
|---|---|
| off R8 `r5_count(m, a, c as nat);` | ✗ overflow `w = if v1 >= 0 { w + 1 } else { w };` · ✗ invariant maintained `v == lrun(lstart(m, a), c as nat).v,` · ✗ overflow `let v1 = if v >= 0 { v + a as i64 - m as i64 } else { v + a as i64 };` · ✘ `w + 1 < 4294967296` |
| off R8 `r5_count(m, a, k as nat);` | ✗ postcondition `res.1 == norm(lrun(lstart(m, a), k as nat).v, m as int)` · ✘ `res.1 == norm(lrun(lstart(old(m), old(a)), old(k)).v, old(m))` |

Without the call after the loop, Verus also prints "value may be out of range of the target type"
at the two casts. In the exercise the lemma is your `nr_run`, the overflow goals are `2 * r` and
`2 * q + 1` (the second needs `q < 2^i` and R1), and the cast is the corrected remainder's
`as u32`.

## Traps

- **An invariant about `r` itself is not kept** (R4). A negative `r` stands for `r + d`. State
  the division equation and the bound through `corrected(s)`, not `s.r`. With `s.r`, `nr_step`
  fails on the division conjunct.
- **The bound `0 <= corrected(s) < d` is not needed by `nr_step`.** The equation is kept without
  it. It is needed by the converse (R6) and by `divide`'s `i64` arithmetic (R4, R8). Leaving it
  out moves the failure there.
- **A product with a factor that is 0 is still a product** (W2). In `nr_run`'s base, `q * d` at
  `init(n, d)` is not known to be 0, and the tree marks every part of `inv` ✔ while the whole
  fails.
- **A shift means nothing outside bit_vector**, not even a shift by 0 or by 32 (R2's probe). The
  base needs `(n as u64) >> 32u64 == 0` and `nr_correct` needs `(n as u64) >> 0u64 == n as u64`,
  both by bit_vector.
- **Take the bit in `u32`.** `((n >> (31 - i)) & 1) as i64` always fits, and Verus already equates
  it with `bit(n, (31 - i) as u64)`. The spec's `u64` form cast to `i64` has an unknown value
  (the cast may not fit), and `2 * r + b` then fails its overflow check.
- **`divide` needs `q < 2^i`.** The spec's `q` is a `nat` and never overflows, but the exec `q` is
  a `u32`. Some conjunct of `inv` has to bound it.
- **`requires` are forgotten inside the loop.** Restate `d != 0`, or the `nr_run` call fails its
  precondition.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| literal powers of two, `pow2(t + 1) == 2 * pow2(t)` for bounded `t` | `vstd::arithmetic::power2::lemma2_to64();` | R1 |
| a bit_vector fact about a `nat` shift amount, in arithmetic form | `let a = t as u16; let b = (t + 1) as u16; assert(x >> a == 2 * (x >> b) + ((x >> a) & 1u16)) by (bit_vector) requires b == a + 1, a < 15;` | R2 |
| a shift by 0 as arithmetic | `assert(x >> 0u16 == x) by (bit_vector);` | R2 |
| multiply out a product | `assert((k + 3) * w == k * w + 3 * w) by (nonlinear_arith);` | R3 |
| a register that stands for another value | state facts through the reading, `norm(v, m)`; its bound gives `-m <= v < m` | R4 |
| induction over clock cycles | `decreases k` and, where `k > 0`, `lemma((k - 1) as nat);` | R5 |
| quotient and remainder from `x == p * size + off` | `lemma_fundamental_div_mod_converse(x as int, size as int, p as int, off as int);` | R6 |
| exec registers follow the spec machine | `invariant v == lrun(lstart(m, a), c as nat).v, w == lrun(lstart(m, a), c as nat).w` | R7 |
| bounds for exec overflow and casts | `proof { r5_count(m, a, c as nat); }` before the arithmetic, and once more after the loop | R8 |
| an invariant at the start state with a zero factor | `assert(lstart(m, a).w * lstart(m, a).m == 0);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
