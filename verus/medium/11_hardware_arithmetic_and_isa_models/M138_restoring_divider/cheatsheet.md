# M138 · Restoring divider: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, structs, `if`/`else` in
proofs, induction by a `proof fn` that calls itself (M132), `u32`/`u64` and `as` casts,
`assert(F) by (bit_vector) requires A;` (E111). **New here:** proving a clocked unit (an invariant
of one state, a one-cycle lemma, induction over `run`), vstd's `pow2` with `lemma2_to64`, a bound
that keeps a frozen cast exact, bit_vector facts about shift amounts that come from a `nat`,
multiplying out a product with `nonlinear_arith`, and reading `/` and `%` off with the converse of
the division theorem.

**The model (this topic's convention).** A datapath unit is a frozen spec-level state machine:
`cycle(s)` is one clock cycle, `run(s, k)` is `k` cycles from `s` (the last cycle applied to the
first `k - 1`), and `init(n, d)` is the state at reset; the GOAL describes the divider's `Div`.
Each cycle shifts the next bit of `n`, most significant first, into the remainder; when the
remainder reaches `d` the unit subtracts and shifts a 1 into `q`, otherwise it keeps the value
(it "restores") and shifts a 0 in. For `d == 0` the subtraction always happens, which gives
DIVU/REMU's `q == 0xFFFF_FFFF`, `r == n` with no special case. A 4-bit run with `n = 1101` (13)
and `d = 3`:

| cycle | bit in | r1 | r1 >= 3? | r | q |
|---|---|---|---|---|---|
| 1 | 1 | 1 | no | 1 | 0 |
| 2 | 1 | 3 | yes | 0 | 1 |
| 3 | 0 | 0 | no | 0 | 10 |
| 4 | 1 | 1 | no | 1 | 100 (4) |

13 = 4 · 3 + 1.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M138` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: a bit_vector fact (R4), `lemma2_to64` (R1), a product multiplied out (R5), the converse (R6) |
| postcondition not satisfied on the one-cycle lemma, the ✘ on the equation conjunct | a cast in `cycle` may not be exact, or a fact about the shifts or products is missing | a bound in the invariant (R2), then R4 and R5 |
| precondition not satisfied at the one-cycle lemma's call | its `requires` (the invariant, or the cycle count) is not known for that state | the induction call first, and the cycle count in the run lemma's `ensures`: `.i == k` in the exercise (the guide's `.t == k`, R3) |
| precondition not satisfied at `lemma_fundamental_div_mod_converse` | its `x == q * d + r` (or `r < d`) is not known in that form | multiply out the product (R5, W2), or the bit_vector fact that turns the shift into the number |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: the relation between the shift names is missing | `requires b == a + 1, a < …` (R4) |
| IntRange error: expected finite-width integer for bit-vector, got Int(Nat) | a `nat` or `int` term (a cycle count) appears inside `by (bit_vector)`. Verus stops before verifying | name it as a machine integer with `let` and relate the names in `requires` (R4) |
| unsupported for bit-vector: expression conversion UnaryOpr(Field(FieldOpr { … field: "…" … | a field of a struct variable (`w.m`) appears inside `by (bit_vector)`, even a fixed-width one; the long dump names the field after `field:`. Verus stops before verifying | give the field a `let` name first (`let x = w.m;`, with `as u64` if the fact is in u64) and write the name in the fact (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| NOTE: Verus failed to prove an assertion even though all of its sub-assertions succeeded | every part is ✔ but the whole is not: the verifier did not connect the parts by itself | assert the clause once more, written out (see Traps) |

In the trees Verus writes `e as nat` as `clip(nat, e)`, `e as u64` as `clip(u64, e)`, `old(x)` for
the parameter `x` (a proof fn's parameters never change), `tmp%` for an argument already computed,
and `x << 1u16` as `x << 1`.

---

## Part 1 · `divu_correct`

Statement: for every `n` and `d`, 32 cycles of the frozen restoring divider from `init(n, d)` leave
`q == n / d` and `r == n % d` when `d != 0`, and `q == 0xFFFF_FFFF`, `r == n` when `d == 0`.

### Powers of two

**R1 · `vstd::arithmetic::power2::lemma2_to64();`** changes the **context**. vstd's `pow2(e)` is
2^e, but by default the verifier knows nothing about it, not even `pow2(0) == 1`. The call adds
`pow2(0) == 1`, `pow2(1) == 2`, …, `pow2(32) == 2^32` (and `pow2(64)`). When the exponent is
bounded (here `t < 31`), the verifier uses those literals for a symbolic `t` too: it gets
`pow2(t + 1) == 2 * pow2(t)` and `2 * pow2(t) < 2^32`, because the solver can split on which of
the finitely many values `0..30` `t` has and look each one up. Placeholders:
`t: nat` with `t < 31`.

| Experiment | Verifier |
|---|---|
| probe `assert(vstd::arithmetic::power2::pow2(0) == 1);` | ✗ unknown |
| off R1 `vstd::arithmetic::power2::lemma2_to64();` | ✗ postcondition `vstd::arithmetic::power2::pow2(t + 1) == 2 * vstd::arithmetic::power2::pow2(t)` · ✗ postcondition `2 * vstd::arithmetic::power2::pow2(t) < 0x1_0000_0000` · ✘ `pow2(clip(nat, old(t) + 1)) == clip(nat, 2 * pow2(old(t)))` · ✘ `clip(nat, 2 * pow2(old(t))) < 4294967296` |

### A bound that keeps a cast exact

**R2 · a bound in the `requires` (or the invariant)** changes the **context** of a one-cycle lemma.
A frozen cycle function stores its results with casts, such as the guide's `(2 * s.m) as u32`,
which equals `2 * s.m` only when that fits in a `u32` (otherwise its value is unknown; Verus does
not even say it wraps). The one-cycle lemma needs a fact that makes every cast exact. In the
guide, `winv` pins `m == 2^t`, so the cycle count's bound `t < 31` is enough. When the invariant
does not pin a register's value (it depends on the input), put the bound on the register itself
into the invariant, and prove that the cycle keeps it. Placeholders: the guide's walking-ones
register `Walk { m: u32, t: nat }`, a single 1 bit that moves up one place per cycle, with
`winv(s)`: `s.m == pow2(s.t)`.

| Experiment | Verifier |
|---|---|
| off R2 `s.t < 31,` | ✗ postcondition `winv(wcycle(s))` |

### Induction over cycles

**R3 · an invariant after `k` cycles, by induction on `k`.** `wrun(s, k)` unfolds one level to
`wcycle(wrun(s, k - 1))`, so the step case is the call for `k - 1` (the induction hypothesis),
then the one-cycle lemma on the state `wrun(winit(), (k - 1) as nat)`. The one-cycle call changes
the **context**: the invariant of the next state is known after it. Its `requires` are goals at
the call, so the induction also carries what they need: the cycle count (`.t == k`) and any field
the cycle never changes. The base case is the invariant at `winit()`, which here needs `pow2(0)`
(R1). Placeholders: `k: nat` with `k <= 31`.

| Experiment | Verifier |
|---|---|
| off R3 `wrun(winit(), k).t == k,` | ✗ precondition `s.t < 31` · ✗ postcondition `wrun(winit(), 31).m == 0x8000_0000` · ✘ `tmp%.t < 31` |
| off R3 `vstd::arithmetic::power2::lemma2_to64();` | ✗ postcondition `winv(wrun(winit(), k))` · ✘ `winv(wrun(winit(), old(k)))` |
| probe `assert(wrun(winit(), (k - 1) as nat).t == (k - 1) as nat);` | ✗ unknown |
| off R3 `r3_run((k - 1) as nat);` | ✗ precondition `winv(s)` · ✗ postcondition `wrun(winit(), k).t == k` · ✘ `winv(tmp%)` · ✘ `tmp%.t < 31` |
| off R3 `r2_step(wrun(winit(), (k - 1) as nat));` | ✗ postcondition `winv(wrun(winit(), k))` · ✘ `winv(wrun(winit(), old(k)))` |

Without `.t == k` the call `r2_step` cannot show its `s.t < 31`, and W1 loses the cycle count
too. The probe sits before the induction call, where nothing is known about the earlier state.
Without that call only `.t == k` is reported among the `ensures`: after a failed `requires` Verus
assumes it and goes on, so `winv` of the next state still follows.

### Shift amounts that come from a nat

**R4 · bit_vector facts about a shift by a `nat`.** `by (bit_vector)` takes only fixed-width
integers. A `nat` such as the cycle count `t` inside the fact stops Verus before verifying ("IntRange
error: expected finite-width integer for bit-vector, got Int(Nat)"). So name each shift amount as a
machine integer, `let a = t as u16;`, and give the relation between the names in the assert's
`requires`: bit_vector sees nothing else (E111). A field of a struct variable is rejected too,
even a `u32` one ("unsupported for bit-vector: expression conversion …"): name it first,
`let x = w.m;`, and write `x` in the fact. The step changes the **goal**: the fact is
proved about `a` and `b`, and is then known about the shifts in the `ensures`, since `a` and `b`
are those casts. A second conjunct says a bit taken with `& 1` is 0 or 1, which also only
bit_vector knows. Facts about `>>` are named the same way: one `let` per shift amount, their
relation in the `requires`. Placeholders: `x: u16`, `t: nat` with `t < 15`.

| Experiment | Verifier |
|---|---|
| probe `assert(x << b == (x << a) << 1u16 && (x >> a) & 1u16 <= 1) by (bit_vector);` | ✗ assertion `assert(x << b == (x << a) << 1u16 && (x >> a) & 1u16 <= 1) by (bit_vector);` |
| off R4 `assert(x << b == (x << a) << 1u16 && (x >> a) & 1u16 <= 1) by (bit_vector) requires b == a + 1, a < 15;` | ✗ postcondition `x << ((t + 1) as u16) == (x << (t as u16)) << 1u16` · ✗ postcondition `(x >> (t as u16)) & 1u16 <= 1` · ✘ `old(x) << clip(u16, clip(nat, old(t) + 1)) == old(x) << clip(u16, old(t)) << 1` · ✘ `old(x) >> clip(u16, old(t)) & 1 <= 1` |

The probe has no `requires`: the message is "bitvector assertion not satisfied". The `let` values
`b == a + 1` are not visible to bit_vector, and without them the fact is false (take `a = 3`,
`b = 0`).

### Products of two unknowns

**R5 · `assert(F) by (nonlinear_arith);`** changes the **goal**: `F` is proved by a solver that
multiplies out products. The ordinary arithmetic does not distribute a product of two unknowns:
`(3 * k + 2) * w == 3 * (k * w) + 2 * w` is not known by itself. This identity holds for all `k`
and `w`, so it needs no `requires` (compare M132's R4, where the fact depends on a definition and
goes in the `requires`). Placeholders: `k w: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert((3 * k + 2) * w == 3 * (k * w) + 2 * w);` | ✗ unknown |
| off R5 `assert((3 * k + 2) * w == 3 * (k * w) + 2 * w) by (nonlinear_arith);` | ✗ postcondition `(3 * k + 2) * w + 1 == 3 * (k * w) + 2 * w + 1` |

### Quotient and remainder

**R6 · `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x, d, q, r);`** changes the
**context**. Division by a variable is nearly unknown to the verifier: from `t == h * w + c` with
`0 <= c < w` it does not get `t / w == h`. The lemma requires `d != 0`, `0 <= r < d` and
`x == q * d + r` (all `int`), and ensures `q == x / d` and `r == x % d`. Placeholders: a time stamp
`t` that is `h` whole windows of width `w` plus an offset `c < w`.

| Experiment | Verifier |
|---|---|
| probe `assert(t / w == h);` | ✗ unknown |
| off R6 `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(t as int, w as int, h as int, c as int);` | ✗ postcondition `t / w == h` · ✗ postcondition `t % w == c` · ✘ `old(t) / old(w) == old(h)` · ✘ `old(t) % old(w) == old(c)` |

### Worked combinations

**W1 · R3 + R1:** the walking-ones register after 31 cycles holds 2^31. The invariant at
`k = 31` (R3) gives `m == pow2(31)`, and the literal value of `pow2(31)` comes from R1. This is
the shape of the exercise's last step: the run lemma at the final cycle, then the facts that turn
the invariant into the answer.

| Experiment | Verifier |
|---|---|
| off W1 `r3_run(31);` | ✗ postcondition `wrun(winit(), 31).m == 0x8000_0000` |
| off W1 `vstd::arithmetic::power2::lemma2_to64();` | ✗ postcondition `wrun(winit(), 31).m == 0x8000_0000` |

**W2 · R5 + R6:** tripling a time stamp. If `t` is `h` windows plus `c`, and `3 * c` still fits in
a window, then `3 * t` is `3 * h` windows plus `3 * c`. Multiply out `3 * (h * w)` as
`(3 * h) * w` (R5), then read the quotient and remainder off with the converse (R6).

| Experiment | Verifier |
|---|---|
| off W2 `assert(3 * (h * w) == (3 * h) * w) by (nonlinear_arith);` | ✗ precondition `lemma_fundamental_div_mod_converse((3 * t) as int` · ✘ `tmp% == tmp% * w + tmp%` |
| off W2 `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((3 * t) as int, w as int, (3 * h) as int, (3 * c) as int);` | ✗ postcondition `(3 * t) / w == 3 * h` · ✗ postcondition `(3 * t) % w == 3 * c` · ✘ `clip(nat, 3 * old(t)) / old(w) == clip(nat, 3 * old(h))` · ✘ `clip(nat, 3 * old(t)) % old(w) == clip(nat, 3 * old(c))` |

Without the product step the converse's own `requires` `x == q * d + r` fails at the call: the
verifier has `3 * (h * w)`, the lemma needs `(3 * h) * w`.

The exercise uses all of these: R1, R2, R4 and R5 in the one-cycle lemma, R3 for the induction,
and W1's and W2's shapes at the end.

## Traps

- **The bound on `q` belongs in the invariant** (R2). The value of `q` depends on `n` and `d`, so
  nothing else says `2 * q + 1` fits in a `u32`. Without the bound the one-cycle lemma fails on the
  division conjunct, although every bit of it is true.
- **The new bit is 0 or 1 only inside bit_vector** (R4). Without that conjunct, "the remainder
  stays below the divisor" fails in the one-cycle lemma.
- **`>>` binds more loosely than `+` and `-`.** In `(n as u64) >> (32 - k) as u64 - x` the shift
  amount is `(32 - k) as u64 - x`. Put the whole shift in parentheses:
  `((n as u64) >> (32 - k) as u64) - x`.
- **A shift has no arithmetic meaning outside bit_vector,** not even a shift by 0 or by 32. The
  ends of the induction need `(x >> 32u64) == 0` and `(x >> 0u64) == x` as bit_vector facts.
- **Carry the cycle count** (R3). The run lemma's `ensures` says `run(init(n, d), k).i == k`, and
  that `n` and `d` are unchanged. Otherwise the one-cycle lemma's `s.i < 32` cannot be shown at the
  call, and the final step cannot see that the shift is by 0.
- **vstd's `pow2` is opaque** (R1): call `lemma2_to64()` in each function that needs it.
- **Every part ✔, and the clause still fails.** The run lemma's `ensures` can fail with every part
  ✔ in the tree and the note "Verus failed to prove an assertion even though all of its
  sub-assertions succeeded". The reference proof does not need the invariant asserted at
  `init(n, d)` in the base, but without that line this happens when something else is off.
  Measured: an extra conjunct `s.i <= 32` in the invariant (the only error), a bit_vector fact
  in the one-cycle lemma without its `requires`, or the product for the branch without `+ 1`
  missing (each besides its own error). With the line in the base, each case reports only its
  own error, or none. Write it from the start.
- **`d == 0` is part of the theorem**, so the invariant needs a conjunct for that case too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| powers of two as literals (vstd's `pow2`) | `vstd::arithmetic::power2::lemma2_to64();` | R1 |
| a frozen `as u32` in a cycle stays exact | a bound in the one-cycle lemma's `requires`, or in the invariant | R2 |
| an invariant after `k` cycles | `decreases k`; where `k > 0`: `r3_run((k - 1) as nat); r2_step(wrun(winit(), (k - 1) as nat));` | R3 |
| the one-cycle lemma's `requires` at the call | carry the cycle count: `ensures wrun(winit(), k).t == k` | R3 |
| a bit_vector fact about a shift by a `nat` | `let a = t as u16; let b = (t + 1) as u16;` then `assert(F) by (bit_vector) requires b == a + 1, a < 15;` | R4 |
| a bit is 0 or 1 | `(x >> a) & 1u16 <= 1` inside the bit_vector fact | R4 |
| multiply out a product of two unknowns | `assert((3 * k + 2) * w == 3 * (k * w) + 2 * w) by (nonlinear_arith);` | R5 |
| `t / w` and `t % w` from `t == h * w + c`, `c < w` | `vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(t as int, w as int, h as int, c as int);` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
