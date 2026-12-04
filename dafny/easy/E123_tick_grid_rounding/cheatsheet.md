# E123 · Tick-grid rounding: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, assignments, integer arithmetic.
**New here:** Dafny's Euclidean `/` and `%` (and how they differ from C's), a `const`, an `if`
statement and what each path must prove, a predicate whose body the verifier unfolds by itself,
and the price model that every problem of this topic shares: prices are `int`s in the smallest
price unit, the tick size is a fixed `const TICK`, the tick grid is `OnGrid`, and every rounding
rule says which way it rounds and in whose favour.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E123` checks that. To try a SKELETON
checkpoint, edit a copy of `problem.dfy` and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, or the part of a chain `a <= p < b` that fails) | on some path the value of `r` breaks that clause | the right value on that path; for a chain, look at which half the related location marks |
| Related location: this proposition could not be proved (pointing into `OnGrid`) | the failing `ensures` is `OnGrid(r)`: `r % TICK == 0` does not follow | an `r` built from `p - p % TICK`, or a multiple of `TICK` (R1, R2) |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `r` (the empty stub) | assign `r` on every path |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `RoundBuy`

Statement: an exchange accepts only prices on its **tick grid**, the multiples of the tick size
`TICK` (here 5 price units: with cents as the unit, a 5-cent tick). Prices are `int`s and may be
negative: a calendar spread, or a futures contract such as WTI crude in April 2020, can trade
below zero. `OnGrid(p)` is `p % TICK == 0`. A client's buy limit `p` (a **bid**: the most the buyer
will pay) must be rounded onto the grid **passively**, so that the order never becomes more
aggressive than the client asked: a bid may only move down. `RoundBuy(p)` is the grid price `r`
with `r <= p < r + TICK`, the largest grid price at or below `p`. The two `ensures` pin `r` to that
one value. Later problems of this topic declare `TICK` and `OnGrid` again, byte for byte.

### Euclidean division

**R1 · `x / m` and `x % m` with a constant `m > 0`** change the **context**: Dafny's division is
Euclidean. For every `x`, negative ones included, `0 <= x % m < m` and
`x == m * (x / m) + x % m`, with no step. So `x / m` rounds **down** (toward minus infinity), and
`x - x % m` is the multiple of `m` at or below `x`. C, Java and Rust round toward zero instead:
there `-1 / 7 == 0` and `-1 % 7 == -1`, and code written for them splits on the sign. A `const`'s
value is known everywhere. Placeholders: the guide's `const WEEK: int := 7` (day 0 is a Monday,
day `-1` the Sunday before it, and day `d` lies in week `d / WEEK`), and `d: int`, in the lemma
`R1_euclid(d)`.

| Experiment | Verifier |
|---|---|
| probe `assert WEEK == 7;` | ✓ known |
| probe `assert -1 / WEEK == -1 && -1 % WEEK == 6;` | ✓ known |
| probe `assert -1 / WEEK == 0;` | ✗ unknown |
| probe `assert 0 <= d % WEEK < WEEK;` | ✓ known |
| probe `assert d == WEEK * (d / WEEK) + d % WEEK;` | ✓ known |
| probe `assert d - d % WEEK <= d < d - d % WEEK + WEEK;` | ✓ known |
| probe `assert d < 0 ==> d / WEEK == -((-d) / WEEK);` | ✗ unknown |

The third probe is C's answer, and it fails: day `-1` is in week `-1`, not week 0. The last probe
is the C habit "round the size of `x`, then put the sign back": it is false in Dafny (`d = -1`
gives `-1` on the left and `0` on the right), so a sign split rounds a negative `x` the wrong way.

### The grid as a predicate

**R2 · a predicate with a body** (`predicate IsMonday(d: int) { d % WEEK == 0 }`) changes the
**context**: wherever `IsMonday(t)` appears, the verifier knows it equals `t % WEEK == 0`. So an
`ensures IsMonday(r)` is the goal `r % WEEK == 0`, and no step unfolds it. When it fails, the
related location points into the predicate's body. Placeholders: `d q: int`, in the lemma
`R2_predicate(d, q)`.

| Experiment | Verifier |
|---|---|
| probe `assert IsMonday(-14);` | ✓ known |
| probe `assert IsMonday(-1);` | ✗ unknown |
| probe `assert IsMonday(WEEK * q);` | ✓ known |
| probe `assert IsMonday(d - d % WEEK);` | ✓ known |

The last probe is R1's "multiple at or below `x`" seen through the predicate: it is on the grid
for every `d`, negative or not. `RoundBuy` is R1 and R2 with `TICK` for `WEEK` and `OnGrid` for
`IsMonday`: one assignment, no case split, no assert.

## Part 2 · `RoundSell`

Statement: a sell limit `p` (an **ask**: the least the seller will take) may only move **up**.
`RoundSell(p)` is the grid price `r` with `r - TICK < p <= r`, the smallest grid price at or above
`p`. When `p` is already on the grid, that is `p` itself.

### Rounding up needs a case split

**R3 · `if c { A }`** (an `if` statement; `if c { A } else { B }` likewise) changes the
**context**: `c` is known inside `A` (and `!c` inside `B`). Each path through the `if` is checked
separately against every `ensures`, and after the `if` only what holds on both paths is known.
Placeholders: `n: int` days, and `R3_WeeksToCover(n)`, the number of whole weeks needed to cover
`n` days: `n / WEEK` rounded **up**, which needs one more week only when `n` is not a whole number
of weeks.

| Experiment | Verifier |
|---|---|
| probe `assert WEEK * w <= n;` | ✓ known |
| probe `assert WEEK * w < n;` | ✓ known |
| off R3 `w := w + 1;` | ✗ postcondition `ensures WEEK * (w - 1) < n <= WEEK * w` |
| probe `assert n % WEEK != 0;` | ✗ unknown |

The first probe sits before the `if`: R1's floor. The second sits inside it, where
`n % WEEK != 0` is known, so the floor is strictly below `n`. Without the step, the off-grid path
keeps the floor, and the `n <= WEEK * w` half fails there. The last probe sits after the `if`: the
test is known on one path only, so it is forgotten.

### Worked combination

**W1 · R1 + R3:** the Sunday on or before day `d`. Sundays are the days with `d % WEEK == 6`, a
grid shifted by 6. Start from the Sunday just before `d`'s Monday, `d - d % WEEK - 1` (R1), and keep
`d` itself when `d` is already a Sunday (R3).

| Experiment | Verifier |
|---|---|
| off W1 `s := d;` | ✗ postcondition `ensures s % WEEK == 6 && s <= d < s + WEEK` |

Without the step, a `d` that is already a Sunday gets the Sunday a week earlier. `RoundSell` is the
same shape turned the other way: start from `RoundBuy`'s grid price, then move up a tick on the
off-grid path only (R3).

## Traps

- **Dafny's `%` is not C's.** `p % TICK` is in `0 .. TICK - 1` even for a negative `p` (R1), so
  `p - p % TICK` already rounds down for every `p`. A sign split carried over from C
  (`if p < 0 { r := -((-p) - (-p) % TICK); } else { … }`) rounds a negative bid toward zero,
  that is up: "a postcondition could not be proved on this return path" on the `r <= p` half
  (`p = -7` gives `-5`, above the client's limit).
- **An on-grid ask must not move.** `r := p - p % TICK + TICK;` with no test asks one tick more
  than the client wanted for every `p` already on the grid: the same error on the `r - TICK < p`
  half (`p = 10` gives `15`).
- **The test the right way round.** `if p % TICK == 0 { r := r + TICK; }` moves exactly the wrong
  prices: two errors, one for each half of `r - TICK < p <= r`.
- **Passive means toward the client's side.** A bid rounds down and an ask rounds up. Rounding a
  bid up, or an ask down, would make the order trade at a price the client never accepted.
- **A chain is two goals.** `r <= p < r + TICK` is `r <= p && p < r + TICK`; Dafny reports each
  half on its own, and the related location marks which.
- **The empty stub also gives "out-parameter 'r' … might be uninitialized".** That error goes as
  soon as every path assigns `r`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fixed constant | `const TICK: int := 5` (its value is known everywhere) | R1 |
| the remainder above the grid, `0 .. m - 1` for every `x` | `x % m` with `m > 0` (Euclidean) | R1 |
| the quotient rounded down (toward minus infinity) | `x / m` | R1 |
| the grid price at or below `x` | `x - x % m`, or `x / m * m` | R1 |
| "on the grid" as a named fact | `predicate OnGrid(p: int) { p % TICK == 0 }` (unfolds by itself) | R2 |
| round up only when off the grid | `if x % m != 0 { r := r + m; }` | R3 |
| a fact known only on one path | inside the `if`; after it, only what holds on both paths | R3 |
| a shifted grid (`x % m == k`) | start from `x - x % m`, then step by `k` or `k - m` | W1 |
| passive rounding | bid: down (`r <= p < r + TICK`); ask: up (`r - TICK < p <= r`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
