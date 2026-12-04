# E141 · Tick and lot validation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `u64`, bool expressions.
**New here:** the "divisor is not zero" goal of an exec `%` by a variable and the two ways to
discharge it (a `requires`, or a test on the left of `&&`), the two directions of a bool `<==>`
postcondition, and the topic's units: prices in $0.0001, tick and lot grids.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E141` checks that.
To try an idea on the exercise itself, copy `solution.rs` or your `problem.rs` and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible division by zero | the divisor of an exec unsigned `/` or `%` is not known to be nonzero at that point | a `requires d > 0` (R1), or test `d > 0 &&` to the left of the `%` (R1) |
| postcondition not satisfied (`failed this postcondition` under the `<==>` clause) | at some return the result disagrees with the condition for some inputs: a rule is missing (says yes wrongly) or too strict (says no wrongly) | compare each rule in the code with the condition, one by one (R2, W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed `<==>` split into its two directions and its conjuncts | do not trust its ✘ marks here: for a `<==>` it marks every conjunct, also the ones the code gets right |

In the ✔/✘ tree `old(n)` is the parameter `n` as it was passed in.

---

## Part 1 · `valid_order`

Statement: a venue accepts a new order only on its price and size grids. A price `px` is an integer
in units of $0.0001, the four implied decimals of NASDAQ ITCH prices, so `px = 1234500` is $123.45.
The **tick** `tick > 0` is the minimum price increment in the same units (`tick = 100` is a one-cent
tick), and a price is on the tick grid when `px % tick == 0`. A quantity `qty` is an integer number
of shares. The **lot** `lot > 0` is the minimum quantity increment (`lot = 100` for a round lot), and
`max_qty` is the largest order the venue accepts. Return `true` exactly when `px > 0`,
`px % tick == 0`, `qty > 0`, `qty % lot == 0` and `qty <= max_qty`. There are no floats: every value
is a `u64`, and spec `%` is the remainder on integers.

### A remainder by a variable

**R1 · exec `x % d` with a variable `d`** changes the **goal list**: it adds the goal `d != 0`
("possible division by zero"), and no overflow goal. A `requires d > 0` puts `d != 0` in the
**context** and discharges it. Without a `requires`, a test can do the same: in
`d > 0 && x % d == 0` the right side is evaluated only when the left side is true, so its goal is
checked knowing `d > 0`. In the other order the `%` is evaluated first, and its goal fails. Exec `%`
on unsigned integers has the same value as `%` in the `ensures`, so `x % d == 0` in code proves
`x % d == 0` in the spec with no proof text. Placeholders: `x d: u64`; `r1_divides` has
`requires d > 0`, `r1_tested` has no `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(d != 0);` | ✓ known |
| probe `let bad: bool = x % d == 0;` | ✗ unknown: possible division by zero |
| probe `let bad: bool = x % d == 0 && d > 0;` | ✗ unknown: possible division by zero |

The second probe is the exercise with its `requires tick > 0` removed: the divisor has to come from
somewhere. The exercise's `requires` are frozen, so there the first form is enough and the rules can
be written in any order.

### Accept exactly when

**R2 · `ensures r <==> P` on a bool result** changes the **goal list**: at every return there are
two goals, `r ==> P` (never accept wrongly) and `P ==> r` (never reject wrongly). Rejecting
everything fails the second, accepting everything fails the first. So does a missing reject branch
for a case that `P` rules out (the step below), or an extra one for a case that `P` allows.
Placeholders: `n cap: u64`, with `P` = `n > 0 && n <= cap`.

| Experiment | Verifier |
|---|---|
| probe `return false;` | ✗ postcondition `r <==> (n > 0 && n <= cap)` |
| probe `return true;` | ✗ postcondition `r <==> (n > 0 && n <= cap)` |
| off R2 `return false;` | ✗ postcondition `r <==> (n > 0 && n <= cap)` |

Without the step, `n == 0` falls through to `n <= cap`, which is true: the function accepts an
empty record.

### Worked combinations

**W1 · R1 + R2:** a record at byte offset `off` with length `len` fits a buffer when `len > 0`, `off`
is on the alignment grid (`off % align == 0`, with `requires align > 0`) and `len <= cap`. Each rule
is one bool expression; the rules are joined with `&&`, one per line. Commenting out a line drops
that rule, and the `<==>` fails.

| Experiment | Verifier |
|---|---|
| off W1 `&& off % align == 0` | ✗ postcondition `ok <==> (len > 0 && off % align == 0 && len <= cap)` |
| off W1 `&& len <= cap` | ✗ postcondition `ok <==> (len > 0 && off % align == 0 && len <= cap)` |

The exercise is W1 with two grids instead of one: a price rule pair (`px > 0`, the tick grid) and a
quantity rule triple (`qty > 0`, the lot grid, the size cap).

## Traps

- **A zero price is on every tick grid** (`0 % tick == 0`), and a zero quantity on every lot grid.
  That is why `px > 0` and `qty > 0` are rules of their own; dropping either fails the `<==>`.
- **`qty <= max_qty`, not `<`**: an order of exactly `max_qty` shares is accepted. The strict test
  rejects it and fails the `P ==> r` direction (R2).
- **The divisor goal** (R1): `px % tick` verifies only because the frozen `requires tick > 0` is in
  the context. A helper `fn` you write that computes `% tick` needs the same `requires`, or a
  `tick > 0 &&` before the `%`.
- **The ✘ marks under a failed `<==>` are not a pointer to the bug.** Find the missing or wrong
  rule by comparing the code with the condition, conjunct by conjunct.
- **Units:** `px` is not in ticks. A price in ticks would be on the grid by construction; this
  check is for prices sent in $0.0001 units, as ITCH and most order-entry protocols send them.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x` is a multiple of `d` | `x % d == 0` (exec and spec mean the same) | R1 |
| `x % d` with `d` from the `requires` | `requires d > 0`, then `x % d` anywhere | R1 |
| `x % d` with nothing known about `d` | `d > 0 && x % d == 0` (test on the left) | R1 |
| a bool result true exactly when `P` | `ensures r <==> P`; every rule of `P` in the code | R2 |
| several venue rules at once | `rule1 && rule2 && …`, one rule per conjunct | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
