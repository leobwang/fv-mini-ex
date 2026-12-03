# E006 · Sum 0..n by loop: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `if`, assignment, `int` and `nat`
(`nat` is the non-negative `int`s; both are unbounded, so nothing overflows). **New here:** `while`
loops, loop invariants (a bound for the counter and an accumulator in closed form), and
termination (`decreases`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E006` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the invariants and the negated guard, which are all the verifier knows after the loop, do not imply that `ensures` | a missing invariant: a bound for the counter (R1) or the accumulator's closed form (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again at the end of the pass | fix the body (often the order of its lines), or strengthen the invariants |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values (`s := 0;`), or the invariant at `i = 0` |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny's guessed measure does not shrink on every pass | `decreases e` with an `e` that does (R3) |
| out-parameter 's', which is subject to definite-assignment rules, might be uninitialized at this return point | the method can end without ever assigning the result `s` (this is what the untouched stub shows, next to the postcondition error) | assign `s` on every path, e.g. `s := 0;` before the loop |
| variable 's', which is subject to definite-assignment rules, might be uninitialized here | `s` is read before any assignment | give it a start value before the loop |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SumTo`

Statement: return `s = 0 + 1 + … + n`, computed by a `while` loop, and prove `s == n(n+1)/2`.

### The loop and what survives it

**R1 · `while G invariant J { body }`** changes the **goal list**. Three goals replace the loop:
`J` holds before the first pass; one pass of the body, started with `J` and `G`, ends with `J`
again; and the code after the loop is proved from `J` and `!G` **alone**. Everything else the
verifier knew about a variable the loop changes is forgotten. So a counting loop needs a **bound
invariant** `i <= n`: with the negated guard `!(i < n)` it gives `i == n` after the loop.
Placeholders: `n: nat`, the counter `i` (the result), the guard `i < n`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant i <= n` | ✗ postcondition `ensures i == n` |
| probe `assert i < n;` | ✓ known |
| probe `assert !(i < n);` | ✓ known |
| probe `assert i == n;` | ✓ known |

Inside the body the guard is known; after the loop its negation is. Without the step only
`!(i < n)`, that is `i >= n`, is known at the end, which is not `i == n`.

### The accumulator

**R2 · `invariant c == F(i)`** changes the **goal list**. It is the loop's "meaning so far":
usually the postcondition with the bound `n` replaced by the counter `i`. It must hold before the
loop (at `i = 0`) and at the **end** of every pass, not in the middle of the body. After the loop,
R1's `i == n` turns it into the postcondition. Placeholders: `n: nat`, the accumulator `c` that
grows by 3 on every pass, `F(i) = 3 * i`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant c == 3 * i` | ✗ postcondition `ensures c == 3 * n` |
| probe `assert c == 3 * i;` | ✗ unknown |

The probe sits between `c := c + 3;` and `i := i + 1;`: there `c == 3 * i + 3`, so the invariant is
false in the middle of the pass. That is allowed; it only has to hold again after `i := i + 1;`.

### Termination

**R3 · `decreases e`** changes the **goal list**: every pass must make `e` smaller, and `e` must
stay `>= 0` while the loop runs, which proves the loop ends. Dafny guesses `e` for guards such as
`i < n` (it takes `n - i`), so a counting loop needs no `decreases`. With the guard `x != y` in a
subtraction loop, Dafny's guess (the distance between `x` and `y`) does not shrink on every pass:
from `x = 4, y = 6` the body sets `y = 2` and the distance stays 2. `x + y` does shrink.
Placeholders: `a b: nat`, both positive, locals `x, y` that start as `a, b`; the body subtracts the
smaller from the larger.

| Experiment | Verifier |
|---|---|
| off R3 `decreases x + y` | ✗ termination `while x != y` |
| probe `assert x == y;` | ✓ known |

After the loop the negated guard `!(x != y)` is `x == y`, as in R1.

### Worked combinations

**W1 · R1 + R2:** `s = 1 + 3 + 5 + …` (the first `n` odd numbers) is `n * n`. A bound for the
counter (R1) and the closed form for the accumulator (R2). In the body, add the odd number for the
**current** `i` (`2 * i + 1`) first, then move `i` on.

| Experiment | Verifier |
|---|---|
| off W1 `invariant i <= n` | ✗ postcondition `ensures s == n * n` |
| off W1 `invariant s == i * i` | ✗ postcondition `ensures s == n * n` |
| probe `assert s == i * i;` | ✓ known |
| probe `assert s == i * i && i == n;` | ✓ known |

Each invariant is needed: without the bound the verifier does not know `i == n` at the end; without
the closed form it knows nothing about `s`. The first probe is at the end of the body, where the
invariant holds again (compare R2's probe in the middle).

The exercise has the same shape as W1, with a different closed form. Its body may move `i` on
first and then add the **new** `i`, or add `i + 1` first and then move `i` on; adding the old `i`
is the trap below.

## Traps

- **Order in the body.** `s := s + i;` then `i := i + 1;` adds `0 + … + (n - 1)`. The verifier
  reports "this invariant could not be proved to be maintained by the loop" on the closed-form
  invariant. Either move `i` first and add the new `i`, or add `i + 1` before moving.
- **After the loop the verifier knows only the invariants and the negated guard** (R1). The guard
  `i < n` negated is `i >= n`; `i == n` needs the bound invariant `i <= n`.
- **`var i := 0;` makes `i` an `int`, not a `nat`.** Here that is harmless: `0 <= i` is not needed,
  since `i <= n` and the closed form are enough. Write it anyway if it helps you read the loop.
- **`decreases` is guessed for `i < n`** (R3). Write it only when Dafny says "cannot prove
  termination".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over `i = 0 … n - 1` | `var i := 0; while i < n invariant … { …; i := i + 1; }` | R1 |
| know `i == n` after the loop | `invariant i <= n` (with the guard `i < n`) | R1 |
| a running total | start it before the loop, `invariant acc == F(i)` (the postcondition with `n` → `i`) | R2 |
| prove the loop ends | `decreases e`, `e` shrinks every pass and stays `>= 0` (guessed for `i < n`) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
