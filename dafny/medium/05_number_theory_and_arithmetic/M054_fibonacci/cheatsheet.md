# M054 · Fibonacci: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, recursive
functions. **New here:** a `for` loop whose invariant tracks a recursive function at the loop index,
simultaneous assignment `x, y := e1, e2;`, and an invariant over two running values. The spec
function `Fib` is a `ghost function`: it may appear in `ensures`, invariants and asserts, never in
code that computes a value.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M054` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that says what the loop computed (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a second invariant for the other running value (R3), or a simultaneous update (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values: the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ComputeFib`

Statement: return `Fib(n)`, computed by a loop of `n` passes. `Fib` is a `ghost function`, so the
method cannot call it: the loop has to build the value, and `Fib` only describes it in the invariant.
Dafny does not check running time, so an exponential recursion would also verify; the exercise is
the loop.

### The loop

**R1 · `for i := 0 to n` with `invariant p == F(i)`** changes the **goal list**. The loop is replaced
by two proof obligations (`p == F(0)` on entry; `p == F(i)` plus one pass of the body gives
`p == F(i + 1)`), and then the code after the loop may assume `p == F(n)` (the invariant at
`i = n`). For the second obligation the verifier unfolds `F(i + 1)` to its definition by itself,
so the body only has to compute `F(i + 1)` from `F(i)`. It unfolds a level or two only: `F(i + 3)`
is out of reach. The loop index is the argument of `F`. Placeholders: `n: nat`, the running value `p`, `F = Pow2` (`Pow2(n) = 2^n`, recursive).

| Experiment | Verifier |
|---|---|
| off R1 `invariant p == Pow2(i)` | ✗ postcondition `ensures p == Pow2(n)` |
| probe `assert Pow2(i + 1) == 2 * Pow2(i);` | ✓ known |
| probe `assert Pow2(i + 3) == 8 * Pow2(i);` | ✗ unknown |
| probe `assert p == Pow2(n);` | ✓ known |

### Updating two values at once

**R2 · `x, y := e1, e2;`** (simultaneous assignment) changes the **context**. Both right-hand sides
are evaluated first, with the old values, and only then assigned. So `x, y := y, x;` swaps `x` and
`y`, while the two statements `x := y; y := x;` copy the old `y` into both. Placeholders:
`a b: int`, the outputs `x y`.

| Experiment | Verifier |
|---|---|
| off R2 `x, y := y, x;` | ✗ postcondition `ensures x == b && y == a` |
| probe `assert y == a;` | ✓ known |

### A second running value

**R3 · a second invariant `invariant d == Odd(i)`** changes the **goal list**. When `F(i + 1)` is
built from something other than `F(i)` alone (here `Sq(i + 1) = Sq(i) + Odd(i)`), an invariant
about `s` alone is not kept: at the start of a pass the verifier knows nothing about `d`, because
the loop changes `d`. A second invariant pins `d` down, and the body updates both values.
Placeholders: `n: nat`, `s` and `d` with `Sq(n) = n * n` built from `Odd(n) = 2n + 1`, both
recursive.

| Experiment | Verifier |
|---|---|
| off R3 `invariant d == Odd(i)` | ✗ invariant maintained `invariant s == Sq(i)` |
| probe `assert Sq(i + 1) == Sq(i) + Odd(i);` | ✓ known |

### Worked combinations

**W1 · R1 + R3 + R2:** the tribonacci numbers (`Trib(n)` is the sum of the three before it;
`Trib(0), Trib(1), Trib(2)` = 0, 0, 1) with a window of three consecutive values `x, y, z` =
`Trib(i), Trib(i + 1), Trib(i + 2)`. Each conjunct
of the window needs the next one (R3), the body slides the window in one simultaneous assignment
(R2), and after the loop `x` is `Trib(n)` (R1).

| Experiment | Verifier |
|---|---|
| off W1 `invariant x == Trib(i)` | ✗ postcondition `ensures t == Trib(n)` · ✗ invariant maintained `invariant z == Trib(i + 2)` |
| off W1 `invariant y == Trib(i + 1)` | ✗ invariant maintained `invariant x == Trib(i)` |
| off W1 `invariant z == Trib(i + 2)` | ✗ invariant maintained `invariant y == Trib(i + 1)` |
| probe `assert Trib(i + 3) == Trib(i + 2) + Trib(i + 1) + Trib(i);` | ✓ known |

Each "off" row fails on a *different* line from the one removed: removing one value's invariant
breaks the invariant of the value that is computed from it. Once an invariant fails it is assumed
afterwards, so only the first one that breaks is reported (`z` is computed from `y` too, but the
failed `x` check is assumed afterwards, which pins `y`, so `z`'s check passes). The exercise is the
same window with two values instead of three.

## Traps

- **`Fib` is ghost.** `f := Fib(n);` is rejected before verification: "a call to a ghost function
  is allowed only in specification contexts". Use `Fib` in the invariant and in asserts; compute
  `f` with ordinary code.
- **Recursion is not the exercise.** A recursive body (ComputeFib calling itself on `n - 1` and
  `n - 2`, a recursive helper method, or a compiled copy of `Fib`) verifies with no invariant at all,
  but it takes exponential time and skips R1–R3. The spec cannot rule it out; write the loop.
- **Two statements are not a simultaneous update.** `x := y; y := x + y;` computes the new `y` from
  the new `x`, so it is wrong. The invariant on `y` then fails with "this invariant could not be
  proved to be maintained by the loop". Write `x, y := …, …;` (R2).
- **An invariant on `x` alone is not kept** (R3): the loop changes `y`, so the verifier knows
  nothing about it at the start of a pass. Both running values need their invariant.
- **The start values are the invariant at `i = 0`.** Wrong start values give "this loop invariant
  could not be proved on entry".
- **`for i := 0 to n` runs `i = 0 … n - 1`.** After the loop `i` is gone. Facts about the end are
  the invariants at `i = n`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over `0 .. n - 1` | `for i := 0 to n invariant … { … }` | R1 |
| a running value that is `F` at the loop index | `invariant p == F(i)`; after the loop `p == F(n)` | R1 |
| update two variables from their old values | `x, y := e1, e2;` | R2 |
| swap two variables | `x, y := y, x;` | R2 |
| a value computed from another running value | one invariant per running value | R3 |
| a window of consecutive values | `invariant x == F(i)`, `invariant y == F(i + 1)`, … slid by one simultaneous assignment | W1 |
| a spec-only function | `ghost function F(…)`: usable in `ensures`, invariants, asserts; not callable from code | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
