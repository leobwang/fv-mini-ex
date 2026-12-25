# E022 · Division with remainder: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `if`, `while` loops with invariants, and
`nat` (the integers `>= 0`). **New here:** several out-parameters, simultaneous assignment
`x, y := e1, e2;`, and a loop invariant that relates several changing variables.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E022` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; after a loop it knows only the invariants and the negated guard | an invariant that supplies the missing half, or a guard whose negation does |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | fix the body (both variables must move together), or strengthen the invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values |
| out-parameter 'q', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `q` | assign every out-parameter before the loop |
| variable 'r', which is subject to definite-assignment rules, might be uninitialized here | `r` is read (in the guard or the invariant) before any assignment to it | assign every out-parameter before the loop |
| value does not satisfy the subset constraints of 'nat' | a value assigned to a `nat` might be negative (usually `r - b`) | a guard or invariant that gives `r >= b` there |
| Ambiguous use of && and \|\|. Use parentheses to disambiguate. | Dafny refuses `A && B \|\| C && D` without parentheses | write `(A && B) \|\| (C && D)` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `DivMod`

Statement: for `a >= 0` and `b > 0`, return the quotient `q` and the remainder `r`:
`a = q·b + r` with `0 <= r < b`, computed by subtracting `b` repeatedly (no `/` or `%`).

### Two results, assigned together

**R1 · `returns (lo: int, hi: int)` and `lo, hi := e1, e2;`** A method may have several
out-parameters, and each `ensures` may relate them to each other and to the inputs: that is the
**goal list** at the end. A **simultaneous assignment** changes the **context**: all right-hand
sides are evaluated first, with the old values, and then assigned together. So
`lo, hi := hi, lo;` swaps, while the two lines `lo := hi; hi := lo;` would give both the old `hi`.
A caller binds all the results at once, `var q, r := DivMod(17, 5);`, and then knows the
`ensures` about them. Placeholders: `x y: int`, the results `lo`, `hi`, the guard `lo > hi`.

| Experiment | Verifier |
|---|---|
| probe `assert lo <= hi;` | ✗ unknown |
| off R1 `lo, hi := hi, lo;` | ✗ postcondition `ensures lo <= hi` |
| probe `assert lo == y && hi == x;` | ✓ known |

Before the `if`, `lo <= hi` is unknown (x may be larger). Inside the branch, right after the swap,
the verifier knows the new `lo` is the old `hi` (which was `y`) and the new `hi` is the old `lo`.
Without the swap only `lo <= hi` fails: the second `ensures` still holds with `lo, hi` = `x, y`.

### The loop and its invariant

**R2 · an invariant that relates several changing variables** changes the **goal list**: the
invariant must hold before the loop, after every pass, and is all the verifier knows about the
loop's variables afterwards, together with the negated guard. It is not "accumulator == F(counter)":
here `x` and `y` both move on every pass, and what stays true is a relation between them (their
total is `n`). The negated guard often is one half of the postcondition by itself. Placeholders:
`n: nat`, the results `x y: nat` that meet in the middle, the guard `x > y`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant x + y == n` | ✗ postcondition `ensures x + y == n` |
| off R2 `invariant y <= x + 1` | ✗ postcondition `ensures x <= y <= x + 1` |
| probe `assert x <= y;` | ✓ known |
| probe `assert x == n / 2;` | ✓ known |
| probe `assert x == y;` | ✗ unknown |

After the loop `x <= y` comes from the negated guard alone, and the two invariants pin `x` down to
`n / 2` (rounded down). `x == y` is unknown: it is false for odd `n`.

### Worked combinations

**W1 · R1 + R2:** the pair `(Fib(n), Fib(n + 1))` as two out-parameters `a`, `b`, where Fib(k) is
the k-th Fibonacci number: Fib(0) = 0, Fib(1) = 1, Fib(k) = Fib(k-1) + Fib(k-2) (`Fib` in
guide.dfy). The body `a, b := b, a + b;` needs the old `a` and `b` on its right (R1). The
invariant relates `a`, `b` and the counter `i` (R2), and the bound `i <= n` with the negated guard
gives `i == n` after the loop.

| Experiment | Verifier |
|---|---|
| off W1 `invariant i <= n` | ✗ postcondition `ensures a == Fib(n) && b == Fib(n + 1)` |
| off W1 `invariant a == Fib(i) && b == Fib(i + 1)` | ✗ postcondition `ensures a == Fib(n) && b == Fib(n + 1)` |
| probe `assert b == Fib(i + 1);` | ✓ known |

Each step's failure is reported twice, once for each half of the `&&`. The probe shows that the
body re-establishes the invariant for the new `i`: Dafny unfolds `Fib(i + 1)` one level by itself.

The exercise combines the two: both out-parameters start in one assignment and move together in
one assignment (R1), and the invariant relates `q` and `r` to `a` and `b` (R2), with the negated
guard supplying `r < b`.

## Traps

- **`/` and `%` are banned.** `return a / b, a % b;` meets the `ensures` with no loop. `./check`
  reports it as "banned for this problem", also inside an invariant or an assert.
- **`r - b` into a `nat`.** Assigning `r - b` to the `nat` variable `r` needs `r >= b` at that point.
  The guard `r >= b` gives it; a guard such as `r > 0` gives "value does not satisfy the subset
  constraints of 'nat'".
- **The guard decides the second half of the ensures.** After the loop the verifier knows the
  negated guard. With `while r >= b` that is `r < b`; with `while r > b` it is only `r <= b`, and
  `r < b` fails.
- **Move `q` and `r` together.** Each pass must keep the invariant: one more `b` in `q · b`, one
  fewer `b` in `r`. Subtracting anything else from `r` makes the invariant "not maintained".
- **Mixing `&&` and `||` needs parentheses.** `A && B || C && D` is a resolution error in Dafny;
  write `(A && B) || (C && D)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a method with two results | `method M(x: int) returns (lo: int, hi: int)` | R1 |
| set both results at once | `lo, hi := e1, e2;` (right sides use the old values) | R1 |
| swap two variables | `lo, hi := hi, lo;` | R1 |
| call it and bind both results | `var q, r := DivMod(17, 5);` | R1 |
| a loop whose variables move together | `invariant` relating them, e.g. `x + y == n` | R2 |
| the other half of the ensures after the loop | choose the guard so that its negation is that half | R2 |
| a loop with a counter and a pair of results | `invariant i <= n` and `invariant a == F(i) && b == G(i)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
