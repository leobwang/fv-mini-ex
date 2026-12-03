# E070 · Memoized evaluation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`. E035 (*Evaluate by computation*): `assert(F) by (compute);` evaluates a closed term (no
free variables) with Verus's interpreter instead of the SMT solver. **New here:**
`#[verifier::memoize]`, and `by (compute_only)` as the strict form of `by (compute)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E070` checks that.
A failing `by (compute)` or `by (compute_only)` probe does not report an ordinary failed goal: the
interpreter stops Verus with one error and no `verification results` line. Those rows say
`✗ unknown`, and the paragraph above the table gives the error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the SMT solver unfolds a recursive spec fn one level per use, so it cannot reach a deep value such as `fib(80)` | evaluate the clause with the interpreter: `assert(F) by (compute_only);` (R2) |
| `assert_by_compute timed out`, pointing into a spec fn's body | the interpreter ran out of time; a spec fn with two recursive calls makes exponentially many calls when evaluated as written | `#[verifier::memoize]` on that spec fn (R1) |
| `assert_by_compute_only failed to simplify down to true. Instead got: …` | the interpreter finished but something is left, e.g. a variable (`228826127 + x > x`) | `by (compute)` to hand the rest to the SMT solver (R2) |
| `assert_by_compute exceeded maximum recursion depth` | a recursive call has a variable argument (`lucas_memo(n)`), so it never reaches the base case | assert the closed term (`lucas_memo(50)`) instead (W1) |
| ``expression simplifies to `a == b`, which evaluates to false`` | the interpreter computed the value and it differs from the one you wrote | fix the number |

These interpreter errors end the run before the `verification results` line, so `./check` reports
`FAIL`, not `TODO`.

---

## Part 1 · `fib80`

Statement: `fib(80) == 23416728348467685`, where `fib(0) == 0`, `fib(1) == 1` and
`fib(n) == fib(n - 1) + fib(n - 2)` for `n ≥ 2`.

### Memoization

**R1 · `#[verifier::memoize]`** on a `spec fn` changes how a **goal** is evaluated by
`by (compute_only)`: no fact about the function changes, but the interpreter stores the value of each
call the first time it computes it and reuses it afterwards. `lucas_memo(60)` then costs 61
evaluations instead of about 10^12. Without the attribute a small value still evaluates
(`lucas(15)`, a few thousand calls), but `lucas(60)` never finishes: Verus stops with
`assert_by_compute timed out`. With the step off, only the SMT solver is left, and it unfolds one
level. Placeholders: `lucas(n)`, the Lucas numbers `2, 1, 3, 4, 7, 11, …` (each the sum of the
previous two), and `lucas_memo`, the same definition marked `#[verifier::memoize]`.

| Experiment | Verifier |
|---|---|
| probe `assert(lucas(15) == 1364) by (compute_only);` | ✓ known |
| probe `assert(lucas(60) == 3461452808002) by (compute_only);` | ✗ unknown |
| off R1 `assert(lucas_memo(60) == 3461452808002) by (compute_only);` | ✗ postcondition `lucas_memo(60) == 3461452808002,` |

The attribute is a line of the function's declaration, so in the exercise it must sit outside fib's
frozen region: on the line directly above its `// BEGIN SPEC` marker. Rust attaches an attribute to
the next item, and comment lines in between do not matter.

### Compute only

**R2 · `by (compute_only)` vs `by (compute)`**: both change the **goal** by running the interpreter
on it first. `by (compute_only)` must reduce the whole assertion to `true`; anything left over stops
Verus with `failed to simplify down to true. Instead got: 228826127 + x > x`. `by (compute)` hands
what is left to the SMT solver, which can reason about `x`. On a closed equation such as
`fib(80) == …` nothing is left, so both work; `compute_only` says that the interpreter alone decides.
Placeholders: `lucas_memo`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(lucas_memo(40) + x > x) by (compute_only);` | ✗ unknown |
| off R2 `assert(lucas_memo(40) + x > x) by (compute);` | ✗ postcondition `lucas_memo(40) + x > x,` |

### Worked combinations

**W1 · R1 + R2 on a variable with a known value:** the interpreter works on closed terms and ignores
the `requires`. `lucas_memo(n)` with `n == 50` known still has the variable `n`, and evaluating it
fails with `assert_by_compute exceeded maximum recursion depth`: `n` never reaches 0 or 1. Assert
the closed term `lucas_memo(50) == 28143753123` instead; the SMT solver then puts `n == 50` and that
fact together to prove `lucas_memo(n) > 1000000000`.

| Experiment | Verifier |
|---|---|
| probe `assert(lucas_memo(n) > 1000000000) by (compute_only);` | ✗ unknown |
| off W1 `assert(lucas_memo(50) == 28143753123) by (compute_only);` | ✗ postcondition `lucas_memo(n) > 1000000000,` |

The exercise needs R1 and R2 only: its goal is already a closed term.

## Traps

- **The attribute goes outside the frozen region**, on the line directly above fib's `// BEGIN SPEC`
  marker (R1). Inside the region, `./check` reports a changed spec.
- **Without memoize the run stops, it does not fail a goal.** `assert_by_compute timed out` ends
  Verus before the results line, so `./check` says `FAIL` rather than `TODO` (R1).
- **`by (compute)` also works here** once fib is memoized; the checker cannot tell the two apart on
  a closed goal. `compute_only` is the habit to build: it fails loudly when anything is left over
  (R2).
- **The interpreter ignores `requires` and variables** (W1). Give it closed terms.
- **Other routes do not get through.** `reveal_with_fuel(fib, 81)` exceeds the resource limit, and a
  chain of 79 `assert(fib(k) == …);` lines fails partway. Raising the limit with
  `#[verifier::rlimit]` is banned.
- **A wrong number is caught by the interpreter**, with ``expression simplifies to `a == b`, which
  evaluates to false``.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| evaluate a doubly recursive spec fn at a large argument | `#[verifier::memoize]` on the line above `spec fn f` | R1 |
| memoize a frozen spec fn | the attribute on the line above its `// BEGIN SPEC` marker | R1 |
| prove a closed term by the interpreter alone | `assert(F) by (compute_only);` | R2 |
| evaluate, then let SMT finish (variables left) | `assert(F) by (compute);` | R2 |
| a variable whose value is known | assert the closed term `f(50) == v`; SMT substitutes | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
