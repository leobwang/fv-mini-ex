# E038 · Compose: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas with `requires`/`ensures`, `forall` in a contract.
**New here:** function types `int -> int`, applying a function value `f(x)`, lambdas `x => e`, and
functions that take and return functions.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E038` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the function value the body returns does not give, at every `x`, what the `ensures` says | check the lambda's body at an arbitrary `x`: which function is applied first? |
| unresolved identifier: x (+ Function body type mismatch (expected int -> int, got int)) | a resolution error: the body is an `int` expression that mentions `x`, but nothing introduces `x` | make the body a lambda: `x => …` |
| incorrect argument type for function application parameter (expected int, found int -> int) | a resolution error: a function was passed where an `int` is expected, as in `f(f)` | apply to a number (`f(f(x))` inside a lambda), or call a function that takes functions |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Compose`

Statement: `Compose(f, g)` is the function "f after g": at every `x` it gives `f(g(x))`.

### Function types and application

**R1 · a parameter of function type, `f: int -> int`, applied as `f(x)`.** `int -> int` is a
**total** function type: `f(x)` is defined for every `int` `x`, with no precondition and no heap
reads, so applying it needs no proof. A `requires` about `f` changes the **context**: it is all the
verifier knows about `f`. Without one, `f` is an arbitrary function; the only fact about it is that
equal arguments give equal results. Placeholders: `f: int -> int` with `f(x) > x` everywhere.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall x :: f(x) > x` | ✗ postcondition `ensures f(f(0)) >= 2` |
| probe `assert f(0) >= 1;` | ✓ known |
| probe `assert f(0) == 1;` | ✗ unknown |
| probe `assert f(3 - 3) == f(0);` | ✓ known |

The exercise's `f` and `g` have no `requires` at all: its body can only apply them.

### A function whose result is a lambda

**R2 · `function F(k: int): int -> int { x => e }`.** A function may return a function; its body is
then a lambda `x => e`, whose parameter type is inferred from the result type. The body changes the
**context** everywhere: `Shift(k)` is that lambda, and applying it, `Shift(10)(5)`, runs the
lambda's body with `x = 5`. The verifier does this by itself, also under a `forall`. A function
written with no body is legal, but then it is an arbitrary function of its type and nothing about
its results is known. Placeholders: `Shift(k)`, the function that adds `k`.

| Experiment | Verifier |
|---|---|
| off R2 `{ x => x + k }` | ✗ postcondition `ensures Shift(10)(5) == 15` · ✗ postcondition `ensures forall x :: Shift(k)(x) - k == x` |
| probe `assert Shift(k) == (y => y + k);` | ✓ known |
| probe `assert Shift(1) == (x => 1 + x);` | ✗ unknown |

The two probes: a function value equals a lambda that is literally its body (renaming `x` to `y`
does not matter), but not a lambda that only gives the same results (`x + 1` versus `1 + x`). That
is why the exercise's `ensures` compare results at every `x`, never the functions themselves.

### Worked combinations

**W1 · R1 + R2:** `Plus(f, k)` takes a function and returns a new one, `x => f(x) + k`: inside the
lambda it applies its parameter (R1). A caller can pass it one of its own results,
`Plus(Plus(f, 1), 2)`; the verifier unfolds both calls and both lambdas by itself. Two function
values are known equal only when they are the same lambda.

| Experiment | Verifier |
|---|---|
| off W1 `{ x => f(x) + k }` | ✗ postcondition `ensures Plus(Plus(f, 1), 2)(7) >= 3` |
| off W1 `requires forall x :: f(x) >= 0` | ✗ postcondition `ensures Plus(Plus(f, 1), 2)(7) >= 3` |
| probe `assert Plus(Plus(f, 1), 2)(7) == f(7) + 3;` | ✓ known |
| probe `assert Plus(Plus(f, 1), 2) == Plus(f, 3);` | ✗ unknown |

`Compose` is R2 with two function parameters applied inside the lambda, like `f` in `Plus`.

## Part 2 · `Twice`

Statement: `Twice(f)` is the function "f applied twice": at every `x` it gives `f(f(x))`.

It uses no new entry. Its body is a function value: either a call that returns one, as W1 passes a
`Plus` result to `Plus`, or a new lambda as in R2. The verifier can prove `Twice`'s `ensures` from
the `ensures` of the function it calls.

## Traps

- **"f after g" means g first.** `Compose(f, g)(x)` is `f(g(x))`; `x => g(f(x))` fails the
  postcondition.
- **The body must be a function, not a number.** `f(g(x))` alone does not resolve: `x` is unbound
  and the body has type `int`, not `int -> int`. Write `x => …`.
- **Function values are not compared by their results.** `(x => x + 1) == (x => 1 + x)` cannot be
  proved (R2's second probe). State and use facts at a point, `F(..)(x) == …`, as the exercise's
  `ensures` do.
- **`Twice` can verify while `Compose` is still wrong.** At a call, the verifier assumes
  `Compose`'s `ensures` even though `Compose` itself is not proved yet (it also sees the body:
  Dafny functions are transparent). So with the stub `x => 0` in `Compose` only `Compose` reports
  an error. Both bodies must verify.
- **Do not delete a body.** A function with no body is legal (R2's step shows it), but then its
  `ensures` is assumed, not proved: Dafny warns "This ensures clause is part of a bodyless
  function", and Dafny exits with an error code, so `./check` does not report PASS.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a parameter that is a function | `f: int -> int` (total: no precondition, no reads) | R1 |
| apply a function value | `f(3)`, `f(g(x))` | R1 |
| a fact about a function parameter | `requires forall x :: f(x) > x` | R1 |
| return a function | `function F(k: int): int -> int { x => x + k }` | R2 |
| apply a returned function | `F(10)(5)`: the verifier runs the lambda's body | R2 |
| pass a function's result to another function | `Plus(Plus(f, 1), 2)` | W1 |
| say two functions agree | `forall x :: h(x) == k(x)`, not `h == k` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
