# M012 · Function by method: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: recursive functions, methods, `requires`/`ensures`, loops with
invariants. **New here:** `function … by method` (a spec expression with compiled code beside it),
a loop invariant tying a local to the function at the loop index, simultaneous assignment, and the
two-value invariant for a function that looks back two steps.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M012` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the line `by method`) | the value this `return` gives is not known to equal the function's expression | an invariant that ties the returned local to the function (R2, R4) |
| out-parameter '#result', which is subject to definite-assignment rules, might be uninitialized at this return point | the by method body can end without a `return` | end the body with `return v;` (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant for `i + 1` | carry the second value too (R4), or update both locals at once (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the index in the invariant (off by one) |
| value does not satisfy the subset constraints of 'nat' | an `int` local is returned as a `nat` and nothing says it is `>= 0` | the invariant tying it to a `nat` function supplies that |
| decreases clause might not decrease | the by method calls its own function at the same argument | compute the value with a loop instead |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Fib`

Statement: `Fib` is defined by its doubly recursive expression. Write the by method body that
compiled code runs: a loop whose result is proved equal to `Fib(n)`.

### The by method and its hidden postcondition

**R1 · `function F(x) { e } by method { body }`** changes the **goal list**. `F` has two bodies.
The expression `e` is what `F` means: callers and proofs see only `e`. The method body is what
compiled code runs. The method body gets one goal, like a hidden `ensures`: every `return v;` must
give `v == e`. Dafny reports a miss as "a postcondition could not be proved", with the line
`by method` as its related location. The body has no named result variable; it ends with
`return v;`. Placeholders: `a b: int`, the function `R1_Max(a, b)`.

| Experiment | Verifier |
|---|---|
| off R1 `if a < b { return b; }` | ✗ postcondition `by method` |
| probe `assert a >= b;` | ✓ known |
| probe `assert R1_Max(3, 7) == 7;` | ✓ known |

The second probe sits in a lemma: a caller computes `R1_Max(3, 7)` from the expression, not from
the method body.

### The loop

**R2 · `invariant p == F(i)`** (a local tied to the function at the loop index) changes the
**goal list**: the three loop goals of `for` with an invariant. It is kept by one pass because the
verifier unfolds `F(i + 1)` one level by itself: `F(i + 1)` is defined from `F(i)`. After the loop,
the invariant at `i = n` is `p == F(n)`. Placeholders: `n: nat`, `F = Pow2`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant p == Pow2(i)` | ✗ postcondition `ensures p == Pow2(n)` |
| probe `assert Pow2(i + 1) == 2 * Pow2(i);` | ✓ known |

### Two values per step

**R3 · `x, y := e1, e2;`** (simultaneous assignment) changes the **context**: both right-hand
sides are evaluated with the old values of `x` and `y`, then both change at once. Two separate
assignments are different: the second one sees the new `x`. Placeholders: `a b: int`.

| Experiment | Verifier |
|---|---|
| off R3 `x, y := y, x + y;` | ✗ postcondition `ensures x == b && y == a + b` |
| probe `assert y == a + b;` | ✗ unknown |
| probe `assert y == b + b;` | ✓ known |

Without the step both halves of the `ensures` fail (two errors on the same clause). The probes are
in `R3_sequential`, which writes `x := y; y := x + y;`: there `y` ends as `b + b`, not `a + b`.

**R4 · two consecutive values in the invariant** changes the **goal list**. A function that looks
back two steps (`F(i + 2)` from `F(i + 1)` and `F(i)`) cannot be followed with one invariant
`x == F(i)`: one pass must then produce `F(i + 1)` from nothing it knows. With a second local and
`y == F(i + 1)`, the verifier unfolds `F(i + 2)` to `y + x` and the pass goes through.
Placeholders: `n: nat`, `F = Lucas`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant y == Lucas(i + 1)` | ✗ invariant maintained `invariant x == Lucas(i)` |
| probe `assert x + y == Lucas(i + 2);` | ✓ known |

### Worked combination

**W1 · R1 + R3 + R4:** `Pell(n)` (0, 1, 2, 5, 12, …: twice the previous value plus the one before)
with a loop carrying two consecutive values as its by method.

| Experiment | Verifier |
|---|---|
| off W1 `invariant x == Pell(i) && y == Pell(i + 1)` | ✗ postcondition `by method` |
| off W1 `x, y := y, 2 * y + x;` | ✗ invariant maintained `invariant x == Pell(i) && y == Pell(i + 1)` |

The exercise's `Fib` is W1's shape: `Pell` with `x + y` in place of `2 * y + x`.

## Part 2 · `SumSquares`

Statement: `SumSquares(n) = n * n + … + 1 * 1` by its recursive expression. Write the by method
body: one running total in a loop, returned at the end. It uses R1 and R2 only; W2 is the same
shape on another function.

### Worked combination

**W2 · R1 + R2:** `Tri(n) = 0 + 1 + … + n` with a loop as its by method. The loop counts
`i = 1 … n`, so before pass `i` the total holds `Tri(i - 1)`. After the loop (`i = n + 1`) that is
`Tri(n)`, the value R1 asks the `return` to give.

| Experiment | Verifier |
|---|---|
| probe `invariant t == Tri(i)` | ✗ invariant on entry `invariant t == Tri(i)` |
| off W2 `invariant t == Tri(i - 1)` | ✗ postcondition `by method` |
| probe `assert t == Tri(n);` | ✓ known |

The first probe is the off-by-one invariant: before the first pass `i = 1` and `t = 0`, but
`Tri(1) = 1`.

The exercise's `SumSquares` is W2's shape.

## Traps

- **The stub's errors.** An empty by method body gives "a postcondition could not be proved" and
  "out-parameter '#result' … might be uninitialized": the body must end with `return v;`.
- **Calling the function in its own by method.** `return Fib(n);` fails with "decreases clause
  might not decrease". Calls on smaller arguments do verify, but compiled code then runs the by
  method recursively, as slowly as the definition. The point of the exercise is the loop.
- **Two assignments are not one.** `x := y; y := x + y;` uses the new `x` in the second line, and
  the invariant is "not maintained". Write `x, y := y, x + y;` (R3).
- **Off by one.** With `for i := 1 to n + 1`, the total before pass `i` is about `i - 1`. The
  invariant written with `i` is false on entry (W2's first probe).
- **The `nat` error at `return s;`.** `var s := 0;` makes `s` an `int`. Without the invariant,
  returning it as a `nat` also fails "value does not satisfy the subset constraints of 'nat'"; the
  invariant `s == SumSquares(…)` fixes both errors.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a spec function with fast compiled code | `function F(n: nat): nat { e } by method { … return v; }` | R1 |
| the by method's goal | every `return v;` gives `v == e`; a miss is reported at `by method` | R1 |
| a loop computing `F(n)` | `for i := 0 to n invariant x == F(i) { … }`, then `return x;` | R2 |
| a loop counting `1 .. n` | `for i := 1 to n + 1 invariant s == F(i - 1) { … }` | W2 |
| update two locals from their old values | `x, y := y, x + y;` | R3 |
| follow a function that looks back two steps | two locals and `invariant x == F(i) && y == F(i + 1)` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
