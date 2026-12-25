# E005 · Sum of a range: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions whose body is one expression, `if … then … else …` expressions, `requires`,
and `int`/`nat`. **New here:** a function that calls itself, and the termination measure
`decreases e` that proves the calls stop.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E005` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause | there is no `decreases` clause, and the default measure (the parameters in order) does not go down at this call | write `decreases e` with an `e` that goes down at the call (R1) |
| decreases clause might not decrease | the `decreases` you wrote does not go down at this call | measure the distance that the call shrinks (R1) |
| decreases expression must be bounded below by 0 (+ related location: the measure) | at this call the measure may be negative | make the guard send every such case to the base case (R2) |
| decreases expression at index 0 must be bounded below by 0 | the same, for the first component of a tuple measure. The default measure is the tuple of parameters, e.g. `(lo, hi)`, compared left to right: it decreases if `lo` decreases (and `lo` was at least 0 before the call), or if `lo` is unchanged and `hi` decreases. Index 0 is `lo`, an `int` that may be negative | as above, or a different measure (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in the exercise: a test value in `SumRangeTests`, or the law `AddTop` or `EmptyRange`, does not follow from the body | fix the body: compute the test by hand from your definition |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SumRange`

Statement: `SumRange(lo, hi)` is `lo + (lo + 1) + … + (hi - 1)`, and `0` when the range is empty
(`lo >= hi`). It must be recursive, and Dafny must see that the recursion stops. `SumRangeTests`
checks four ranges. `AddTop` (`SumRange(lo, hi + 1) == SumRange(lo, hi) + hi` when `lo <= hi`) and
`EmptyRange` check every range. Their proofs are given.

### The termination measure

**R1 · `decreases e`** with an expression `e` changes the **goal list**: at every recursive call
the verifier must prove that `e` got smaller and that `e` was at least 0 before the call. Without a
clause Dafny uses the parameters in order as the measure: a tuple such as `(x, limit)`, compared
left to right. It decreases if `x` decreases (and `x` was at least 0 before the call), or if `x` is
unchanged and `limit` decreases; "index 0" in an error message is the first component, `x`. In
`R1_Doublings(x, limit)`, `x` goes **up** at the call `R1_Doublings(2 * x, limit)`; the distance to
the limit, `limit - x`, goes down. The clause goes between the signature (and its `requires`) and the body.
Placeholders: `x: int` with `x >= 1`, `limit: int`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases limit - x` | ✗ termination `if x >= limit then 0 else 1 + R1_Doublings(2 * x, limit)` |

### The measure must be at least 0 at every call

**R2 · the `if` guard** changes the **context**: at a call in the `else` branch the verifier knows
the guard is false, and from that alone it must show the measure is at least 0. `R2_Down(k)` has no
clause, so its measure is its one parameter `k`. A guard `k == 0` lets the `else` branch run with a
negative `k`; adding `|| k < 0` sends those cases to the base case. Placeholders: `k: int`, a call
on `k - 2`.

| Experiment | Verifier |
|---|---|
| probe `decreases k + 10` | ✓ known |
| probe `decreases k - 10` | ✗ termination `else 1 + R2_Down(k - 2)` |
| off R2 `\|\| k < 0` | ✗ termination `else 1 + R2_Down(k - 2)` |

Only "at least 0 at the call, and smaller" matters: `k + 10` works as well as `k`, while `k - 10`
can be negative at a call (for `k = 1`).

### Worked combinations

**W1 · R1 + R2:** climb from `pos` to `goal` in steps of `step >= 1` and count the steps. The
measure is the distance left, `goal - pos` (R1). In the `else` branch the guard `pos >= goal` is
false, so the distance is positive at the call (R2). The last step may overshoot, and then the
distance is negative **inside** the call. That is fine: that call takes the base case and makes no
further call.

| Experiment | Verifier |
|---|---|
| off W1 `decreases goal - pos` | ✗ termination `1 + W1_Climb(pos + step, goal, step)` · ✗ termination `function W1_Climb(pos: int, goal: int, step: int): nat` |
| probe `assert goal - pos > 0;` | ✓ known |
| probe `assert goal - (pos + step) >= 0;` | ✗ unknown |

Without the clause there are two errors at the call: "cannot prove termination", and "decreases
expression at index 0 must be bounded below by 0", whose related location is the signature: the
default measure starts with `pos`, an `int` that may be negative. `SumRange` without its clause
gives the same pair.

The exercise is the same shape: one bound moves toward the other, so the measure is the distance
between them (R1), and the guard must catch every empty range, `lo > hi` included (R2).

## Traps

- **The default measure is the parameters in order.** For `SumRange(lo, hi)` that is `lo, hi`, and
  `lo` goes up at the call. With no clause you get two errors at the call: "cannot prove
  termination" and "decreases expression at index 0 must be bounded below by 0" (`lo` is an `int`).
- **`lo == hi` is not enough as the base case.** With `if lo == hi then 0 else …`, a call with
  `lo > hi` never stops: "decreases expression must be bounded below by 0" at the call, and the test
  `SumRange(5, 2) == 0` and `EmptyRange` fail.
- **`decreases hi` does not work:** `hi` does not change at the call. The measure must change.
- **The clause goes outside the spec region,** after `// END SPEC` and before the `{` of the body.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a recursive function stops | `decreases e` between the signature and the body | R1 |
| a bound moves up toward a limit | `decreases limit - x` (the distance left) | R1 |
| know the default | no clause = the parameters in order, e.g. `lo, hi` for `SumRange(lo, hi)` | R1 |
| the measure is ≥ 0 at every call | a guard whose `else` branch implies it, e.g. `if x >= limit then … else …` | R2 |
| a step that may overshoot | fine: only the value before the call must be ≥ 0 | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
