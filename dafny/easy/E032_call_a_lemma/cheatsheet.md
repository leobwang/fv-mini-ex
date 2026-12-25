# E032 · Call a lemma: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with an out-parameter, `requires`/`ensures`, recursive functions,
lemmas (a lemma states a fact in its `ensures` and proves it in its body), and `nat` (the integers
`>= 0`). **New here:** calling a lemma from a method, `L(e);`, to bring its `ensures` into the
method's context, and choosing the argument `e`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E032` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; for a recursive function on a symbolic argument, it knows only a bounded number of unfoldings (here one or two), never all the way | call the lemma that gives the missing fact (R1), at the argument the `ensures` mentions (R2) |
| value does not satisfy the subset constraints of 'nat' | a lemma was called at an argument such as `n - 1` that may be negative, but its parameter is a `nat` | call it at an argument known to be `>= 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Gauss`

Statement: `s` is the number `n * (n + 1) / 2`, and the method must prove that it equals
`SumTo(n) = n + (n - 1) + ... + 1 + 0`, defined by recursion. The lemma `SumToFormula` (given, and
proved) states the closed form; the body only has to use it.

### Calling a lemma

**R1 · a lemma call `L(x);`** changes the **context**: `L`'s `ensures` at `x` become known facts
from that line on (and `L`'s `requires` at `x`, if any, become a goal at the call). This is how a
method uses a fact that needs induction. On its own, the verifier unfolds a recursive function a
bounded number of levels on a symbolic argument `n` (here one or two, never all the way; on a literal
such as `3` it evaluates fully), so it never reaches the closed form by itself. Lemmas are ghost: the call is checked but compiled to nothing, so it costs
nothing at run time. Placeholders: `n: nat`, the guide's `Odds(n) = 1 + 3 + ... + (2n - 1)` and its
lemma `OddsSquare(n)`, which ensures `Odds(n) == n * n`.

| Experiment | Verifier |
|---|---|
| probe `assert n > 0 ==> Odds(n) == Odds(n - 1) + 2 * n - 1;` | ✓ known |
| probe `assert Odds(3) == 9;` | ✓ known |
| probe `assert r == Odds(n);` | ✗ unknown |
| off R1 `OddsSquare(n);` | ✗ postcondition `ensures r == Odds(n)` |
| probe `assert Odds(n) == r;` | ✓ known |

The first two probes show what the verifier does alone: a bounded unfolding on `n` (the probe shows
one level; two also verify, three do not), full evaluation on `3`. The third, before the call, is the gap; after the call the same fact is known.

**R2 · the argument of the call.** `L(e);` changes the **context** with `e` in place of `L`'s
parameter, and says nothing about other arguments. Call the lemma at the argument the goal mentions.
Placeholders: `n: nat`, the goal `r == Odds(2 * n)` with `r := 4 * n * n`.

| Experiment | Verifier |
|---|---|
| off R2 `OddsSquare(2 * n);` | ✗ postcondition `ensures r == Odds(2 * n)` |
| probe `assert Odds(2 * n) == 2 * n * (2 * n);` | ✓ known |
| probe `assert Odds(n) == n * n;` | ✗ unknown |

After `OddsSquare(2 * n);` the closed form is known at `2 * n` only; at `n` it is still unknown.

### Worked combinations

**W1 · R1 + R2:** two calls at two arguments, `ensures r == Odds(m) + Odds(n)`. The lemma's facts
are about `Odds`, not about `r`, so a call may come before or after the assignment to `r`: anywhere
before the end of the method. The guide puts one call before and one after.

| Experiment | Verifier |
|---|---|
| off W1 `OddsSquare(m);` | ✗ postcondition `ensures r == Odds(m) + Odds(n)` |
| probe `assert r == Odds(m) + n * n;` | ✓ known |
| off W1 `OddsSquare(n);` | ✗ postcondition `ensures r == Odds(m) + Odds(n)` |

The exercise needs one call, like R1: the lemma that talks about `SumTo`, at the argument in
`ensures s == SumTo(n)`, before or after `s := …`.

## Traps

- **`SumTo` is ghost** (for the specification only). `s := SumTo(n);` is rejected before
  verification: "a call to a ghost function is allowed only in specification contexts". The
  `ensures` and the lemma may use it.
- **The verifier never unfolds a recursive function "all the way" on a symbolic `n`.** It sees a
  bounded number of levels (here one or two: `SumTo(n) == n + (n - 1) + SumTo(n - 2)` verifies for
  `n > 1`, three levels do not) and stops. A fact about every `n` needs induction, and induction
  lives in a lemma; a method gets the fact by calling the lemma.
- **A lemma call is a statement, not a value.** Write `SumToFormula(n);` on its own line; its
  `ensures` become known, and nothing is assigned.
- **Arguments must fit the lemma's parameter types.** `SumToFormula(n - 1)` fails with "value does
  not satisfy the subset constraints of 'nat'", since `n` may be 0.
- **A bounded unfolding can bridge a nearby argument.** In the exercise `SumToFormula(n + 1)` and
  `SumToFormula(n + 2)` also verify: the verifier unfolds `SumTo(n + 2)` down to `SumTo(n)` and does
  the rest by arithmetic. `SumToFormula(n + 3)` and `SumToFormula(0)` do not. Call at the argument
  the goal mentions, and don't rely on such luck.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a lemma's `ensures` inside a method | `L(x);` as a statement, before the point that needs it | R1 |
| the closed form of a recursive function at `e` | call its lemma at exactly `e`: `L(e);` | R2 |
| facts at several arguments | one call per argument: `L(m); L(n);` | W1 |
| where the call goes | anywhere before the end of the method; before or after assignments | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
