# M008 · Calc chain with inequalities: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if`, induction by a recursive
lemma call (M002), `{:induction false}`, and `calc` chains of `==` steps with a hint per step
(E018). **New here:** an induction whose base case is not 0, `calc` steps with `>=` and `>` mixed
with `==`, and moving a nonlinear fact (a product of unknowns) into a lemma over plain variables
when the verifier runs out of resource.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M008` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the induction hypothesis (R1), or a `calc` that proves it step by step (R2) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma call whose argument may break the lemma's `requires`, e.g. the hypothesis at `n - 1` called when `n - 1` is below the base | guard the call by `n > b`, not `n > 0` (R1) |
| the calculation step between the previous line and this line could not be proved | the step ending at this line does not follow from the line before it and the context | a hint `{ L(x); }` on that step, or a fact stated before the `calc` (R2) |
| Verification out of resource (`Name`), at the lemma's name | the solver gave up searching; the lemma is not shown false. Typical cause: a product of unknowns next to facts about a recursive function | move the nonlinear fact into a lemma over plain variables and call it (R3) |
| this operator cannot continue this calculation | a `calc` mixes directions (`>=` then `<=`) | keep all steps one way: `==`, `>=`, `>` (or `==`, `<=`, `<`) |

Out of resource is kind `out of resource` in the experiment tables. It points at the lemma's name,
not at a step: it does not say which step was too hard.

---

## Part 1 · `Pow2BeatsSquare`

Statement: `Pow2(n) >= n * n` for every `n >= 4`, where `Pow2(n)` is `2^n`, with Dafny's automatic
induction off (`{:induction false}`).

### Induction from a nonzero base

**R1 · induction from base `b`: `requires n >= b`, and the call `L(n - 1)` guarded by `n > b`**
changes the **context**: in the step case, the lemma at `n - 1` (the induction hypothesis) is
known. The guard matters: the call must meet the lemma's own `requires`, `n - 1 >= b`, so it is
made only when `n > b`. The base case `n == b` needed no code here: the verifier works out `Tri`
at 3 by itself. The last probe guards the call by `n > 0` instead, so at `n = 3` it calls the
lemma at 2. Placeholders: `Tri(n) = 0 + 1 + … + n`; `R1_TriAbove(n)` says `Tri(n) >= 2 * n` for
`n >= 3`.

| Experiment | Verifier |
|---|---|
| probe `assert Tri(n - 1) >= 2 * (n - 1);` | ✗ unknown |
| off R1 `R1_TriAbove(n - 1);` | ✗ postcondition `ensures Tri(n) >= 2 * n` |
| probe `assert Tri(n - 1) >= 2 * n - 2;` | ✓ known |
| probe `lemma {:induction false} R1_Bad(n: nat) requires n >= 3 ensures Tri(n) >= 2 * n { if n > 0 { R1_Bad(n - 1); } }` | ✗ precondition `R1_Bad(n - 1);` |

The first two probes sit before and after the call: the hypothesis is unknown before it and known
after it.

### A calc with mixed relations

**R2 · `calc { e0; == e1; >= { L(x); } e2; > e3; }`** changes the **goal**: the inequality
`e0 > e3` becomes a chain of steps, each proved on its own, each with its own hint. The chain
proves `e0 R e3` where `R` is the strongest relation along it: steps that are all `==` or `>=` give
`>=`, and one `>` step makes the whole chain `>`. All steps must point the same way (`==` with `>=`
and `>`, or `==` with `<=` and `<`). An operator and its hint may stand on separate lines, so
toggling the hint keeps the operator. A hint's fact holds for its own step only: after the calc it
is unknown (the last probe). Placeholders: `R2_TriPast(n)` says `Tri(n) > 2 * n + 1` for `n >= 4`;
its hint is R1's lemma at `n - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert Tri(n) > 2 * n + 1;` | ✗ unknown |
| off R2 `{ R1_TriAbove(n - 1); }` | ✗ calc step `n + 2 * (n - 1);` |
| probe `assert Tri(n - 1) + 2 >= 2 * n;` | ✗ unknown |

The first probe is the goal itself, before the calc: unknown. After the calc it holds (the lemma
verifies), but the hint's fact about `Tri(n - 1)` does not.

### A nonlinear fact over plain variables

**R3 · a lemma over plain variables, `lemma L(x: nat) ensures x * x >= x {}`, called at a function
value `L(F(n));`** changes the **context**: it adds `F(n) * F(n) >= F(n)`. A product of two
unknowns is nonlinear arithmetic, which the solver handles by searching. Next to the facts about a
recursive function (here `Pow3`, unfolded on demand) the search can blow up, and the verifier
answers "Verification out of resource": it gave up, it did not find the fact false. Over a plain
variable the same fact verifies with an empty body (`R3_SqGe`): a lemma's body is proved with only
its own `requires` in context. Here the same fact as an inline `assert` (the probe) runs out of
resource too: an `assert` is proved in the context at its line, which is just as crowded. How
crowded is too crowded is hard to predict, and an `assert` placed before the facts that crowd it
can get through (W1's first probe). The helper lemma is the form that does not depend on where it
sits. Placeholders: `Pow3(n) = 3^n`; `R3_PowSq(n)` says `Pow3(n) * Pow3(n) >= Pow3(n)`.

| Experiment | Verifier |
|---|---|
| probe `assert Pow3(n) * Pow3(n) >= Pow3(n);` | ✗ out of resource `R3_PowSq` |
| off R3 `R3_SqGe(Pow3(n));` | ✗ out of resource `R3_PowSq` |

### Worked combination

**W1 · R1 + R2 + R3:** `Pow3(n) >= 2 * (n * n)` for `n >= 2` (at `n = 1` it fails: `3 < 4`). Base
2, so the hypothesis call at `n - 1` is guarded by `n > 2` (R1). The hypothesis is a statement
before the calc, so its fact holds in every step. The step case is a calc of `==` and `>=` steps
from `Pow3(n)` down to `2 * (n * n)` (R2). One step needs `(n - 1) * (n - 1) >= 2 * (n - 1)`, a
product of unknowns: its hint is a lemma over plain variables, `W1_MulMono(a, b, c)`
(`a >= b` gives `a * c >= b * c`), at `(n - 1, 2, n - 1)` (R3). The probes state that fact as an
inline `assert` instead, on both sides of the hypothesis: before it, no `Pow3` fact is in context
yet and the `assert` verifies; right after it, the same `assert` runs out of resource.

| Experiment | Verifier |
|---|---|
| probe `assert 2 * (n - 1) <= (n - 1) * (n - 1);` | ✓ known |
| off W1 `W1_Pow3Above(n - 1);` | ✗ calc step `>= 3 * (2 * ((n - 1) * (n - 1)));` |
| probe `assert (n - 1) * (n - 1) >= 2 * (n - 1);` | ✗ out of resource `W1_Pow3Above` |
| off W1 `{ W1_MulMono(n - 1, 2, n - 1); }` | ✗ out of resource `W1_Pow3Above` |

`Pow2BeatsSquare` has the same shape with base 4 and its own constants. Work the chain out on
paper first: from `2 * (n - 1)^2` to `n^2 = (n - 1)^2 + 2(n - 1) + 1`, which product fact about
`k = n - 1` makes every other step linear?

## Traps

- **"Out of resource" is not "false".** The solver gave up. Here it means: a product of unknowns
  is being proved next to the `Pow2` facts. Move that one fact into a lemma over a plain variable
  (R3). Measured on the exercise: the hypothesis alone, the chain without the helper's hint, and
  the product fact as an inline `assert` right after the hypothesis all run out of resource.
- **Where a fact sits decides what is in context, and that is fragile.** The product fact never
  mentions `Pow2`, so anything that keeps the `Pow2` facts away from it works. Each of these
  verifies on the exercise (measured), with no helper: the inline `assert` one line earlier,
  *before* the hypothesis call (even with no calc at all:
  `if n > 4 { assert (n - 1) * (n - 1) >= 4 * (n - 1); Pow2BeatsSquare(n - 1); }`); the same
  `assert` after the call but cut off from it by `assert {:split_here} true;`; the same `assert` as
  the hint of its calc step, `>= { assert (n - 1) * (n - 1) >= 4 * (n - 1); }`; and the hypothesis
  as the hint of its own calc step (`>= { Pow2BeatsSquare(n - 1); }`), which leaves no `Pow2` fact
  around the other steps, so they need no nonlinear hint at all. They are valid proofs, but small
  edits flip them: moving the `assert` below the call, or writing the hint as
  `{ var k := n - 1; assert k * k >= 4 * k; }`, runs out of resource again. The helper lemma
  verified in every arrangement tried, which is why the exercise teaches it. The calc is for
  readability, not for the verifier: `Pow2BeatsSquare(n - 1); SquareAbove(n - 1);` with no calc
  verifies too. Write the chain anyway: it is how you find which product fact to isolate.
- **Guard the hypothesis by the base, not by 0.** With `if n > 0` the call at `n - 1` happens at
  `n = 4`, where `n - 1 = 3` breaks the `requires`: "a precondition for this call could not be
  proved".
- **`{:induction false}` on `Pow2BeatsSquare`.** Without it Dafny tries automatic induction on
  the empty body and runs out of resource instead of reporting an ordinary error. With it, the
  empty body fails with a postcondition error, and the induction hypothesis is the call you write.
- **One direction per calc.** `>=` and `<=` in the same chain gives "this operator cannot
  continue this calculation".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction from base `b` | `if n > b { L(n - 1); }`; the base case is often automatic | R1 |
| an inequality in readable steps | `calc { e0; == e1; >= { hint } e2; >= e3; }` proves `e0 >= e3` | R2 |
| a strict result | one `>` step in the chain makes it `e0 > en` | R2 |
| a fact for one step only | `>= { L(x); }` on that step | R2 |
| a fact for every step | a statement `L(x);` before the `calc` | W1 |
| a product of unknowns that runs out of resource in context | `lemma M(k: nat) requires k >= c ensures k * k >= c * k {}`, called as a hint `{ M(n - 1); }` | R3, W1 |
| monotonicity of multiplication | `lemma Mono(a: nat, b: nat, c: nat) requires a >= b ensures a * c >= b * c {}` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
