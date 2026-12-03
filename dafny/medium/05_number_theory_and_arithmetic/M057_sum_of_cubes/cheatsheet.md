# M057 · Sum of cubes: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions on `nat`, `if`,
integer arithmetic. **New here:** induction by a recursive lemma call under `{:induction false}`,
a helper lemma you state yourself (and Dafny's automatic induction for it), and `calc` chains with
a lemma call as a step's hint.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M057` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the missing fact: the induction hypothesis (R1) or a helper call (R2) |
| the calculation step between the previous line and this line could not be proved | the step that ends at this line of a `calc` does not follow from the line before it and the context | a hint `{ L(x); }` on that step (R3), or split it into smaller steps |
| assertion might not hold | the asserted fact is not known there | the lemma call that would supply it, before the assert |
| Verification out of resource | the verifier gave up searching; often a nonlinear goal (products of unknowns) it cannot settle | give it the fact it lacks, or smaller `calc` steps |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 2` may be negative where a `nat` is expected | call at an argument known to be `>= 0` (inside `if n > 0`, use `n - 1`) |

---

## Part 1 · `Nicomachus`

Statement: the sum of the first `n` cubes, `SumCubes(n)`, equals the square of the sum of the first
`n` numbers, `SumTo(n) * SumTo(n)`. Both functions add their last term to the value at `n - 1`.

### Induction

**R1 · a lemma that calls itself on `n - 1`** changes the **context**: the call `R1_sumsq(n - 1);`
puts the lemma's own `ensures` at `n - 1` into the context. That is the induction hypothesis. The
verifier checks that `n - 1` is smaller and still a `nat` (it is inside `if n > 0`), so the
recursion is a proof by induction; `n = 0` is the base case. `{:induction false}` turns off Dafny's
automatic induction, which would otherwise supply the call by itself; then the step really is
needed. The unfolding of the function one level (`SumSq(n) == SumSq(n - 1) + n * n`) is known
without any step. Placeholders: `SumSq(n) = 1·1 + … + n·n`, the closed form
`6 * SumSq(n) == n * (n + 1) * (2 * n + 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert SumSq(n) == SumSq(n - 1) + n * n;` | ✓ known |
| probe `assert 6 * SumSq(n - 1) == (n - 1) * n * (2 * n - 1);` | ✗ unknown |
| off R1 `R1_sumsq(n - 1);` | ✗ postcondition `ensures 6 * SumSq(n) == n * (n + 1) * (2 * n + 1)` |

### A helper lemma

**R2 · a helper lemma you state yourself, then call,** changes the **context**: `OddsSq(2 * k);`
puts `OddsSq`'s `ensures` at the argument `2 * k` into the context, and at no other argument (so
`Odds(k) == k * k` stays unknown). Learner lemmas may go anywhere outside the spec regions. A
helper **without** `{:induction false}` may have an empty body `{}` when its proof is a plain
induction on `n`: Dafny's automatic induction does it. The probe in `OddsSq`'s header adds
`{:induction false}` and the empty body no longer verifies. Placeholders:
`Odds(n) = 1 + 3 + … + (2n - 1)`, the helper `OddsSq(n)` with `ensures Odds(n) == n * n`.

| Experiment | Verifier |
|---|---|
| probe `{:induction false}` | ✗ postcondition `ensures Odds(n) == n * n` |
| probe `assert Odds(2 * k) == (2 * k) * (2 * k);` | ✗ unknown |
| off R2 `OddsSq(2 * k);` | ✗ postcondition `ensures Odds(2 * k) == 4 * k * k` |
| probe `assert Odds(k) == k * k;` | ✗ unknown |

### A calc chain with a hint

**R3 · `calc { e0; == { hint } e1; == e2; }`** changes the **goal**: the equation `e0 == e2`
becomes a chain of steps, and each step is proved on its own. A hint `{ L(x); }` between two lines
adds `L`'s `ensures` at `x` for that one step only. After the calc the verifier knows `e0 == e2`,
but not the hint's fact: the probe after the calc fails. (Dafny reports that failing probe as
"out of resource": from `Odds(n) * Odds(n) == n * n * n * n` alone it would have to take a square
root.) `R3_calc` carries `{:induction false}` for symmetry with the exercise; it is not what makes
the hint needed. Without it, the step off still fails, but Dafny reports "Verification out of
resource" on `R3_calc` instead of the calc step. Placeholders: `Odds` and `OddsSq` from R2.

| Experiment | Verifier |
|---|---|
| off R3 `== { OddsSq(n); }` | ✗ calc step `(n * n) * (n * n);` |
| probe `assert Odds(n) == n * n;` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2 + R3:** `Fourth(n) == Odds(n) * Odds(n)` by induction on `n`, where `Fourth` adds
`(2k - 1) * (2k(k - 1) + 1)` for `k = 1 … n`. Name `b := Odds(n - 1)`, so `Odds(n) == b + 2 * n - 1`.
The helper at `n - 1` gives `b == (n - 1) * (n - 1)` (R2). A calc expands the square; the induction
hypothesis (R1) is the hint of the step that replaces `b * b` by `Fourth(n - 1)` (R3); the last step
is arithmetic with the helper's fact.

| Experiment | Verifier |
|---|---|
| off W1 `OddsSq(n - 1);` | ✗ calc step `== Fourth(n);` |
| probe `assert b == (n - 1) * (n - 1);` | ✓ known |
| off W1 `== { W1_fourth(n - 1); }` | ✗ calc step `Fourth(n - 1) + 2 * (2 * n - 1) * b + (2 * n - 1) * (2 * n - 1);` |

Each missing fact shows up on the one calc step that needs it: that is what the calc is for. The
exercise has the same shape: an induction hypothesis as a hint, and a helper lemma for the other
sum.

## Traps

- **`{:induction false}` on `Nicomachus`.** Without it, Dafny's automatic induction would supply
  the hypothesis `Nicomachus(n - 1)` by itself (the helper call alone would then be enough). It is
  on the spec lemma so that you write that call yourself (R1). Your own helper lemma does not need
  it, and without it an empty body is enough for a plain induction (R2).
- **The induction hypothesis is a call, not a fact you can assume.** It is available only where you
  call it, and inside a `calc` hint only for that step (R3).
- **Call at `n - 1`, inside `if n > 0`.** At `n - 2` the argument may be
  negative: "value does not satisfy the subset constraints of 'nat'".
- **Products of unknowns (nonlinear arithmetic).** Once the induction hypothesis and the closed
  form of `SumTo` are both in context, the verifier closes the goal by itself: the two calls
  `Nicomachus(n - 1);` and the helper call at `n - 1`, with no calc, verify. What it cannot do is
  invent those facts; drop either call and the only error is the postcondition of `Nicomachus`,
  which does not say what is missing. The calc (R3) is the readable form, and it shows which step
  fails. If a step with products still fails, split it into smaller steps.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on `n` | `if n > 0 { L(n - 1); }` inside lemma `L` | R1 |
| keep Dafny from doing the induction | `lemma {:induction false} L(n: nat)` | R1 |
| a fact about a function at one argument | a helper `lemma H(m: nat) ensures …`, then `H(x);` | R2 |
| prove a plain induction with no body | a helper lemma without `{:induction false}`, body `{}` | R2 |
| an equation in readable steps | `calc { e0; == e1; == e2; }` | R3 |
| a fact for one step only | `== { L(x); }` between the two lines | R3 |
| name a subterm | `var b := Odds(n - 1);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
