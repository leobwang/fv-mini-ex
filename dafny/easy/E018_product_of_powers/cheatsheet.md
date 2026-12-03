# E018 · Product of powers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, `if`, integer
arithmetic. **New here:** calling a lemma at chosen arguments, `calc` chains with a hint per step,
and what `{:induction false}` turns off.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E018` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the missing fact: a lemma call (R1), or a `calc` that proves the equation step by step (R2) |
| the calculation step between the previous line and this line could not be proved | the step that ends at this line of a `calc` does not follow from the line before it and the context | a hint `{ L(x); }` on that step (R2), at the arguments that match the terms in the step (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource | the verifier gave up searching; often a goal with products of unknowns | give it the fact it lacks, or smaller `calc` steps |

---

## Part 1 · `ThreePowers`

Statement: `Pow2(a + b + c) == Pow2(a) * Pow2(b) * Pow2(c)`, where `Pow2(n)` is 2 to the power
`n`, defined by recursion on `n`. `Pow2Add(a, b)` (two summands) is already proved and may be
called. `ThreePowers` is marked `{:induction false}`: Dafny does not try induction on it, so it is
sure to need a body that supplies the steps.

### Calling a lemma

**R1 · a lemma call `L(x);`** changes the **context**: `L`'s `ensures`, with its parameter replaced
by the argument `x`, is known after the call, at that argument only. The argument may be any
expression (`2 * k`, `a + b`). The guide's helper `DblIs` has an empty body: Dafny's automatic
induction proves it. Adding `{:induction false}` to its header (the first probe) turns automatic
induction off, and the empty body no longer verifies. The attribute guarantees that a lemma needs
a body; the exercise's `ThreePowers` carries it. Placeholders: `Dbl(n) = 2 + … + 2` (`n` times),
`DblIs(n)` with `ensures Dbl(n) == 2 * n`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `{:induction false}` | ✗ postcondition `ensures Dbl(n) == 2 * n` |
| probe `assert Dbl(2 * k) == 4 * k;` | ✗ unknown |
| off R1 `DblIs(2 * k);` | ✗ postcondition `ensures Dbl(2 * k) == 4 * k` |
| probe `assert Dbl(k) == 2 * k;` | ✗ unknown |

Before the call the fact is unknown; after it, the verifier knows `Dbl(2 * k) == 4 * k` but still
not `Dbl(k) == 2 * k`: the call speaks about its own argument only.

### A calc chain with hints

**R2 · `calc { e0; == { L(x); } e1; == { L(y); } e2; }`** changes the **goal**: the equation
`e0 == e2` becomes a chain of steps, each proved on its own. A hint `{ L(x); }` written between two
lines adds `L`'s `ensures` at `x` for that one step only. After the calc the verifier knows
`e0 == e2`, but not the hints' facts: the probe after the calc fails. A step with no hint
(`== e2;`) must follow from the context alone. `R2_calc` carries `{:induction false}`: without it,
automatic induction proves it even with the first hint removed. Placeholders: `x y: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `== { DblIs(x); }` | ✗ calc step `2 * x + Dbl(y);` |
| off R2 `== { DblIs(y); }` | ✗ calc step `2 * x + 2 * y;` |
| probe `assert Dbl(x) == 2 * x;` | ✗ unknown |

Each missing hint shows up on the one step that needs it: the error points at the line that ends
that step.

### Worked combinations

**W1 · R1 + R2:** `Dbl(k + 1) + Dbl(k) == 4 * k + 2` as a calc. The first hint calls `DblIs` at the
compound argument `k + 1`, so the fact it adds is about the term `Dbl(k + 1)` that the step
rewrites. The second rewrites `Dbl(k)`; the last step is arithmetic and needs no hint.

| Experiment | Verifier |
|---|---|
| off W1 `== { DblIs(k + 1); }` | ✗ calc step `2 * (k + 1) + Dbl(k);` |
| off W1 `== { DblIs(k); }` | ✗ calc step `2 * (k + 1) + 2 * k;` |

The exercise has the same shape: two steps, each with a lemma hint at the arguments of the term it
rewrites, the second one inside a product.

## Traps

- **`{:induction false}` on `ThreePowers`.** It turns off Dafny's automatic induction, so the
  verifier does not look for a proof by induction on its own. An empty body fails with "a
  postcondition could not be proved on this return path": the steps must come from you (the
  `{:induction false}` probe in R1 shows the same on the guide's helper). At the pinned Dafny the
  empty body fails even without the attribute; the attribute guarantees that this stays true.
- **`a + b + c` is `(a + b) + c`.** `+` groups to the left, so the split that matches the term as
  written is `Pow2Add(a + b, c)`, then `Pow2Add(a, b)`. Splitting at `(a, b + c)`, then `(b, c)`,
  verifies too: the verifier knows that `+` is associative.
- **A hint is local to its step.** After the calc only `e0 == en` is known, not the facts the hints
  added (the R2 probe).
- **The calc is the readable form, not the only one.** The two hint calls written as plain
  statements in the body also verify; the calc shows which step needs which fact. With only one
  of the two calls (either one) there is no ordinary error: Dafny reports "Verification out of
  resource (ThreePowers)", because the verifier lacks the other fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a proved lemma at chosen arguments | `L(e1, e2);` (any expressions as arguments) | R1 |
| see why a lemma needs a body | `lemma {:induction false} L(…)` with `{}` fails | R1 |
| an equation in readable steps | `calc { e0; == e1; == e2; }` | R2 |
| a fact for one `calc` step | `== { L(x); }` on the line before that step's result | R2 |
| split `F(a + b + c)` | at `(a + b, c)`, as written (`+` groups to the left); `(a, b + c)` works too | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
