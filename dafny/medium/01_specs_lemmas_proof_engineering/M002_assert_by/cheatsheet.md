# M002 · Assert by: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn** there
(R1 is the lemma `FibGe`). Toggle its step and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: recursive functions, lemmas, methods, `requires`/`ensures`, `while`
loops with invariants. **New here:** proving a lemma by induction yourself (`{:induction false}`
and a recursive call), a loop's termination measure (`decreases`), and bringing in one fact with
`assert P by { … }`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M002` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the lemma call (R1) or `assert … by` (R3) that supplies the missing fact |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny's guessed measure for the loop does not shrink, or it found none | write `decreases e` (R2) |
| decreases expression must be bounded below by 0 at end of loop iteration | the measure is not known to stay `>= 0` | supply the bound inside the body, e.g. with `assert … by` (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or guard the first pass (`k == 0 \|\| …`) |
| value does not satisfy the subset constraints of 'nat' | a `nat` expression may be negative, e.g. `k - 1` at `k == 0` | guard it: `k == 0 \|\| …` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Pow2Grows`

Statement: `Pow2(n) > n` for every `n`. The lemma is marked `{:induction false}`, so the proof is an
induction you write.

**R1 · a recursive lemma call (with `{:induction false}`)** changes the **context**. Inside a lemma
`L(n)`, the call `L(n - 1);` adds `L`'s `ensures` at `n - 1`: that is the induction hypothesis. Put
the call under the case split that excludes the base case, so the recursion stops (Dafny checks
that `n - 1` is smaller). `{:induction false}` turns off Dafny's automatic induction: without the
attribute, Dafny proves `FibGe` with an empty body, and the spec lemma of the exercise would need
no work. With it, only the calls you write count. `Fib` is the guide's Fibonacci function,
`Fib(n) = if n < 2 then n else Fib(n - 1) + Fib(n - 2)` (0, 1, 1, 2, 3, 5, …). Placeholders:
`FibGe(n: nat)` with `ensures n <= Fib(n) + 1`, base cases `n < 2`.

| Experiment | Verifier |
|---|---|
| probe `assert n - 1 <= Fib(n - 1) + 1;` | ✗ unknown |
| off R1 `FibGe(n - 1);` | ✗ postcondition `ensures n <= Fib(n) + 1` |
| probe `assert n <= Fib(n - 1) + 2;` | ✓ known |

The two probes sit before and after the call: the fact about `n - 1` is unknown until the call
adds it.

## Part 2 · `Log2Above`

Statement: return the smallest `k` with `Pow2(k) > x`: `Pow2(k) > x`, and `k == 0` or
`Pow2(k - 1) <= x`.

### The termination measure

**R2 · `decreases e` on a loop** changes the **goal list**: every pass of the loop must make `e`
smaller, and `e` must stay bounded below by 0. Dafny guesses `e` from a guard such as `i < n`
(it takes `n - i`). When the guess fails, or there is no guess, you write `e` yourself, and you
may need facts in the body that keep `e >= 0`. Placeholders: `n: nat`, a counter `i`, a boolean
guard `more`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases n - i` | ✗ termination `while more` |
| probe `assert i < n;` | ✓ known |

The probe shows why `n - i` stays `>= 0`: inside the body `i < n` is known (from the guard and the
invariant).

### Bringing in one fact

**R3 · `assert P by { L(x); }`** changes the **context** by `P` alone. Inside the block, the lemma
call adds `L`'s `ensures` at `x`; those facts prove `P`, and are then forgotten. After the line,
`P` is known and `L`'s `ensures` is not. A bare call `L(x);` would also prove `P`, but would keep
`L`'s facts in the context for the rest of the method; `assert … by` keeps the context small and
says which fact is used. Placeholders: `n: nat, x: nat` with `requires Fib(n) <= x`, the lemma `FibGe`
of R1.

| Experiment | Verifier |
|---|---|
| off R3 `assert n <= x + 1 by { FibGe(n); }` | ✗ postcondition `ensures n <= x + 1` |
| probe `assert n <= x + 1;` | ✓ known |
| probe `assert n <= Fib(n) + 1;` | ✗ unknown |

The last probe is the point of R3: `FibGe(n)` was called inside the block, yet its fact
`n <= Fib(n) + 1` is unknown after it. Only `P` survives.

### Worked combination

**W1 · R1 + R2 + R3:** return some `j` with `Fib(j) > m` by counting `j` up from 0. Dafny's own
guess for the loop, `m - Fib(j)`, does not decrease (`Fib(1) == Fib(2)`), so the measure is
`m + 1 - j` (R2). It must stay `>= 0`, so `j <= m + 1` must be known in the body. That follows from
the guard `Fib(j) <= m` and the R1 lemma at `j`, brought in with `assert … by` (R3).

| Experiment | Verifier |
|---|---|
| off W1 `decreases m + 1 - j` | ✗ termination `while Fib(j) <= m` |
| probe `assert j <= m + 1;` | ✗ unknown |
| off W1 `assert j <= m + 1 by { FibGe(j); }` | ✗ termination `decreases m + 1 - j` |

The last row's message is "decreases expression must be bounded below by 0 at end of loop
iteration": the measure decreases, but without the lemma's fact it may go negative. The exercise
has the same shape with `Pow2` and `x - k`, plus an invariant for the second postcondition.

## Traps

- **`{:induction false}` is why the lemma needs work.** Without it Dafny proves simple inductive
  lemmas like `Pow2Grows` by itself (it proves R1's `FibGe` with an empty body). The attribute is
  in the frozen spec so that you write the induction: the recursive call at `n - 1`, under `n > 0`.
- **The measure must stay `>= 0`, not only shrink.** For `decreases x - k`, the body must know
  `k < x`; "decreases expression must be bounded below by 0 at end of loop iteration" means that
  fact is missing (R3 supplies it).
- **Dafny can find a measure of its own here.** With no `decreases` clause and no lemma,
  `Log2Above` verifies: the measure Dafny guesses from the guard `Pow2(k) <= x` is enough (an
  explicit `decreases x - Pow2(k)` verifies without the lemma too). The exercise asks for the
  measure `x - k`, which needs the lemma: write that one.
- **`k - 1` is not a `nat` at `k == 0`.** The invariant needs the guard `k == 0 || …`, as in the
  second postcondition. Without it: "value does not satisfy the subset constraints of 'nat'" and
  "this loop invariant could not be proved on entry".
- **A bare lemma call also works, but keeps its facts.** `Pow2Grows(k);` instead of
  `assert k < Pow2(k) by { Pow2Grows(k); }` verifies too; `assert … by` keeps only the fact you
  name (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact that needs induction, proved by hand | `lemma {:induction false} L(n: nat) ensures F(n) { if n > 0 { L(n - 1); } }` | R1 |
| the induction hypothesis at `n - 1` | `L(n - 1);` inside `L`'s body, under the non-base case | R1 |
| a loop's termination measure | `decreases e` after the invariants; `e` shrinks every pass and stays `>= 0` | R2 |
| one fact from a lemma, and nothing else | `assert P by { L(x); }` | R3 |
| a measure that needs a lemma to stay `>= 0` | `assert k < F(k) by { L(k); }` first in the body | W1 |
| "the previous candidate was too small" | `invariant k == 0 \|\| F(k - 1) <= x` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
