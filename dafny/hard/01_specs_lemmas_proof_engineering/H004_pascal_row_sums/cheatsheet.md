# H004 · Pascal's triangle: generalize before you induct: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if` expressions and
statements, lemma calls, induction by a recursive lemma call (M001, M006), `{:induction false}`
(M006). **New here:** generalizing a statement over a free argument before the induction, an
induction that follows a two-argument recursion (one hypothesis call per recursive call), `calc`
with a lemma call as a hint (optional here: a way to localize a failing step), and case splits that keep recursive calls legal at the
nat-subtraction edges `k == 0` and `k == n`.

**Symbols.** `C(n, k)` is the binomial coefficient "n choose k" (the entry `k` of row `n` of
Pascal's triangle), defined by Pascal's rule: `C(n, 0) = 1`, `C(0, k) = 0` for `k > 0`, otherwise
`C(n, k) = C(n - 1, k - 1) + C(n - 1, k)`. `S(n, m) = C(n, 0) + … + C(n, m - 1)` is the sum of the
first `m` entries of row `n` (recursive on `m`). `Pow2(n) = 2^n`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H004` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not imply the `ensures` | a hypothesis call (R1, R4), a helper lemma call (R2, W1), or a more general lemma |
| the calculation step between the previous line and this line could not be proved | one step of a `calc` chain does not follow from what is known plus that step's hint | a hint `{ L(x); }` on that step (R3) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma is called where its `requires` is not known to hold | move the call into the case where it holds (R5) |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 1` or `k - 1` may be negative | guard the call with `n > 0` / `k > 0` |
| assertion might not hold | the asserted fact is not known at that point (a probe) | the step that would supply it |

---

## Part 1 · `RowSum`

Statement: `S(n, n + 1) == Pow2(n)`: row `n` sums to `2^n`. The lemma is `{:induction false}`, so the
induction hypothesis is a call you write (with automatic induction on, Dafny would supply
`RowSum(n - 1)` by itself).

### The induction hypothesis is a call

**R1 · `{:induction false}` and the hypothesis as a call** change the **context**. With the
attribute Dafny does not try induction by itself: a fact about `R1_Two(n - 1)` becomes known only
when you call the lemma at `n - 1`, inside `if n > 0` so that `n - 1` is a nat. The verifier unfolds
`R1_Two(n)` one level by itself (first probe), knows nothing about `R1_Two(n - 1)` before the call
(second probe), and knows it after the call (third probe). Without the attribute, Dafny's automatic
induction proves the same lemma with an empty body (last probe). Placeholders: `R1_Two(n)` is
`0` at `n == 0`, otherwise `R1_Two(n - 1) + 2`.

| Experiment | Verifier |
|---|---|
| probe `assert R1_Two(n) == R1_Two(n - 1) + 2;` | ✓ known |
| probe `assert R1_Two(n - 1) == 2 * (n - 1);` | ✗ unknown |
| off R1 `R1_TwoIs(n - 1);` | ✗ postcondition `ensures R1_Two(n) == 2 * n` |
| probe `assert R1_Two(n - 1) == 2 * n - 2;` | ✓ known |
| probe `lemma R1_Auto(n: nat) ensures R1_Two(n) == 2 * n { }` | ✓ known |

### Generalize before you induct

**R2 · generalizing a statement over a free argument** changes the **goal**. `R2_Tied` ties the
second argument to the first (`m = n + 1`). Induction on `n` fails (the probe `R2_Direct`):
`R2_Cnt` unfolds along `m`, from `R2_Cnt(n, n + 1)` to `R2_Cnt(n, n)` (the first probe), and never
changes its first argument to `n - 1`, which is all the hypothesis talks about. So prove a statement for **every**
`m` (`R2_CntIs`, by induction on `m`) and use it at the one `m` you need. Placeholders:
`R2_Cnt(n, m)` counts how many of `0, 1, …, m - 1` are below `n`; its value is `m` up to `m = n`,
and `n` from there on.

| Experiment | Verifier |
|---|---|
| off R2 `R2_CntIs(n, m - 1);` | ✗ postcondition `ensures R2_Cnt(n, m) == if m <= n then m else n` |
| probe `assert R2_Cnt(n, n + 1) == R2_Cnt(n, n);` | ✓ known |
| off R2 `R2_CntIs(n, n + 1);` | ✗ postcondition `ensures R2_Cnt(n, n + 1) == n` |
| probe `lemma {:induction false} R2_Direct(n: nat) ensures R2_Cnt(n, n + 1) == n { if n > 0 { R2_Direct(n - 1); } }` | ✗ postcondition `ensures R2_Cnt(n, n + 1) == n` |

`R2_Cnt` has a closed form for every `m`. `S(n, m)` has none (no simple formula for a partial row
sum), so `RowSum` generalizes differently: a relation between row `n + 1` and row `n` that holds
for every `m`. That is the milestone `SumPascal`, and W1 shows the route on `R2_Cnt`.

### A chain of rewrites

**R3 · `calc { e0; == e1; == { hint } e2; }`** changes the **goal**: the equation `e0 == e2`
becomes a chain of steps, each proved on its own, and a hint (a lemma call in braces) is known only
in its own step. Unhinted steps are unfoldings the verifier does by itself. Without the hint, the
error points at the one step that needs it, not at the whole lemma. Placeholders: `R1_Two` and
`R1_TwoIs` from R1.

| Experiment | Verifier |
|---|---|
| off R3 `== { R1_TwoIs(n); }` | ✗ calc step `2 * n + 2;` |

### Worked combination

**W1 · R1 + R2 + R3:** `R2_Cnt(n, n + 1) == n` again, by the route that needs no closed form.
`W1_Shift` relates neighbouring first arguments (`n + 1` and `n`) at every `m`, `R2_Cnt(n + 1, m + 1) == R2_Cnt(n, m) + 1`,
by induction on `m` (R2), its step a `calc` with the hypothesis at `m - 1` as the hint (R3).
`W1_Tied` is then an induction on `n` (R1): the hypothesis at `n - 1` plus `W1_Shift` at
`(n - 1, n)`.

| Experiment | Verifier |
|---|---|
| off W1 `== { W1_Shift(n, m - 1); }` | ✗ calc step `R2_Cnt(n, m - 1) + 1 + (if m - 1 < n then 1 else 0);` |
| off W1 `W1_Tied(n - 1);` | ✗ postcondition `ensures R2_Cnt(n, n + 1) == n` |
| off W1 `W1_Shift(n - 1, n);` | ✗ postcondition `ensures R2_Cnt(n, n + 1) == n` |

`RowSum` has the shape of `W1_Tied` with one call more: after `SumPascal(n - 1, n)` the term
`S(n - 1, n + 1)` unfolds to `S(n - 1, n) + C(n - 1, n)`, and `C(n - 1, n) == 0` needs its own
induction (the milestone `CZero`, proved like R4's `R4_EZero`). For `SumPascal` the calc is
optional: at Dafny 4.11 the single call `SumPascal(n, m - 1);` verifies its step. Written as a calc
(unfold `S(n + 1, m + 1)`, apply the hypothesis at `m - 1` as the hint, unfold `C(n + 1, m)`, then
unfold `S` twice and regroup), each unhinted step is one unfolding, and a missing hint is reported
at its own step.

## Part 2 · `Sym`

Statement: `C(n, k) == C(n, n - k)` for `k <= n`: row `n` reads the same from both ends. The lemma
is `{:induction false}`.

### One hypothesis call per recursive call

**R4 · an induction that follows a two-argument recursion** changes the **context** once per
call. `R4_E(n, k)` unfolds to the larger of `R4_E(n - 1, k - 1)` and `R4_E(n - 1, k)`, so the proof
needs the hypothesis at **both** argument pairs, one call each. Each call must meet the lemma's
`requires`: `k > n` gives `k - 1 > n - 1` and `k > n - 1` (and `k - 1` is a nat since `k > n >= 0`).
Placeholders: `R4_E(n, k)` is `1` at `k == 0`, `0` at `n == 0 < k`, otherwise the larger of
`R4_E(n - 1, k - 1)` and `R4_E(n - 1, k)` (a triangle like Pascal's with "the larger of" for `+`);
its value is `1` for `k <= n` and `0` for `k > n`.

| Experiment | Verifier |
|---|---|
| probe `assert R4_E(n - 1, k - 1) == 0;` | ✗ unknown |
| off R4 `R4_EZero(n - 1, k - 1);` | ✗ postcondition `ensures R4_E(n, k) == 0` |
| off R4 `R4_EZero(n - 1, k);` | ✗ postcondition `ensures R4_E(n, k) == 0` |
| probe `assert R4_E(n - 1, k - 1) == 0 && R4_E(n - 1, k) == 0;` | ✓ known |

### Keeping a call legal at the edges

**R5 · a case split that keeps a recursive call legal** changes the **goal list**: every call adds
the goal "the callee's `requires` holds here". With `requires k <= n`, the call at `(n - 1, k)`
needs `k <= n - 1`, so it goes in the case `k < n`. The edge `k == n` is its own case (here
`R5_Gap(n, n)` unfolds to `0` by itself). Guarding by `n > 0` only (the probe `R5_Bad`) keeps `n - 1`
a nat, but not the `requires`. Placeholders: `R5_Gap(n, k)`, for `k <= n` only, is `0` at
`k == n`, otherwise `R5_Gap(n - 1, k) + 1`; its value is `n - k`.

| Experiment | Verifier |
|---|---|
| off R5 `R5_GapIs(n - 1, k);` | ✗ postcondition `ensures R5_Gap(n, k) == n - k` |
| probe `lemma {:induction false} R5_Bad(n: nat, k: nat) requires k <= n ensures R5_Gap(n, k) == n - k { if n > 0 { R5_Bad(n - 1, k); } }` | ✗ precondition `R5_Bad(n - 1, k);` |

### Worked combination

**W2 · R4 + R5:** `R4_E(n, k) == 1` for `k <= n`. R4's two hypothesis calls, at `(n - 1, k - 1)`
and `(n - 1, k)`, are both legal only for `0 < k < n` (R5). `k == 0` unfolds to `1` by itself. At the
edge `k == n` the call at `(n - 1, k - 1)` is legal but the one at `(n - 1, k)` is not (the probe),
and `R4_EZero(n - 1, k)` supplies `R4_E(n - 1, n) == 0` in its place (R4).

| Experiment | Verifier |
|---|---|
| probe `W2_EOne(n - 1, k);` | ✗ precondition `W2_EOne(n - 1, k);` |
| off W2 `W2_EOne(n - 1, k - 1);` | ✗ postcondition `ensures R4_E(n, k) == 1` |
| off W2 `R4_EZero(n - 1, k);` | ✗ postcondition `ensures R4_E(n, k) == 1` |
| off W2 `W2_EOne(n - 1, k);` | ✗ postcondition `ensures R4_E(n, k) == 1` |

In `Sym` the edges `k == 0` and `k == n` are one case, because there both sides are `C(n, 0)`
and `C(n, n)`. `C(n, 0)` unfolds to `1`; `C(n, n) == 1` is the milestone `CDiag`, an induction on
`n` that uses `CZero` for the entry `C(n - 1, n)`, as W2's edge uses `R4_EZero`.

## Traps

- **Induction on `n` alone does not prove `RowSum`.** The hypothesis is about row `n - 1`, and `S`
  unfolds along its second argument only. Without a lemma that relates rows at every `m`
  (`SumPascal`), `RowSum` fails with "a postcondition could not be proved" on its `ensures`.
- **`{:induction false}` on `RowSum` and `Sym`.** With automatic induction on, Dafny would supply
  `RowSum(n - 1)` by itself (R1's last probe shows the same on `R1_Two`); the attribute keeps the
  hypothesis a call you write. The milestones carry it too; they are yours to change, and without
  it `CZero` verifies with an empty body.
- **nat subtraction.** `RowSum(n - 1)` outside `if n > 0` gives "value does not satisfy the subset
  constraints of 'nat'". In `Sym`, `k - 1` needs `k > 0` and the call at `(n - 1, k)` needs `k < n`:
  treating only `k == 0` as the edge gives "a precondition for this call could not be proved" at
  `Sym(n - 1, k)`.
- **`C(n - 1, n)` is 0, but not by unfolding.** It needs its own induction (`CZero`). In
  `RowSum`, `assert C(n - 1, n) == 0;` in place of the call gives "assertion might not hold"; call
  the lemma.
- **A `calc` hint is known only in its own step.** Put the hypothesis call on the step that uses
  it, or before the `calc` (then every step knows it).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction hypothesis at `n - 1` | `if n > 0 { L(n - 1); }` | R1 |
| a statement whose arguments are tied (`m = n + 1`) | prove `G(n, m)` for every `m`, then call `G(n, n + 1)` | R2 |
| no closed form for every `m` | relate neighbouring rows: `F(n + 1, m + 1) == … F(n, m) …`, by induction on `m` | W1 |
| a chain of rewrites, one hint where needed | `calc { e0; == e1; == { L(x); } e2; }` | R3 |
| the hypothesis for a two-argument recursion | one call per recursive call: `L(n - 1, k - 1); L(n - 1, k);` | R4 |
| a call whose `requires` fails at an edge | split: `if k == 0 \|\| k == n { … } else { L(n - 1, k - 1); L(n - 1, k); }` | R5, W2 |
| a fact that needs its own induction | a helper lemma, called at the point (`L(n - 1, n);`) | W1, W2 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
