# E151 · Softmax is an order-preserving probability vector: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `∧`, `refine ⟨?_, ?_⟩`, `intro` and `have`.
M150 (the Boltzmann distribution) proves the same normalisation for physlib's canonical ensemble; you do
not need it. **New here:** the `softmax` definition that every ML problem of this topic reuses (logits
`x : Fin (n + 1) → ℝ`, `softmax x i = exp (x i) / ∑ j, exp (x j)`), sums `∑ j` over a finite index type,
and four Mathlib moves on quotients: `positivity`, `Finset.sum_div`, `div_self` and `gcongr`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite index type (`Fin 3`,
  `Fin (n + 1)`, `Bool`), which is what a `∑ j` over all indices needs.
- The guide's `nrm f i = f i / ∑ j, f j` (rescale scores so they sum to 1) plays the role of `softmax`:
  `softmax x` is `nrm` applied to the vector of `exp (x j)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin (n + 1) → ℝ` | a real vector with indices `0, …, n`: at least one entry |
| `rexp t` | `Real.exp t`, the real exponential `e^t` (you type `exp t` under `open Real`) |
| `∑ j, f j` | `Finset.univ.sum f`: the sum of `f j` over every index `j` of the type |
| `∑ i, f i / c` | `∑ i, (f i / c)`: the `/ c` is inside the sum |
| `(∑ i, f i) / c` | the whole sum divided by `c` |
| `a / b` | real division; Lean defines `a / 0 = 0`, so every fact about `/` needs `b ≠ 0` from you |
| `a ≠ 0` | `¬ (a = 0)` |
| `case refine_1`, `case refine_2` | the two goals after `refine ⟨?_, ?_⟩` |
| `case a` | the goal `gcongr` leaves after peeling a common shape (R6) |

---

## Part 1 · `softmax_is_distribution`

Statement: `(∀ i, 0 < softmax x i) ∧ ∑ i, softmax x i = 1`: every probability is positive and they sum
to 1. Both halves are about quotients with the common denominator `S = ∑ j, exp (x j)`, which is
positive because `Fin (n + 1)` has at least one index and every `exp` is positive.

**R1 · `unfold nrm`** changes the **goal**: the defined name is replaced by its body, also inside a
`∑`, and the `fun i => …` is applied to its argument. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ)`.
In the exercise, `unfold softmax`.

| Before | After |
|---|---|
| `⊢ P (∑ i, nrm f i)` | `⊢ P (∑ i, f i / ∑ j, f j)` |

**R2 · `positivity`** **closes** a goal `0 < e` or `0 ≤ e` when `e` is built from positive pieces: it knows
`exp t > 0`, that a sum of positive terms over a nonempty index type is positive, that a quotient of
positives is positive, and it uses hypotheses `0 < c` about variables. Placeholders: `{n : ℕ} (a : ℝ)
(y : Fin (n + 1) → ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < ∑ j, rexp (y j)` | no goals |
| `⊢ 0 < rexp a / ∑ j, rexp (y j)` | no goals |
| `y : Fin n → ℝ ⊢ 0 ≤ ∑ j, rexp (y j)` | no goals (over `Fin n` only `0 ≤`: the sum may be empty) |

**R3 · `rw [← Finset.sum_div]`** changes the **goal**. The lemma is
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; `←` uses it right to left and pulls the common
denominator out of the sum. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)` (it holds in any
`DivisionSemiring`; `ℝ`, `ℚ`, `ℂ` qualify).

| Before | After |
|---|---|
| `⊢ P (∑ i, f i / c)` | `⊢ P ((∑ i, f i) / c)` |

**R4 · `have h := ha.ne'`** changes the **context**: from `ha : 0 < a` it adds `h : a ≠ 0`. The lemma is
`LT.lt.ne' : b < a → a ≠ b`, and dot notation `ha.ne'` applies it to `ha`. (`ha.ne` gives `0 ≠ a`, the
wrong way round for R5.) Inside a term you can write `hS.ne'` directly, without the `have`.
Placeholders: `(a : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `ha : 0 < a ⊢ G` | `h : a ≠ 0 ⊢ G` |

**R5 · `rw [div_self h]`** changes the **goal**: `a / a` becomes `1`. The lemma is
`div_self : a ≠ 0 → a / a = 1`. If the goal becomes `1 = 1`, `rw` closes it by itself (it tries `rfl`).
Placeholders: `(a : ℝ) (h : a ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (a / a)` | `⊢ P 1` |

**W1 · normalised scores sum to 1** (guide W1, with a hypothesis `hS : 0 < ∑ j, f j` in place of
`positivity`): R1, R3, then R4 and R5 in one `rw [div_self hS.ne']`.

```lean-goal
⊢ ∑ i, nrm f i = 1
⊢ ∑ i, f i / ∑ j, f j = 1
⊢ (∑ i, f i) / ∑ j, f j = 1
```

**W2** shows R2 on another total, `0 < ∑ j, (y j ^ 2 + 1)`.

---

## Part 2 · `softmax_le_softmax`

Statement: if `x i ≤ x j` (hypothesis `h`) then `softmax x i ≤ softmax x j`. After R1 both sides are
`exp (·) / S` with the same `S`: dividing by a positive number and taking `exp` both preserve `≤`.

**R6 · `gcongr`** changes the **goal**. "Generalized congruence": it compares two sides of the same shape,
peels the common parts (`/ c`, with side goal `0 ≤ c` that it proves by `positivity`; then `exp`, which
is monotone), and leaves the parts that differ. A hypothesis `a ≤ b` (or `a < b`) in the context closes
that last goal at once, so in the exercise `gcongr` finishes the proof. Placeholders: `(a b c : ℝ)
(hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ rexp a / c ≤ rexp b / c` | `⊢ a ≤ b` |

**W3** (guide): a softmax with an extra zero logit, denominator `1 + ∑ j, exp (y j)`, keeps order too:
`gcongr` alone closes it, using `h : y i ≤ y k` from the context.

| Before | After |
|---|---|
| `h : y i ≤ y k ⊢ rexp (y i) / (1 + ∑ j, rexp (y j)) ≤ rexp (y k) / (1 + ∑ j, rexp (y j))` | no goals |

---

## Traps

- `rw [softmax]` fails on `∑ i, softmax x i = 1` ("Failed to rewrite using equation theorems for `softmax`"):
  `rw` cannot rewrite `softmax x i` under the `∑ i`. On the other two goals it works, one entry at a time:
  `softmax x i ≤ softmax x j` needs `rw [softmax, softmax]`. `unfold softmax` (R1) works on all three.
- `rw [Finset.sum_div]` (without `←`) fails on `∑ i, f i / S`: left to right it looks for `(∑ …) / a`.
- `div_self hS` with `hS : 0 < S` is a type error: `div_self` wants `S ≠ 0`. Pass `hS.ne'` (R4).
- The index type must be nonempty. Over `Fin n` the sum can be empty and equal to `0`, `positivity`
  proves only `0 ≤` (R2), and in Lean `a / 0 = 0`. That is why the spec indexes logits by `Fin (n + 1)`.
- `positivity` does not look inside a definition: on `0 < softmax x i` it fails until you `unfold softmax`.
- Shorter alternative for the sum, once `hS` is in the context:
  `simp [softmax, ← Finset.sum_div, hS.ne']`. Without `hS.ne'`, `simp` stops at `¬∑ j, rexp (x j) = 0`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see the quotient inside `softmax`, also under `∑` | `unfold softmax` | R1 |
| `0 < exp …`, `0 < ∑ j, exp (x j)`, `0 < a / b` | `positivity` | R2 |
| `∑ i, f i / c → (∑ i, f i) / c` | `rw [← Finset.sum_div]` | R3 |
| `a ≠ 0` from `ha : 0 < a` | `ha.ne'` | R4 |
| `a / a → 1` | `rw [div_self h]` (`h : a ≠ 0`) | R5 |
| `exp a / c ≤ exp b / c` → `a ≤ b` | `gcongr` | R6 |
| split `A ∧ B`; open `∀ i` | `refine ⟨?_, ?_⟩`; `intro i` | TACTIC_STATES |
| see the state | infoview | |
