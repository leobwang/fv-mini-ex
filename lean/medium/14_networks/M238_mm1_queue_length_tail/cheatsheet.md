# M238 · M/M/1: the chance that k or more packets are in the system is ρ^k: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `have`, `rw` and `intro`. E142 proves that
the probabilities in the law used here sum to 1; you do not need it. **New here:** Mathlib's probability measures on
ℕ, its geometric law `geometricMeasure`, and the type `unitInterval`. The model:

- An **M/M/1 queue** has one server. Packets arrive at random at rate `lam` (packets per second, on average)
  and are served at rate `mu`. Both the gaps between arrivals and the service times are exponentially
  distributed. (`λ` is a Lean keyword, hence the names.)
- The **utilisation** is ρ = `lam / mu`, the fraction of time the server is busy. The queue is stable when
  ρ < 1, that is, when `lam < mu`.
- In the long run, `n` packets are **in the system** with probability $(1-\rho)\rho^n$. "In the system" counts
  the packet being served as well as those behind it. The exercise takes this law as given.
- A **measure** `μ` on ℕ gives each set of numbers a size. It is a **probability measure** when all of ℕ has
  size 1. Then `μ.real s` is the probability that the random number falls in `s`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders. A bracket such as `[IsProbabilityMeasure μ]` is a requirement that
  Lean checks by itself. It holds for every `geometricMeasure q`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `geometricMeasure q` | for `q ≠ 0`: the probability measure on ℕ that gives the number `n` the probability `(1 - q) ^ n * q` |
| `μ.real s` | the size of the set `s` as a real number. (Plain `μ s` has values in `[0, ∞]`, a different type.) |
| `p lam mu hl hlm` | the parameter `1 - lam / mu`, of type `unitInterval`. `hl` and `hlm` are the proofs it needs |
| `⟨x, _, _⟩ : unitInterval` | the real number `x` packed with proofs of `0 ≤ x` and `x ≤ 1` |
| `↑q`, for `q : unitInterval` | the real number inside `q` |
| `↑s`, for `s : Finset ℕ` | the finite set `s`, seen as a `Set ℕ` |
| `Finset.range k` | the finite set `{0, 1, …, k-1}` |
| `sᶜ` | the complement of the set `s`. Type it as `\^c` |
| `{n \| k ≤ n}` | the set of all `n` with `k ≤ n` |
| `∑ i ∈ Finset.range k, f i` | `f 0 + f 1 + … + f (k-1)` |
| `x ≠ y` | `¬ (x = y)`, which is `x = y → False` |

---

## Part 1 · `tail`

Statement: for `0 < lam < mu` and every `k : ℕ`, the probability of `{n | k ≤ n}` under
`geometricMeasure (p lam mu hl hlm)` is `(lam / mu) ^ k`. The plan is to compute the complement.
Write $N$ for the random number of packets in the system, ρ for `lam / mu`, and $\Pr$ for "the probability that":

$$\Pr(N \ge k) = 1 - \Pr(N < k) = 1 - \sum_{i<k} (1-\rho)\rho^i = 1 - (1 - \rho^k) = \rho^k.$$

### A number of type `unitInterval` is not zero

The formula for `geometricMeasure q` holds only for `q ≠ 0` (R10), so this comes first.

**R1 · `have h := hab.trans hbc`** changes the **context**: it chains two inequalities. Placeholders:
`(a b c : ℝ) (hab : a < b) (hbc : b < c)`.

| Before | After |
|---|---|
| `hab : a < b, hbc : b < c ⊢ G` | `h : a < c ⊢ G` |

**R2 · `have h1 : a / b < 1 := (div_lt_one hb).mpr hab`** changes the **context**. The lemma is
`div_lt_one : 0 < b → (a / b < 1 ↔ a < b)`. `.mpr` uses the `↔` from right to left. Placeholders:
`(a b : ℝ) (hb : 0 < b) (hab : a < b)`.

| Before | After |
|---|---|
| `hb : 0 < b, hab : a < b ⊢ G` | `h1 : a / b < 1 ⊢ G` |

**R3 · `intro h` on a goal `x ≠ y`** changes the **goal and the context**: it assumes the equation, and
asks for a contradiction. Placeholders: `{α : Type} (x y : α)`.

| Before | After |
|---|---|
| `⊢ x ≠ y` | `h : x = y ⊢ False` |

**R4 · `have h0 : (x : ℝ) = (y : ℝ) := congrArg Subtype.val h`** changes the **context**. From an equation
between two `unitInterval`s it makes the equation of the real numbers inside. `congrArg f h` applies the
function `f` to both sides of `h`, and `Subtype.val` is the function that takes the number out.
Placeholders: `(x y : unitInterval) (h : x = y)`.

When `x` is a *defined* `unitInterval`, write the number itself in the type of `h0`: Lean unfolds the definition
to check it. W1 does this with `h0 : (1 / 3 : ℝ) = 0`.

| Before | After |
|---|---|
| `h : x = y ⊢ G` | `h0 : ↑x = ↑y ⊢ G` |

**R5 · `linarith`** **closes** the goal `False` when the hypotheses, read as linear inequalities, contradict
each other. A product or quotient of variables, such as `a / b`, counts as one unknown. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `h0 : b - a = 0, h1 : a < b ⊢ False` | no goals |

**W1 · a defined `unitInterval` is not zero** (guide W1). `c` is defined as `⟨1 / 3, _, _⟩`:

| Step | State after |
|---|---|
| start | `⊢ c ≠ 0` |
| `intro h` | `h : c = 0 ⊢ False` |
| `have h0 : (1 / 3 : ℝ) = 0 := congrArg Subtype.val h` | `h0 : 1 / 3 = 0 ⊢ False` |
| `linarith` | no goals |

### Rewriting an event

**R6 · `ext x`** changes the **goal and the context**: two sets are equal when they have the same elements.
Placeholders: `{α : Type} (A B : Set α)`.

| Before | After |
|---|---|
| `⊢ A = B` | `x : α ⊢ x ∈ A ↔ x ∈ B` |

**R7 · `simp` on set membership** changes the **goal**: each `∈` becomes the condition it stands for. Plain
`simp` does the whole job at once and **closes** the goal, also when the finite set is a `Finset.range k`. (One
lemma at a time, that case needs two more: `Finset.mem_range : m ∈ Finset.range n ↔ m < n`, and `not_lt`, which
turns `¬ n < k` into `k ≤ n`.) Placeholders: `(s : Finset ℕ) (n : ℕ)`.

| Step | State after |
|---|---|
| start | `⊢ n ∈ {m \| m ∉ s} ↔ n ∈ (↑s)ᶜ` |
| `simp only [Set.mem_setOf_eq]` | `⊢ n ∉ s ↔ n ∈ (↑s)ᶜ` |
| `simp only [Set.mem_compl_iff]` | `⊢ n ∉ s ↔ n ∉ ↑s` |
| `simp only [Finset.mem_coe]` | no goals |

### Probabilities

**R8 · `rw [probReal_compl_eq_one_sub (Finset.measurableSet _)]`** changes the **goal**. The lemma is
`probReal_compl_eq_one_sub : MeasurableSet s → μ.real sᶜ = 1 - μ.real s`, for a probability measure `μ`.
*Measurable* means that `μ` can give the set a size; `Finset.measurableSet _` proves it for a finite set, and
`_` lets Lean find out which one. Placeholders:
`(μ : Measure ℕ) [IsProbabilityMeasure μ] (s : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ P (μ.real (↑s)ᶜ)` | `⊢ P (1 - μ.real ↑s)` |

**R9 · `rw [← sum_measureReal_singleton]`** changes the **goal**: the probability of a finite set becomes the
sum of the probabilities of its elements. The lemma is `∑ b ∈ s, μ.real {b} = μ.real ↑s`, used right to left.
Placeholders: as in R8.

| Before | After |
|---|---|
| `⊢ P (μ.real ↑s)` | `⊢ P (∑ b ∈ s, μ.real {b})` |

**R10 · `simp only [geometricMeasure_real_singleton hq]`** changes the **goal**: the formula of the geometric law.
The lemma is `q ≠ 0 → (geometricMeasure q).real {n} = (1 - ↑q) ^ n * ↑q`. (For `q = 0` Mathlib defines the
measure differently, so the hypothesis is needed.) `simp only` also rewrites below a `∑`, where the number is
a bound variable. Lean may rename that variable. Placeholders:
`(q : unitInterval) (hq : q ≠ 0) (s : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ n ∈ s, (geometricMeasure q).real {n})` | `⊢ P (∑ x ∈ s, (1 - ↑q) ^ x * ↑q)` |

**W2 · the probability of "any number except 5"** (guide W2). First the event as a complement,
`hset : {n | n ≠ 5} = ({5} : Set ℕ)ᶜ`, by R6 and R7. Then:

| Step | State after |
|---|---|
| `rw [hset]` | `⊢ (geometricMeasure q).real {5}ᶜ = 1 - (1 - ↑q) ^ 5 * ↑q` |
| `rw [probReal_compl_eq_one_sub (measurableSet_singleton 5)]` | `⊢ 1 - (geometricMeasure q).real {5} = 1 - (1 - ↑q) ^ 5 * ↑q` |
| `rw [geometricMeasure_real_singleton hq]` | no goals |

`{5}` is written as a `Set` here and not as a cast `Finset`, so its measurability proof is
`measurableSet_singleton 5`.

### Finite sums and the geometric series

**R11 · `rw [← Finset.sum_mul]`** changes the **goal**: a factor on the right that every term shares moves out
of the sum. The lemma is `(∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c`, used right to left. Placeholders:
`(s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ s, f i * c)` | `⊢ P ((∑ i ∈ s, f i) * c)` |

**W3 · a finite set, from probability to formula** (guide W3), by R9, R10, R11:

| Step | State after |
|---|---|
| start | `⊢ (geometricMeasure q).real ↑s = (∑ n ∈ s, (1 - ↑q) ^ n) * ↑q` |
| `rw [← sum_measureReal_singleton]` | `⊢ ∑ b ∈ s, (geometricMeasure q).real {b} = (∑ n ∈ s, (1 - ↑q) ^ n) * ↑q` |
| `simp only [geometricMeasure_real_singleton hq]` | `⊢ ∑ x ∈ s, (1 - ↑q) ^ x * ↑q = (∑ n ∈ s, (1 - ↑q) ^ n) * ↑q` |
| `rw [← Finset.sum_mul]` | no goals |

**R12 · `have hc : (c : ℝ) = 1 / 3 := rfl`** changes the **context**: it states which real number a defined
`unitInterval` contains. `rfl` proves it, because it is true by definition. Then `rw [hc]` replaces every `↑c`
in the goal. Placeholders: `c` defined by
`noncomputable def c : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩`.

| Before | After |
|---|---|
| `⊢ G` | `hc : ↑c = 1 / 3 ⊢ G` |

**R13 · `rw [sub_sub_cancel]`** changes the **goal**. The lemma is `a - (a - b) = b`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a - (a - b))` | `⊢ P b` |

**R14 · `rw [geom_sum_mul_neg]`** changes the **goal**: the finite geometric series, multiplied out,
$(1 + x + \dots + x^{n-1})(1 - x) = 1 - x^n$. It needs no hypothesis on `x`. Placeholders:
`(x : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((∑ i ∈ Finset.range n, x ^ i) * (1 - x))` | `⊢ P (1 - x ^ n)` |

---

## Traps

- `p … ≠ 0` is a statement about `unitInterval`s, and `linarith` works with numbers. Without R4 it fails with
  "linarith failed to find a contradiction". It fails in the same way if you write
  `have h0 := congrArg Subtype.val h` without the type: `h0` is then `↑(p …) = ↑0`, and `linarith` does not
  unfold `p`. Write out `h0 : 1 - lam / mu = 0`.
- `simp [p]` does not prove `p … ≠ 0` either. It stops at `¬⟨1 - lam / mu, ⋯⟩ = 0`.
- R8 and R9 need the right shape. On the original goal, both fail with "Did not find an occurrence of the
  pattern", because `{n | k ≤ n}` is neither written as a complement nor a finite set.
- `(Finset.range k)ᶜ` fails with "failed to synthesize instance of type class `Compl (Finset ℕ)`": the complement
  of a finite set of numbers is infinite, so it is not a `Finset`. Cast first:
  `(↑(Finset.range k) : Set ℕ)ᶜ`.
- `rw [geometricMeasure_real_singleton hp]` fails below the `∑` ("Did not find an occurrence of the pattern"),
  because the number there is a bound variable. Use `simp only` (R10). Without `hp`,
  `simp only [geometricMeasure_real_singleton]` fails with "`simp` made no progress".
- After R8 or R9, do not use plain `simp`. It rewrites the finite set to the interval `Set.Iio k` (all numbers below
  `k`), and undoes R9.
- R14 does not find its pattern before `↑(p …)` has been replaced by `1 - lam / mu` (R12, R13): it looks for
  the same `x` in `x ^ i` and in `1 - x`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a < c` from `a < b`, `b < c` | `hab.trans hbc` | R1 |
| `a / b < 1` | `(div_lt_one hb).mpr hab` | R2 |
| prove `x ≠ y` | `intro h`, then a contradiction | R3 |
| equation in `unitInterval` → in ℝ | `have h0 : … := congrArg Subtype.val h` | R4 |
| contradiction between linear facts | `linarith` | R5 |
| two sets are equal | `ext n; simp` | R6, R7 |
| `μ.real sᶜ` → `1 - μ.real s` | `rw [probReal_compl_eq_one_sub (Finset.measurableSet _)]` | R8 |
| probability of a finite set → sum | `rw [← sum_measureReal_singleton]` | R9 |
| probability of `{n}` → formula, also below `∑` | `simp only [geometricMeasure_real_singleton hq]` | R10 |
| common right factor out of a sum | `rw [← Finset.sum_mul]` | R11 |
| the number inside a defined `unitInterval` | `have hc : (c : ℝ) = … := rfl` | R12 |
| `a - (a - b)` → `b` | `rw [sub_sub_cancel]` | R13 |
| finite geometric series | `rw [geom_sum_mul_neg]` | R14 |
| see the state | infoview | |
