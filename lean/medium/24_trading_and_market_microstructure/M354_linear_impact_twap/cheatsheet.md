# M354 · Optimal execution under linear impact: TWAP minimises cost: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `induction`, `have`, `rw`), plus `ring` (E034) and
`linarith` (E035). **New here:** a case split `N = 0` or `N > 0` with `rcases`; Mathlib's finite
sums `∑ t ∈ range N, f t` and the lemmas that peel, count and bound them; `ℕ → ℝ` casts; `field_simp`;
Cauchy-Schwarz on a finite sum (`sq_sum_le_card_mul_sum_sq`); dividing out of an inequality
(`div_le_iff₀`). The trading notions (all over `ℝ`):

- **parent order** `X`: the total number of shares the trader must buy.
- **slice** `v t`: the shares bought at step `t`, one *child order*. A **schedule** is the whole
  function `v : ℕ → ℝ`; only `v 0, …, v (N-1)` matter. `v t > 0` is a buy.
- **arrival price** `p0`: the price before the trader starts.
- **permanent impact** `g`: every share already bought raises all later prices by `g`. Slice `t` sees
  `g * ∑ s ∈ range t, v s`.
- **temporary impact** `e`: the slice's own size raises its own price by `e` per share, and the effect
  is gone by the next slice.
- **execution cost** `cost p0 g e v N`: the cash paid, `∑ t, v t * (price of slice t)`.
- **TWAP** (time-weighted average price) schedule `twap X N`: the same `X / N` shares in every slice.
- **effective temporary impact** `e - g / 2`: by `cost_eq`, the coefficient of `∑ v t ^ 2` in the cost.
  `g / 2 ≤ e` makes it `≥ 0`, so spreading the order evenly is cheapest (at `g / 2 = e` every schedule
  with the same total costs the same). This is the risk-neutral core of the Almgren-Chriss execution
  model.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal the entry does not care about.
- Placeholders are written as Lean binders. `{β : Type} [AddCommMonoid β]` is any type with a
  commutative `+` and a `0`; `ℕ`, `ℤ`, `ℝ` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `range N` | the finite set `{0, 1, …, N-1}` (`Finset.range N`, shortened by `open Finset`) |
| `∑ t ∈ range N, v t` | `v 0 + v 1 + … + v (N-1)`; `0` when `N = 0` |
| `∑ s ∈ range t, v s` | the shares bought before slice `t` |
| `#s` | the number of elements of the finite set `s` (`Finset.card s`) |
| `k • c` | `c + c + … + c`, `k` times (`k : ℕ`) |
| `↑N` | the natural number `N` cast into `ℝ` |
| `X / ↑N` | real division; it is `0` when `N = 0`, which is why `field_simp` wants `0 < ↑N` |
| `twap X N t` | the TWAP slice `X / ↑N`, the same for every `t` |
| `ih : …` | the induction hypothesis, for `n` slices |
| `case zero`, `case succ` | the goals for `N = 0` and for `N = n + 1` |

---

## Part 1 · `cost_eq`

Statement: for every schedule `v` and every `N`,
`cost p0 g e v N = p0 * S + g * (S ^ 2 - Q) / 2 + e * Q`, where `S = ∑ t ∈ range N, v t` is the total
bought and `Q = ∑ t ∈ range N, v t ^ 2`. In words: the permanent-impact part of the cost
(`∑ t, v t * g * (bought before t)`) is `g/2 · (S² − Q)`, since each pair of slices `s < t` meets once.

### Induction on the number of slices

**R1 · `induction n with | zero => ?_ | succ n ih => ?_`** changes the **goal list and the context**: one
goal for `0` and one for `n + 1`, with `ih` the statement for `n`. Placeholders: `(P : ℕ → Prop) (N : ℕ)`.

| Before | After |
|---|---|
| `⊢ P N` | `⊢ P 0`, `ih : P n ⊢ P (n + 1)` |

**R2 · `Finset.sum_range_zero`** changes the **goal**: a sum over `range 0` is `0`. The lemma is
`∑ x ∈ range 0, f x = 0`. `simp` applies it by itself, so `simp [cost]` closes the `zero` case.
Placeholders: `{β : Type} [AddCommMonoid β] (f : ℕ → β)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ range 0, f x)` | `⊢ P 0` |

### Peeling off the last slice

**R3 · `simp only [d] at h ⊢`** changes **a hypothesis and the goal**: the definition `d` is unfolded in
both, so they keep speaking the same terms. In the exercise, unfold `cost` in `ih` and in the goal
together; then `ih`'s left side appears literally in the goal. Placeholders: `(f : ℕ → ℝ) (n : ℕ)`, with
`tot f n := ∑ t ∈ range n, f t`.

| Before | After |
|---|---|
| `h : P (tot f n) ⊢ Q (tot f (n + 1))` | `h : P (∑ t ∈ range n, f t) ⊢ Q (∑ t ∈ range (n + 1), f t)` |

**R4 · `Finset.sum_range_succ`** changes the **goal**: the last term of a sum over `range (n + 1)` is
split off. The lemma is `∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`. An inner sum over
`range t` is left alone, because `t` is not of the form `_ + 1`; in the split-off term `t` becomes `n`.
With `simp only [cost, Finset.sum_range_succ] at ih ⊢` it rewrites every `range (n + 1)` sum, on both
sides of the equation. Placeholders: `(f : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ t ∈ range (n + 1), ∑ s ∈ range t, f s)` | `⊢ P (∑ x ∈ range n, ∑ s ∈ range x, f s + ∑ s ∈ range n, f s)` |

**W1: a telescoping sum.** `gap f n := ∑ t ∈ range n, (f (t + 1) - f t)`; prove `gap f n = f n - f 0`.
After R1, `simp [gap]` closes `zero` (R2). In `succ`, `simp only [gap, Finset.sum_range_succ] at ih ⊢`
(R3, R4) leaves

```lean-goal
⊢ ∑ t ∈ range n, (f (t + 1) - f t) + (f (n + 1) - f n) = f (n + 1) - f 0
```

and `rw [ih]` turns the `range n` sum into its closed form:

```lean-goal
⊢ f n - f 0 + (f (n + 1) - f n) = f (n + 1) - f 0
```

which `ring` closes. `cost_eq` has the same shape; its final `ring` also expands
`(∑ s ∈ range n, v s + v n) ^ 2`.

---

## Part 2 · `twap_optimal`

Statement: if `g / 2 ≤ e` and `∑ t ∈ range N, v t = X`, then
`cost p0 g e (twap X N) N ≤ cost p0 g e v N`, for every `N`. By Part 1 both costs are
`p0 * X + g * X ^ 2 / 2 + (e - g / 2) * Q`, with `Q = X ^ 2 / N` for TWAP; Cauchy-Schwarz gives
`X ^ 2 / N ≤ Q` for every schedule. That needs `N > 0`, so `N = 0` (no slices, both costs `0`) is
split off first.

### Splitting off the empty case

**R5 · `rcases Nat.eq_zero_or_pos n with rfl | hn`** changes the **goal list and the context**:
`Nat.eq_zero_or_pos n : n = 0 ∨ 0 < n`. In the first goal `rfl` replaces `n` by `0` everywhere (in the
hypotheses too); in the second, `hn : n > 0` is added (Lean prints `0 < n` as `n > 0`). In the
exercise the `N = 0` goal closes with `simp [cost]` (R2). Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `hn : n > 0 ⊢ P n` |

### Constant sums and casts

**R6 · `exact_mod_cast h`** **closes** a goal that is `h` up to casts. Here `0 < n` in `ℕ` gives
`0 < ↑n` in `ℝ`. Placeholders: `(n : ℕ) (hn : 0 < n)`.

| Before | After |
|---|---|
| `hn : 0 < n ⊢ 0 < ↑n` | no goal |

**R7 · `Finset.sum_const`** changes the **goal**: a sum of a constant is a count times the constant. The
lemma is `∑ _x ∈ s, c = #s • c`. Put `twap` in the same `simp only` list
(`simp only [twap, Finset.sum_const, …]`): it unfolds `twap X N t` to the constant `X / ↑N`, which
`Finset.sum_const` then matches. Placeholders: `(c : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ _t ∈ range n, c)` | `⊢ P (#(range n) • c)` |

**R8 · `Finset.card_range`** changes the **goal**: `#(range n) = n`. Placeholders: `(c : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (#(range n) • c)` | `⊢ P (n • c)` |

**R9 · `nsmul_eq_mul`** changes the **goal**: repeated addition becomes a product with a cast. The lemma
is `k • a = ↑k * a`. Placeholders: `(c : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n • c)` | `⊢ P (↑n * c)` |

**R10 · `field_simp`** clears denominators and **closes** the goal when what is left is a ring identity.
It must know that each denominator is not zero; a hypothesis `hn : 0 < ↑n` (or `↑n ≠ 0`) in the context
is enough. Placeholders: `(x : ℝ) (n : ℕ) (hn : 0 < ↑n)`.

| Before | After |
|---|---|
| `hn : 0 < ↑n ⊢ ↑n * (x / ↑n) ^ 3 = x ^ 3 / ↑n ^ 2` | no goal |

**W2: a sum of equal terms.** `simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]` (R7–R9)
then `field_simp` (R10):

```lean-goal
⊢ ∑ _t ∈ range n, (Y / ↑n) ^ 3 = Y ^ 3 / ↑n ^ 2
⊢ ↑n * (Y / ↑n) ^ 3 = Y ^ 3 / ↑n ^ 2
```

### Cauchy-Schwarz and inequalities

**R11 · `have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)`** changes the **context**: it adds
Cauchy-Schwarz for the finite sum of `f` over `s`. The lemma is
`(∑ i ∈ s, f i) ^ 2 ≤ ↑(#s) * ∑ i ∈ s, f i ^ 2`. Its `s` and `f` are implicit, so Lean cannot guess
them from an empty goal: pass them by name with `(s := …) (f := …)`. Placeholders:
`(s : Finset ℕ) (f : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : (∑ i ∈ s, f i) ^ 2 ≤ ↑(#s) * ∑ i ∈ s, f i ^ 2 ⊢ G` |

**R12 · `rw [l₁, l₂] at h`** changes **a hypothesis**: `h` is rewritten with each equation in turn. Use
it with `Finset.card_range` and the total `hs : ∑ i ∈ range n, f i = Y`. Bound-variable names do not
matter: `hs` rewrites `∑ i ∈ range n, f i` even if it was stated with `t`. Placeholders:
`(f : ℕ → ℝ) (n : ℕ) (Y : ℝ)`.

| Before | After |
|---|---|
| `h : (∑ i ∈ range n, f i) ^ 2 ≤ ↑(#(range n)) * ∑ i ∈ range n, f i ^ 2 ⊢ G` | `h : Y ^ 2 ≤ ↑n * ∑ i ∈ range n, f i ^ 2 ⊢ G` |

**R13 · `rw [div_le_iff₀ hc]`** changes the **goal**: the division is gone. The lemma is
`0 < c → (a / c ≤ b ↔ a ≤ b * c)`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a / c ≤ b` | `⊢ a ≤ b * c` |

**R14 · `have h := mul_le_mul_of_nonneg_left hbc (by linarith : (0 : ℝ) ≤ k - m)`** changes the
**context**: an inequality multiplied on the left by a nonnegative factor. The lemma is
`b ≤ c → 0 ≤ a → a * b ≤ a * c`. The factor `a` appears only in the conclusion, so `hbc` does not
determine it. The type ascription `(by linarith : (0 : ℝ) ≤ k - m)` says which `a` it is and proves
`0 ≤ a` on the spot. Placeholders: `(b c k m : ℝ) (hbc : b ≤ c) (hmk : m < k)`.

| Before | After |
|---|---|
| `⊢ G` | `h : (k - m) * b ≤ (k - m) * c ⊢ G` |

**R15 · `rw [L]`, then `rw [L]` again, with your own theorem `L : ∀ n, F n = A n`** changes the **goal**.
The first `rw [L]` fixes `n` from the first match and rewrites only that instance; the second takes
the next one. In the exercise, `rw [cost_eq, cost_eq]` rewrites the TWAP cost, then the cost of `v`.
Placeholders: `(F A : ℕ → ℝ) (L : ∀ n, F n = A n)`.

| Before | After `rw [L]` | After `rw [L]` again |
|---|---|---|
| `⊢ P (F 2) (F 3)` | `⊢ P (A 2) (F 3)` | `⊢ P (A 2) (A 3)` |

**R16 · `linarith` with products** **closes** a goal that is a sum of hypotheses times constants, after
multiplying out every product. A product of unknowns such as `k * a` is then one atom. So
`h : (k - m / 2) * a ≤ (k - m / 2) * b` counts as `k * a - m * a / 2 ≤ k * b - m * b / 2`, which is
enough for the goal below. Placeholders: `(a b k m : ℝ)`.

| Before | After |
|---|---|
| `h : (k - m / 2) * a ≤ (k - m / 2) * b ⊢ m * (1 - a) / 2 + k * a ≤ m * (1 - b) / 2 + k * b` | no goal |

**W3: Cauchy-Schwarz with a known total.** `hs : ∑ i ∈ range n, w i = 6`, `hn : 0 < ↑n`; prove
`36 / ↑n ≤ ∑ i ∈ range n, w i ^ 2`. R11, then R12 with `[Finset.card_range, hs]`:

| Before | After |
|---|---|
| `h : (∑ i ∈ range n, w i) ^ 2 ≤ ↑(#(range n)) * ∑ i ∈ range n, w i ^ 2 ⊢ 36 / ↑n ≤ ∑ i ∈ range n, w i ^ 2` | `h : 6 ^ 2 ≤ ↑n * ∑ i ∈ range n, w i ^ 2 ⊢ 36 ≤ (∑ i ∈ range n, w i ^ 2) * ↑n`, after `rw [div_le_iff₀ hn]` (R13) |

and `linarith` closes it (`6 ^ 2` is the number `36` to it).

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `induction` as a term:
  "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight: run `./check -v lean M354`.** On a failure `./check lean M354`
  prints only the last 25 lines, which are the checker's own probe output (`#print axioms`, elaborated
  definitions); Lean's errors come before them. `-v` shows the whole output.
- **`rw [Finset.sum_range_succ]` rewrites one sum only.** `rw` rewrites the first match (and its copies).
  After unfolding `cost`, the goal of `cost_eq` has three different `range (n + 1)` sums in five places:
  the cost sum, `∑ v t` (twice) and `∑ v t ^ 2` (twice). Use `simp only [Finset.sum_range_succ]`,
  which rewrites them all.
- **`rw [ih]` fails if `cost` is unfolded in the goal but not in `ih`** (or the other way round). Unfold
  in both at once: `simp only [cost, Finset.sum_range_succ] at ih ⊢` (R3).
- **`field_simp` needs a fact that `N` is not `0`.** Real division by `0` is `0`, so
  `↑N * (X / ↑N) = X` is false at `N = 0`; with no such fact in the context `field_simp` leaves the
  goal unsolved. That is why `N = 0` is split off first (R5): the `hN : N > 0` it gives is enough for
  `field_simp`, but `div_le_iff₀` wants the real `0 < ↑N` as an argument: prove `hN'` first (R6).
- **`mul_le_mul_of_nonneg_left hq (by linarith)`** fails: Lean does not know which factor you mean, and
  `linarith` gets a goal `0 ≤ ?a` with an unknown in it. Write the type (R14).
- **`div_le_iff₀` puts the factor on the right:** `a / c ≤ b` becomes `a ≤ b * c`, while
  Cauchy-Schwarz gives `↑N * Q`. `linarith` does not mind `Q * ↑N` against `↑N * Q` (R16), but
  `exact hcs` does.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the number of slices | `induction N with \| zero => … \| succ n ih => …` | R1 |
| close the `zero` case | `simp [cost]` | R2 |
| unfold in a hypothesis and the goal | simp only [cost, Finset.sum_range_succ] at ih ⊢ | R3, R4 |
| split off the last term of a sum | `Finset.sum_range_succ` | R4 |
| use the induction hypothesis, then finish | `rw [ih]`, `ring` | |
| split off `N = 0` | `rcases Nat.eq_zero_or_pos N with rfl \| hN`, then `· simp [cost]` | R5, R2 |
| `0 < N` in `ℕ` → `0 < ↑N` in `ℝ` | `have hN' : (0 : ℝ) < N := by exact_mod_cast hN` | R6 |
| sum of a constant | `simp only [twap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]` | R7–R9 |
| clear `/ ↑N` | `field_simp` (needs `0 < ↑N` in context) | R10 |
| Cauchy-Schwarz on a finite sum | `have h := sq_sum_le_card_mul_sum_sq (s := range N) (f := v)` | R11 |
| rewrite a hypothesis | `rw [Finset.card_range, hv] at h` | R12 |
| `a / c ≤ b` → `a ≤ b * c` | `rw [div_le_iff₀ hc]` | R13 |
| multiply an inequality by `a ≥ 0` | `mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ a)` | R14 |
| use your earlier theorem twice | `rw [cost_eq, cost_eq]` | R15 |
| finish a linear goal with products as atoms | `linarith` | R16 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
