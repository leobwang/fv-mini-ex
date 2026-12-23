# M382 · Policy evaluation is a γ-contraction with a unique value: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** finite Markov decision processes (MDPs) as a
structure, the sup norm on functions `S → ℝ`, sums over a finite type, and Mathlib's `ContractingWith` with
Banach's fixed-point theorem.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`), not the transition function `M.P`. The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite type; your state type `S` is
  one. `{α : Type} [MetricSpace α]` is any type with a distance; `S → ℝ` is one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.P s a s'` | the probability that action `a` in state `s` leads to state `s'` |
| `M.R s a`, `M.γ` | the reward for action `a` in state `s`; the discount, `0 ≤ M.γ < 1` |
| `M.P_nonneg`, `M.P_sum`, `M.γ_nonneg`, `M.γ_lt_one` | the facts stored in `M`: probabilities are `≥ 0` and add up to 1; `0 ≤ γ`; `γ < 1` |
| `qval M V s a` | reward now plus `γ` times the expected value `V` of the next state |
| `evalOp M π V` | the function `s ↦ qval M V s (π s)`: one evaluation step for the policy `π` |
| `∑ s', f s'` | the sum of `f` over all states |
| `‖V‖` for `V : S → ℝ` | the sup norm: the largest `\|V s\|` (and `0` if there are no states) |
| `‖V s‖` | the norm of one real number, which is `\|V s\|` (R7) |
| `dist V W` | the distance `‖V - W‖` (R3) |
| `NNReal` | the type of real numbers `≥ 0`: a number packaged with its proof |
| `↑(γNN M)` | the packaged discount cast back to `ℝ`; by definition it is `M.γ` (R4) |
| `ContractingWith K f` | `K < 1`, and `f` shrinks every distance by the factor `K` |
| `Function.IsFixedPt f x` | by definition `f x = x` |
| `∃! V, Q V` | there is exactly one `V` with `Q V` |

---

## Part 1 · `evalOp_contracting`

Statement: `ContractingWith (γNN M) (evalOp M π)`. One evaluation step brings any two value functions closer
by the factor `γ`, measured in the sup norm.

### From a contraction to one inequality

**R1 · `refine ⟨?_, ?_⟩`** changes the **goal list**: `ContractingWith K f` is the conjunction of `K < 1` and
`LipschitzWith K f`. Placeholders: `{α : Type} [MetricSpace α] (K : NNReal) (f : α → α)`.

| Before | After |
|---|---|
| `⊢ ContractingWith K f` | `⊢ K < 1`, `⊢ LipschitzWith K f` |

**R2 · `refine LipschitzWith.of_dist_le_mul fun x y => ?_`** changes the **goal and the context**. The lemma
is `(∀ x y, dist (f x) (f y) ≤ K * dist x y) → LipschitzWith K f`. Placeholders: as in R1.

| Before | After |
|---|---|
| `⊢ LipschitzWith K f` | `x y : α ⊢ dist (f x) (f y) ≤ ↑K * dist x y` |

**R3 · `rw [dist_eq_norm]`** changes the **goal**. The lemma is `dist f g = ‖f - g‖`. One `rw` rewrites one
pair `f g`; repeat it for the other distance. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (dist f g)` | `⊢ P ‖f - g‖` |

**R4 · `change _ ≤ c * _`** changes the **goal**: it replaces the goal by one that is equal by definition. Each
`_` keeps what was there. Placeholders: `(c x y : ℝ) (hc : 0 ≤ c)`, and `pack c hc : NNReal` defined as
`⟨c, hc⟩`, the way `γNN M` is. `change _ ≤ c * _ at h` does the same to a hypothesis.

| Before | After |
|---|---|
| `⊢ y ≤ ↑(pack c hc) * x` | `⊢ y ≤ c * x` |

### The sup norm

**R5 · `rw [pi_norm_le_iff_of_nonneg hc]`, then `intro i`** changes the **goal**. The lemma is
`0 ≤ c → (‖f‖ ≤ c ↔ ∀ i, ‖f i‖ ≤ c)`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)`.
For a product, `mul_nonneg` builds `hc`, and `norm_nonneg _` proves `0 ≤ ‖_‖`.

| Before | After `rw` | After `intro i` |
|---|---|---|
| `⊢ ‖f‖ ≤ c` | `⊢ ∀ (i : ι), ‖f i‖ ≤ c` | `i : ι ⊢ ‖f i‖ ≤ c` |

**R6 · `have h := norm_le_pi_norm f i`** changes the **context**: one coordinate is at most the norm. This is
the other direction of R5. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ‖f i‖ ≤ ‖f‖ ⊢ G` |

**R7 · `rw [Real.norm_eq_abs]`** changes the **goal**: the norm of a real number is its absolute value.
Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖x‖` | `⊢ P \|x\|` |

**R8 · `Pi.sub_apply`** changes the **goal**: a coordinate of `f - g`. Placeholders:
`{ι : Type} (f g : ι → ℝ) (i : ι)`. Give it to `simp only` when it must act under a `∑`.

| Before | After |
|---|---|
| `⊢ P ((f - g) i)` | `⊢ P (f i - g i)` |

### Weighted sums

**R9 · `mul_sub`, then `Finset.sum_sub_distrib`** changes the **goal**: a weighted sum of differences becomes a
difference of weighted sums. `rw` cannot rewrite under a `∑`, so `mul_sub` goes through `simp only`,
which may rename the summation variable.
Placeholders: `{ι : Type} [Fintype ι] (w f g : ι → ℝ)`.

| Before | After `simp only [mul_sub]` | After `rw [Finset.sum_sub_distrib]` |
|---|---|---|
| `⊢ P (∑ i, w i * (f i - g i))` | `⊢ P (∑ x, (w x * f x - w x * g x))` | `⊢ P (∑ x, w x * f x - ∑ x, w x * g x)` |

**R10 · `rw [abs_mul]`, then `rw [abs_of_nonneg hc]`** changes the **goal**: a nonnegative factor leaves the
absolute value. Placeholders: `(c x : ℝ) (hc : 0 ≤ c)`.

| Before | After `rw [abs_mul]` | After `rw [abs_of_nonneg hc]` |
|---|---|---|
| `⊢ P \|c * x\|` | `⊢ P (\|c\| * \|x\|)` | `⊢ P (c * \|x\|)` |

**R11 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`.
Placeholders: `(a b c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R12 · `calc`** changes the **goal list**: one goal per link. Write `calc a ≤ b := proof`, then
`_ ≤ c := proof` on the next line, where `_` is the previous right side. A link may also be `_ = c`. A proof
written `?_` is left as a goal. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ a ≤ b`, `⊢ b ≤ c` |

**R13 · `refine (Finset.abs_sum_le_sum_abs _ _).trans ?_`** changes the **goal**. The lemma is
`|∑ i, f i| ≤ ∑ i, |f i|`, and `.trans` continues from its right side. As a `calc` link the lemma alone is the
proof: `Finset.abs_sum_le_sum_abs _ _`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|∑ i, f i\| ≤ c` | `⊢ ∑ i, \|f i\| ≤ c` |

**R14 · `refine Finset.sum_le_sum fun i _ => ?_`** changes the **goal and the context**: compare two sums term
by term. The unnamed `_` is the proof that `i` is in the index set. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `i : ι ⊢ f i ≤ g i` |

**R15 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, w i) * c = ∑ i, w i * c`, and right
to left it pulls the constant out. Placeholders: `{ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, w i * c)` | `⊢ P ((∑ i, w i) * c)` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: bounding a weighted sum** by R13, R14, R10, R11. The weights `w` have no fixed total, so the total stays
in the bound:

```lean-goal
⊢ |∑ i, w i * x i| ≤ (∑ i, w i) * b
⊢ ∑ i, |w i * x i| ≤ (∑ i, w i) * b
⊢ ∑ i, |w i * x i| ≤ ∑ i, w i * b
⊢ |w i * x i| ≤ w i * b
⊢ w i * |x i| ≤ w i * b
⊢ |x i| ≤ b
```

**W2: a contraction from the definition.** `third x = 1 / 3 * x + 5` on `ℝ`, with constant `1 / 3`. Prove what
the difference is first (`hd`), then rewrite with it. The added 5 cancels there, as the rewards do in the
exercise.

---

## Part 2 · `evalOp_existsUnique`

Statement: `∃! V, evalOp M π V = V`. The policy has exactly one value function. Banach's theorem gives it from
Part 1. The theorem needs a complete, nonempty metric space; Lean finds both facts for `S → ℝ` by itself.

**R16 · `refine ⟨a, ?_, ?_⟩`** changes the **goal list**: `a` has the property, and everything with the property
is `a`. Lean prints the property as a function applied to a point: `(fun x => Q x) a` is `Q a`, and `exact` treats
them as the same. Placeholders: `{α : Type} (Q : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ ∃! x, Q x` | `⊢ (fun x => Q x) a`, `⊢ ∀ (y : α), (fun x => Q x) y → y = a` |

**R17 · `have h := hf.fixedPoint_isFixedPt`** changes the **context**: the point `hf.fixedPoint` is fixed by `f`.
`exact` accepts this fact where `f x = x` is asked for. Placeholders:
`{α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] (hf : ContractingWith K f)`.

| Before | After |
|---|---|
| `⊢ G` | `h : Function.IsFixedPt f (ContractingWith.fixedPoint f hf) ⊢ G` |

**R18 · `have h := hf.fixedPoint_unique hx`** changes the **context**: any fixed point is that point.
Placeholders: as in R17, with `(hx : f x = x)`.

| Before | After |
|---|---|
| `⊢ G` | `h : x = ContractingWith.fixedPoint f hf ⊢ G` |

**W3** in the guide chains R16–R18 for the flipped equation `x = third x`; `.symm` turns `a = b` into `b = a`.

---

## Part 3 · `value_norm_le`

Statement: if `0 ≤ Rmax`, every reward has `|M.R s a| ≤ Rmax`, and `evalOp M π V = V`, then
`‖V‖ ≤ Rmax / (1 - M.γ)`. Compare `V` with the zero function: `evalOp M π 0` contains only rewards. Also uses
R3, R4 and R5.

**R19 · `have h := hf.toLipschitzWith.dist_le_mul x y`** changes the **context**: it applies a contraction to two
points. Placeholders: `{α : Type} [MetricSpace α] (hf : ContractingWith K f) (x y : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : dist (f x) (f y) ≤ ↑K * dist x y ⊢ G` |

**R20 · `rw [sub_zero]`** changes the **goal** (or `h`, with `at h`). Placeholders: `(f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖f - 0‖` | `⊢ P ‖f‖` |

**R21 · `have h := norm_le_norm_sub_add f g`** changes the **context**: the triangle inequality through `g`.
Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ‖f‖ ≤ ‖f - g‖ + ‖g‖ ⊢ G` |

**R22 · `simp`** changes the **goal**: a sum against the zero function disappears. Placeholders:
`{ι : Type} [Fintype ι] (w : ι → ℝ) (r c : ℝ)`. `simp` does not open your definitions: on a goal about
`evalOp M π 0 s` it cannot reach the sum until you run `unfold evalOp qval`. `simpa [names] using e` does it in one
step: it unfolds the definitions `names` (here `evalOp, qval`), simplifies both the goal and `e`, then closes the
goal with `e`.

| Before | After |
|---|---|
| `⊢ P (r + c * ∑ i, w i * 0 i)` | `⊢ P r` |

**R23 · `rw [le_div_iff₀ hc]`** changes the **goal**: it clears a positive denominator. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R24 · `rw [sub_pos]`** changes the **goal**. The lemma is `0 < a - b ↔ b < a`. As a term,
`sub_pos.mpr h` turns `h : b < a` into a proof of `0 < a - b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < a - b` | `⊢ b < a` |

**R25 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them
by numbers. It multiplies out first and then treats a product such as `c * x` as one unknown. So it proves
`x * (1 - c) ≤ b` from `h : x ≤ c * x + b`.

**W4: solving for `x`** by R23, then R25:

```lean-goal
⊢ x ≤ b / (1 - 1 / 3)
⊢ x * (1 - 1 / 3) ≤ b
```

---

## Traps

- `norm_le_pi_norm` and R5 speak of `‖f i‖`, not `|f i|`. `exact` sees through the difference, `rw` does not:
  use R7 first.
- `rw` cannot rewrite under a `∑`, because the summation variable is bound there. Use `simp only [...]`, or go to
  one term with R14.
- `simp` leaves `evalOp M π 0 s` in the goal: the sum is still hidden inside `evalOp` and `qval`. Unfold them
  first (R22).
- `linarith` does not know that `↑(γNN M)` is `M.γ`. Run R4 before it, also on hypotheses (`change … at h`).
- `abs_of_nonneg` needs the proof for the factor in front: `M.γ_nonneg` for `M.γ`, `M.P_nonneg _ _ _` for a
  probability.
- The hypothesis `0 ≤ Rmax` is needed. With no states, `hR` holds even for `Rmax = -1`, while
  `‖V‖ = 0`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| contraction → `K < 1` and Lipschitz | `refine ⟨?_, ?_⟩` | R1 |
| Lipschitz → one inequality | `refine LipschitzWith.of_dist_le_mul fun x y => ?_` | R2 |
| distance → norm | `rw [dist_eq_norm]` | R3 |
| `↑(γNN M)` → `M.γ` | `change _ ≤ M.γ * _` | R4 |
| bound a sup norm | `rw [pi_norm_le_iff_of_nonneg hc]; intro i` | R5 |
| one coordinate ≤ the norm | `norm_le_pi_norm f i` | R6 |
| norm of a real → absolute value | `rw [Real.norm_eq_abs]` | R7 |
| split a difference of sums | `simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]` | R8, R9 |
| factor out of an absolute value | `rw [abs_mul, abs_of_nonneg hc]` | R10 |
| cancel a left factor | `refine mul_le_mul_of_nonneg_left ?_ hc` | R11 |
| chain inequalities | `calc a ≤ b := …` then `_ ≤ c := …` | R12 |
| absolute value into a sum | `Finset.abs_sum_le_sum_abs _ _` | R13 |
| compare sums term by term | `refine Finset.sum_le_sum fun i _ => ?_` | R14 |
| pull a constant out of a sum | `rw [← Finset.sum_mul]` | R15 |
| exactly one solution | `refine ⟨a, ?_, ?_⟩` | R16 |
| Banach: exists / unique | `hf.fixedPoint_isFixedPt` / `hf.fixedPoint_unique hx` | R17, R18 |
| apply a contraction to two points | `hf.toLipschitzWith.dist_le_mul x y` | R19 |
| compare with zero | `rw [sub_zero]`; `unfold evalOp qval`, then `simp` | R20, R22 |
| triangle inequality | `norm_le_norm_sub_add f g` | R21 |
| clear a denominator | `rw [le_div_iff₀ (sub_pos.mpr h)]` | R23, R24 |
| linear finish | `linarith` | R25 |
