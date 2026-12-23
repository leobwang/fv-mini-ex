# M386 · The simulation lemma and sim-to-real transfer: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** two Markov decision processes (MDPs) compared
with each other, a real one and a simulator; the sup norm on functions `S → ℝ`; sums over a finite type.
M382 introduces the same MDP and the same norm, but nothing here depends on it.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`), not the transition function `M.P`. The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite type; your state type `S` is
  one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M`, `M'` | the real system and the simulator |
| `M.P s a s'` | the probability that action `a` in state `s` leads to state `s'` |
| `M.R s a`, `M.γ` | the reward for action `a` in state `s`; the discount, `0 ≤ M.γ < 1` |
| `M.γ_nonneg`, `M.γ_lt_one`, `M'.P_nonneg`, `M'.P_sum` | facts stored in the structures: `0 ≤ γ`; `γ < 1`; probabilities are `≥ 0` and add up to 1 |
| `hR : M.R = M'.R`, `hγ : M.γ = M'.γ` | the simulator has the right rewards and discount |
| `hP` | the model error: for each `s` and `a`, the probabilities are off by at most `ε` in total |
| `evalOp M π V = V` | `V` is the value of the policy `π`: at each `s`, reward plus `γ` times the expected next value |
| `Vr π`, `Vs π` | the value of `π` in the real system and in the simulator |
| `Vs π ≤ Vs π'` | an inequality between functions: it holds at every state (R22) |
| `∑ s', f s'`, `∑ x, f x` | the sum of `f` over all states; `simp only` may rename the summation variable |
| `‖V‖` for `V : S → ℝ` | the sup norm: the largest `\|V s\|` (and `0` if there are no states) |
| `‖V s‖` | the norm of one real number, which is `\|V s\|` (R14) |

---

## Part 1 · `simulation_lemma`

Statement: `‖V - V'‖ ≤ M.γ * ε * ‖V‖ / (1 - M.γ)`, where `V` and `V'` are the values of the same policy `π` in
the real system and in the simulator. An error of `ε` in the model costs at most this much in the value.

### From functions to one state

**R1 · `rw [pi_norm_le_iff_of_nonneg hc]`, then `intro i`** changes the **goal**. The lemma is
`0 ≤ c → (‖f‖ ≤ c ↔ ∀ i, ‖f i‖ ≤ c)`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)`.
Build `hc` from `mul_nonneg`, `add_nonneg` and `norm_nonneg _`, which proves `0 ≤ ‖_‖`.

| Before | After `rw` | After `intro i` |
|---|---|---|
| `⊢ ‖f‖ ≤ c` | `⊢ ∀ (i : ι), ‖f i‖ ≤ c` | `i : ι ⊢ ‖f i‖ ≤ c` |

**R2 · `have h : f i = … := (congrFun hf i).symm`** changes the **context**. `congrFun hf i` reads an equation
between functions at one point, and `.symm` turns `a = b` into `b = a`. In the guide `bump f` is defined as
`i ↦ 2 * f i + 1`. You may write the unfolded formula after `have h :`, and Lean checks that it is equal
by definition. `evalOp M π V s` unfolds the same way. Placeholders: `{ι : Type} (f : ι → ℝ) (hf : bump f = f) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f i = 2 * f i + 1 ⊢ G` |

**R3 · `Pi.sub_apply`** changes the **goal**: a coordinate of `f - g`. Placeholders:
`{ι : Type} (f g : ι → ℝ) (i : ι)`. Give it to `simp only` when it must act under a `∑`.

| Before | After |
|---|---|
| `⊢ P ((f - g) i)` | `⊢ P (f i - g i)` |

### Rearranging sums

**R4 · `sub_mul` or `mul_sub`, then `Finset.sum_sub_distrib`** changes the **goal**: a sum of differences
becomes a difference of sums. `rw` cannot rewrite under a `∑`, so the first step goes through `simp only`.
Placeholders: `{ι : Type} [Fintype ι] (v w f g : ι → ℝ)`.

| Before | After `simp only [sub_mul]` / `[mul_sub]` | After `rw [Finset.sum_sub_distrib]` |
|---|---|---|
| `⊢ P (∑ i, (v i - w i) * f i)` | `⊢ P (∑ x, (v x * f x - w x * f x))` | `⊢ P (∑ x, v x * f x - ∑ x, w x * f x)` |
| `⊢ P (∑ i, w i * (f i - g i))` | `⊢ P (∑ x, (w x * f x - w x * g x))` | `⊢ P (∑ x, w x * f x - ∑ x, w x * g x)` |

**R5 · `ring`** **closes** an equation that holds in every commutative ring. It treats each whole `∑` as one
unknown, so it proves `r + c * ∑ i, f i - (r + c * ∑ i, g i) = c * (∑ i, f i - ∑ i, g i)`. It does not split a
`∑`: do that first (R4).

### Bounding the two sums

**R6 · `calc`** changes the **goal list**: one goal per link. Write `calc a ≤ b := proof`, then
`_ ≤ c := proof` on the next line, where `_` is the previous right side. A link may also be `_ = c`. A proof
written `?_` is left as a goal. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ a ≤ b`, `⊢ b ≤ c` |

**R7 · `refine (Finset.abs_sum_le_sum_abs _ _).trans ?_`** changes the **goal**. The lemma is
`|∑ i, f i| ≤ ∑ i, |f i|`, and `.trans` continues from its right side. As a `calc` link the lemma alone is the
proof: `Finset.abs_sum_le_sum_abs _ _`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|∑ i, f i\| ≤ c` | `⊢ ∑ i, \|f i\| ≤ c` |

**R8 · `refine Finset.sum_le_sum fun i _ => ?_`** changes the **goal and the context**: compare two sums term
by term. The unnamed `_` is the proof that `i` is in the index set. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `i : ι ⊢ f i ≤ g i` |

**R9 · `rw [abs_mul]`, then `rw [abs_of_nonneg hc]`** changes the **goal**: a nonnegative factor leaves the
absolute value. Placeholders: `(c x : ℝ) (hc : 0 ≤ c)`. The proof is `M.γ_nonneg` for `M.γ` and
`M'.P_nonneg _ _ _` for a probability. The factor `M.P … - M'.P …` can be negative: stop after `abs_mul`.

| Before | After `rw [abs_mul]` | After `rw [abs_of_nonneg hc]` |
|---|---|---|
| `⊢ P \|c * x\|` | `⊢ P (\|c\| * \|x\|)` | `⊢ P (c * \|x\|)` |

**R10 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`.
When `c` is an absolute value, `abs_nonneg _` proves `0 ≤ c`. Placeholders: `(a b c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R11 · `refine mul_le_mul_of_nonneg_right ?_ hc`** changes the **goal**: the same for a right factor. When `c`
is a norm, `norm_nonneg _` proves `0 ≤ c`. Placeholders: as in R10.

| Before | After |
|---|---|
| `⊢ a * c ≤ b * c` | `⊢ a ≤ b` |

**R12 · `have h := norm_le_pi_norm f i`** changes the **context**: one coordinate is at most the norm. `‖f i‖` and
`|f i|` are equal by definition, and so are `(f - g) i` and `f i - g i`. So you may state the fact with `|…|`, and
`exact` accepts it for a goal with `|…|`. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ‖f i‖ ≤ ‖f‖ ⊢ G` |
| `⊢ G` | `h : \|f i - g i\| ≤ ‖f - g‖ ⊢ G` |

**R13 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, w i) * c = ∑ i, w i * c`, and right
to left it pulls the constant out. Placeholders: `{ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, w i * c)` | `⊢ P ((∑ i, w i) * c)` |

### Assembling the bound

**R14 · `rw [Real.norm_eq_abs]`** changes the **goal**: the norm of a real number is its absolute value.
Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖x‖` | `⊢ P \|x\|` |

**R15 · `refine (abs_add_le _ _).trans ?_`** changes the **goal**. The lemma is the triangle inequality
`|x + y| ≤ |x| + |y|`. Placeholders: `(x y c : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|x + y\| ≤ c` | `⊢ \|x\| + \|y\| ≤ c` |

**R16 · `refine add_le_add ?_ ?_`** changes the **goal list**: compare two sums summand by summand. With both
facts at hand, `exact add_le_add h1 h2` closes the goal. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a + b ≤ c + d` | `⊢ a ≤ c`, `⊢ b ≤ d` |

**R17 · `rw [le_div_iff₀ hc]`** changes the **goal**: it clears a positive denominator. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R18 · `rw [sub_pos]`** changes the **goal**. The lemma is `0 < a - b ↔ b < a`. As a term,
`sub_pos.mpr h` turns `h : b < a` into a proof of `0 < a - b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < a - b` | `⊢ b < a` |

**R19 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them
by numbers. It multiplies out first and then treats a product such as `c * x` as one unknown. So it proves
`x * (1 - c) ≤ c * b` from `h : x ≤ c * (b + x)`.

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: two changes at once.** Both the factor and the number differ between `a * x` and `b * y`. Go through
the mixed product `b * x`: prove `hd : a * x - b * y = (a - b) * x + b * (x - y)` by R5, rewrite with it, then
use R15, R9, R16, and close the two goals by R11 and R10. The choice of mixed product decides that the bound contains `|x|` and not `|y|`.

```lean-goal
⊢ |a * x - b * y| ≤ d * |x| + b * e
⊢ |(a - b) * x + b * (x - y)| ≤ d * |x| + b * e
⊢ |(a - b) * x| + |b * (x - y)| ≤ d * |x| + b * e
⊢ |a - b| * |x| + b * |x - y| ≤ d * |x| + b * e
```

**W2: a weighted sum whose weights may be negative**, by R7, R13 (used left to right), R8, R9, R10:

```lean-goal
⊢ |∑ i, w i * x i| ≤ (∑ i, |w i|) * b
⊢ ∑ i, |w i * x i| ≤ (∑ i, |w i|) * b
⊢ ∑ i, |w i * x i| ≤ ∑ i, |w i| * b
⊢ |w i * x i| ≤ |w i| * b
⊢ |w i| * |x i| ≤ |w i| * b
⊢ |x i| ≤ b
```

**W3: solving for `x`** when it stands on both sides (`h : x ≤ 1 / 3 * (b + x)`), by R17, then R19:

```lean-goal
⊢ x ≤ 1 / 3 * b / (1 - 1 / 3)
⊢ x * (1 - 1 / 3) ≤ 1 / 3 * b
```

---

## Part 2 · `sim_to_real`

Statement: if `π'` is optimal in the simulator, then for every policy `π` and state `s`,
`Vr π s - Vr π' s ≤ M.γ * ε * (‖Vr π‖ + ‖Vr π'‖) / (1 - M.γ)`. Training in an accurate simulator loses little in
reality. Part 1 is used twice, once per policy. Also uses R12 and R19.

**R20 · `refine h1.trans ?_`** changes the **goal**: it continues from the right side of `h1 : a ≤ b`. With both
facts at hand, `h1.trans h2` proves `a ≤ c`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ b ≤ c` |

**R21 · `have h := abs_le.mp hx`** changes the **context**. The lemma is `|x| ≤ c ↔ -c ≤ x ∧ x ≤ c`; `h.1` is the
lower bound and `h.2` the upper bound. `linarith` uses both halves by itself. Placeholders: `(x c : ℝ) (hx : |x| ≤ c)`.

| Before | After |
|---|---|
| `⊢ G` | `h : -c ≤ x ∧ x ≤ c ⊢ G` |

**R22 · `have h : f i ≤ g i := hfg i`** changes the **context**: `f ≤ g` between functions means `f i ≤ g i` for
every `i`, so apply it to a point. Placeholders: `{ι : Type} (f g : ι → ℝ) (hfg : f ≤ g) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f i ≤ g i ⊢ G` |

**R23 · `rw [mul_add]`, then `rw [add_div]`** changes the **goal**: a fraction with a sum on top becomes two
fractions. Placeholders: `(a b c d : ℝ)`.

| Before | After `rw [mul_add]` | After `rw [add_div]` |
|---|---|---|
| `⊢ P (c * (a + b) / d)` | `⊢ P ((c * a + c * b) / d)` | `⊢ P (c * a / d + c * b / d)` |

**W4** in the guide compares `x` with `y` through nearby numbers `x'` and `y'`: from `|x - x'| ≤ c`, `|y - y'| ≤ d`
and `x' ≤ y'` it gets `x - y ≤ c + d` by R21 (twice), then R19.

---

## Traps

- State `hVat'` with `M.R` and `M.γ`, not `M'.R` and `M'.γ`. Otherwise the rewards do not cancel in `hdiff`, and
  `ring` fails: it does not use `hR` and `hγ`.
- Write `P * V` for the function `s ↦ ∑ s', M.P s (π s) s' * V s'`, and `P' * V'` for the same with `M'.P` and `V'`.
  There are two ways to split `P * V - P' * V'`. The bound contains `‖V‖`, so the model error `P - P'` must stand
  next to the real value `V`, and the value error next to the simulator's `P'`.
- `rw` cannot rewrite under a `∑`, because the summation variable is bound there. Use `simp only [...]`, or go to
  one term with R8.
- After R1 the goal has `‖(V - V') s‖`, a norm, while `hmodel` and `hvalue` have `|…|`. `rw [abs_mul]` finds
  nothing until you use R14.
- `linarith` treats the fraction `M.γ * ε * (‖Vr π‖ + ‖Vr π'‖) / (1 - M.γ)` as one unknown, unrelated to the two
  fractions that Part 1 gives. Split it first (R23).
- `hε : 0 ≤ ε` is only needed for the side condition of R1. If there is at least one state, it follows from `hP`,
  because a sum of absolute values is `≥ 0`. With no states, `hP` says nothing about `ε`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bound a sup norm | `rw [pi_norm_le_iff_of_nonneg hc]; intro s` | R1 |
| `0 ≤ M.γ * (ε * ‖V‖ + ‖V - V'‖)` | `mul_nonneg M.γ_nonneg (add_nonneg (mul_nonneg hε (norm_nonneg _)) (norm_nonneg _))` | R1 |
| the value equation at one state | `have hVat : V s = … := (congrFun hV s).symm` | R2 |
| `M'.R`, `M'.γ` instead of `M.R`, `M.γ` in the goal | `rw [hR, hγ]` | R2 |
| split a sum of differences | `simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]` | R3, R4 |
| equation between rearranged sums | `ring` | R5 |
| chain inequalities | `calc a ≤ b := …` then `_ ≤ c := …` | R6 |
| absolute value into a sum | `Finset.abs_sum_le_sum_abs _ _` | R7 |
| compare sums term by term | `refine Finset.sum_le_sum fun s' _ => ?_` | R8 |
| factor out of an absolute value | `rw [abs_mul, abs_of_nonneg hc]` | R9 |
| cancel a left / right factor | `mul_le_mul_of_nonneg_left h hc` / `mul_le_mul_of_nonneg_right h hc` | R10, R11 |
| one coordinate ≤ the norm | `norm_le_pi_norm f i` | R12 |
| pull a constant out of a sum | `rw [← Finset.sum_mul]` | R13 |
| norm of a real → absolute value | `rw [Real.norm_eq_abs]` | R14 |
| bound `\|x + y\|` by two bounds | `exact (abs_add_le _ _).trans (add_le_add h1 h2)` | R15, R16 |
| clear the denominator `1 - M.γ` | `rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]` | R17, R18 |
| linear finish | `linarith` | R19 |
| join two inequalities | `h1.trans h2` | R20 |
| open an absolute value | `abs_le.mp h` | R21 |
| `f ≤ g` at one point | `hfg i` | R22 |
| split a fraction | `rw [mul_add, add_div]` | R23 |
