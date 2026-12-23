# M387 · Acting greedily on an approximate value function (Singh–Yee bound): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). If you solved M382, Part 1 is its contraction again, stated
with norms, and with the averaging step supplied. **New here:** finite Markov decision processes (MDPs) as a
structure, the sup norm on functions `S → ℝ`, two operators on such functions, and splitting a difference of
their fixed points.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`), not the transition function `M.P`. The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite type; your state type `S` is
  one, so `f : ι → ℝ` stands for a value function.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.P s a s'` | the probability that action `a` in state `s` leads to state `s'` |
| `M.R s a`, `M.γ` | the reward for action `a` in state `s`; the discount |
| `M.P_nonneg`, `M.P_sum`, `M.γ_nonneg`, `M.γ_lt_one` | the facts stored in `M`: probabilities are `≥ 0` and add up to 1; `0 ≤ γ`; `γ < 1` |
| `qval M V s a` | reward now plus `γ` times the expected value `V` of the next state |
| `evalOp M π V` | the function `s ↦ qval M V s (π s)`: one backup for the policy `π` |
| `bellman M V` | the function `s ↦` the largest `qval M V s a`: one backup with the best action |
| `V`, `Vs`, `Vπ` | the estimate; the optimal value (`bellman M Vs = Vs`); the value of `π` (`evalOp M π Vπ = Vπ`) |
| `∑ s', f s'` | the sum of `f` over all states |
| `‖V‖` for `V : S → ℝ` | the sup norm: the largest `\|V s\|` (and `0` if there are no states) |
| `‖V s‖` | the norm of one real number, which is `\|V s\|` (R5) |
| `(V - W) s` | by definition `V s - W s` (R3) |

---

## Part 1 · `evalOp_sub_norm_le`

Statement: `‖evalOp M π V - evalOp M π W‖ ≤ M.γ * ‖V - W‖`. One backup under a fixed policy brings any two value
functions closer by the factor `γ`. The file supplies, already proved,
`abs_expect_le M s a X : |∑ s', M.P s a s' * X s'| ≤ ‖X‖`: an average is at most the largest entry.

**R1 · `rw [pi_norm_le_iff_of_nonneg hc]`, then `intro i`** changes the **goal**. The lemma is
`0 ≤ c → (‖f‖ ≤ c ↔ ∀ i, ‖f i‖ ≤ c)`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)`.
In the exercise the bound is the product `M.γ * ‖V - W‖`, and `hc` is
`mul_nonneg M.γ_nonneg (norm_nonneg _)`.

| Before | After `rw` | After `intro i` |
|---|---|---|
| `⊢ ‖f‖ ≤ c` | `⊢ ∀ (i : ι), ‖f i‖ ≤ c` | `i : ι ⊢ ‖f i‖ ≤ c` |

That term uses two lemmas: `mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`, here for real numbers `a b`, and
`norm_nonneg f : 0 ≤ ‖f‖`. With `_` for `f`, Lean finds the function itself.

| Before | After `refine mul_nonneg hc ?_` |
|---|---|
| `⊢ 0 ≤ c * ‖f‖` | `⊢ 0 ≤ ‖f‖` |

**R2 · `simp only [score]`** changes the **goal**: a defined function applied to its arguments becomes its body.
Several names go in one list, as in `simp only [evalOp, qval]`. Placeholders: `(r c x : ℝ)`, and `score` defined
by `def score (r c x : ℝ) : ℝ := r + c * x`.

| Before | After |
|---|---|
| `⊢ P (score r c x)` | `⊢ P (r + c * x)` |

**R3 · `Pi.sub_apply`** changes the **goal**: a coordinate of `f - g`. Placeholders:
`{ι : Type} (f g : ι → ℝ) (i : ι)`. Give it to `simp only` when it must act under a `∑`.

| Before | After |
|---|---|
| `⊢ P ((f - g) i)` | `⊢ P (f i - g i)` |

**R4 · `mul_sub`, then `Finset.sum_sub_distrib`** changes the **goal**: a weighted sum of differences becomes a
difference of weighted sums. `rw` cannot rewrite under a `∑`, so `mul_sub` goes through `simp only`, which may
rename the summation variable. Placeholders: `{ι : Type} [Fintype ι] (w f g : ι → ℝ)`.

| Before | After `simp only [mul_sub]` | After `rw [Finset.sum_sub_distrib]` |
|---|---|---|
| `⊢ P (∑ i, w i * (f i - g i))` | `⊢ P (∑ x, (w x * f x - w x * g x))` | `⊢ P (∑ x, w x * f x - ∑ x, w x * g x)` |

**R5 · `rw [Real.norm_eq_abs]`** changes the **goal**: the norm of a real number is its absolute value.
Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖x‖` | `⊢ P \|x\|` |

**R6 · `rw [abs_mul]`, then `rw [abs_of_nonneg hc]`** changes the **goal**: a nonnegative factor leaves the
absolute value. Placeholders: `(c x : ℝ) (hc : 0 ≤ c)`. For the factor `M.γ`, `hc` is `M.γ_nonneg`.

| Before | After `rw [abs_mul]` | After `rw [abs_of_nonneg hc]` |
|---|---|---|
| `⊢ P \|c * x\|` | `⊢ P (\|c\| * \|x\|)` | `⊢ P (c * \|x\|)` |

**R7 · `mul_le_mul_of_nonneg_left`** says `a ≤ b → 0 ≤ c → c * a ≤ c * b`. With `refine` it changes the **goal**:
it cancels the common left factor. With `have` it changes the **context**: it multiplies a known inequality by
`c`. Part 2 uses it that way. Placeholders: `(a b c : ℝ) (hc : 0 ≤ c) (hab : a ≤ b)`.

| Before | After `refine mul_le_mul_of_nonneg_left ?_ hc` |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

| Before | After `have h := mul_le_mul_of_nonneg_left hab hc` |
|---|---|
| `⊢ G` | `h : c * a ≤ c * b ⊢ G` |

**W1: a difference where the constant cancels** (R2–R4 in one `simp only`, then `ring`). In the exercise the
reward plays the role of `r`:

```lean-goal
⊢ score r c (∑ i, w i * f i) - score r c (∑ i, w i * g i) = c * ∑ i, w i * (f - g) i
⊢ r + c * ∑ i, w i * f i - (r + c * ∑ i, w i * g i) = c * ∑ x, w x * f x - c * ∑ x, w x * g x
```

---

## Part 2 · `greedy_loss_le`

Statement: if `bellman M Vs = Vs`, `‖V - Vs‖ ≤ ε`, `π` is greedy for `V`, and `evalOp M π Vπ = Vπ`, then
`‖Vs - Vπ‖ ≤ 2 * M.γ * ε / (1 - M.γ)`. The two fixed points belong to different operators, and a contraction bound
compares one operator with itself. The operators agree at `V`, so the path from `Vs` to `Vπ` changes operator
there. To apply `hT` or the first theorem, give the two points: `hT Vs V`, `evalOp_sub_norm_le M π V Vs`.

**R8 · `have h := funext hfk`** changes the **context**: functions that agree at every point are equal. The
hypothesis may state the values in any form that is equal by definition, so with a stated type,
`have hgr : evalOp M π V = bellman M V := funext hgreedy` accepts `qval M V s (π s)` for `evalOp M π V s`.
Placeholders: `{ι : Type} (f k : ι → ℝ) (hfk : ∀ i, f i = k i)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f = k ⊢ G` |

**R9 · `abel`** **closes** an equation that follows from the rules of `+` and `-` alone, such as
`f - g = f - k + (k - g)`. It works on functions as well as on numbers, and treats `bellman M V` as one unknown. It
does not use hypotheses, so `rw` with the fixed-point equations first. `ring` also closes such a goal.
`linarith` does not: it needs an ordered field, and functions are not one.

**R10 · `refine norm_add₃_le.trans ?_`** changes the **goal**. The lemma is `‖f + g + k‖ ≤ ‖f‖ + ‖g‖ + ‖k‖`, and
`.trans` continues from its right side. If the goal is the lemma itself, `exact norm_add₃_le` closes it. For two
terms the lemma is `norm_add_le f g`. Placeholders: `{ι : Type} [Fintype ι] (f g k : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ ‖f + g + k‖ ≤ c` | `⊢ ‖f‖ + ‖g‖ + ‖k‖ ≤ c` |

**R11 · `rw [norm_sub_rev f g]`** changes the **goal** (or `h`, with `at h`): it swaps the two sides of a
difference inside a norm. Name `f` and `g`, or `rw` takes the first norm of a difference it meets. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖f - g‖` | `⊢ P ‖g - f‖` |

**R12 · `rw [le_div_iff₀ hc]`** changes the **goal**: it clears a positive denominator. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`. For the denominator `1 - M.γ`, `hc` is `sub_pos.mpr M.γ_lt_one` (R13).

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R13 · `rw [sub_pos]`** changes the **goal**. The lemma is `0 < a - b ↔ b < a`. As a term,
`sub_pos.mpr h` turns `h : b < a` into a proof of `0 < a - b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < a - b` | `⊢ b < a` |

**R14 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them
by numbers. It multiplies out first and then treats a product such as `c * x` as one unknown. So it proves
`x * (1 - c) ≤ b` from `h : x ≤ c * x + b`. It never multiplies a hypothesis by an unknown such as `c`; do that
yourself with R7.

### Worked combinations (W2–W4, on objects that are not the exercise's)

**W2: fixed points of two different maps.** `F p = p`, `H q = q`, and `F x = H x`. The split
`p - q = (F p - F x) + (H x - H q)` is proved by `rw [hx, hp, hq]`, which leaves an identity for `abel`:

```lean-goal
⊢ p - q = F p - F x + (H x - H q)
⊢ p - q = p - H x + (H x - q)
```

**W3** in the guide turns this split into a bound on `‖p - q‖`: `norm_add_le`, one bound for each map, `linarith`.

**W4: solving for `x`** when it is on both sides, by R12, then R14:

```lean-goal
⊢ x ≤ 1 / 4 * d / (1 - 1 / 3)
⊢ x * (1 - 1 / 3) ≤ 1 / 4 * d
```

`linarith` can use `he : e ≤ d` directly here, because the factor `1 / 4` is a number. In the exercise the factor
is `M.γ`, so R7 has to come first.

---

## Traps

- Without `hγε`, the last `linarith` fails. It has `M.γ * ‖V - Vs‖` and `M.γ * ε` as two unrelated unknowns, and
  `hε` says nothing about them until you multiply it by `M.γ` (R7).
- `‖V - Vs‖` and `‖Vs - V‖` are different unknowns for `linarith` too. Bring `h1` to the form in `hε` (R11).
- `rw [norm_sub_rev] at h1` without arguments turns around the left side,
  `‖bellman M Vs - bellman M V‖`, and `h1` no longer fits `htri`.
- In `hsplit`, use `hVs` left to right. `rw [← hVs]` replaces every `Vs`, also inside the operators, and leaves
  `bellman M (bellman M Vs)`.
- `rw [hgreedy]` finds nothing in a goal about `evalOp M π V`: `rw` looks for the text `qval M V _ (π _)`. State
  `hgr` and prove it with R8.
- `rw [abs_mul]` before `rw [hdiff]` fails: there is no product inside `|…|` yet.
- `linarith` does not clear the denominator `1 - M.γ`. Run R12 before it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bound a sup norm | `rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _))]; intro s` | R1 |
| unfold, and split a difference of sums | `simp only [evalOp, qval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]` | R2, R3, R4 |
| norm of a real → absolute value | `rw [Real.norm_eq_abs]` | R5 |
| factor out of an absolute value | `rw [abs_mul, abs_of_nonneg M.γ_nonneg]` | R6 |
| cancel a left factor | `refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg` | R7 |
| multiply a fact by `c ≥ 0` | `have h := mul_le_mul_of_nonneg_left hab hc` | R7 |
| equal at every point → equal functions | `funext h` | R8 |
| cancel `+` and `-` between functions | `abel` | R9 |
| triangle inequality, three terms | `norm_add₃_le` | R10 |
| `‖f - g‖` → `‖g - f‖` | `rw [norm_sub_rev f g]` | R11 |
| contraction at two points | `hT Vs V`, `evalOp_sub_norm_le M π V Vs` | Part 2 |
| clear the denominator `1 - M.γ` | `rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]` | R12, R13 |
| linear finish | `linarith` | R14 |
| see the state | infoview | |
