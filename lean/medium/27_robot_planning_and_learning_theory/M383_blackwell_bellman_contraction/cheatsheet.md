# M383 · Blackwell's conditions make the Bellman optimality operator a contraction: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E187 introduces the same Markov decision process (MDP) with
numbers. **New here:** the maximum of a function over a finite type (`Finset.sup'`), inequalities between
functions, `gcongr`, and the sup norm on functions `S → ℝ`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`), not the transition function `M.P`. The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite type: your states `S` and
  actions `A` are examples. `[Nonempty ι]` says it has an element, so a maximum exists; `A` has it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.P s a s'` | the probability that action `a` in state `s` leads to state `s'` |
| `evalOp M π V s` | `qval M V s (π s)`, the backup when `π : S → A` fixes the action. No theorem here uses it |
| `M.R s a`, `M.γ` | the reward for action `a` in state `s`; the discount, `0 ≤ M.γ < 1` |
| `M.P_nonneg`, `M.P_sum`, `M.γ_nonneg` | facts stored in `M`: probabilities are `≥ 0` and add up to 1; `0 ≤ γ` |
| `qval M V s a` | reward now plus `γ` times the expected `V` of the next state |
| `bellman M V` | the function `s ↦` the largest `qval M V s a` over all actions `a` |
| `Finset.univ` | the finite set of all elements of a finite type |
| `Finset.univ.sup' ⋯ f` | the largest value of `f`. The `⋯` hides the proof that the set is not empty |
| `qval M V s` as an argument of `sup'` | the function `a ↦ qval M V s a` |
| `T : (S → ℝ) → S → ℝ` | any map from value functions to value functions; `bellman M` is one (Part 3) |
| `V ≤ W` for functions | `V s ≤ W s` in every state `s` (R1) |
| `∑ s', f s'` | the sum of `f` over all states |
| `‖V‖` for `V : S → ℝ` | the sup norm: the largest `\|V s\|` (and `0` if there are no states) |
| `‖V s‖` | the norm of one real number, which is `\|V s\|` (R13) |
| `(fun s => V s + c) s` | the function applied at `s`: by definition `V s + c` |

---

## Part 1 · `bellman_mono`

Statement: if `V ≤ W`, then `bellman M V ≤ bellman M W`. Better values everywhere make every backup at least as
good.

**R1 · `intro i`** changes the **goal and the context**. `f ≤ g` between functions means `∀ i, f i ≤ g i`, and
`intro` sees through that. Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ f ≤ g` | `i : ι ⊢ f i ≤ g i` |

**R2 · `unfold d`** changes the **goal**: a definition applied to its arguments becomes its body. `simp only [d]`
does the same and can be combined with other lemmas. Placeholders:
`{ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (i : ι)`, and `rowMax t i`, the largest entry in row `i`
of the table `t`.

| Before | After |
|---|---|
| `⊢ P (rowMax t i)` | `⊢ P (Finset.univ.sup' ⋯ (t i))` |

**R3 · `apply Finset.sup'_le`, then `intro i hi`** changes the **goal and the context**: a maximum is at most `c`
when every value is. Use it for a maximum on the **left** of `≤`. Placeholders:
`{ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After `apply` | After `intro i hi` |
|---|---|---|
| `⊢ Finset.univ.sup' ⋯ f ≤ c` | `⊢ ∀ b ∈ Finset.univ, f b ≤ c` | `i : ι, hi : i ∈ Finset.univ ⊢ f i ≤ c` |

**R4 · `refine le_trans ?_ (Finset.le_sup' f hi)`** changes the **goal**. The lemma `Finset.le_sup' f hi` says
`f i ≤` the maximum of `f`, where `hi : i ∈ Finset.univ`. `le_trans : a ≤ b → b ≤ c → a ≤ c` leaves the first
half as your goal. Use it for a maximum on the **right** of `≤`. `f` is the function inside that maximum, such as
`qval M W s`. Placeholders: `{ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (x : ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ x ≤ Finset.univ.sup' ⋯ f` | `⊢ x ≤ f i` |

**R5 · `gcongr with i _`** changes the **goal list**. The two sides must have the same shape. `gcongr` strips what
they share and leaves the parts that differ. Multiplying by `c` keeps `≤` only if `0 ≤ c`, so it also needs signs:
it finds `hc : 0 ≤ c` in the context, and it returns the signs it cannot find as goals. `with i _` names the
summation index and leaves the proof that `i` is in the index set unnamed. Placeholders:
`{ι : Type} [Fintype ι] (w f g : ι → ℝ) (r c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ r + c * ∑ i, w i * f i ≤ r + c * ∑ i, w i * g i` | `i : ι ⊢ 0 ≤ w i`, `i : ι ⊢ f i ≤ g i` |

---

## Part 2 · `bellman_add_const`

Statement: `bellman M (fun s => V s + c) = fun s => bellman M V s + M.γ * c`. Raising every value by `c` raises
every backup by `γ * c`, because the probabilities add up to 1. `c` may be negative. Also uses R2.

**R6 · `funext i`** changes the **goal and the context**: two functions are equal when all their values are. This
is R1 for `=`; plain `intro` fails on an equation. Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : ι ⊢ f i = g i` |

**R7 · `rw [Finset.sup'_add]`** changes the **goal**: a constant added to a maximum moves inside, to every value.
Placeholders: `{ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Finset.univ.sup' ⋯ f + c)` | `⊢ P (Finset.univ.sup' ⋯ fun i => f i + c)` |

**R8 · `congr 1`** changes the **goal**: both sides are the same operation, so it is enough that the arguments
agree. The number is how many layers to strip. Continue with R6 on the equation of the two functions.
Placeholders: `{ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ Finset.univ.sup' ⋯ f = Finset.univ.sup' ⋯ g` | `⊢ f = g` |

**R9 · `simp only [mul_add, Finset.sum_add_distrib]`** changes the **goal**: a weighted sum of `f i + b` becomes two
sums. The lemmas are `a * (b + c) = a * b + a * c` and `∑ i, (f i + g i) = ∑ i, f i + ∑ i, g i`. Add the name of a
definition to the list to unfold it in the same step. `simp only` may rename the summation variable to `x`.
Placeholders: `{ι : Type} [Fintype ι] (w f : ι → ℝ) (b : ℝ)`.

| Before | After `simp only [mul_add]` | After `simp only [Finset.sum_add_distrib]` |
|---|---|---|
| `⊢ P (∑ i, w i * (f i + b))` | `⊢ P (∑ x, (w x * f x + w x * b))` | `⊢ P (∑ x, w x * f x + ∑ x, w x * b)` |

**R10 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, w i) * b = ∑ i, w i * b`, and right to
left it pulls the constant out. What is left in front is a plain sum of weights, which `rw [M.P_sum]` turns
into `1` in the exercise. Placeholders: `{ι : Type} [Fintype ι] (w : ι → ℝ) (b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, w i * b)` | `⊢ P ((∑ i, w i) * b)` |

**R11 · `ring`** **closes** an equation that holds by the laws of `+` and `*` alone. A whole sum `∑ …` counts as one
unknown, so it proves `r + (c * ∑ i, w i + c * (1 * b)) = r + c * ∑ i, w i + c * b`, but it does not know that the
weights add up to 1.

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: two maxima with a gap of 1**, from `h : ∀ i, f i ≤ g i + 1`, by R7, R3, R4. The function given to R4 is
the one inside the maximum at that moment, `fun i => g i + 1`:

```lean-goal
⊢ Finset.univ.sup' ⋯ f ≤ Finset.univ.sup' ⋯ g + 1
⊢ Finset.univ.sup' ⋯ f ≤ Finset.univ.sup' ⋯ fun i => g i + 1
⊢ f i ≤ Finset.univ.sup' ⋯ fun i => g i + 1
⊢ f i ≤ g i + 1
```

**W2: a constant inside a weighted sum**, by R9, R10, R11. The weights `w` have no fixed total, so the total stays:

```lean-goal
⊢ ∑ i, w i * (f i + b) = b * ∑ i, w i + ∑ i, w i * f i
⊢ ∑ x, w x * f x + ∑ x, w x * b = b * ∑ i, w i + ∑ x, w x * f x
⊢ ∑ x, w x * f x + (∑ i, w i) * b = b * ∑ i, w i + ∑ x, w x * f x
```

---

## Part 3 · `blackwell_contraction`

Statement: let `0 ≤ γ`, and let `T` be any map from value functions to value functions that is monotone (`hmono`)
and turns `+ c` into `+ γ * c` (`hdisc`). Then `‖T V - T W‖ ≤ γ * ‖V - W‖`. `T` has no definition to unfold: these
two hypotheses are all you know. The argument: `V` lies below `W` raised by the constant `‖V - W‖`. By `hmono`,
`T V` lies below `T` of the raised `W`. By `hdisc` that is `T W` plus `γ * ‖V - W‖`. Swapping `V` and `W` gives the
other half. Also uses R1.

**R12 · `have h := norm_le_pi_norm (f - g) i`** changes the **context**: one coordinate is at most the norm.
Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ‖(f - g) i‖ ≤ ‖f - g‖ ⊢ G` |

**R13 · `rw [Real.norm_eq_abs]`, then `rw [Pi.sub_apply]`** changes the **goal**, or a hypothesis `h` with `at h`:
the norm of a real number is its absolute value, and a coordinate of `f - g` is a difference of numbers.
Placeholders: `{ι : Type} (f g : ι → ℝ) (i : ι)`.

| Before | After `rw [Real.norm_eq_abs]` | After `rw [Pi.sub_apply]` |
|---|---|---|
| `⊢ P ‖(f - g) i‖` | `⊢ P \|(f - g) i\|` | `⊢ P \|f i - g i\|` |

**R14 · `abs_le`** says `|x| ≤ c ↔ -c ≤ x ∧ x ≤ c`. As `rw [abs_le]` it changes the **goal**. On a hypothesis
`h : |x| ≤ c`, `(abs_le.mp h).1` is the lower half and `(abs_le.mp h).2` the upper half; `have` puts it into the
**context**. Placeholders: `(x c : ℝ)`.

| Step | Before | After |
|---|---|---|
| `rw [abs_le]` | `⊢ \|x\| ≤ c` | `⊢ -c ≤ x ∧ x ≤ c` |
| `have h2 := (abs_le.mp h).2` | `h : \|x\| ≤ c ⊢ G` | `h2 : x ≤ c ⊢ G` |

**R15 · `have h := hfg i`** changes the **context**: apply a `∀`, or a `≤` between functions, to an argument. So
`hmono _ _ hle s` is an inequality at the state `s` (Lean fills in each `_`, the two functions, from `hle`), and
`key V W s` is `key` for those three values.
Placeholders: `{ι : Type} (f g : ι → ℝ) (hfg : f ≤ g) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f i ≤ g i ⊢ G` |

**R16 · `rw [e] at h`** changes the **context**: the left side of the equation `e` is replaced inside `h`. If `e` is
an equation of functions, `h` then contains `(fun j => …) i`. That is the body at `i` by definition, and `exact h`
and `linarith` accept it. Placeholders: `{ι : Type} (F : (ι → ℝ) → ι → ℝ) (f g : ι → ℝ) (b x : ℝ)` with
`e : F f = fun j => g j + b` in the first row, and `norm_sub_rev : ‖a - b‖ = ‖b - a‖` in the second.

| Step | Before | After |
|---|---|---|
| `rw [e] at h` | `h : x ≤ F f i ⊢ x ≤ g i + b` | `h : x ≤ (fun j => g j + b) i ⊢ x ≤ g i + b` |
| `rw [norm_sub_rev] at h` | `h : x ≤ ‖g - f‖ ⊢ x ≤ ‖f - g‖` | `h : x ≤ ‖f - g‖ ⊢ x ≤ ‖f - g‖` |

**R17 · `rw [pi_norm_le_iff_of_nonneg hc]`, then `intro i`** changes the **goal**. The lemma is
`0 ≤ c → (‖f‖ ≤ c ↔ ∀ i, ‖f i‖ ≤ c)`. For the bound in the exercise, `hc` is
`mul_nonneg hγ (norm_nonneg _)`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)`.

| Before | After `rw` | After `intro i` |
|---|---|---|
| `⊢ ‖f‖ ≤ c` | `⊢ ∀ (i : ι), ‖f i‖ ≤ c` | `i : ι ⊢ ‖f i‖ ≤ c` |

**R18 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them by
numbers. A product such as `c * n` counts as one unknown. So it proves `-(c * n) ≤ y - x` from
`h : x ≤ y + c * n`.

### Worked combination (W3)

**W3: one inequality, used in both directions**, by R14, R15, R16, R18. `q : ℝ → ℝ` is any map with
`key : ∀ x y, q x ≤ q y + 3 * ‖x - y‖`. `key a b` and `key b a` give the two halves once the norm in the second one
is flipped, from `h2 : q b ≤ q a + 3 * ‖b - a‖` to `h2 : q b ≤ q a + 3 * ‖a - b‖`:

```lean-goal
⊢ |q a - q b| ≤ 3 * ‖a - b‖
⊢ -(3 * ‖a - b‖) ≤ q a - q b ∧ q a - q b ≤ 3 * ‖a - b‖
⊢ -(3 * ‖a - b‖) ≤ q a - q b
⊢ q a - q b ≤ 3 * ‖a - b‖
```

---

## Part 4 · `bellman_contraction`

Statement: `‖bellman M V - bellman M W‖ ≤ M.γ * ‖V - W‖`. This is Part 3 for `T = bellman M`; Parts 1 and 2 are its
two hypotheses.

**R19 · `apply key`** changes the **goal list**: when the conclusion of `key` matches the goal, one goal per
hypothesis of `key` remains. Lean finds `T = F` by comparing the two. Placeholders:
`{ι : Type} (F : (ι → ℝ) → ι → ℝ) (Q R G : ((ι → ℝ) → ι → ℝ) → Prop) (key : ∀ T, Q T → R T → G T)`.

| Before | After |
|---|---|
| `⊢ G F` | `⊢ Q F`, `⊢ R F` |

In the exercise `key` is `blackwell_contraction`, with three hypotheses. For the monotone one, `intro V W h` first
and then give `bellman_mono M h`.

---

## Traps

- `gcongr` cannot look inside `qval`: on `qval M V s a ≤ qval M W s a` it fails with "gcongr did not make
  progress". Unfold `qval` first.
- `gcongr` can also go through the two maxima. After `unfold bellman qval` and the `have` for `0 ≤ M.γ`, one
  `gcongr with a _ s' _` replaces R3–R5 and leaves the same two goals. That is a valid proof. The SKELETON takes
  the longer route to show `sup'_le` and `le_sup'`, which you need when the two sides do not have the same shape
  (W1).
- Without `0 ≤ M.γ` in the context, `gcongr` leaves it as a third goal. `exact M.γ_nonneg` closes it, so you may
  also skip the `have`.
- `congr 1` before R7 does nothing: the left side is a maximum, the right side a sum. Move the constant inside
  first.
- `rw [mul_add]` fails under a `∑`, because the summation variable is bound there. Use `simp only`.
- `rw [M.P_sum]` needs the plain sum `∑ s', M.P s a s'`. As long as `* c` is inside the sum, it fails; do R10 first.
- State `key` with `∀ X Y`. If you prove it only for the given `V` and `W`, you cannot swap them and have to prove
  the second half again.
- `exact bellman_mono M` does not close the monotone goal of Part 4: the goal has `∀ (V W : S → ℝ)`, while
  `bellman_mono` takes `V` and `W` as implicit arguments. Use `intro V W h` first.
- The bound needs no assumption that a state exists: with no states both norms are `0`. It does need an action
  (`[Nonempty A]`), because a maximum over nothing has no value.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `f ≤ g` / `f = g` → one coordinate | `intro i` / `funext i` | R1, R6 |
| open a definition | `unfold bellman`, `unfold qval` | R2 |
| maximum on the left of `≤` | `apply Finset.sup'_le; intro i hi` | R3 |
| maximum on the right of `≤` | `refine le_trans ?_ (Finset.le_sup' f hi)` | R4 |
| same shape on both sides of `≤` | `gcongr with i _` | R5 |
| signs for the MDP | `M.γ_nonneg`, `M.P_nonneg s a s'` | R5 |
| constant into a maximum | `rw [Finset.sup'_add]` | R7 |
| equal maxima → equal functions | `congr 1` | R8 |
| split a weighted sum | `simp only [mul_add, Finset.sum_add_distrib]` | R9 |
| pull a constant out of a sum | `rw [← Finset.sum_mul]` | R10 |
| probabilities add up to 1 | `rw [M.P_sum]` | R10 |
| equation by ring laws | `ring` | R11 |
| one coordinate ≤ the norm | `norm_le_pi_norm (f - g) i` | R12 |
| norm of a coordinate → absolute value | `rw [Real.norm_eq_abs, Pi.sub_apply]` | R13 |
| absolute value → two inequalities | `rw [abs_le]`, `(abs_le.mp h).2` | R14 |
| use a `∀` or `f ≤ g` at a point | `have h := hfg i` | R15 |
| rewrite in a hypothesis | `rw [e] at h` | R16 |
| `‖g - f‖` → `‖f - g‖` | `rw [norm_sub_rev] at h` | R16 |
| bound a sup norm | `rw [pi_norm_le_iff_of_nonneg hc]; intro i` | R17 |
| `0 ≤ γ * ‖V - W‖` | `mul_nonneg hγ (norm_nonneg _)` | R17 |
| linear finish | `linarith` | R18 |
| use a general theorem | `apply blackwell_contraction` | R19 |
