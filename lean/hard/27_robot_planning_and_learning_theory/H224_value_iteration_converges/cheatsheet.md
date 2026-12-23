# H224 · Value iteration converges, and its greedy policy is optimal: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E187 introduces the same Markov decision process (MDP) with
numbers. M382 (contractions), M383 (`bellman`) and M384 (the smallest-gap argument) are good preparation, but
every entry you need is repeated here. **New here:** powers of a contraction (`f^[k]`) and the error bound they
give, a maximizer of a finite maximum, and `choose`, which turns "for every state there is an action" into a policy.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`), not the transition function `M.P`. The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- An entry that changes only the context has the goal `G`, which stands for any goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite type: your states `S` and
  actions `A` are examples. `[Nonempty ι]` says that it has an element. `{α : Type} [MetricSpace α]` is any type
  with a distance; `S → ℝ` is one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.P s a s'` | the probability that action `a` in state `s` leads to state `s'` |
| `M.R s a`, `M.γ` | the reward for action `a` in state `s`; the discount, `0 ≤ M.γ < 1` |
| `M.P_nonneg`, `M.P_sum`, `M.γ_nonneg`, `M.γ_lt_one` | the facts stored in `M`: probabilities are `≥ 0` and add up to 1; `0 ≤ γ`; `γ < 1` |
| `qval M V s a` | reward now plus `γ` times the expected `V` of the next state |
| `evalOp M π V` | the function `s ↦ qval M V s (π s)`: one round for the fixed policy `π` |
| `bellman M V` | the function `s ↦` the largest `qval M V s a` over all actions `a` |
| `(bellman M)^[k] V0` | `bellman M` applied `k` times to `V0`: value iteration after `k` rounds |
| `bellman M Vs = Vs` | `Vs` is a fixed point of `bellman M`: the optimal value function |
| `evalOp M π W = W` | `W` is the value of the policy `π`; each policy has exactly one such `W` (proved in M382) |
| `Finset.univ.sup' ⋯ f` | the largest value of `f` over a finite type; `⋯` hides the proof that it is nonempty |
| `‖V‖` for `V : S → ℝ` | the sup norm: the largest `\|V s\|` (and `0` if there are no states) |
| `dist V W` | the distance `‖V - W‖` (R18) |
| `NNReal`, `↑(γNN M)` | the type of real numbers `≥ 0`; `γNN M` cast back to `ℝ`, which is `M.γ` by definition |
| `↑(γNN M ^ k)` | the `k`-th power, cast back to `ℝ`: by definition `M.γ ^ k` |
| `LipschitzWith K f` | `dist (f x) (f y) ≤ K * dist x y` for all `x` and `y` |
| `ContractingWith K f` | `K < 1` and `LipschitzWith K f`: `f` shrinks every distance at least by the factor `K` |
| `Function.IsFixedPt f x` | by definition `f x = x` |
| `∃! V, Q V` | there is exactly one `V` with `Q V` |
| `V ≤ W` for functions | `V s ≤ W s` in every state `s` (R24) |

---

## Part 1 · `bellman_contracting` (with milestones `qval_close`, `bellman_lipschitz`)

Statement: `ContractingWith (γNN M) (bellman M)`. One round of value iteration brings any two value functions
closer by the factor `γ`, measured in the sup norm. Milestone 1 proves this for one action, where the rewards
cancel and an average remains. Milestone 2 carries it over to the best action.

### Weighted sums and absolute values

**R1 · `mul_sub`, then `Finset.sum_sub_distrib`** changes the **goal**: a weighted sum of differences becomes a
difference of weighted sums. Put both into one `simp only [...]`, together with the names of definitions to
unfold (`qval`). `ring` finishes an equation whose sides now differ only by ring laws; a whole sum counts as one
unknown. Placeholders: `{ι : Type} [Fintype ι] (w f g : ι → ℝ)`.

| Before | After `simp only [mul_sub]` | After `simp only [Finset.sum_sub_distrib]` |
|---|---|---|
| `⊢ P (∑ i, w i * (f i - g i))` | `⊢ P (∑ x, (w x * f x - w x * g x))` | `⊢ P (∑ x, w x * f x - ∑ x, w x * g x)` |

**R2 · `rw [abs_mul]`, then `rw [abs_of_nonneg hc]`** changes the **goal**: a nonnegative factor leaves the
absolute value. Placeholders: `(c x : ℝ) (hc : 0 ≤ c)`.

| Before | After `rw [abs_mul]` | After `rw [abs_of_nonneg hc]` |
|---|---|---|
| `⊢ P \|c * x\|` | `⊢ P (\|c\| * \|x\|)` | `⊢ P (c * \|x\|)` |

**R3 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`.
Placeholders: `(a b c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R4 · `calc`** changes the **goal list**: one goal per link. Write `calc a ≤ b := proof`, then `_ ≤ c := proof`
on the next line, where `_` is the previous right side. A proof written `?_` is left as a goal. Placeholders:
`(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ d` | `⊢ a ≤ b`, `⊢ b ≤ c`, `⊢ c = d` |

**R5 · `refine (Finset.abs_sum_le_sum_abs _ _).trans ?_`** changes the **goal**. The lemma is
`|∑ i, f i| ≤ ∑ i, |f i|`, and `.trans` continues from its right side. As a `calc` link the lemma alone is the
proof: `Finset.abs_sum_le_sum_abs _ _`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|∑ i, f i\| ≤ c` | `⊢ ∑ i, \|f i\| ≤ c` |

**R6 · `refine Finset.sum_le_sum fun i _ => ?_`** changes the **goal and the context**: compare two sums term by
term. The unnamed `_` is the proof that `i` is in the index set. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `i : ι ⊢ f i ≤ g i` |

**R7 · `norm_le_pi_norm (f - g) i`** proves that one coordinate is at most the norm. As a `have` it changes the
**context**. The norm of a real number is its absolute value by definition, so
`exact norm_le_pi_norm (f - g) i` also **closes** the goal `|f i - g i| ≤ ‖f - g‖`. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ‖(f - g) i‖ ≤ ‖f - g‖ ⊢ G` |

**R8 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, w i) * c = ∑ i, w i * c`, and right to
left it pulls the constant out. If the weights add up to 1, continue with that fact and `one_mul : 1 * a = a`; in
the exercise the fact is `M.P_sum`. Placeholders:
`{ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1) (c : ℝ)`.

| Before | After `rw [← Finset.sum_mul]` | After `rw [hw]` | After `rw [one_mul]` |
|---|---|---|---|
| `⊢ P (∑ i, w i * c)` | `⊢ P ((∑ i, w i) * c)` | `⊢ P (1 * c)` | `⊢ P c` |

### Maxima and the sup norm

**R9 · `apply Finset.sup'_le`, then `intro i hi`** changes the **goal and the context**: a maximum is at most `c`
when every value is. Use it for a maximum on the **left** of `≤`. `apply` sees through a name such as `rowMax` or
`bellman`. Placeholders: `{ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (j : ι) (c : ℝ)`, and
`rowMax t j`, the largest entry in row `j` of the table `t`.

| Before | After `apply` | After `intro i hi` |
|---|---|---|
| `⊢ rowMax t j ≤ c` | `⊢ ∀ b ∈ Finset.univ, t j b ≤ c` | `i : κ, hi : i ∈ Finset.univ ⊢ t j i ≤ c` |

**R10 · `abs_le`** says `|x| ≤ c ↔ -c ≤ x ∧ x ≤ c`. As `rw [abs_le]` it changes the **goal**. On a hypothesis
`h : |x| ≤ c`, `(abs_le.mp h).2` is the upper half; `have` puts it into the **context**. Placeholders: `(x c : ℝ)`.

| Step | Before | After |
|---|---|---|
| `rw [abs_le]` | `⊢ \|x\| ≤ c` | `⊢ -c ≤ x ∧ x ≤ c` |
| `have h2 := (abs_le.mp h).2` | `h : \|x\| ≤ c ⊢ G` | `h2 : x ≤ c ⊢ G` |

**R11 · `have h : t j i ≤ rowMax t j := Finset.le_sup' (t j) (Finset.mem_univ i)`** changes the **context**: one
value is at most the maximum. Write the type out, so that the fact names `rowMax` (your `bellman`) and not the
raw maximum. `Finset.mem_univ i` proves `i ∈ Finset.univ`; a hypothesis `hi` from R9 does too. In a goal,
`exact Finset.le_sup' …` closes such an inequality. Placeholders: as in R9, with `(i : κ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : t j i ≤ rowMax t j ⊢ G` |

**R12 · `rw [pi_norm_le_iff_of_nonneg hc]`, then `intro i`** changes the **goal**. The lemma is
`0 ≤ c → (‖f‖ ≤ c ↔ ∀ i, ‖f i‖ ≤ c)`. For the bound in the exercise, `hc` is
`mul_nonneg M.γ_nonneg (norm_nonneg _)`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)`.

| Before | After `rw` | After `intro i` |
|---|---|---|
| `⊢ ‖f‖ ≤ c` | `⊢ ∀ (i : ι), ‖f i‖ ≤ c` | `i : ι ⊢ ‖f i‖ ≤ c` |

**R13 · `rw [Real.norm_eq_abs]`, then `rw [Pi.sub_apply]`** changes the **goal**: the norm of a real number is its
absolute value, and a coordinate of `f - g` is a difference of numbers. Placeholders:
`{ι : Type} (f g : ι → ℝ) (i : ι)`.

| Before | After `rw [Real.norm_eq_abs]` | After `rw [Pi.sub_apply]` |
|---|---|---|
| `⊢ P ‖(f - g) i‖` | `⊢ P \|(f - g) i\|` | `⊢ P \|f i - g i\|` |

**R14 · `rw [norm_sub_rev] at h`** changes the **context**. The lemma is `‖a - b‖ = ‖b - a‖`. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ) (x : ℝ)`.

| Before | After |
|---|---|
| `h : x ≤ ‖g - f‖ ⊢ x ≤ ‖f - g‖` | `h : x ≤ ‖f - g‖ ⊢ x ≤ ‖f - g‖` |

**R15 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them by
numbers. It multiplies out first and then treats a product such as `c * p` as one unknown; a whole sum `∑ …` is
an unknown too. So it proves `c * (p - q) ≤ x - y` from `h1 : r + c * p ≤ x` and `h2 : y = r + c * q`. Write
`linarith [e]` to give it one more fact `e`.

### From one inequality to a contraction

**R16 · `refine ⟨?_, ?_⟩`** changes the **goal list**: `ContractingWith K f` is the conjunction of `K < 1` and
`LipschitzWith K f`. For `γNN M`, `exact M.γ_lt_one` closes the first half as it stands. Placeholders:
`{α : Type} [MetricSpace α] (K : NNReal) (f : α → α)`.

| Before | After |
|---|---|
| `⊢ ContractingWith K f` | `⊢ K < 1`, `⊢ LipschitzWith K f` |

**R17 · `refine LipschitzWith.of_dist_le_mul fun x y => ?_`** changes the **goal and the context**. The lemma is
`(∀ x y, dist (f x) (f y) ≤ K * dist x y) → LipschitzWith K f`. Placeholders: as in R16.

| Before | After |
|---|---|
| `⊢ LipschitzWith K f` | `x y : α ⊢ dist (f x) (f y) ≤ ↑K * dist x y` |

**R18 · `rw [dist_eq_norm]`** changes the **goal**, or a hypothesis `h` with `at h`. The lemma is
`dist f g = ‖f - g‖`. One `rw` rewrites one pair `f g`; repeat it for the other distance. For `S → ℝ` the two
sides are equal by definition, so `exact` accepts one for the other. In this exercise the step only makes a goal
or a fact easier to read. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (dist f g)` | `⊢ P ‖f - g‖` |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: bounding a weighted sum** by R5, R6, R2, R3. The weights `w` have no fixed total, so the sum on the right
stays:

```lean-goal
⊢ |∑ i, w i * x i| ≤ ∑ i, w i * b
⊢ ∑ i, |w i * x i| ≤ ∑ i, w i * b
⊢ |w i * x i| ≤ w i * b
⊢ w i * |x i| ≤ w i * b
⊢ |x i| ≤ b
```

**W2: two maxima that differ by at most 1**, from `h : ∀ a, t i a ≤ t j a + 1`, by R9, R11, R15. After R9 one
action is left. The value `t j a` in the middle links the two maxima:

```lean-goal
⊢ rowMax t i ≤ rowMax t j + 1
⊢ t i a ≤ rowMax t j + 1
```

The two facts `h1 : t i a ≤ t j a + 1` and `h2 : t j a ≤ rowMax t j` then finish it.

**W3: one inequality, used in both directions**, by R10, R14, R15. `q : ℝ → ℝ` is any map with
`key : ∀ x y, q x ≤ q y + 3 * ‖x - y‖`. `key a b` and `key b a` give the two halves once the norm in the second
one is flipped:

```lean-goal
⊢ |q a - q b| ≤ 3 * ‖a - b‖
⊢ -(3 * ‖a - b‖) ≤ q a - q b ∧ q a - q b ≤ 3 * ‖a - b‖
⊢ -(3 * ‖a - b‖) ≤ q a - q b
⊢ q a - q b ≤ 3 * ‖a - b‖
```

**W4: a contraction from the definition**, by R16, R17, R18. `third x = 1 / 3 * x + 5` on `ℝ`, with the constant
`pack (1 / 3) _ : NNReal`. The last `exact` uses an inequality about `1 / 3` where the goal has
`↑(pack (1 / 3) _)`: the two are equal by definition.

---

## Part 2 · `value_iteration_converges`

Statement: exactly one `Vs` satisfies `bellman M Vs = Vs`; and for this `Vs`, every start `V0` and every `k`,
`‖(bellman M)^[k] V0 - Vs‖ ≤ M.γ ^ k * ‖V0 - Vs‖`. So the error shrinks at least by the factor `γ` per round. The
first half follows from Part 1 by Banach's theorem: a contraction of a nonempty complete metric space has exactly
one fixed point. (Complete: every Cauchy sequence converges.) Lean finds both facts for `S → ℝ` by itself. No
induction on `k` is needed. Also uses R18.

**R19 · `refine ⟨a, ?_, ?_⟩`** on `∃!` changes the **goal list**: `a` has the property, and everything with the
property is `a`. Lean prints the property as a function applied to a point: `(fun x => Q x) a` is `Q a`, and
`exact` treats them as the same. Placeholders: `{α : Type} (Q : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ ∃! x, Q x` | `⊢ (fun x => Q x) a`, `⊢ ∀ (y : α), (fun x => Q x) y → y = a` |

**R20 · `have h := hf.fixedPoint_isFixedPt`** changes the **context**: the point `hf.fixedPoint` is fixed by `f`.
`exact` accepts this fact where `f x = x` is asked for. Placeholders:
`{α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] (hf : ContractingWith K f)`.

| Before | After |
|---|---|
| `⊢ G` | `h : Function.IsFixedPt f (ContractingWith.fixedPoint f hf) ⊢ G` |

**R21 · `have h := hf.fixedPoint_unique hx`** changes the **context**: any fixed point is that point.
Placeholders: as in R20, with `(x : α) (hx : f x = x)`.

| Before | After |
|---|---|
| `⊢ G` | `h : x = ContractingWith.fixedPoint f hf ⊢ G` |

**R22 · `have h := (hf.toLipschitzWith.iterate k).dist_le_mul x y`** changes the **context**. Read it from the
left: `hf.toLipschitzWith : LipschitzWith K f`; then `.iterate k : LipschitzWith (K ^ k) f^[k]`; then
`.dist_le_mul x y` applies that to two points. Placeholders: `{α : Type} [MetricSpace α]
(hf : ContractingWith K f) (k : ℕ) (x y : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : dist (f^[k] x) (f^[k] y) ≤ ↑(K ^ k) * dist x y ⊢ G` |

**R23 · `have h : f^[k] x = x := Function.IsFixedPt.iterate hx k`** changes the **context**: a fixed point stays
where it is for `k` rounds. The proof `hx : f x = x` is accepted as `Function.IsFixedPt f x`. Placeholders:
`{α : Type} (f : α → α) (x : α) (hx : f x = x) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f^[k] x = x ⊢ G` |

**W5: two runs of `third` after `k` rounds** by R22 and R18. The last state differs from the goal only by the
cast, so `exact h` closes it. In the exercise one run starts at the fixed point, and R23 removes its `f^[k]` first:

| After R22 | After R18, twice, `at h` |
|---|---|
| `h : dist (third^[k] x) (third^[k] y) ≤ ↑(pack (1 / 3) ⋯ ^ k) * dist x y ⊢ ‖third^[k] x - third^[k] y‖ ≤ (1 / 3) ^ k * ‖x - y‖` | `h : ‖third^[k] x - third^[k] y‖ ≤ ↑(pack (1 / 3) ⋯ ^ k) * ‖x - y‖ ⊢ ‖third^[k] x - third^[k] y‖ ≤ (1 / 3) ^ k * ‖x - y‖` |

---

## Part 3 · `greedy_policy_optimal` (with milestones `eval_le_bellman`, `dominated`, `greedy_exists`)

Statement: let `bellman M Vs = Vs`. First, `W ≤ Vs` for the value `W` of every policy. Second, there is a policy
`π` that picks a best action under `Vs` in every state, and `evalOp M π Vs = Vs`: its value is `Vs`. Together they
say that `Vs` is the best value any policy can have and that a greedy policy reaches it. This reading uses a fact
from M382 that the proof does not need: for each policy exactly one `W` satisfies `evalOp M π W = W`.

The argument for the first part: let `d` be the smallest gap `Vs s - W s`, reached at `m`. One step of the two
equations at `m` bounds `d` from below by `γ` times an average of gaps, and that average is at least `d`. So
`d ≥ γ * d`, and `γ < 1` gives `d ≥ 0`. Also uses R1, R3, R4, R6, R8, R11, R15.

### Functions, one state at a time

**R24 · `intro i`** changes the **goal and the context**: for functions, `f ≤ g` means `∀ i, f i ≤ g i` by
definition. Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ f ≤ g` | `i : ι ⊢ f i ≤ g i` |

**R25 · `have : Nonempty ι := ⟨i⟩`** changes the **context**: an element of `ι` proves that `ι` is nonempty. Lean
then finds the fact by itself wherever a lemma asks for `[Nonempty ι]`. Placeholders: `{ι : Type} (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `this : Nonempty ι ⊢ G` |

**R26 · `obtain ⟨m, hm⟩ := Finite.exists_min f`** changes the **context**: it gives an index `m` where `f` is
smallest. You may write `f` on the spot, as in `Finite.exists_min fun x => g x - f x`. Placeholders:
`{ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `m : ι, hm : ∀ (x : ι), f m ≤ f x ⊢ G` |

**R27 · `have h := congrFun e i`** changes the **context**: equal functions have equal values at `i`.
`(congrFun e i).symm` is the same equation read from right to left. With the type written out, `have` also accepts
any statement that agrees after unfolding definitions, so a sum hidden behind a name becomes visible. Placeholders:
`{ι : Type} (f g : ι → ℝ) (e : f = g) (i : ι)` in the first row; in the second,
`def shrink c f := fun i => 1 + c * f (i + 1)` and `(e : shrink c f = f)`.

| Step | Before | After |
|---|---|---|
| `have h := congrFun e i` | `⊢ G` | `h : f i = g i ⊢ G` |
| `have h : f i = 1 + c * f (i + 1) := (congrFun e i).symm` | `⊢ G` | `h : f i = 1 + c * f (i + 1) ⊢ G` |

**R28 · `have h' := h.trans_eq e`** changes the **context**: it replaces the right side of `h : a ≤ b` by means of
`e : b = c`. An inequality `h : f ≤ g` between functions gives one at a state by applying it: `h i : f i ≤ g i`.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h' : a ≤ c ⊢ G` |

**R29 · `have h' := mul_le_mul_of_nonneg_left h hc`** changes the **context**: the lemma of R3, used forward. It
multiplies the inequality `h` by `c`. Placeholders: `(a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ G` | `h' : c * a ≤ c * b ⊢ G` |

**R30 · `nlinarith [e]`** **closes** an inequality that needs a product of two facts. It assumes the negated goal,
multiplies pairs taken from the context, your list and the negated goal, and then runs `linarith`. The list is for
facts that are not in the context. In the first row, `r.c_lt_one : r.c < 1` is stored in the structure `r`, as
`M.γ_lt_one` is in `M`; plain `nlinarith` fails there. In the second row `hc` is in the context, so no list is
needed. Both times the product of `0 < 1 - c` and the negated goal `x < 0` contradicts `h`. Placeholders:
`(r : Leak) (c x : ℝ)`, where `structure Leak` has the fields `c : ℝ` and `c_lt_one : c < 1`.

| Step | Before | After |
|---|---|---|
| `nlinarith [r.c_lt_one]` | `h : r.c * x ≤ x ⊢ 0 ≤ x` | no goals |
| `nlinarith` | `hc : c < 1, h : c * x ≤ x ⊢ 0 ≤ x` | no goals |

### Choosing a best action

**R31 · `obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f`** changes the **context**: some
index attains the maximum. The unnamed `_` is the fact `a ∈ Finset.univ`. The maximum is on the left of `ha`; use
`ha.symm` for the other direction. Placeholders: `{ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)`. In the exercise,
`f` is `qval M V s`.

| Before | After |
|---|---|
| `⊢ G` | `a : ι, ha : Finset.univ.sup' ⋯ f = f a ⊢ G` |

**R32 · `choose u hu using h`** changes the **context**: from "for every `i` there is an `a`" it makes a function `u`
that picks one, and the fact `hu` about it. `h` is used up. Placeholders:
`{ι κ : Type} (Q : ι → κ → Prop) (h : ∀ i, ∃ a, Q i a)`.

| Before | After |
|---|---|
| `h : ∀ (i : ι), ∃ a, Q i a ⊢ G` | `u : ι → κ, hu : ∀ (i : ι), Q i (u i) ⊢ G` |

**R33 · `funext i`** changes the **goal and the context**: two functions are equal when all their values are. This is
R24 for `=`; plain `intro` fails on an equation. Then `exact e1.trans e2` proves `a = c` from `e1 : a = b` and
`e2 : b = c`. Both also hold up to unfolding definitions. Placeholders: `{ι : Type} (f k : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ f = k` | `i : ι ⊢ f i = k i` |

### Worked combinations (W6–W7, on objects that are not the exercise's)

**W6: looking at the smallest value** by R25, R26, R29, R30, R15. Every value of `f : ι → ℝ` is at least `c` times some
value of `f`, with `0 ≤ c < 1`. Then no value is negative: at the smallest one, `f m`, the hypothesis gives
`c * f m ≤ f m`.

**W7: a function from `∀ … ∃ …`** by R32. From `h : ∀ n, ∃ m, f m = 2 * n`, `choose u hu using h` gives `u` with
`hu : ∀ (n : ℕ), f (u n) = 2 * n`, and `⟨u, hu⟩` proves the goal:

```lean-goal
⊢ ∃ u, ∀ (n : ℕ), f (u n) = 2 * n
```

---

## Traps

- State `key` in milestone 2 with `∀ X Y`. If you prove it only for the given `V` and `W`, you cannot swap them.
- `rw [mul_sub]` fails under a `∑`, because the summation variable is bound there. Use `simp only` (R1).
- `rw` with a lemma about `sup'` does not find the maximum inside `bellman M V s`. `apply` and `exact` do (R9, R11).
- `linarith` does not know that `↑(γNN M)` is `M.γ`. Finish with `exact`, which checks equality by definition.
- Without the written-out type, `h1` in milestone 4 reads `evalOp M π Vs m ≤ Vs m`. The sum is hidden inside
  `evalOp`, and `linarith` cannot use it (R27).
- Take the minimum of the gap `Vs x - W x`, not of `Vs` or `W`. Only the gap appears in both equations.
- `Finite.exists_min` without R25 fails with `failed to synthesize instance of type class Nonempty S`.
- `linarith` does not prove `h0`, even with `M.γ_lt_one`: it does not multiply `M.γ < 1` by an unknown.
  `nlinarith` without `[M.γ_lt_one]` fails too, because that fact is stored in `M`, not in the context.
- You cannot start milestone 5 with `refine ⟨fun s => ?_, …⟩` and then `obtain` the action: Lean does not take
  data out of an `∃` that way. Prove `∀ s, ∃ a, …` first, then use `choose` (R32).
- The theorems need no `[Nonempty S]`: with no states there is only one function `S → ℝ`, and all norms are 0.
  They do need an action (`[Nonempty A]`), because a maximum over nothing has no value.
- `greedy_policy_optimal` is about the fixed point `Vs`. A policy that is greedy for `(bellman M)^[k] V0` after
  finitely many rounds need not be optimal; M387 bounds its loss.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| difference of two `qval`s | `simp only [qval, mul_sub, Finset.sum_sub_distrib]`, then `ring` | R1 |
| factor out of an absolute value | `rw [abs_mul, abs_of_nonneg hc]` | R2 |
| cancel a left factor | `refine mul_le_mul_of_nonneg_left ?_ hc` | R3 |
| signs for the MDP | `M.γ_nonneg`, `M.P_nonneg _ _ _` | R2, R3 |
| chain inequalities | `calc a ≤ b := …` then `_ ≤ c := …` | R4 |
| absolute value into a sum | `Finset.abs_sum_le_sum_abs _ _` | R5 |
| compare sums term by term | `refine Finset.sum_le_sum fun i _ => ?_` | R6 |
| one coordinate ≤ the norm | `norm_le_pi_norm (V - W) s'` | R7 |
| probabilities add up to 1 | `rw [← Finset.sum_mul, M.P_sum, one_mul]` | R8 |
| maximum on the left of `≤` | `apply Finset.sup'_le; intro a ha` | R9 |
| absolute value → two inequalities | `rw [abs_le]`, `(abs_le.mp h).2` | R10 |
| one action ≤ the best action | `Finset.le_sup' (qval M V s) (Finset.mem_univ a)` | R11 |
| bound a sup norm | `rw [pi_norm_le_iff_of_nonneg hc]; intro s` | R12 |
| `0 ≤ M.γ * ‖V - W‖` | `mul_nonneg M.γ_nonneg (norm_nonneg _)` | R12 |
| norm of a coordinate → absolute value | `rw [Real.norm_eq_abs, Pi.sub_apply]` | R13 |
| `‖W - V‖` → `‖V - W‖` | `rw [norm_sub_rev] at h` | R14 |
| linear finish | `linarith`, `linarith [hm s]` | R15 |
| contraction → one inequality | `refine ⟨M.γ_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩` | R16, R17 |
| distance → norm | `rw [dist_eq_norm]` | R18 |
| exactly one solution | `refine ⟨a, ?_, ?_⟩` | R19 |
| Banach: exists / unique | `hT.fixedPoint_isFixedPt` / `hT.fixedPoint_unique hW` | R20, R21 |
| `k` rounds of a contraction | `(hT.toLipschitzWith.iterate k).dist_le_mul x y` | R22 |
| `k` rounds from a fixed point | `Function.IsFixedPt.iterate hx k` | R23 |
| `f ≤ g` / `f = g` → one state | `intro s` / `funext s` | R24, R33 |
| `S` is nonempty | `have : Nonempty S := ⟨s⟩` | R25 |
| the state with the smallest gap | `obtain ⟨m, hm⟩ := Finite.exists_min fun x => …` | R26 |
| equation of functions → at one state | `congrFun e m`, `(congrFun e m).symm` | R27 |
| replace the right side of `≤` | `h.trans_eq e` | R28 |
| multiply a fact by `γ` | `mul_le_mul_of_nonneg_left h M.γ_nonneg` | R29 |
| use `γ < 1` in a product | `nlinarith [M.γ_lt_one]` | R30 |
| an action that attains the maximum | `Finset.exists_mem_eq_sup' Finset.univ_nonempty f` | R31 |
| one action per state → a policy | `choose π hπ using h` | R32 |
| two equations in a row | `e1.trans e2` | R33 |
