# H223 · Simulated rollouts: Monte-Carlo evaluation is unbiased for the truncated value: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033).
[M382](../../../medium/27_robot_planning_and_learning_theory/M382_policy_evaluation_unique_value/problem.lean)
introduces the same decision process, and half of its first theorem is Milestone 3; it helps, but it is not needed.
**New here:** sums over *functions* `Fin (H + 1) → S` (paths), split at the first entry with `Fin.consEquiv`;
iterating a function, `f^[n]`; and how a Lipschitz constant behaves under iteration.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", not the transition function `M.P`. The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `G` is a whole goal that the step leaves alone (`G : Prop`).
- `{ι : Type} [Fintype ι]` is any type with finitely many elements. The state type `S` is one, and so is
  `Fin H → S`, the type of paths. `{α : Type} [MetricSpace α]` is any type with a distance; `S → ℝ` is one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.P s a s'`, `M.R s a`, `M.γ` | the probability that action `a` in state `s` leads to `s'`; the reward; the discount |
| `M.P_nonneg`, `M.P_sum`, `M.γ_nonneg` | facts stored in `M`: probabilities are `≥ 0`, they add up to 1 over `s'`, and `0 ≤ γ` |
| `x : Fin H → S` | a path: the `H` states after the start. `x 0` is the first of them |
| `∑ x, pathProb M π H s x` | the sum over all paths of length `H` |
| `Fin.tail x` | the path `x` without its first entry |
| `Fin.cons s y` | the path that visits `s` first and then follows `y` |
| `∑ x, ∑ x_1, …` | after `simp only`, Lean renames summation variables: here `x` is a state, `x_1` a path. Hover to see the type |
| `f^[n] x` | `f` applied `n` times to `x`. `(evalOp M π)^[H] 0` starts from the zero function |
| `evalOp M π V` | one evaluation step for the policy `π`: the function `s ↦ qval M V s (π s)` |
| `‖V‖` for `V : S → ℝ` | the sup norm: the largest `\|V s\|` (and `0` if there are no states) |
| `dist V W` | the distance `‖V - W‖` (R21) |
| `NNReal`, `↑(γNN M)` | the type of real numbers `≥ 0`; the packaged discount cast back to `ℝ`, by definition `M.γ` (R22) |
| `LipschitzWith K f` | `f` stretches no distance by more than the factor `K : NNReal` |

---

## Part 1 · `pathProb_dist`

Statement: for every length `H` and start `s`, each path has probability `≥ 0`, and the probabilities of all paths of
length `H` add up to 1.

### Milestone 1, `sum_cons_split`: a path is a first state and a rest

**R1 · `rw [← Fintype.sum_prod_type']`** changes the **goal**: a double sum becomes one sum over pairs. The lemma is
`∑ x, f x.1 x.2 = ∑ x, ∑ y, f x y`, used right to left. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, ∑ b, f a b)` | `⊢ P (∑ x, f x.1 x.2)` |

**R2 · `symm`** changes the **goal**: it swaps the two sides of an equation. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ b = a` |

**R3 · `refine Fintype.sum_equiv e _ _ fun a => ?_`** changes the **goal and the context**: two sums over different
types are equal if they agree term by term along `e`. Here `e : α ≃ β` is an *equivalence*, a function with an inverse.
The sum over its source `α` must be on the left. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) (g : β → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ a, f a = ∑ b, g b` | `a : α ⊢ f a = g (e a)` |

**R4 · `Fin.consEquiv fun _ => α`** is the equivalence between pairs (first value, rest) and functions
`Fin (n + 1) → α`. By definition it is `Fin.cons`, so `rfl` **closes** the equation. `fun _ => α` says that every entry
has the same type. Placeholders: `{n : ℕ} {α : Type} (a : α) (y : Fin n → α)`.

| Before | After |
|---|---|
| `⊢ (Fin.consEquiv fun x => α) (a, y) = Fin.cons a y` | no goals |

**W1** in the guide runs R1 → R2 → R3 for a split at the *last* entry (`Fin.snoc`, `Fin.snocEquiv`):

```lean-goal
⊢ ∑ z, g z = ∑ a, ∑ y, g (Fin.snoc y a)
⊢ ∑ z, g z = ∑ x, g (Fin.snoc x.2 x.1)
⊢ ∑ x, g (Fin.snoc x.2 x.1) = ∑ z, g z
```

### Induction on the length

**R5 · `induction n generalizing a`** changes the **goal list**: a goal for `0`, and one for `n + 1` with the
hypothesis `ih`. `generalizing a` makes `ih` hold for *every* `a`. You need that when the step uses the statement at
another `a`, as the rest of a path starts in another state. Leave it out when nothing changes. In a proof, write
`induction n generalizing a with`, then `| zero => …` and `| succ n ih => …`. Placeholders:
`{α : Type} (Q : ℕ → α → Prop) (n : ℕ) (a : α)`.

| Before | After |
|---|---|
| `⊢ Q n a` | `⊢ Q 0 a`, `ih : ∀ (a : α), Q n a ⊢ Q (n + 1) a` |

**R6 · `refine mul_nonneg ?_ ?_`** changes the **goal list**: a product is `≥ 0` if both factors are. It sees through
definitions: a goal `0 ≤ F` is accepted if `F` is a product by definition, so you need not unfold `F`. As a term,
`mul_nonneg ha hb` proves the product directly. If `F` is by definition the number 1, as a recursive product of length 0
is, `exact zero_le_one` closes the goal, also without unfolding. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ a * b` | `⊢ 0 ≤ a`, `⊢ 0 ≤ b` |

**W2** in the guide uses R5 and R6 on a recursive product whose argument changes in every step.

**R7 · `simp`** changes the **goal**: a sum over `Fin 0 → α` has exactly one term, because there is one function on the
empty type. Placeholders: `{α : Type} [Fintype α] (c : ℝ)`. Give `simp` the name of a recursive definition and it also
evaluates it at length 0: `simp [D]`.

| Before | After |
|---|---|
| `⊢ P (∑ _x, c)` | `⊢ P c` |

**R8 · `simp only [D]`** changes the **goal**: it takes one step of a recursive definition, at `0` or at `n + 1`.
Placeholders: `(c : ℕ → ℝ) (n : ℕ)`, and `D` defined by `D c 0 = 1` and `D c (n + 1) = c n * D c n`.

| Before | After |
|---|---|
| `⊢ P (D c (n + 1))` | `⊢ P (c n * D c n)` |

**R9 · `Fin.cons_zero`, `Fin.tail_cons`** change the **goal**: the first entry of `Fin.cons a y` is `a`, the rest is
`y`. Under a `∑`, use them with `simp only`, together with R8. Placeholders:
`{n : ℕ} {α : Type} (a : α) (y : Fin n → α)`.

| Before | After `simp only [Fin.cons_zero]` | After `simp only [Fin.tail_cons]` |
|---|---|---|
| `⊢ P (Fin.cons a y 0) (Fin.tail (Fin.cons a y))` | `⊢ P a (Fin.tail (Fin.cons a y))` | `⊢ P a y` |

**R10 · `rw [← Finset.mul_sum]`** changes the **goal**. The lemma is `c * ∑ i, f i = ∑ i, c * f i`. Right to left it
pulls a constant factor out on the left; left to right it pushes the factor in. For an inner sum, use
`simp only [← Finset.mul_sum]`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Step | Before | After |
|---|---|---|
| `rw [← Finset.mul_sum]` | `⊢ P (∑ i, c * f i)` | `⊢ P (c * ∑ i, f i)` |
| `rw [Finset.mul_sum]` | `⊢ P (c * ∑ i, f i)` | `⊢ P (∑ i, c * f i)` |

---

## Part 2 · `rollout_eq_iterate`

Statement: `rolloutValue M π H = (evalOp M π)^[H] 0`. The expected return of an `H`-step rollout is what `H` steps of
policy evaluation compute from the zero function.

### Milestone 2, `rollout_succ`: one more step

This milestone says $v_{H+1}(s) = R(s, \pi s) + \gamma \sum_{s'} P(s, \pi s, s')\, v_H(s')$, where $v_H$ is
`rolloutValue M π H`. It also uses Milestone 1, R8, R9 and R10.

**R11 · `calc`** changes the **goal list**: one goal per link. Write `calc a = b := proof`, then `_ ≤ c := proof` on the
next line, where `_` is the previous right side. A link can be `=` or `≤`. A proof written `?_` is left as a goal.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ a = b`, `⊢ b ≤ c` |

**R12 · `refine Finset.sum_congr rfl fun i _ => ?_`** changes the **goal and the context**: compare two sums over the
same type term by term. The unnamed `_` is the proof that `i` is in the index set. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i = ∑ i, g i` | `i : ι ⊢ f i = g i` |

**R13 · `ring`** **closes** an equation that holds in every commutative ring. A whole `∑` is one unknown to it, so it
moves factors around a sum but not into it. Placeholders: `(f : ι → ℝ) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * b * ∑ i, f i = b * (a * ∑ i, f i)` | no goals |

**R14 · `rw [Finset.sum_add_distrib]`** changes the **goal**: a sum of sums becomes two sums. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i + g i))` | `⊢ P (∑ x, f x + ∑ x, g x)` |

**R15 · `rw [h.2]`** changes the **goal**: `h.1` and `h.2` are the two halves of `h : Q ∧ a = b`. A theorem that ends
in `∧` works the same way once it has its arguments: `(thm x y).2`. Placeholders: `(Q : Prop) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P a` | `⊢ P b` |

**R16 · `simp only [h]`** with `h : ∀ i, f i = g i` changes the **goal**: it rewrites every term under a `∑`, where `rw`
cannot go. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (∑ x, g x)` |

**R17 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, w i) * c = ∑ i, w i * c`, and right to left
it pulls the constant out on the right. Placeholders: `{ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, w i * c)` | `⊢ P ((∑ i, w i) * c)` |

**W3: a weighted sum of `b + c * x i`.** The weights have no fixed total here. First sort each term with R12 and
R13. Then R14, R17 and R10 split the sum and pull the constants out:

```lean-goal
⊢ ∑ i, (w i * b + c * (w i * x i)) = (∑ i, w i) * b + c * ∑ i, w i * x i
⊢ ∑ x, w x * b + ∑ x_1, c * (w x_1 * x x_1) = (∑ i, w i) * b + c * ∑ i, w i * x i
⊢ (∑ i, w i) * b + ∑ x_1, c * (w x_1 * x x_1) = (∑ i, w i) * b + c * ∑ i, w i * x i
```

### The induction

**R18 · `funext i`** changes the **goal and the context**: two functions are equal if they agree at every `i`.
Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : ι ⊢ f i = g i` |

**R19 · `rw [Function.iterate_succ_apply']`** changes the **goal**: of `n + 1` applications, the *last* one comes
outside. Without the prime, the *first* one goes inside. Choose the version that leaves the form of your `ih`.
Placeholders: `{α : Type} (f : α → α) (n : ℕ) (x : α)`.

| Step | Before | After |
|---|---|---|
| `rw [Function.iterate_succ_apply']` | `⊢ P (f^[n + 1] x)` | `⊢ P (f (f^[n] x))` |
| `rw [Function.iterate_succ_apply]` | `⊢ P (f^[n + 1] x)` | `⊢ P (f^[n] (f x))` |

---

## Part 3 · `rollout_truncation_error`

Statement: if `evalOp M π V = V`, then `|rolloutValue M π H s - V s| ≤ M.γ ^ H * ‖V‖`. A finite rollout ignores
everything after step `H`; the ignored part shrinks like `γ ^ H`.

### Milestone 3, `evalOp_lipschitz`: one evaluation step shrinks distances by `γ`

It also uses R11, R13 and R17.

**R20 · `refine LipschitzWith.of_dist_le_mul fun x y => ?_`** changes the **goal and the context**. The lemma is
`(∀ x y, dist (f x) (f y) ≤ K * dist x y) → LipschitzWith K f`. Placeholders:
`{α : Type} [MetricSpace α] (K : NNReal) (f : α → α)`.

| Before | After |
|---|---|
| `⊢ LipschitzWith K f` | `x y : α ⊢ dist (f x) (f y) ≤ ↑K * dist x y` |

**R21 · `rw [dist_eq_norm]`** changes the **goal** (or `h`, with `at h`). The lemma is `dist f g = ‖f - g‖`. One `rw`
rewrites one pair `f g`; repeat it for the other distance. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (dist f g)` | `⊢ P ‖f - g‖` |

**R22 · `change _ ≤ c * _`** changes the **goal**: it replaces the goal by one that is equal by definition. Each `_`
keeps what was there. `change … at h` does the same to a hypothesis. Placeholders: `(c x y : ℝ) (hc : 0 ≤ c) (n : ℕ)`,
and `pack c hc : NNReal` defined as `⟨c, hc⟩`, the way `γNN M` is.

| Step | Before | After |
|---|---|---|
| `change _ ≤ c * _` | `⊢ y ≤ ↑(pack c hc) * x` | `⊢ y ≤ c * x` |
| `change _ ≤ c ^ n * _ at h` | `h : y ≤ ↑(pack c hc ^ n) * x ⊢ G` | `h : y ≤ c ^ n * x ⊢ G` |

**R23 · `rw [pi_norm_le_iff_of_nonneg hc]`, then `intro i`** changes the **goal**. The lemma is
`0 ≤ c → (‖f‖ ≤ c ↔ ∀ i, ‖f i‖ ≤ c)`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)`.
For a product, `mul_nonneg` builds `hc`, and `norm_nonneg _` proves `0 ≤ ‖_‖`.

| Before | After `rw` | After `intro i` |
|---|---|---|
| `⊢ ‖f‖ ≤ c` | `⊢ ∀ (i : ι), ‖f i‖ ≤ c` | `i : ι ⊢ ‖f i‖ ≤ c` |

**R24 · `Pi.sub_apply`** changes the **goal**: a coordinate of `f - g`. Give it to `simp only` when it must act under a
`∑`. Placeholders: `{ι : Type} (f g : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f - g) i)` | `⊢ P (f i - g i)` |

**R25 · `mul_sub`, then `Finset.sum_sub_distrib`** changes the **goal**: a weighted sum of differences becomes a
difference of weighted sums. Placeholders: `{ι : Type} [Fintype ι] (w f g : ι → ℝ)`.

| Before | After `simp only [mul_sub]` | After `rw [Finset.sum_sub_distrib]` |
|---|---|---|
| `⊢ P (∑ i, w i * (f i - g i))` | `⊢ P (∑ x, (w x * f x - w x * g x))` | `⊢ P (∑ x, w x * f x - ∑ x, w x * g x)` |

**R26 · `rw [Real.norm_eq_abs]`** changes the **goal**: the norm of a real number is its absolute value. Placeholders:
`(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖x‖` | `⊢ P \|x\|` |

**R27 · `rw [abs_mul]`, then `rw [abs_of_nonneg hc]`** changes the **goal**: a nonnegative factor leaves the absolute
value. Here `hc` is `M.γ_nonneg` for `M.γ`, and `M.P_nonneg _ _ _` for a probability. Placeholders:
`(c x : ℝ) (hc : 0 ≤ c)`.

| Before | After `rw [abs_mul]` | After `rw [abs_of_nonneg hc]` |
|---|---|---|
| `⊢ P \|c * x\|` | `⊢ P (\|c\| * \|x\|)` | `⊢ P (c * \|x\|)` |

**R28 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`.
Placeholders: `(a b c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R29 · `refine (Finset.abs_sum_le_sum_abs _ _).trans ?_`** changes the **goal**. The lemma is `|∑ i, f i| ≤ ∑ i, |f i|`,
and `.trans` continues from its right side. As a `calc` link the lemma alone is the proof:
`Finset.abs_sum_le_sum_abs _ _`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|∑ i, f i\| ≤ c` | `⊢ ∑ i, \|f i\| ≤ c` |

**R30 · `refine Finset.sum_le_sum fun i _ => ?_`** changes the **goal and the context**: compare two sums term by term.
Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `i : ι ⊢ f i ≤ g i` |

**R31 · `refine (norm_le_pi_norm f i).trans ?_`** changes the **goal**: the lemma `‖f i‖ ≤ ‖f‖` replaces a coordinate
by the norm. With `h : ‖f‖ ≤ c` at hand, `exact (norm_le_pi_norm f i).trans h` closes the goal. `exact` also accepts it
for a goal about `|f i|`, and accepts `norm_le_pi_norm f i` for `|f i| ≤ ‖f‖`. Placeholders:
`{ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ ‖f i‖ ≤ c` | `⊢ ‖f‖ ≤ c` |

**W4: bounding a weighted sum** by R29, R17 (left to right), R30, R27, R28. The weights `w` have no fixed total, so the
total stays in the bound:

```lean-goal
⊢ |∑ i, w i * x i| ≤ (∑ i, w i) * b
⊢ ∑ i, |w i * x i| ≤ (∑ i, w i) * b
⊢ ∑ i, |w i * x i| ≤ ∑ i, w i * b
⊢ |w i * x i| ≤ w i * b
⊢ w i * |x i| ≤ w i * b
⊢ |x i| ≤ b
```

### From one step to `H` steps

**R32 · `have h : f^[n] x = x := Function.IsFixedPt.iterate hx n`** changes the **context**: a fixed point of `f` does
not move under `n` applications. `Function.IsFixedPt f x` is by definition `f x = x`, so `hx : f x = x` is accepted.
Write the type of `h` out, or Lean shows it as `Function.IsFixedPt f^[n] x`. Placeholders:
`{α : Type} (f : α → α) (x : α) (hx : f x = x) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f^[n] x = x ⊢ G` |

**R33 · `hf.iterate n`, then `.dist_le_mul x y`** changes the **context**: `n` applications have the Lipschitz constant
`K ^ n`, and `dist_le_mul` turns that into an inequality for two points. In one step:
`have h := (hf.iterate n).dist_le_mul x y`. Placeholders:
`{α : Type} [MetricSpace α] (K : NNReal) (f : α → α) (hf : LipschitzWith K f) (n : ℕ) (x y : α)`.

| Before | After `have hn := …` | After `have h := …` |
|---|---|---|
| `⊢ G` | `hn : LipschitzWith (K ^ n) f^[n] ⊢ G` | `h : dist (f^[n] x) (f^[n] y) ≤ ↑(K ^ n) * dist x y ⊢ G` |

**R34 · `rw [zero_sub]`, then `rw [norm_neg]`** changes the **goal** (or `h`, with `at h`): the distance from 0 is the
norm. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ)`.

| Before | After `rw [zero_sub]` | After `rw [norm_neg]` |
|---|---|---|
| `⊢ P ‖0 - f‖` | `⊢ P ‖-f‖` | `⊢ P ‖f‖` |

**W5: the distance to a fixed point `p` after `n` steps.** R33 gives `h`; rewriting with R32 (`at h`) removes `f^[n] p`:

| Before the rewrite | After `rw [… hp n] at h` |
|---|---|
| `h : dist (f^[n] x) (f^[n] p) ≤ ↑(K ^ n) * dist x p ⊢ dist (f^[n] x) p ≤ ↑(K ^ n) * dist x p` | `h : dist (f^[n] x) p ≤ ↑(K ^ n) * dist x p ⊢ dist (f^[n] x) p ≤ ↑(K ^ n) * dist x p` |

---

## Traps

- `induction H` without `generalizing s` gives an `ih` about the one start `s` only. The rest of a path starts in
  another state, so `ih` does not apply, and you are stuck at
  `∑ x, M.P s (π s) x * ∑ i, pathProb M π H x i = 1`.
- `rw` cannot rewrite a term that contains the summation variable of a `∑`. After Milestone 1 and
  `simp only [pathProb]` the goal shows `Fin.cons x x_1 0`, but `rw [Fin.cons_zero]` reports that it finds no such
  term, because `x` and `x_1` are bound by the sums. `rw [hinner]` in Milestone 2 fails for the same reason. Use
  `simp only [...]` for both.
- Directly after `rw [sum_cons_split]` there is no `Fin.cons … 0` in the goal at all: `pathProb` still hides it. Name
  `pathProb` in the same `simp only` as `Fin.cons_zero` and `Fin.tail_cons`.
- Plain `simp` does not open `pathProb`. At length 0 it stops at `pathProb M π 0 s default = 1`, where `default` is the
  empty path. Name the definition: `simp [pathProb]`.
- In Milestone 2, `simp only [rolloutValue]` also unfolds the values under the `∑` on the right, and then `hinner` no
  longer leads to the goal. `rw [rolloutValue]` unfolds only the left side.
- Use `hinner` alone, before any `mul_add`. `simp only [hinner, mul_add]` multiplies the inner term out first, and the
  left side of `hinner` is gone.
- `Fintype.sum_prod_type` without the prime expects a term of the form `f (x, y)`; it does not match in Milestone 1.
- `Function.iterate_succ_apply` without the prime leaves `(evalOp M π)^[H] (evalOp M π 0)`, which `ih` does not match.
- `linarith` does not know that `↑(γNN M ^ H)` is `M.γ ^ H`. Run R22 on `h` first. `exact … .trans h` needs no R22:
  it accepts terms that are equal by definition.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| double sum → sum over pairs | `rw [← Fintype.sum_prod_type']` | R1 |
| swap the sides of `=` | `symm` | R2 |
| change the type a sum runs over | `Fintype.sum_equiv e _ _ fun a => …` | R3 |
| first entry and rest ≃ function | `Fin.consEquiv fun _ => S` | R4 |
| induction for every start | `induction n generalizing a with` | R5 |
| product `≥ 0` | `mul_nonneg h1 h2` | R6 |
| `0 ≤` a value that is 1 by definition | `exact zero_le_one` | R6 |
| sum over `Fin 0 → α` | `simp [names]` | R7 |
| one step of the recursion, on `Fin.cons` | `simp only [names, Fin.cons_zero, Fin.tail_cons]` | R8, R9 |
| constant out of a sum, left / right | `rw [← Finset.mul_sum]` / `rw [← Finset.sum_mul]` | R10, R17 |
| constant out of an inner sum | `simp only [← Finset.mul_sum]` | R10 |
| chain of equations or inequalities | `calc a = b := …` then `_ ≤ c := …` | R11 |
| equal sums, term by term | `Finset.sum_congr rfl fun i _ => by ring` | R12, R13 |
| split a sum of sums | `rw [Finset.sum_add_distrib]` | R14 |
| half of an `∧` | `rw [(thm x y).2]` | R15 |
| rewrite under a `∑` | `simp only [h]` | R16 |
| equal functions → equal values | `funext i` | R18 |
| last step of an iteration outside | `rw [Function.iterate_succ_apply']` | R19 |
| Lipschitz → one inequality of norms | `refine LipschitzWith.of_dist_le_mul fun x y => ?_`, `rw [dist_eq_norm, dist_eq_norm]` | R20, R21 |
| `↑(γNN M)` → `M.γ` | `change _ ≤ M.γ * _` | R22 |
| bound a sup norm | `rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _))]; intro s` | R23 |
| split a difference of sums | `simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]` | R24, R25 |
| factor out of an absolute value | `rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]` | R26, R27 |
| cancel a left factor | `refine mul_le_mul_of_nonneg_left ?_ hc` | R28 |
| absolute value into a sum | `Finset.abs_sum_le_sum_abs _ _` | R29 |
| compare sums term by term | `refine Finset.sum_le_sum fun i _ => ?_` | R30 |
| one coordinate ≤ the norm ≤ `c` | `(norm_le_pi_norm f i).trans h` | R31 |
| fixed point under iteration | `Function.IsFixedPt.iterate hx n` | R32 |
| `n` Lipschitz steps | `(hf.iterate n).dist_le_mul x y` | R33 |
| distance from 0 | `rw [zero_sub, norm_neg]` | R34 |
