# M385 · Expected TD(0) is a damped Bellman iteration that converges to V^π: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M382 helps but is not required: its contraction is given here,
already proved, as `evalOp_norm_sub_le`. **New here:** norms of sums and scalar multiples of functions
`S → ℝ`, `gcongr`, and Mathlib's `ContractingWith` used to prove a limit (`Tendsto`).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop` or `P : Prop → Prop`), not the transition function `M.P`. The
  step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite type; your state type `S` is
  one. `{α : Type} [MetricSpace α]` is any type with a distance; `S → ℝ` is one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.P s a s'` | the probability that action `a` in state `s` leads to state `s'` |
| `M.R s a`, `M.γ` | the reward for action `a` in state `s`; the discount |
| `M.γ_nonneg`, `M.γ_lt_one` | the facts `0 ≤ M.γ` and `M.γ < 1`, stored in `M` |
| `evalOp M π V` | one Bellman evaluation step `T V` for the policy `π`, a function `S → ℝ` |
| `tdStep M π η V` | one expected TD(0) (temporal-difference learning, one-step lookahead) update of `V` with step size `η`, a function `S → ℝ` |
| `‖V‖` for `V : S → ℝ` | the sup norm: the largest `\|V s\|` (and `0` if there are no states) |
| `c • f` | scalar times function: `(c • f) i` is `c * f i` |
| `dist V W` | the distance `‖V - W‖` (R23) |
| `NNReal` | the type of real numbers `≥ 0`: a number packaged with its proof |
| `⟨c, hc⟩`, `↑⟨c, hc⟩` | the packaged number, and its cast back to `ℝ`; the cast is `c` by definition |
| `ContractingWith K f` | `K < 1`, and `f` shrinks every distance by the factor `K` |
| `f^[k] x` | `f` applied `k` times to `x` |
| `Tendsto u atTop (𝓝 a)` | the sequence `u 0, u 1, …` converges to `a` |
| `ContractingWith.fixedPoint f hf` | the unique fixed point of the contraction `f`, also written `hf.fixedPoint` |

---

## Part 1 · `tdStep_fixed_iff`

Statement: for `η ≠ 0`, `tdStep M π η V = V ↔ evalOp M π V = V`. The update stops moving exactly at the
solutions of the Bellman equation.

**R1 · `rw [funext_iff]`** changes the **goal**. The lemma is `f = g ↔ ∀ i, f i = g i`. One `rw` rewrites one
equation; repeat it for the other. Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (f = g)` | `⊢ P (∀ (x : ι), f x = g x)` |

**R2 · `refine forall_congr' fun i => ?_`** changes the **goal and the context**: to compare two `∀` statements,
compare them at each point. Placeholders: `{ι : Type} (p q : ι → Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (i : ι), p i) ↔ ∀ (i : ι), q i` | `i : ι ⊢ p i ↔ q i` |

**R3 · `simp only [D]`** changes the **goal**: it replaces a defined function, applied to its arguments, by its
body. Placeholders: `shift c f i` defined as `f i + c`.

| Before | After |
|---|---|
| `⊢ P (shift c f i)` | `⊢ P (f i + c)` |

**R4 · `rw [add_eq_left]`** changes the **goal**. The lemma is `a + b = a ↔ b = 0`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a + b = a)` | `⊢ P (b = 0)` |

**R5 · `rw [mul_eq_zero]`** changes the **goal**. The lemma is `a * b = 0 ↔ a = 0 ∨ b = 0`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * b = 0)` | `⊢ P (a = 0 ∨ b = 0)` |

**R6 · `rw [or_iff_right hA]`** changes the **goal**: a false left alternative disappears. Placeholders:
`(A B : Prop) (hA : ¬A)`. A hypothesis `a ≠ 0` is by definition `¬(a = 0)`, so it fits as `hA`.

| Before | After |
|---|---|
| `⊢ P (A ∨ B)` | `⊢ P B` |

**R7 · `rw [sub_eq_zero]`** changes the **goal**. The lemma is `a - b = 0 ↔ a = b`. Placeholders: `(a b : ℝ)`.
After its last rewrite, `rw` tries `rfl`, so it closes a goal `A ↔ A` by itself.

| Before | After |
|---|---|
| `⊢ P (a - b = 0)` | `⊢ P (a = b)` |

**W1** in the guide chains R1, R2, R4, R5 and R6 on another equation:

```lean-goal
⊢ (fun i => f i + 2 * g i) = f ↔ g = 0
⊢ f i + 2 * g i = f i ↔ g i = 0 i
⊢ 2 * g i = 0 ↔ g i = 0 i
⊢ 2 = 0 ∨ g i = 0 ↔ g i = 0 i
⊢ g i = 0 ↔ g i = 0 i
```

---

## Part 2 · `tdStep_norm_sub_le`

Statement: for `0 < η ≤ 1`, `‖tdStep M π η V - tdStep M π η W‖ ≤ (1 - η * (1 - M.γ)) * ‖V - W‖`. The update is
the weighted average `(1 - η) • V + η • T V`. The old part keeps its distance and the Bellman part shrinks by `γ`.

### Splitting the difference

**R8 · `ext i`** changes the **goal and the context**: two functions are equal when they agree at every point.
Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : ι ⊢ f i = g i` |

**R9 · `simp only [Pi.sub_apply]`** changes the **goal**: a coordinate of `f - g`. Placeholders:
`{ι : Type} (f g : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f - g) i)` | `⊢ P (f i - g i)` |

**R10 · `Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`** change the **goal**: a coordinate of a combination
becomes arithmetic on real numbers. Give all three to one `simp only`. Placeholders:
`{ι : Type} (a b : ℝ) (f g : ι → ℝ) (i : ι)`.

| Before | After `simp only [Pi.add_apply]` | After `simp only [Pi.smul_apply]` | After `simp only [smul_eq_mul]` |
|---|---|---|---|
| `⊢ P ((a • f + b • g) i)` | `⊢ P ((a • f) i + (b • g) i)` | `⊢ P (a • f i + b • g i)` | `⊢ P (a * f i + b * g i)` |

**R11 · `ring`** **closes** an equation that holds by multiplying out and collecting terms. A norm `‖V - W‖` or
a value `evalOp M π V s` counts as one unknown. It does not use hypotheses.

### The chain of norms

**R12 · `calc`** changes the **goal list**: one goal per link. Write `calc a ≤ b := proof`, then
`_ = c := proof` on the next line, where `_` is the previous right side. A link may be `≤` or `=`. A proof
written `?_` is left as a goal. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ a ≤ b`, `⊢ b = c` |

**R13 · `have h := norm_add_le f g`** changes the **context**: the triangle inequality. As a `calc` link,
`exact norm_add_le _ _` is the proof. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ‖f + g‖ ≤ ‖f‖ + ‖g‖ ⊢ G` |

**R14 · `rw [norm_smul]`** changes the **goal**. The lemma is `‖c • f‖ = ‖c‖ * ‖f‖`. One `rw` handles one
scalar; repeat it for the other. Placeholders: `{ι : Type} [Fintype ι] (c : ℝ) (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖c • f‖` | `⊢ P (‖c‖ * ‖f‖)` |

**R15 · `rw [Real.norm_of_nonneg hc]`** changes the **goal**: the norm of a nonnegative real is the number
itself. Placeholders: `(c : ℝ) (hc : 0 ≤ c)`. From `h : 0 < c`, write `h.le` for `hc`.

| Before | After |
|---|---|
| `⊢ P ‖c‖` | `⊢ P c` |

**R16 · `rw [sub_nonneg]`** changes the **goal**. The lemma is `0 ≤ a - b ↔ b ≤ a`. As a term, `sub_nonneg.mpr h`
turns `h : b ≤ a` into a proof of `0 ≤ a - b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ a - b` | `⊢ b ≤ a` |

**R17 · `gcongr`** changes the **goal**: when both sides have the same shape, only the parts that differ remain.
It proves the side condition `0 ≤ c` from `hc`, and closes the remaining goal if it is in the context.
Placeholders: `(a c x y : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a + c * x ≤ a + c * y` | `⊢ x ≤ y` |

**W2** in the guide runs this chain on `‖3 • f + 2 • g‖`, with `‖g‖ ≤ b` in the context for `gcongr`.

---

## Part 3 · `tdStep_tendsto`

Statement: for `0 < η ≤ 1` and a given `Vπ` with `evalOp M π Vπ = Vπ` (a hypothesis; M382 proves that exactly one
exists), the iterates `(tdStep M π η)^[k] V0` converge to `Vπ` from
every start `V0`. Banach's fixed-point theorem gives a limit, and Part 1 shows that it is `Vπ`. The theorem needs
a complete, nonempty metric space; Lean finds both facts for `S → ℝ` by itself.

### The factor

**R18 · `refine mul_pos ha ?_`, then `rw [sub_pos]`** changes the **goal**. As a term:
`mul_pos ha (sub_pos.mpr h)`. Placeholders: `(a b c : ℝ) (ha : 0 < a) (h : b < c)`.

| Before | After `refine` | After `rw` |
|---|---|---|
| `⊢ 0 < a * (c - b)` | `⊢ 0 < c - b` | `⊢ b < c` |

**R19 · `linarith [e]`** **closes** a linear inequality that follows from the context and the extra fact `e`. It
multiplies out first, then treats a product such as `a * b` as one unknown. It does not find signs of products by
itself: give them as `mul_nonneg ha hb : 0 ≤ a * b`.

### The contraction

**R20 · `refine ⟨?_, ?_⟩`** changes the **goal list**: `ContractingWith K f` is the conjunction of `K < 1` and
`LipschitzWith K f`. The factor must be an `NNReal`, so package your number: `(⟨c, hc⟩ : NNReal)`. Placeholders:
`{α : Type} [MetricSpace α] (c : ℝ) (hc : 0 ≤ c) (f : α → α)`.

| Before | After |
|---|---|
| `⊢ ContractingWith ⟨c, hc⟩ f` | `⊢ ⟨c, hc⟩ < 1`, `⊢ LipschitzWith ⟨c, hc⟩ f` |

**R21 · `change c < 1`** changes the **goal**: it replaces the goal by one that is equal by definition, here
without the package. `linarith` needs this form. Placeholders: `(c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ ⟨c, hc⟩ < 1` | `⊢ c < 1` |

**R22 · `refine LipschitzWith.of_dist_le_mul fun x y => ?_`** changes the **goal and the context**. Placeholders:
`{α : Type} [MetricSpace α] (K : NNReal) (f : α → α)`.

| Before | After |
|---|---|
| `⊢ LipschitzWith K f` | `x y : α ⊢ dist (f x) (f y) ≤ ↑K * dist x y` |

**R23 · `rw [dist_eq_norm]`** changes the **goal**. The lemma is `dist f g = ‖f - g‖`. One `rw` rewrites one
pair `f g`; repeat it for the other distance. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (dist f g)` | `⊢ P ‖f - g‖` |

**R24 · `exact h`** **closes** a goal that equals `h` by definition. So `h : y ≤ c * x` proves
`y ≤ ↑⟨c, hc⟩ * x` with no `change`. On `S → ℝ`, `dist V W` is `‖V - W‖` by definition too, so in this exercise
`exact` works with or without R23; the rewrite only makes the goal readable.

### The limit

**R25 · `have hA := h.mpr hB`** changes the **context**: it uses `h : A ↔ B` from right to left. Placeholders:
`(A B : Prop) (h : A ↔ B) (hB : B)`. If a theorem `t` with arguments ends in an `↔`, write `(t …).mpr hB`.

| Before | After |
|---|---|
| `⊢ G` | `hA : A ⊢ G` |

**R26 · `have h := ha.ne'`** changes the **context**: a positive number is not zero. (`ha.ne` is `0 ≠ a`.)
Placeholders: `(a : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≠ 0 ⊢ G` |

**R27 · `rw [hf.fixedPoint_unique hx]`** changes the **goal**: any fixed point `x` is the fixed point of the
contraction. Placeholders: `{α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α]`
`(hf : ContractingWith K f) (x : α) (hx : f x = x)`.

| Before | After |
|---|---|
| `⊢ P x` | `⊢ P (ContractingWith.fixedPoint f hf)` |

**R28 · `have h := hf.tendsto_iterate_fixedPoint x`** changes the **context**: Banach's theorem, the iterates from
any start `x` converge to the fixed point. Placeholders: as in R27.

| Before | After |
|---|---|
| `⊢ G` | `h : Tendsto (fun n => f^[n] x) atTop (𝓝 (ContractingWith.fixedPoint f hf)) ⊢ G` |

**W3: the whole route on `ℝ`.** `third x = 1 / 3 * x + 5` is a contraction with fixed point `15 / 2`:

```lean-goal
⊢ Tendsto (fun n => third^[n] x0) atTop (𝓝 (15 / 2))
⊢ Tendsto (fun n => third^[n] x0) atTop (𝓝 (ContractingWith.fixedPoint third hf))
```

---

## Traps

- `rw [funext_iff]` once leaves the second equation between functions as it was. Rewrite twice before R2.
- `ring` cannot prove `hsplit` while it is about functions with `•`: go to one state first (R8), then unfold
  (R3, R9, R10).
- `norm_smul` gives `‖1 - η‖`, not `1 - η`. The bars go away only with a proof of `0 ≤ 1 - η`, which is where
  `η ≤ 1` is used. For a larger step size the factor `1 - η * (1 - γ)` is no longer valid in general.
- `gcongr` needs the bound `hT` in the context. Without it, the goal
  `‖evalOp M π V - evalOp M π W‖ ≤ M.γ * ‖V - W‖` is left over.
- `linarith` cannot start on `⟨c, hc⟩ < 1`: use R21 first.
- `ContractingWith` wants an `NNReal`. Prove `hK` before you state `hc`, because the package contains it.
- `tdStep_fixed_iff` asks for `η ≠ 0`, while you have `0 < η` (R26).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equation of functions → every point | `rw [funext_iff]` | R1 |
| `(∀ i, p i) ↔ ∀ i, q i` → one point | `refine forall_congr' fun i => ?_` | R2 |
| unfold a definition | `simp only [tdStep]` | R3 |
| `a + η * b = a` → `b = 0` | `rw [add_eq_left, mul_eq_zero, or_iff_right hη]` | R4–R6 |
| `a - b = 0` → `a = b` | `rw [sub_eq_zero]` | R7 |
| prove an equation of functions | `ext s` | R8 |
| coordinates of `+`, `-`, `•` | `simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]` | R9, R10 |
| algebraic identity | `ring` | R11 |
| chain inequalities | `calc a ≤ b := …` then `_ = c := …` | R12 |
| triangle inequality | `norm_add_le _ _` | R13 |
| scalar out of a norm | `rw [norm_smul, Real.norm_of_nonneg hc]` | R14, R15 |
| `0 ≤ 1 - η`; `0 ≤ η` | `sub_nonneg.mpr hη1`; `hη0.le` | R16, R15 |
| replace a term by a larger one | `gcongr` | R17 |
| `0 < η * (1 - M.γ)` | `mul_pos hη0 (sub_pos.mpr M.γ_lt_one)` | R18 |
| linear finish with a product fact | `linarith [mul_nonneg hη0.le M.γ_nonneg]` | R19 |
| a contraction with factor `c` | `ContractingWith (⟨c, hc⟩ : NNReal) f`, then `refine ⟨?_, ?_⟩` | R20 |
| `⟨c, hc⟩ < 1` → `c < 1` | `change c < 1` | R21 |
| Lipschitz → one norm inequality | `refine LipschitzWith.of_dist_le_mul fun x y => ?_`; `rw [dist_eq_norm, dist_eq_norm]` | R22, R23 |
| use an `↔` right to left; `a ≠ 0` | `h.mpr hB`; `ha.ne'` | R25, R26 |
| Banach: which point; convergence | `rw [hf.fixedPoint_unique hx]`; `hf.tendsto_iterate_fixedPoint x` | R27, R28 |
