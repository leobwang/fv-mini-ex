# M402 · Velocity-level constraints drift: the pendulum rod keeps growing: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E192 (removing one component of a velocity) is a good warm-up.
**New here:** the norm of a sum of vectors (`norm_add_sq_real`), a projection along a vector that is not a unit
vector, and an induction over simulation steps whose hypothesis also has to supply a side condition.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- `G` is any goal: the step changes a hypothesis and leaves the goal alone.
- `a b c : E` are vectors. `{E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]` says that `E` is a vector
  space with a dot product; the plane `V2` is one. `r s : ℝ` are numbers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Your proof replaces the final `sorry`: write `by`, then the tactics on indented lines.

## Reading the goals

| You see | It means |
|---|---|
| `V2` | short for `EuclideanSpace ℝ (Fin 2)`: vectors in the plane, with the usual dot product and length |
| `⟪a, b⟫_ℝ` | the inner (dot) product of `a` and `b`, a real number; 0 means that they are orthogonal |
| `‖a‖` | the length (norm) of `a`; for a real number `r`, `‖r‖` is its absolute value |
| `r • a` | the number `r` times the vector `a` |
| `(⟪x, u⟫_ℝ / ‖x‖ ^ 2) • x` | the part of `u` along `x`. Dividing by `‖x‖ ^ 2` allows an `x` of any length |
| `proj x u` | `u` without that part: the velocity that a rigid rod allows |
| `(run h g x0 v0 k).1`, `.2` | the position, the velocity, after `k` steps |
| `∑ j ∈ Finset.range k, t j` | `t 0 + t 1 + … + t (k - 1)`; the exercise sums over the velocities after steps 1 to `k` |

The model has no position correction: nothing in `step` looks at the length the rod should have. That is the
point of the exercise. Engines add a correction term (Baumgarte stabilization) or project the position. The
theorem is about the constraint only; it says nothing about how accurate the motion is.

---

## Part 1 · `step_lengthens_rod`

Statement: if `x ≠ 0`, one straight move by `h • proj x u` turns the squared rod length `‖x‖ ^ 2` into
`‖x‖ ^ 2 + h ^ 2 * ‖proj x u‖ ^ 2`. This is Pythagoras: first the right angle (R1–R7), then the square (R8–R12).

### The right angle

**R1 · `rw [f]`** changes the **goal**: it replaces a defined name, with its arguments, by its body.
Placeholders: `(x y : ℝ)`, and `f` defined by `def f (x y : ℝ) : ℝ := x + 2 * y`.

| Before | After |
|---|---|
| `⊢ P (f x y)` | `⊢ P (x + 2 * y)` |

**R2 · `rw [inner_sub_right]`** changes the **goal**. The lemma is `⟪a, b - c⟫_ℝ = ⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ`.
Placeholders: `(a b c : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, b - c⟫_ℝ` | `⊢ P (⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ)` |

**R3 · `rw [inner_smul_right]`** changes the **goal**. The lemma is `⟪a, r • b⟫_ℝ = r * ⟪a, b⟫_ℝ`: the number moves
out, and `•` becomes `*`. Placeholders: `(a b : E) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, r • b⟫_ℝ` | `⊢ P (r * ⟪a, b⟫_ℝ)` |

**R4 · `rw [real_inner_self_eq_norm_sq]`** changes the **goal**. The lemma is `⟪a, a⟫_ℝ = ‖a‖ ^ 2`.
Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, a⟫_ℝ` | `⊢ P (‖a‖ ^ 2)` |

**R5 · `positivity`** **closes** `0 < X`, `0 ≤ X` and `X ≠ 0`. For the norm of a vector it looks for `a ≠ 0` in the
context. Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `ha : a ≠ 0 ⊢ ‖a‖ ^ 2 ≠ 0` | no goals |
| `ha : a ≠ 0 ⊢ 0 < ‖a‖ ^ 2` | no goals |

**R6 · `rw [div_mul_cancel₀ _ hs]`** changes the **goal**. The lemma is `r / s * s = r`, given `hs : s ≠ 0`. The `_`
stands for `r`, which Lean finds by itself. Placeholders: `(r s : ℝ) (hs : s ≠ 0)`.

| Before | After |
|---|---|
| `hs : s ≠ 0 ⊢ P (r / s * s)` | `⊢ P r` |

**R7 · `rw [sub_self]`** changes the **goal**. The lemma is `r - r = 0`. After a rewrite `rw` tries `rfl`, so a goal
that has become `0 = 0` is closed at once. Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (r - r)` | `⊢ P 0` |

**W1: R2, R3, R4 in a row**, on `⟪a, b - 3 • a⟫_ℝ`:

```lean-goal
⊢ ⟪a, b - 3 • a⟫_ℝ = ⟪a, b⟫_ℝ - 3 * ‖a‖ ^ 2
⊢ ⟪a, b⟫_ℝ - ⟪a, 3 • a⟫_ℝ = ⟪a, b⟫_ℝ - 3 * ‖a‖ ^ 2
⊢ ⟪a, b⟫_ℝ - 3 * ⟪a, a⟫_ℝ = ⟪a, b⟫_ℝ - 3 * ‖a‖ ^ 2
```

The last rewrite makes both sides equal, and `rw` closes the goal.

### The square

**R8 · `rw [norm_add_sq_real]`** changes the **goal**. The lemma is
`‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2`. Placeholders: `(a b : E)`.

| Before | After |
|---|---|
| `⊢ P (‖a + b‖ ^ 2)` | `⊢ P (‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2)` |

**R9 · `rw [norm_smul]`** changes the **goal**. The lemma is `‖r • a‖ = ‖r‖ * ‖a‖`. Placeholders: `(a : E) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖r • a‖` | `⊢ P (‖r‖ * ‖a‖)` |

**R10 · `rw [mul_pow]`** changes the **goal**. The lemma is `(r * s) ^ n = r ^ n * s ^ n`. Placeholders: `(r s : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((r * s) ^ 2)` | `⊢ P (r ^ 2 * s ^ 2)` |

**R11 · `rw [Real.norm_eq_abs]`, then `rw [sq_abs]`** changes the **goal**. The norm of a real number is its absolute
value, and squaring removes the absolute value. So `h` may have any sign. Placeholders: `(r : ℝ)`.

| Before | After `Real.norm_eq_abs` | After `sq_abs` |
|---|---|---|
| `⊢ P (‖r‖ ^ 2)` | `⊢ P (\|r\| ^ 2)` | `⊢ P (r ^ 2)` |

**R12 · `ring`** **closes** an identity of real numbers. A norm, an inner product or a whole sum `∑ …` counts as one
unknown number. It does not use hypotheses. Placeholders: `(a : E) (r s : ℝ)`.

| Before | After |
|---|---|
| `⊢ s + r * ‖a‖ + r * 0 = r * (‖a‖ + 0) + s` | no goals |

**W2: a squared norm when the inner product is known.** With `hab : ⟪a, b⟫_ℝ = 5`, use R8, then `rw [hab]`, then R12:

```lean-goal
⊢ ‖a + b‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 + 10
⊢ ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 + 10
⊢ ‖a‖ ^ 2 + 2 * 5 + ‖b‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 + 10
```

---

## Part 2 · `rod_length_drift`

Statement: if `x0 ≠ 0`, then after `k` steps the squared rod length is `‖x0‖ ^ 2` plus `h ^ 2` times the sum of the
squared velocities after steps 1 to `k`. Every term is ≥ 0, so the length never decreases, and a step with `h ≠ 0`
and a nonzero new velocity makes the rod strictly longer.

### Induction over the steps

**R13 · `induction k with`** changes the **goal list and the context**: one goal for `0`, and one for `k + 1` with the
induction hypothesis `ih`. Write the cases as `| zero => …` and `| succ k ih => …`, with the tactics
after each `=>` (the guide's entry writes `=> ?_` only to show both goals). Placeholders: `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ Q k` | `⊢ Q 0`, `ih : Q k ⊢ Q (k + 1)` |

R14 and R16 use a bank account: `account b d k` is the pair (balance, last deposit) after `k` deposits
`d 0, d 1, …`. Its definition has the lines `| 0 => (b, 0)` and `| k + 1 => ((account b d k).1 + d k, d k)`.

**R14 · `simp [u]`** for a recursive `u` **closes** a claim about step 0: it uses the line for `0`, and it knows that a
sum over `Finset.range 0` is 0. Placeholders: `(b : ℝ) (d : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ (account b d 0).1 = b + ∑ j ∈ Finset.range 0, d j` | no goals |

**R15 · `rw [Finset.sum_range_succ]`** changes the **goal**: it splits the last term off a sum. Lean renames
the summation variable to `x`, which changes nothing. Placeholders: `(t : ℕ → ℝ) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ Finset.range (k + 1), t j)` | `⊢ P (∑ x ∈ Finset.range k, t x + t k)` |

**R16 · `rw [u]`** for a recursive `u` changes the **goal**: `u (k + 1)` becomes its defining line, which mentions
`u k`. Placeholders: `(b : ℝ) (d : ℕ → ℝ) (k : ℕ) (P : ℝ × ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (account b d (k + 1))` | `⊢ P ((account b d k).1 + d k, d k)` |

**R17 · `dsimp only`** changes the **goal**: it computes `.1` and `.2` of an explicit pair. Placeholders:
`(p q : ℝ) (P : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (p, q).1 (p, q).2` | `⊢ P p q` |

**W3: a running total.** The guide proves `(account b d k).1 = b + ∑ j ∈ Finset.range k, d j` with R13–R17, then
`rw [ih]` and R12. No step there needs a side condition. In the exercise one does: `step_lengthens_rod` has a
hypothesis, and you have to prove it for step `k` before you can use the lemma.

### A vector that cannot be 0

**R18 · `intro h0`** on a goal `a ≠ 0` changes the **goal and the context**: `a ≠ 0` means `a = 0 → False`.
Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `⊢ a ≠ 0` | `h0 : a = 0 ⊢ False` |

**R19 · `rw [h0, norm_zero] at hr`** changes the **context**. The lemma is `‖0‖ = 0`. Placeholders: `(a : E) (r : ℝ)`.

| Before | After `rw [h0] at hr` | After `rw [norm_zero] at hr` |
|---|---|---|
| `h0 : a = 0, hr : ‖a‖ ^ 2 = r ⊢ G` | `hr : ‖0‖ ^ 2 = r ⊢ G` | `hr : 0 ^ 2 = r ⊢ G` |

**R20 · `mul_nonneg`, `Finset.sum_nonneg`, `sq_nonneg`** change the **goal list**: `0 ≤` a product or a sum becomes
`0 ≤` each factor or term, and `sq_nonneg r : 0 ≤ r ^ 2` closes a square. As one term:
`mul_nonneg hr (Finset.sum_nonneg fun j _ => …)`. Placeholders: `(r s : ℝ) (t : ℕ → ℝ) (k : ℕ)`.

| Step | Before | After |
|---|---|---|
| `apply mul_nonneg` | `⊢ 0 ≤ r * s` | `⊢ 0 ≤ r`, `⊢ 0 ≤ s` |
| `apply Finset.sum_nonneg` | `⊢ 0 ≤ ∑ j ∈ Finset.range k, t j ^ 2` | `⊢ ∀ i ∈ Finset.range k, 0 ≤ t i ^ 2` |
| `intro j hj` | `⊢ ∀ i ∈ Finset.range k, 0 ≤ t i ^ 2` | `hj : j ∈ Finset.range k ⊢ 0 ≤ t j ^ 2` |

**R21 · `linarith`** **closes** `False` when the hypotheses contradict each other by adding and scaling them. It treats a
product or a sum as one unknown, so its sign must be a hypothesis. Placeholders: `(r s : ℝ)`.

| Before | After |
|---|---|
| `hr : 0 < r, hs : 0 ≤ s, h : 0 ^ 2 = r + s ⊢ False` | no goals |

---

## Traps

- `positivity` on `0 ≤ h ^ 2 * ∑ …` stops with `(deterministic) timeout` in the case `succ k ih`, because `ih` is in the
  context. The fact `0 < ‖x0‖ ^ 2` in the context causes the same timeout. Use R20, which is not affected. Or start the
  proof of the sign with `clear ih`, before you add `0 < ‖x0‖ ^ 2`: `have hs : 0 ≤ … := by clear ih; positivity`.
  Inside that `by`, `clear ih` removes `ih` for this one proof only.
- `simp only [run, step]` in place of `rw [run, step]` also unfolds the `run … (j + 1)` inside the sum. Then the sum no
  longer matches the one in `ih`, and the final `ring` fails. `rw` cannot rewrite under the `∑`, and here that helps.
- After `rw [run, step]` the goal has `(…, …).1` and `(…, …).2`. Use `dsimp only` (R17) to make it readable.
- `‖h‖` for the number `h` is not `h`: nothing says that the time step is positive. R11 handles the square.
- `div_mul_cancel₀` needs the whole denominator to be nonzero: `‖x‖ ^ 2 ≠ 0`, not `x ≠ 0`.
- Both identities also hold for a rod of length 0, because Lean sets `r / 0 = 0`, so `proj 0 u = u`. The hypotheses
  `x ≠ 0` and `x0 ≠ 0` are there because a rod of length 0 has no direction to project along.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| definition → body | `rw [f]` | R1 |
| expand `⟪a, b - r • c⟫_ℝ` | `rw [inner_sub_right, inner_smul_right]` | R2, R3 |
| `⟪a, a⟫_ℝ` → `‖a‖ ^ 2` | `rw [real_inner_self_eq_norm_sq]` | R4 |
| `‖a‖ ^ 2 ≠ 0` or `0 < ‖a‖ ^ 2` from `a ≠ 0` | `positivity` | R5 |
| `r / s * s` → `r` | `rw [div_mul_cancel₀ _ hs]` | R6 |
| `r - r` → `0` | `rw [sub_self]` | R7 |
| expand `‖a + b‖ ^ 2` | `rw [norm_add_sq_real]` | R8 |
| `‖r • a‖ ^ 2` → `r ^ 2 * ‖a‖ ^ 2` | `rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]` | R9–R11 |
| finish the algebra | `ring` | R12 |
| a claim for every step `k` | `induction k with` | R13 |
| step 0 of a recursive function | `simp [u]` | R14 |
| split the last term off a sum | `rw [Finset.sum_range_succ]` | R15 |
| unfold step `k + 1`, compute the pair | `rw [u]`, then `dsimp only` | R16, R17 |
| prove `a ≠ 0` | `intro h0`, then derive `False` | R18 |
| use `a = 0` inside `‖a‖` | `rw [h0, norm_zero] at hr` | R19 |
| a sum of squares is ≥ 0 | `Finset.sum_nonneg fun j _ => sq_nonneg _` | R20 |
| contradictory (in)equalities | `linarith` | R21 |
