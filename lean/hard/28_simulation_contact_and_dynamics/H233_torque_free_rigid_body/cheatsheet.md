# H233 · Torque-free rigid body: two conserved quantities and minor-axis stability: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and `HasDerivAt` as in E105. A good warm-up, not
required, is E035 (`linarith`; R18 here gives what you need). **New here:** building the derivative of a sum of
squares, turning "derivative 0" into "constant", combining two equations to remove an unknown, and `linarith`.

**The model.** A trajectory is three functions `w1 w2 w3 : ℝ → ℝ` of continuous time that satisfy Euler's
equations at every `t`. The model does not track which way the body points, does not claim that a solution
exists or is unique, and says nothing about spin about the middle axis (which is unstable). Stability here
means only that the off-axis part `w2² + w3²` stays bounded by a constant times its start value.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal": the step changes only the part inside `P (…)`. When a step adds or changes a
  hypothesis, the goal is a bare `G`, and it stays the same.
- `f'` is just a name for a real number, the value of the derivative. Lean does not compute it from `f`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.
- In the exercise, each final `sorry` stands for a whole proof. Replace it by `by` and your tactics, or by a term.

## Reading the goals

| You see | It means |
|---|---|
| `HasDerivAt f f' t` | `f` is differentiable at `t` and its derivative there is the number `f'` |
| `deriv f t` | the derivative of `f` at `t` as a value. It is `0` by convention where `f` is not differentiable |
| `Differentiable ℝ f` | `f` is differentiable at every real number |
| `f ^ 2`, `f + g` (functions) | the functions `y ↦ f y ^ 2` and `y ↦ f y + g y` |
| `fun y => I1 * (w1 ^ 2) y` | the function `y ↦ I1 * w1 y ^ 2`, as Lean prints it after R2 and R3 |
| `↑2` | the natural number 2 (an exponent) cast into `ℝ` |
| `x ^ (2 - 1)` | `x`, before anything has simplified the exponent |
| `TwoKE I1 I2 I3 w1 w2 w3 t` | twice the kinetic energy at time `t` |
| `LSq I1 I2 I3 w1 w2 w3 t` | the squared length of the angular momentum at time `t` |

---

## Part 1 · `twoKE_conserved`

Statement: twice the kinetic energy at time `t` equals its value at time 0, for positive moments and any
solution of Euler's equations. Milestones: `hasDerivAt_twoKE` (its derivative is 0) and `eq_at_zero` (a
function with derivative 0 everywhere keeps its value).

### Building a derivative

You do not ask Lean to differentiate. You build a proof of `HasDerivAt` from smaller ones, and the function and
its derivative come out of the lemmas you apply.

**R1 · `have h := hs.law t`** changes the **context**: it takes one equation out of a structure and uses it at
time `t`. Placeholders: `structure Decay (c : ℝ) (x : ℝ → ℝ) : Prop` with one field
`law : ∀ t, HasDerivAt x (-c * x t) t`, and `(hs : Decay c x)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt x (-c * x t) t ⊢ G` |

**R2 · `have h' := h.pow 2`** changes the **context**: it adds the derivative of the square. The lemma is
`HasDerivAt.pow`, and `h.pow n` works for any `n : ℕ`. Placeholders: `(f : ℝ → ℝ) (f' t : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' t ⊢ G` | `h' : HasDerivAt (f ^ 2) (↑2 * f t ^ (2 - 1) * f') t ⊢ G` |

**R3 · `have h' := h.const_mul a`** changes the **context**: it adds the derivative of a constant times the
function. The lemma is `HasDerivAt.const_mul`. Placeholders: `(f : ℝ → ℝ) (a f' t : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' t ⊢ G` | `h' : HasDerivAt (fun y => a * f y) (a * f') t ⊢ G` |

**R4 · `have h := hf.add hg`** changes the **context**: it adds the derivative of a sum. The lemma is
`HasDerivAt.add`. For three terms write `(hf.add hg).add hk`, which matches how `a + b + c` is grouped.
Placeholders: `(f g : ℝ → ℝ) (f' g' t : ℝ)`.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t, hg : HasDerivAt g g' t ⊢ G` | `h : HasDerivAt (f + g) (f' + g') t ⊢ G` |

**R5 · `refine h.congr_deriv ?_`** changes the **goal**: you have derivative `a`, you want derivative `b`, and
what is left is `a = b`. The lemma is `HasDerivAt.congr_deriv`. Lean also unfolds definitions to check that the
two functions are the same. Placeholders: `(f : ℝ → ℝ) (a b t : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f a t ⊢ HasDerivAt f b t` | `⊢ a = b` |

### Finishing the algebra

**R6 · `field_simp`** changes the **goal**: it cancels denominators. It must know they are not zero, and it finds
that from `0 < a` in the context. Placeholders: `(a b c d : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `⊢ a * (b / a * c) = d` | `⊢ b * c = d` |

**R7 · `ring`** **closes** an identity of commutative rings. It evaluates `↑2` and the exponent `2 - 1` by
itself, so you need not simplify them first. Placeholders: `(x y : ℝ)`. It closes this goal:

```lean-goal
⊢ ↑2 * x ^ (2 - 1) * y - 2 * y * x = 0
```

### Zero derivative → constant

**R8 · `refine is_const_of_deriv_eq_zero ?_ ?_ x y`** changes the **goal list**: to show `f x = f y`, show that
`f` is differentiable and that its derivative is 0 everywhere. Placeholders: `(f : ℝ → ℝ) (x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ f x = f y` | `⊢ Differentiable ℝ f`, `⊢ ∀ (x : ℝ), deriv f x = 0` |

**R9 · `intro s`, then `exact (hf s).differentiableAt`** changes the **goal**, then **closes** it.
`Differentiable ℝ f` unfolds to a `∀`, so `intro` works on it. The lemma is `HasDerivAt.differentiableAt`.
Placeholders: `(f g : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (g s) s)`.

| Before | After `intro s` |
|---|---|
| `⊢ Differentiable ℝ f` | `s : ℝ ⊢ DifferentiableAt ℝ f s` |

**R10 · `rw [h.deriv]`** changes the **goal**: `deriv f s` becomes its value. The lemma is `HasDerivAt.deriv`,
and `h.deriv : deriv f s = f'`, so `exact h.deriv` closes a goal of that form. Placeholders:
`(f : ℝ → ℝ) (f' s : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' s ⊢ P (deriv f s)` | `⊢ P f'` |

---

## Part 2 · `lSq_conserved`

Statement: the squared length of the angular momentum at time `t` equals its value at time 0. Milestone:
`hasDerivAt_lSq`. The entries are R1–R7 again, and `eq_at_zero` finishes. The difference is the shape of each
term: `I * w ^ 2` in `TwoKE`, `(I * w) ^ 2` in `LSq`. The last lemma you apply must match the outermost operation.

**W1: the shape Lean gives a derivative.** With `hf : HasDerivAt f 5 t`, the step `(hf.pow 2).const_mul 3` gives
the function `fun y => 3 * (f ^ 2) y`. The goal below writes it as `3 * f y ^ 2`; R5 accepts that, and R7
closes the equation.

```lean-goal
⊢ HasDerivAt (fun y => 3 * f y ^ 2) (30 * f t) t
⊢ 3 * (↑2 * f t ^ (2 - 1) * 5) = 30 * f t
```

---

## Part 3 · `minor_axis_stable`

Statement: if `0 < I1 < I2 ≤ I3`, then at every time `t`,
`w2 t ^ 2 + w3 t ^ 2 ≤ I3 * (I3 - I1) / (I2 * (I2 - I1)) * (w2 0 ^ 2 + w3 0 ^ 2)`.
Milestones: `offAxis_conserved` (a conserved quantity without `w1`) and `coeff_le` (which of its two coefficients
is smaller). No calculus is left in this part.

### Two equations, one unwanted unknown

**R11 · `simp only [Total] at h`** changes the **context**: a defined name in `h` becomes its body, at every time
where it occurs. Placeholders: `def Total (f g : ℝ → ℝ) (t : ℝ) : ℝ := f t + g t`.

| Before | After |
|---|---|
| `h : Total f g t = Total f g 0 ⊢ G` | `h : f t + g t = f 0 + g 0 ⊢ G` |

**R12 · `linear_combination e₁ - c * e₂`** **closes** an equation `L = R`. You name the combination of
hypotheses; Lean subtracts it from the goal and checks with `ring` that nothing is left. The coefficients may be
any expressions, variables included. Placeholders: `(x y u v c : ℝ)`, with
`e₁ : c * x + y = u` and `e₂ : x = v`. It closes this goal:

```lean-goal
⊢ y = u - c * v
```

To find the coefficients, look only at the unknown you want to remove. Its coefficient in the combination must
be 0.

**W2: the unknown `m` is inside a square in one equation.** With `e₁ : (3 * m) ^ 2 + 10 * x = u` and
`e₂ : m ^ 2 + x = v`, note that `(3 * m) ^ 2` is `9 * m ^ 2`. So `linear_combination e₁ - 9 * e₂` closes

```lean-goal
⊢ x = u - 9 * v
```

### Inequalities

**R13 · `refine mul_le_mul ?_ ?_ ?_ ?_`** changes the **goal list**: a product grows when both factors grow and the
signs are right. Placeholders: `(a b c d : ℝ)`. The sign conditions are on `c` and `b`, not on `a` and `d`.

| Before | After |
|---|---|
| `⊢ a * c ≤ b * d` | `⊢ a ≤ b`, `⊢ c ≤ d`, `⊢ 0 ≤ c`, `⊢ 0 ≤ b` |

**R14 · `refine mul_pos ?_ ?_`** changes the **goal list**: a product of positive numbers is positive.
Placeholders: `(a b : ℝ)`. `linarith` (R18) proves a factor such as `0 < q - p` from `p < q`.

| Before | After |
|---|---|
| `⊢ 0 < a * b` | `⊢ 0 < a`, `⊢ 0 < b` |

**R15 · `rw [div_mul_eq_mul_div]`** changes the **goal**. The lemma is `a / b * c = a * c / b`: it makes the
division the outermost operation, which R16 needs. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / b * c)` | `⊢ P (a * c / b)` |

**R16 · `rw [le_div_iff₀ hb]`** changes the **goal**: a division on the right becomes a product on the left. The
lemma is `0 < b → (x ≤ a / b ↔ x * b ≤ a)`. Placeholders: `(x a b : ℝ) (hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ x ≤ a / b` | `⊢ x * b ≤ a` |

**R17 · `have e := mul_le_mul_of_nonneg_right h (sq_nonneg z)`** changes the **context**: it multiplies both sides
of `h` by a square. `sq_nonneg z : 0 ≤ z ^ 2`. Placeholders: `(a b z : ℝ)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ G` | `e : a * z ^ 2 ≤ b * z ^ 2 ⊢ G` |

**R18 · `linarith`** **closes** a linear `=`, `≤` or `<` that follows by adding up hypotheses, each multiplied by
a number if needed. It takes them from the context, so you do not name them. It never multiplies a hypothesis by a
variable or by another hypothesis. It multiplies products out, then treats each one, such as `b * z ^ 2`, as one
unknown. Placeholders: `(a b c d : ℝ)`, with `h₁ : a ≤ b` and `h₂ : b + c = d`. It closes this goal:

```lean-goal
⊢ a + c ≤ d
```

**W3: an upper bound with a ratio in it.** With `ha : 0 < a` and `h : a * x ≤ b * y`, apply R15, then R16;
`linarith` (R18) closes the last goal.

```lean-goal
⊢ x ≤ b / a * y
⊢ x ≤ b * y / a
⊢ x * a ≤ b * y
```

---

## Traps

- **`exact h` after R4 is a type mismatch.** The function agrees, but the derivative in `h` is a long sum, not `0`.
  Use R5.
- **R2 and R3 in the wrong order for `LSq`** give a derivative of `I1 * w1 ^ 2` instead of `(I1 * w1) ^ 2`. The error
  appears at `congr_deriv`: "Type mismatch".
- **`ring` without `field_simp`** fails and leaves terms such as `I1 * I1⁻¹`: `ring` does not know that `I1 ≠ 0`.
- **`linear_combination` on folded names** fails: to `ring`, `TwoKE … t` is one unknown. Unfold first (R11).
- **`linarith` instead of `linear_combination`** fails in `offAxis_conserved`. One equation has to be multiplied by
  a variable, and `linarith` multiplies only by numbers.
- **`rw [le_div_iff₀ hA]` before R15** fails: the right side is a product whose left factor is a division, not a
  division.
- **`linarith` at the end without the products of R17** fails: it does not multiply `coeff_le` by a square for you.
- **`I2 ≤ I3` may be an equality,** and `I1 < I2` may not: the constant divides by `I2 - I1`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an equation of the structure at time `t` | `hs.eq1 t` | R1 |
| derivative of `f ^ 2` | `h.pow 2` | R2 |
| derivative of `a * f` | `h.const_mul a` | R3 |
| derivative of `f + g` | `hf.add hg` | R4 |
| replace the derivative by an equal number | `refine h.congr_deriv ?_` | R5 |
| cancel denominators | `field_simp` (with `0 < a` in context) | R6 |
| close an identity | `ring` | R7 |
| derivative 0 → same value at two times | `refine is_const_of_deriv_eq_zero ?_ ?_ x y` | R8 |
| `Differentiable ℝ f` | `intro s; exact (hf s).differentiableAt` | R9 |
| `deriv f s = f'` | `h.deriv` | R10 |
| unfold a name in a hypothesis | `simp only [D] at h` | R11 |
| combine equations | `linear_combination e₁ - c * e₂` | R12 |
| `a * c ≤ b * d` | `refine mul_le_mul ?_ ?_ ?_ ?_` | R13 |
| `0 < a * b` | `refine mul_pos ?_ ?_` | R14 |
| `x ≤ a / b * c` → no division | `rw [div_mul_eq_mul_div, le_div_iff₀ hb]` | R15, R16 |
| multiply `a ≤ b` by a square | `mul_le_mul_of_nonneg_right h (sq_nonneg z)` | R17 |
| add up linear facts | `linarith` | R18 |
| see the state | infoview | |
