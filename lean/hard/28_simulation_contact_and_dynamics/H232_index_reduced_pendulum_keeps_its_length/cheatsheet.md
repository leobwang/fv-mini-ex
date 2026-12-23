# H232 · An index-reduced pendulum keeps its length, and the rod does no work: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and calculus. **New here:** Mathlib's derivative statement
`HasDerivAt`, its product, sum and power rules, and the fact that a function with derivative 0 is constant.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` (`P : ℝ → Prop`) and `G` (`G : Prop`) stand for "the rest of your goal". A step that adds a fact to the context
  leaves `G` alone.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.
- The last `sorry` (in `pendulum_invariants`) stands where a term is expected: replace it by `by` and then your
  tactics. The milestones already end in `by`.

## Reading the goals

| You see | It means |
|---|---|
| `HasDerivAt f a t` | `f` is differentiable at `t`, and its derivative there is the number `a` |
| `deriv f t` | the derivative of `f` at `t` as a number (0 by convention if `f` is not differentiable at `t`) |
| `Differentiable ℝ f` | `f` is differentiable at every point: `∀ t, DifferentiableAt ℝ f t` |
| `f * k`, `f + k`, `f ^ 2` with `f k : ℝ → ℝ` | the functions `t ↦ f t * k t`, `t ↦ f t + k t`, `t ↦ f t ^ 2` |
| `(fun x => (vx ^ 2 + vy ^ 2) x / 2) + fun y_1 => g * y y_1` | the function `t ↦ (vx t ^ 2 + vy t ^ 2) / 2 + g * y t`. The names after `fun` come from the lemmas of R12 and R13: here `x` and `y_1` are times, not coordinates, and `(vx ^ 2 + vy ^ 2) x` is the function `vx ^ 2 + vy ^ 2` at the time `x` |
| `↑2 * f t ^ (2 - 1) * a` | `2 * f t * a`, the chain rule for a square. `↑2` is the natural number 2 cast to `ℝ` |
| `hm : Motion g x y vx vy` | the four equations of motion. `hm.dx t`, `hm.dy t`, `hm.dvx t`, `hm.dvy t` are the four facts at time `t` |
| `lam g x y vx vy t` | the multiplier at time `t`, a number. The rod accelerates the bob by this number times `(x t, y t)` |

**The model.** The bob has mass 1, so force and acceleration are the same numbers. `y` points up. A negative
multiplier pulls the bob towards the pivot; a positive one pushes it away (a rod can do that, a string cannot).
There is no hypothesis `0 < L`: only `L ^ 2` occurs in the statement.

---

## Part 1 · `const_of_deriv_zero` (milestone 1)

Statement: if `f : ℝ → ℝ` has derivative 0 at every time, then `f t = f 0`.

**R1 · `apply is_const_of_deriv_eq_zero`** changes the **goal list**. The lemma says: if `f` is differentiable and
`deriv f` is 0 everywhere, then `f a = f b` for all `a`, `b`. Its two hypotheses become the goals. Placeholders:
`(f : ℝ → ℝ) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ f a = f b` | `⊢ Differentiable ℝ f`, `⊢ ∀ (x : ℝ), deriv f x = 0` |

**R2 · `(h t).differentiableAt`** **closes** a goal `DifferentiableAt ℝ f t`, from `h t : HasDerivAt f (a t) t`. The
goal `Differentiable ℝ f` is a `∀`, so begin with `intro t`. Placeholders: `(f a : ℝ → ℝ)`.

| Before | After `intro t` |
|---|---|
| `⊢ Differentiable ℝ f` | `t : ℝ ⊢ DifferentiableAt ℝ f t` |

**R3 · `h.deriv`** is the equation `deriv f t = a`, for `h : HasDerivAt f a t`. With `rw` it changes the **goal**; with
`exact` it closes a goal that is this equation. Placeholders: `(f : ℝ → ℝ) (a t : ℝ)`.

| Before | After `rw [h.deriv]` |
|---|---|
| `⊢ P (deriv f t)` | `⊢ P a` |

---

## Part 2 · `rate_deriv` (milestone 2)

Statement: `x * vx + y * vy` has derivative 0 at every time.

### Building a derivative

Each rule below takes `HasDerivAt` facts and gives a new one. They nest: `(hf.mul hk).add hj` is one term.

**R4 · `have h := hs.up t`** changes the **context**. A hypothesis whose type is a structure is a bundle of facts; `.up`
takes out the field named `up`, and `t` picks the time. Placeholders: `(p : ℝ → ℝ) (t : ℝ)`, and `hs : Clock p`, a
structure with a field `up : ∀ t, HasDerivAt p 1 t`.

| Before | After |
|---|---|
| `hs : Clock p ⊢ G` | `h : HasDerivAt p 1 t ⊢ G` |

**R5 · `have h := hf.mul hk`** changes the **context**: the product rule. Placeholders: `(f k : ℝ → ℝ) (a b t : ℝ)`.

| Before | After |
|---|---|
| `hf : HasDerivAt f a t, hk : HasDerivAt k b t ⊢ G` | `h : HasDerivAt (f * k) (a * k t + f t * b) t ⊢ G` |

**R6 · `have h := hf.add hk`** changes the **context**: the derivative of a sum. Placeholders as in R5.

| Before | After |
|---|---|
| `hf : HasDerivAt f a t, hk : HasDerivAt k b t ⊢ G` | `h : HasDerivAt (f + k) (a + b) t ⊢ G` |

### Comparing two derivatives

**R7 · `refine h.congr_deriv ?_`** changes the **goal**. The rules give the derivative in their own form, not in the form
of your goal. This lemma accepts `h` for the goal if the two derivatives are equal, and that equation is the new
goal. The functions may be written differently (`f * k` and `fun s => f s * k s`), because they are equal by
unfolding. Placeholders: `(f : ℝ → ℝ) (a b t : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f a t ⊢ HasDerivAt f b t` | `⊢ a = b` |

**R8 · `simp only [mean]`** changes the **goal**: a defined name becomes its body. Placeholders: `mean f t`, defined in the
guide as `(f t + f 0) / 2`.

| Before | After |
|---|---|
| `⊢ P (mean f t)` | `⊢ P ((f t + f 0) / 2)` |

**R9 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/` is left. It needs the
denominator's `≠ 0` fact in the context. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `hc : c ≠ 0 ⊢ a / c = b` | `⊢ a = c * b` |

**R10 · `ring`** **closes** an equation that holds in every commutative ring. `f t`, `vx t` or a closed definition is an
unknown for it. It also computes `↑2` and `2 - 1`, so the output of R11 needs no cleaning. It uses no hypotheses.

| Before |
|---|
| `⊢ ↑2 * f t ^ (2 - 1) * a = a * f t + f t * a` |

**W2: a quotient behind a name.** `share p q t` is defined as `(1 - p t) / (p t + q t)`, and `hq` says that the
denominator is never 0. Name the instance first (`have hqt := hq t`), then R8, then R9:

```lean-goal
⊢ p t * share p q t + q t * share p q t = 1 - p t
⊢ p t * ((1 - p t) / (p t + q t)) + q t * ((1 - p t) / (p t + q t)) = 1 - p t
```

Here `field_simp` finishes by itself. On a longer equation it stops at one without `/`, and `ring` closes that.

---

## Part 3 · `length_deriv` (milestone 3)

Statement: `x² + y²` has derivative `2 * (x * vx + y * vy)`. Use R4 and R6 again, and one new rule.

**R11 · `have h := hf.pow 2`** changes the **context**: the derivative of a square. Placeholders: `(f : ℝ → ℝ) (a t : ℝ)`.

| Before | After |
|---|---|
| `hf : HasDerivAt f a t ⊢ G` | `h : HasDerivAt (f ^ 2) (↑2 * f t ^ (2 - 1) * a) t ⊢ G` |

**W1: a derivative in the form you want.** The goal has `10 * a * f t`; R11 and R13 give another form. R7 leaves the
comparison, and R10 closes it:

```lean-goal
⊢ HasDerivAt (fun r => 5 * f r ^ 2) (10 * a * f t) t
⊢ 5 * (↑2 * f t ^ (2 - 1) * a) = 10 * a * f t
```

---

## Part 4 · `energy_deriv` (milestone 4)

Statement: the energy has derivative `lam * (x * vx + y * vy)`. This is the rod's force times the velocity, the power
of the rod. The part from gravity cancels. Use R4, R6, R11 and two rules for constants.

**R12 · `have h := hf.div_const c`** changes the **context**: the derivative of `f / c`. Placeholders:
`(f : ℝ → ℝ) (a c t : ℝ)`.

| Before | After |
|---|---|
| `hf : HasDerivAt f a t ⊢ G` | `h : HasDerivAt (fun x => f x / c) (a / c) t ⊢ G` |

**R13 · `have h := hf.const_mul c`** changes the **context**: the derivative of `c * f`. Placeholders as in R12.

| Before | After |
|---|---|
| `hf : HasDerivAt f a t ⊢ G` | `h : HasDerivAt (fun y => c * f y) (c * a) t ⊢ G` |

---

## Part 5 · `pendulum_invariants`

Statement: at every time (a) `x² + y² = L²`, (b) `x * vx + y * vy = 0`, (c) the energy equals its value at time 0.
The milestones give three derivatives. Decide which claim you can prove without the other two, and start there.

**R14 · `exact h.trans h'`** **closes** the goal `a = c`. It joins two equations that share the middle term. Use it for
"value at `t` = value at 0" followed by "value at 0 = the given number". Placeholders: `(a b c : ℝ)`.

| Before |
|---|
| `h : a = b, h' : b = c ⊢ a = c` |

**R15 · `refine ⟨fun t => ?_, hB, fun t => ?_⟩`** changes the **goal list**. The second part is closed by the fact `hB` you
already have; `fun t => ?_` also introduces `t` in the other two. Placeholders: `(A B C : ℝ → Prop)`.

| Before | After |
|---|---|
| `hB : ∀ (t : ℝ), B t ⊢ (∀ (t : ℝ), A t) ∧ (∀ (t : ℝ), B t) ∧ ∀ (t : ℝ), C t` | `t : ℝ ⊢ A t`, `t : ℝ ⊢ C t` |

**R16 · `rw [hc s]`, then `rw [mul_zero]`** changes the **goal**: a factor known to be 0 removes the whole product
(`mul_zero : a * 0 = 0`). Placeholders: `(c : ℝ → ℝ) (a s : ℝ)`.

| Before | After `rw [hc s]` | After `rw [mul_zero]` |
|---|---|---|
| `hc : ∀ (s : ℝ), c s = 0 ⊢ P (a * c s)` | `⊢ P (a * 0)` | `⊢ P 0` |

**W3: a derivative that is 0 only because of another fact.** `f` has derivative `3 * c s`, and `hc` says that `c` is 0
everywhere. R7, then R16; `rw` closes `0 = 0` by itself:

```lean-goal
⊢ HasDerivAt f 0 s
⊢ 3 * c s = 0
⊢ 3 * 0 = 0
```

---

## Traps

- **A value at one time is not enough.** `hvel` speaks about time 0 only. A derivative must be 0 at *every* time before
  milestone 1 applies, so state each helper fact with `∀ s`.
- **`apply is_const_of_deriv_eq_zero` on `f t ^ 2 + k t = f 0 ^ 2 + k 0`** fails with "could not unify": Lean does not
  guess the function. Prove `hd : ∀ s, HasDerivAt (fun r => …) 0 s` first. Then `const_of_deriv_zero hd t` works,
  because `hd` names the function.
- **`exact h` when the derivative has another form** gives "Type mismatch". Use R7.
- **`convert h using 1` in place of R7** leaves four goals, two of them about how `ℝ` is an additive group and a
  module over itself. R7 leaves one equation.
- **`field_simp` without the instance.** It does not use `hq : ∀ t, p t + q t ≠ 0`; it needs `hq t` as its own
  hypothesis. Without it, `ring` then fails with `(p t + q t)⁻¹` in the goal.
- **`field_simp` before `simp only [share]`** sees no `/`: the quotient is still behind the name.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `f a = f b` from a zero derivative | `apply is_const_of_deriv_eq_zero` | R1 |
| differentiable, from `HasDerivAt` | `h.differentiableAt` | R2 |
| `deriv f t = a`, from `HasDerivAt` | `h.deriv` | R3 |
| one equation of motion | `hm.dx t`, `hm.dvx t`, … | R4 |
| derivative of `f * k`, `f + k` | `hf.mul hk`, `hf.add hk` | R5, R6 |
| derivative of `f ^ 2`, `f / c`, `c * f` | `hf.pow 2`, `hf.div_const c`, `hf.const_mul c` | R11, R12, R13 |
| right function, other derivative | `refine h.congr_deriv ?_` | R7 |
| open a definition | `simp only [name]` | R8 |
| cancel a denominator | `have h0 := hp t`, then `field_simp` | R9 |
| close an algebraic identity | `ring` | R10 |
| join two equations | `h.trans h'` | R14 |
| split three `∀` claims, one known | `refine ⟨fun t => ?_, hB, fun t => ?_⟩` | R15 |
| a factor is 0 | `rw [hc s, mul_zero]` | R16 |
