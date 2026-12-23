# M373 · Velocity kinematics and singularities of a planar 2R arm: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's derivative predicate `HasDerivAt`
and its calculus rules, determinants of 2×2 literals, the angle-addition formulas, and
`linear_combination`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : Prop → Prop` in R15 and R16). The step changes only
  the part inside `P (…)`, wherever it sits in a larger goal.
- An entry that adds a hypothesis leaves the goal alone, so the goal is an arbitrary `G : Prop`.
- Placeholders are written as Lean binders. Functions are `f g : ℝ → ℝ`, all other letters are real numbers
  unless the entry says otherwise.
- With `open Matrix` (the exercise has it) you can drop the prefix: `det_fin_two_of` is
  `Matrix.det_fin_two_of`.

## Reading the goals

| You see | It means |
|---|---|
| `HasDerivAt f a t` | the function `f` has derivative `a` at the point `t`; `a` is a number, not a function |
| `(fk l1 l2 θ1 θ2).1`, `.2` | the first and second component of the pair: the tip's x and y |
| `θ1 t` in (a), `θ1` in (b), (c) | in (a) `θ1` is a curve and `θ1 t` its angle at time `t`; in (b) and (c) `θ1` is the angle |
| `(θ1 + θ2) t` | the function `θ1 + θ2` at `t`; equal to `θ1 t + θ2 t` by R7, but different text |
| `(fun y => u y) + fun y => v y` | the sum of two functions, as R2 leaves it |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d` |
| `M i j` | the entry in row `i`, column `j`, counted from 0 |
| `jac l1 l2 θ1 θ2` | the claimed Jacobian of `fk`: the matrix of partial derivatives of x (row 0) and y (row 1) with respect to `θ1` (column 0) and `θ2` (column 1) |
| `M.det` | the determinant |
| `-l1 * x` | `(-l1) * x` |
| `¬l1 * l2 = 0` | `¬(l1 * l2 = 0)`, the same as `l1 * l2 ≠ 0` |

---

## Part 1 · `hasDerivAt_fk`

Statement: if the joint angles have derivatives `ω1`, `ω2` at `t`, then the tip's x has derivative
`J 0 0 * ω1 + J 0 1 * ω2` and its y has derivative `J 1 0 * ω1 + J 1 1 * ω2`, where `J` is `jac` at the angles
`θ1 t`, `θ2 t`. In robot terms: the Jacobian takes the joint velocities `(ω1, ω2)` to the velocity of the tip.

### Building a derivative

You build the derivative as a fact, from the inside of the formula outwards. Each rule takes a
`HasDerivAt` fact and returns a new one, so the calls chain with dots: `hf.cos.const_mul c`.

**R1 · `have h := e`** changes the **context**: it adds `h`. You write no type, because Lean reads it off the
term `e`. The goal stays the same. Placeholders: `(T G : Prop) (e : T)`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `hf.add hg`** (lemma `HasDerivAt.add`), used with R1, changes the **context**: it adds the derivative of a
sum. The new function is written `f + g`, a sum of functions. Placeholders: `(f g : ℝ → ℝ) (a b t : ℝ)`.

| Before | After `have h := hf.add hg` |
|---|---|
| `hf : HasDerivAt f a t, hg : HasDerivAt g b t ⊢ G` | `h : HasDerivAt (f + g) (a + b) t ⊢ G` |

**R3 · `hf.cos`** (lemma `HasDerivAt.cos`) changes the **context**: it adds the derivative of the cosine of `f`.
The chain rule is built in: `a` is the derivative of the inner function. Placeholders:
`(f : ℝ → ℝ) (a t : ℝ)`.

| Before | After `have h := hf.cos` |
|---|---|
| `hf : HasDerivAt f a t ⊢ G` | `h : HasDerivAt (fun x => Real.cos (f x)) (-Real.sin (f t) * a) t ⊢ G` |

**R4 · `hf.const_mul c`** (lemma `HasDerivAt.const_mul`) changes the **context**: it adds the derivative of `f`
times a constant on the left. Placeholders: `(c : ℝ) (f : ℝ → ℝ) (a t : ℝ)`.

| Before | After `have h := hf.const_mul c` |
|---|---|
| `hf : HasDerivAt f a t ⊢ G` | `h : HasDerivAt (fun y => c * f y) (c * a) t ⊢ G` |

**R5 · `hf.sin`** (lemma `HasDerivAt.sin`) changes the **context**: it adds the derivative of the sine of `f`.
Placeholders: `(f : ℝ → ℝ) (a t : ℝ)`.

| Before | After `have h := hf.sin` |
|---|---|
| `hf : HasDerivAt f a t ⊢ G` | `h : HasDerivAt (fun x => Real.sin (f x)) (Real.cos (f t) * a) t ⊢ G` |

**R6 · `refine h.congr_deriv ?_`** (lemma `HasDerivAt.congr_deriv`) changes the **goal**: a derivative claim
becomes an equation between two numbers, "the derivative I have = the derivative I want". The two functions
must agree once definitions are unfolded, and Lean checks that by itself. Placeholders:
`(f : ℝ → ℝ) (a b t : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f a t ⊢ HasDerivAt f b t` | `⊢ a = b` |

### Evaluating, then finishing with algebra

`simp` with the name of your matrix does R7 and R8 in one step. It may also move minus signs around, which is
harmless, because R9 follows.

**R7 · `Pi.add_apply`** changes the **goal**: the sum of two functions, evaluated at a point, becomes the sum of
the two values. Placeholders: `(f g : ℝ → ℝ) (t : ℝ)`.

| Before | After `rw [Pi.add_apply]` |
|---|---|
| `⊢ P ((f + g) t)` | `⊢ P (f t + g t)` |

**R8 · `simp [N]`** changes the **goal**: it unfolds the matrix `N` and reads off the entry. Placeholders:
`N` defined by `def N (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 2; 3, a + 1]`.

| Before | After |
|---|---|
| `⊢ P (N a 1 0)` | `⊢ P 3` |

**R9 · `ring`** **closes** an equation that holds in every commutative ring. It treats `Real.sin a` and
`Real.cos a` as unknowns, so it can reorder, expand and collect them, but it does not know
`sin² + cos² = 1`. Placeholders: `(r a w : ℝ)`. A goal it closes:

```lean-goal
⊢ r * (-Real.sin a * w) = -r * Real.sin a * w
```

### Worked combinations (W1, W2)

**W1: a link on a moving cart.** `cart r p φ` is the pair `(p + r * cos φ, r * sin φ)`. The fact is built as
`hp.add (hφ.cos.const_mul r)`. R6 then turns the claim about `(cart …).1` into an equation, with no need to
unfold `cart` first, and `ring` closes it:

```lean-goal
⊢ HasDerivAt (fun s => (cart r (p s) (φ s)).1) (v - r * w * Real.sin (φ t)) t
⊢ v + r * (-Real.sin (φ t) * w) = v - r * w * Real.sin (φ t)
```

**W2: a sum of functions inside a cosine.** After R6 the left side has `(f + g) t` and the right side has
`f t + g t`. `ring` fails on the first state and closes the second one, which R7 produces:

```lean-goal
⊢ -Real.sin ((f + g) t) * (a + b) = -(a + b) * Real.sin (f t + g t)
⊢ -Real.sin (f t + g t) * (a + b) = -(a + b) * Real.sin (f t + g t)
```

---

## Part 2 · `jac_det`

Statement: `(jac l1 l2 θ1 θ2).det = l1 * l2 * Real.sin θ2`. The determinant does not depend on `θ1`: turning the
whole arm about its base changes nothing.

**R10 · `rw [det_fin_two_of]`** changes the **goal**: the determinant of a 2×2 literal becomes `a * d - b * c`.
The matrix must be visible as `!![…]`, so unfold its name first (`rw [jac]`). Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ P !![a, b; c, d].det` | `⊢ P (a * d - b * c)` |

**R11 · `rw [Real.sin_add]`** changes the **goal**: every copy of the sine of this sum is expanded.
Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.sin (x + y))` | `⊢ P (Real.sin x * Real.cos y + Real.cos x * Real.sin y)` |

**R12 · `rw [Real.cos_add]`** changes the **goal**: every copy of the cosine of this sum is expanded.
Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.cos (x + y))` | `⊢ P (Real.cos x * Real.cos y - Real.sin x * Real.sin y)` |

**R13 · `Real.sin_sq_add_cos_sq x`** is a proof of the Pythagorean identity for the angle `x`. The table shows
what it says by adding it to the **context**; in R14 you pass it directly. Placeholders: `(x : ℝ)`.

| Before | After `have h := Real.sin_sq_add_cos_sq x` |
|---|---|
| `⊢ G` | `h : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 ⊢ G` |

**R14 · `linear_combination c * h`** **closes** an equation. For `h : p = q` and a goal `u = v`, it checks with
`ring` that `u - v - c * (p - q) = 0`. You supply the multiple `c`, which may be any expression, and `h` may be a
term such as R13. Placeholders: `(u p q c : ℝ) (h : p = q)`. A goal it closes:

```lean-goal
⊢ u + c * p = u + c * q
```

### Worked combination (W3: finding the multiple)

`polar r a` is the matrix `!![cos a, -r * sin a; sin a, r * cos a]`, with determinant `r`. After R10:

```lean-goal
⊢ Real.cos a * (r * Real.cos a) - -r * Real.sin a * Real.sin a = r
```

Left minus right is `r * (sin² a + cos² a - 1)`, so `linear_combination r * Real.sin_sq_add_cos_sq a` closes it.
With an angle sum, expand first (R11, R12). The second example in the guide proves
`cos (x + y) * cos x + sin (x + y) * sin x = cos y`. After the two `rw`s:

```lean-goal
⊢ (Real.cos x * Real.cos y - Real.sin x * Real.sin y) * Real.cos x + (Real.sin x * Real.cos y + Real.cos x * Real.sin y) * Real.sin x = Real.cos y
```

Multiply out on paper. The `sin y` terms cancel, `cos y * (cos² x + sin² x)` is left, and the multiple is
`Real.cos y`. Lean can do the multiplying: `ring_nf` leaves only the terms that do not cancel. Read the multiple
off them, then replace `ring_nf` by `linear_combination`.

---

## Part 3 · `jac_singular_iff`

Statement: for `0 < l1` and `0 < l2`, `(jac l1 l2 θ1 θ2).det = 0 ↔ Real.sin θ2 = 0`. At such an angle both columns
of `jac` point along the same line, so the tip cannot move in every direction. The theorem `jac_det` above does
the work; you may use it here before you have proved it.

**R15 · `rw [mul_eq_zero]`** changes the **goal**: "a product is zero" becomes "one of its two factors is zero".
`*` groups to the left, so for `x * y * z` the factors are `x * y` and `z`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * b = 0)` | `⊢ P (a = 0 ∨ b = 0)` |

**R16 · `rw [or_iff_right hA]`** changes the **goal**: it drops the left side of an `∨` that you know is false.
Placeholders: `(A B : Prop) (hA : ¬A)`.

| Before | After |
|---|---|
| `hA : ¬A ⊢ P (A ∨ B)` | `⊢ P B` |

**R17 · `mul_pos ha hb`, then `.ne'`** change the **context**: they add that a product of positive numbers is
positive, then that it is not zero. In one term: `(mul_pos ha hb).ne'`. Placeholders: `(a b : ℝ)`.

| Before | After `have h := mul_pos ha hb` | After `have h' := h.ne'` |
|---|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ G` | `h : 0 < a * b ⊢ G` | `h' : a * b ≠ 0 ⊢ G` |

### Worked combination (W4)

`rw [mul_eq_zero]`, then `rw [or_iff_right hk.ne']` with `hk : 0 < k`. The second `rw` reaches
`x - 1 = 0 ↔ x - 1 = 0` and closes it by itself:

```lean-goal
⊢ k * (x - 1) = 0 ↔ x - 1 = 0
⊢ k = 0 ∨ x - 1 = 0 ↔ x - 1 = 0
```

---

## Traps

- Replace `sorry` with `by …` on its own line, and leave the `-- END SPEC` line alone. A `by` typed on that line
  becomes part of the comment.
- `h1.add h2` speaks about `θ1 + θ2` as a function. Its value prints as `(θ1 + θ2) t`, and `ring` treats that as
  an unknown unrelated to `θ1 t + θ2 t`. Run `simp [jac]` (or R7) before `ring`.
- `HasDerivAt` facts are not equations, so `rw [hx]` cannot use them. Change the derivative's formula with R6.
- When `linear_combination` reports `ring failed`, the multiple is wrong. The goal in the message is what is
  still left over.
- `ring` cannot finish (b) alone: it does not know `sin² + cos² = 1`.
- Names `θ1`, `ω1` are typed `\theta1`, `\omega1`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact without writing its type | `have h := e` | R1 |
| derivative of a sum | `hf.add hg` | R2 |
| derivative of `cos (f s)` / `sin (f s)` | `hf.cos` / `hf.sin` | R3, R5 |
| derivative of `c * f s` | `hf.const_mul c` | R4 |
| right function, other formula for the derivative | `refine h.congr_deriv ?_` | R6 |
| `(f + g) t → f t + g t` | `rw [Pi.add_apply]`, or `simp` | R7 |
| entry of a named matrix | `simp [N]` | R8 |
| algebra with sines and cosines as unknowns | `ring` | R9 |
| 2×2 determinant | `rw [N, det_fin_two_of]` | R10 |
| expand `sin (x + y)` / `cos (x + y)` | `rw [Real.sin_add]` / `rw [Real.cos_add]` | R11, R12 |
| algebra that also needs `sin² + cos² = 1` | `linear_combination c * Real.sin_sq_add_cos_sq x` | R13, R14 |
| `a * b = 0 → a = 0 ∨ b = 0` | `rw [mul_eq_zero]` | R15 |
| drop a false left side of `∨` | `rw [or_iff_right hA]` | R16 |
| `a * b ≠ 0` from positive factors | `(mul_pos ha hb).ne'` | R17 |
| see the state | infoview | |
