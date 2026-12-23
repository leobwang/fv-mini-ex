# H218 · Workspace and closed-form inverse kinematics of a 2-link planar arm: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). The arm is the one of M373, but nothing from that problem is
needed. **New here:** complex numbers in polar form (`Complex.arg`, `Complex.exp`, the norm `‖z‖`),
`Real.arccos`, and moving between a pair of reals and one complex number.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, `P : ℂ → Prop`, or `P : ℝ → ℝ → Prop` when an entry shows
  two rewrites at once). The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- An entry that adds a hypothesis leaves the goal alone, so the goal is an arbitrary `G : Prop`.
- Placeholders are written as Lean binders. They are real numbers unless the entry says `ℂ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `(fk l1 l2 θ1 θ2).1`, `.2` | the first and second component of the pair: the tip's x and y |
| `↑x` | the real number `x` cast into `ℂ` |
| `↑x + ↑y * Complex.I` | the plane point `(x, y)` as a complex number |
| `z.re`, `z.im` | real and imaginary part of `z`, both real numbers |
| `z.arg` | `Complex.arg z`: the angle of `z` in `(-π, π]`; `arg 0 = 0` |
| `‖z‖` | the length of `z`, a real number |
| `Complex.exp (↑a * Complex.I)` | `e^(ia) = cos a + i sin a`: length 1, angle `a`. Multiplying by it rotates by `a` |
| `Real.arccos t` | the angle in `[0, π]` whose cosine is `t`, when `-1 ≤ t ≤ 1` |
| `elbow l1 l2 x y`, `shoulder l1 l2 x y` | the two joint angles computed from the target `(x, y)` |

---

## Part 1 · `fk_sq` (milestone 1)

Statement: `x² + y² = l1² + l2² + 2 l1 l2 cos θ2` for the tip `(x, y)`. This is the law of cosines, and `θ1` does
not occur on the right.

**R1 · `rw [← Real.cos_sub]`** changes the **goal**. The lemma is
`cos (x - y) = cos x * cos y + sin x * sin y`, and `←` uses it right to left. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.cos x * Real.cos y + Real.sin x * Real.sin y)` | `⊢ P (Real.cos (x - y))` |

**R2 · `rw [add_sub_cancel_left]`** changes the **goal**. The lemma is `a + b - a = b`.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a + b - a)` | `⊢ P b` |

**R3 · `simp only [D]`** changes the **goal**: it unfolds a definition that returns a pair and picks the component.
Placeholders: `D` defined by `def D (a b : ℝ) : ℝ × ℝ := (a + b, a * b)`.

| Before | After |
|---|---|
| `⊢ P (D a b).2` | `⊢ P (a * b)` |

**R4 · `Real.sin_sq_add_cos_sq x`** is a proof of the Pythagorean identity for the angle `x`. The table shows
what it says by adding it to the **context**; in R5 you pass it directly. `x` may be any term, such as a sum of
angles. Placeholders: `(x : ℝ)`.

| Before | After `have h := Real.sin_sq_add_cos_sq x` |
|---|---|
| `⊢ G` | `h : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 ⊢ G` |

**R5 · `linear_combination c * h₁ + d * h₂`** **closes** an equation. For `h₁ : p = q`, `h₂ : r = s` and a goal
`u = v`, it checks with `ring` that `u - v` equals `c * (p - q) + d * (r - s)`. You supply the multiples `c`, `d`,
which may be any expressions. Placeholders: `(u p q r s c d : ℝ)`. A goal it closes:

```lean-goal
⊢ u + c * p + d * r = u + c * q + d * s
```

### Worked combination (W1: a chord)

The squared distance between the points at angle `a` on a circle of radius `r` and at angle `b` on the unit
circle. After `rw [Real.cos_sub]`:

```lean-goal
⊢ (r * Real.cos a - Real.cos b) ^ 2 + (r * Real.sin a - Real.sin b) ^ 2 = r ^ 2 + 1 - 2 * r * (Real.cos a * Real.cos b + Real.sin a * Real.sin b)
```

Multiply out on paper: the mixed products cancel, and left minus right is
`r² (sin² a + cos² a - 1) + (sin² b + cos² b - 1)`. So the multiples are `r ^ 2` and `1`.

---

## Part 2 · `workspace`

Statement: `(l1 - l2)² ≤ x² + y² ≤ (l1 + l2)²` for the tip `(x, y)`, whatever the joint angles are.

**R6 · `mul_pos ha hb`** changes the **context**: it adds that a product of positive numbers is positive. `*`
groups to the left, so for `0 < a * b * c` nest it: `mul_pos (mul_pos ha hb) hc`. `two_pos` proves `0 < 2`.
Placeholders: `(a b : ℝ)`.

| Before | After `have h := mul_pos ha hb` |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ G` | `h : 0 < a * b ⊢ G` |

**R7 · `Real.neg_one_le_cos x`, `Real.cos_le_one x`** change the **context**: they add the two bounds on a cosine.
Placeholders: `(x : ℝ)`.

| Before | After `have h₁ := Real.neg_one_le_cos x` | After `have h₂ := Real.cos_le_one x` |
|---|---|---|
| `⊢ G` | `h₁ : -1 ≤ Real.cos x ⊢ G` | `h₂ : Real.cos x ≤ 1 ⊢ G` |

**R8 · `linarith`** **closes** a goal `≤`, `<` or `=` that follows from the hypotheses by adding them up, each
times a number. It never multiplies two hypotheses. It does multiply out squares such as `(a - b) ^ 2`, and then
treats `a ^ 2` and `a * b` as unknowns. Placeholders: `(a b c d : ℝ)`. With `h₁ : a ≤ b` and `h₂ : b + c ≤ d` in
the context, it closes:

```lean-goal
⊢ a + c ≤ d
```

**R9 · `nlinarith [e]`** **closes** an inequality over `ℝ`. It is `linarith` (R8) that also multiplies the facts
it knows in pairs: the hypotheses, the terms in `[…]` and the negated goal. Put the two factors you would multiply
on paper in its reach. Placeholders: `(k c : ℝ) (hk : 0 < k) (hc : c ≤ 1)`. A goal it closes:

```lean-goal
⊢ k * c ≤ k
```

### Worked combination (W2)

With `h : 0 < m * k` in the context, `nlinarith [Real.neg_one_le_cos a]` closes this goal, because right minus
left is `m * k * (1 + cos a)`. Without `h` it would need a product of three facts.

```lean-goal
⊢ m ^ 2 - m * k ≤ m ^ 2 + m * k * Real.cos a
```

---

## Part 3 · `fk_complex` (milestone 2)

Statement: `x + y i = e^(iθ1) * (l1 + l2 * e^(iθ2))` for the tip `(x, y)`. The bracket is the tip at `θ1 = 0`.

**R10 · `refine Complex.ext ?_ ?_`** changes the **goal list**: an equation in `ℂ` becomes two equations in `ℝ`.
Placeholders: `(z w : ℂ)`.

| Before | After |
|---|---|
| `⊢ z = w` | `⊢ z.re = w.re`, `⊢ z.im = w.im` |

**R11 · `simp`** changes the **goal**: `.re` and `.im` of sums, products and casts become real expressions, and the
two parts of `e^(ia)` become `cos a` and `sin a`. It needs no lemma names: `Complex.add_re`, `Complex.mul_re`,
`Complex.ofReal_re`, `Complex.exp_ofReal_mul_I_re` and their `im` versions are all marked for `simp`.
Placeholders: `(a b : ℝ) (z : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (↑a + ↑b * z).re (↑a + ↑b * z).im` | `⊢ P (a + b * z.re) (b * z.im)` |
| `⊢ P (Complex.exp (↑a * Complex.I)).re (Complex.exp (↑a * Complex.I)).im` | `⊢ P (Real.cos a) (Real.sin a)` |

**R12 · `rw [Real.cos_add]`, `rw [Real.sin_add]`** change the **goal**: they expand the cosine or sine of a sum.
Placeholders: `(x y : ℝ)`.

| Before | After `rw [Real.cos_add]` | After `rw [Real.sin_add]` |
|---|---|---|
| `⊢ P (Real.cos (x + y)) (Real.sin (x + y))` | `⊢ P (Real.cos x * Real.cos y - Real.sin x * Real.sin y) (Real.sin (x + y))` | `⊢ P (Real.cos x * Real.cos y - Real.sin x * Real.sin y) (Real.sin x * Real.cos y + Real.cos x * Real.sin y)` |

**R13 · `ring`** **closes** an equation that holds in every commutative ring. Sines and cosines are unknowns to
it. Placeholders: `(r a b : ℝ)`. A goal it closes:

```lean-goal
⊢ r * (Real.cos a + b) = b * r + Real.cos a * r
```

### Worked combination (W3: polar coordinates)

`polar r a b` is the pair `(r * cos (a + b), r * sin (a + b))`. The real part of `polar_complex`, after R10, after
`simp` (R11), and after `simp only [polar]`:

```lean-goal
⊢ (↑(polar r a b).1 + ↑(polar r a b).2 * Complex.I).re = (Complex.exp (↑a * Complex.I) * (↑r * Complex.exp (↑b * Complex.I))).re
⊢ (polar r a b).1 = Real.cos a * (r * Real.cos b) - Real.sin a * (r * Real.sin b)
⊢ r * Real.cos (a + b) = Real.cos a * (r * Real.cos b) - Real.sin a * (r * Real.sin b)
```

---

## Part 4 · `rotate_onto` (milestone 3)

Statement: if `‖w‖ = ‖z‖`, then `e^(i(arg z - arg w)) * w = z`.

**R14 · `rw [Complex.ofReal_sub]`** changes the **goal**: the cast of a difference becomes the difference of the
casts. Placeholders: `(a b : ℝ)`, with the goal in `ℂ`.

| Before | After |
|---|---|
| `⊢ P ↑(a - b)` | `⊢ P (↑a - ↑b)` |

**R15 · `rw [sub_mul]`** changes the **goal**. The lemma is `(a - b) * c = a * c - b * c`.
Placeholders: `(a b c : ℂ)`.

| Before | After |
|---|---|
| `⊢ P ((a - b) * c)` | `⊢ P (a * c - b * c)` |

**R16 · `rw [Complex.norm_mul_exp_arg_mul_I]`** changes the **goal**: length times direction is the number
itself. It holds for `z = 0` too. Used backwards, `← Complex.norm_mul_exp_arg_mul_I z`, it puts `z` in polar form;
then name `z`. Placeholders: `(z : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (↑‖z‖ * Complex.exp (↑z.arg * Complex.I))` | `⊢ P z` |

**R17 · `nth_rewrite n [h]`** changes the **goal**: it rewrites only the `n`-th copy of the left side, counted from
the left, starting at 1. Placeholders: `(a b : ℂ) (h : a = b)`.

| Before | After `nth_rewrite 2 [h]` |
|---|---|
| `⊢ P a a` | `⊢ P a b` |

**R18 · `rw [mul_left_comm]`** changes the **goal**. The lemma is `a * (b * c) = b * (a * c)`.
Placeholders: `(a b c : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (a * (b * c))` | `⊢ P (b * (a * c))` |

**R19 · `rw [← Complex.exp_add]`** changes the **goal**: a product of two exponentials becomes one exponential of
the sum. The two must stand next to each other. Placeholders: `(u v : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (Complex.exp u * Complex.exp v)` | `⊢ P (Complex.exp (u + v))` |

**R20 · `rw [sub_add_cancel]`** changes the **goal**. The lemma is `a - b + b = a`. Placeholders: `(a b : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (a - b + b)` | `⊢ P a` |

### Worked combination (W4: turning a number back onto the positive real axis)

Rotating `z` by `0 - arg z` leaves its length. The states after R14 and R15, then R17, R18, R19 and R20:

```lean-goal
⊢ Complex.exp (↑0 * Complex.I - ↑z.arg * Complex.I) * z = ↑‖z‖
⊢ Complex.exp (↑0 * Complex.I - ↑z.arg * Complex.I) * (↑‖z‖ * Complex.exp (↑z.arg * Complex.I)) = ↑‖z‖
⊢ ↑‖z‖ * (Complex.exp (↑0 * Complex.I - ↑z.arg * Complex.I) * Complex.exp (↑z.arg * Complex.I)) = ↑‖z‖
⊢ ↑‖z‖ * Complex.exp (↑0 * Complex.I - ↑z.arg * Complex.I + ↑z.arg * Complex.I) = ↑‖z‖
⊢ ↑‖z‖ * Complex.exp (↑0 * Complex.I) = ↑‖z‖
```

---

## Part 5 · `cos_elbow` (milestone 4)

Statement: for a target in the ring, `2 l1 l2 cos (elbow l1 l2 x y) = x² + y² - l1² - l2²`. Outside the ring this is
false: there the fraction is not a cosine, and `Real.arccos` returns `0` or `π`.

**R21 · `rw [Real.cos_arccos]`** changes the **goal list**. The lemma is `-1 ≤ t → t ≤ 1 → cos (arccos t) = t`, so
the goal is rewritten and two side goals are added. Placeholders: `(t : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.cos (Real.arccos t))` | `⊢ P t`, `⊢ -1 ≤ t`, `⊢ t ≤ 1` |

**R22 · `field_simp`** clears denominators in the **goal**, and **closes** it when nothing else is left to do. It
needs to know that each denominator is not 0, and gets that from hypotheses such as `hk : 0 < k`. Placeholders:
`(k m a : ℝ) (hk : 0 < k) (hm : 0 < m)`. A goal it closes:

```lean-goal
⊢ k * m * (a / (k * m)) = a
```

**R23 · `rw [le_div_iff₀ hk]`, `rw [div_le_iff₀ hk]`** change the **goal**: a positive denominator moves to the
other side of `≤`. The first is for a fraction on the right, the second for one on the left. Placeholders:
`(a b k : ℝ) (hk : 0 < k)`.

| Lemma | Before | After |
|---|---|---|
| `le_div_iff₀ hk` | `⊢ a ≤ b / k` | `⊢ a * k ≤ b` |
| `div_le_iff₀ hk` | `⊢ b / k ≤ a` | `⊢ b ≤ a * k` |

### Worked combination (W5)

The goal, then the three goals after R21. `field_simp` closes the first. For each of the others use R23, then
`linarith` (R8), which finds `h₁ : 0 ≤ a + k` or `h₂ : a ≤ k` in the context:

```lean-goal
⊢ k * Real.cos (Real.arccos (a / k)) = a
⊢ k * (a / k) = a
⊢ -1 ≤ a / k
⊢ a / k ≤ 1
⊢ -1 * k ≤ a
⊢ a ≤ 1 * k
```

---

## Part 6 · `norm_reach` (milestone 5)

Statement: `‖l1 + l2 * e^(i·elbow)‖ = ‖x + y i‖` for a target in the ring.

**R24 · `rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]`** changes the **goal**: two lengths are equal when their
squares are. The lemma is `0 ≤ a → 0 ≤ b → (a ^ 2 = b ^ 2 ↔ a = b)`, and `norm_nonneg z : 0 ≤ ‖z‖` gives both
hypotheses. Placeholders: `(z w : ℂ)`.

| Before | After |
|---|---|
| `⊢ ‖z‖ = ‖w‖` | `⊢ ‖z‖ ^ 2 = ‖w‖ ^ 2` |

**R25 · `rw [Complex.sq_norm]`, then `rw [Complex.normSq_apply]`** change the **goal**: a squared length becomes
real coordinates. `Complex.normSq z` is the library's name for the squared length. One `rw` handles one `z`, so
repeat it for the other side. Placeholders: `(z : ℂ)`.

| Before | After `rw [Complex.sq_norm]` | After `rw [Complex.normSq_apply]` |
|---|---|---|
| `⊢ P (‖z‖ ^ 2)` | `⊢ P (Complex.normSq z)` | `⊢ P (z.re * z.re + z.im * z.im)` |

### Worked combination (W6)

Given `h : c ^ 2 + s ^ 2 = r ^ 2`, the numbers `c + s i` and `r * e^(ia)` are equally long. The goal, after R24, and
after R25 and `simp` (R11):

```lean-goal
⊢ ‖↑c + ↑s * Complex.I‖ = ‖↑r * Complex.exp (↑a * Complex.I)‖
⊢ ‖↑c + ↑s * Complex.I‖ ^ 2 = ‖↑r * Complex.exp (↑a * Complex.I)‖ ^ 2
⊢ c * c + s * s = r * Real.cos a * (r * Real.cos a) + r * Real.sin a * (r * Real.sin a)
```

`linear_combination h - r ^ 2 * Real.sin_sq_add_cos_sq a` closes it (R5): `h` comes from the context, the other
fact is R4. The sign is `-` because the `sin²`, `cos²` terms stand on the right.

---

## Part 7 · `fk_ik`

Statement: for a target `(x, y)` in the ring, `fk` at the two computed angles is `(x, y)`.

**R26 · `h₁.trans h₂`** changes the **context**: it chains two equations. The middle terms may differ by unfolding
a definition, and Lean checks that by itself. Placeholders: `(a b c : ℂ)`.

| Before | After `have h := h₁.trans h₂` |
|---|---|
| `h₁ : a = b, h₂ : b = c ⊢ G` | `h : a = c ⊢ G` |

**R27 · `refine Prod.ext ?_ ?_`** changes the **goal list**: an equation between pairs becomes one equation per
component. Placeholders: `(p q : ℝ × ℝ)`.

| Before | After |
|---|---|
| `⊢ p = q` | `⊢ p.1 = q.1`, `⊢ p.2 = q.2` |

To prove such a component from a complex equation, take the real part of both sides with `congrArg Complex.re h`
and let `simp` evaluate it. The table shows the two steps in the **context**. In one line, as a closing step:
`simpa using congrArg Complex.re h`. Use `Complex.im` for the second component.

| Before | After `have hr := congrArg Complex.re h` | After `simp at hr` |
|---|---|---|
| `h : ↑a + ↑b * Complex.I = ↑c + ↑d * Complex.I ⊢ G` | `hr : (↑a + ↑b * Complex.I).re = (↑c + ↑d * Complex.I).re ⊢ G` | `hr : a = c ⊢ G` |

### Worked combination (W7: polar coordinates of a point)

`heading x y` is `arg (x + y i)`, and `polar` is from W3. The proof applies `polar_complex` at the angle
`heading x y` and chains it with R16, which speaks about `arg (x + y i)`: `.trans` unfolds `heading`. Then R27:

```lean-goal
⊢ polar ‖↑x + ↑y * Complex.I‖ 0 (heading x y) = (x, y)
⊢ (polar ‖↑x + ↑y * Complex.I‖ 0 (heading x y)).1 = (x, y).1
⊢ (polar ‖↑x + ↑y * Complex.I‖ 0 (heading x y)).2 = (x, y).2
```

---

## Traps

- Replace `sorry` with `by …` on its own line, and leave the `-- END SPEC` line alone. A `by` typed on that line
  becomes part of the comment. The milestones already end in `:= by`; there, replace only `sorry`.
- In `fk_complex`, do not give `fk` to `simp`. With `fk` open, `simp` turns the cast of `Real.cos θ1` into
  `(Complex.cos ↑θ1).re`, and `ring` does not know that this is `Real.cos θ1`. Run `simp` first, `simp only [fk]`
  second.
- In `rotate_onto`, plain `rw [← Complex.norm_mul_exp_arg_mul_I w]` also rewrites the `w` inside `arg w`. Use
  `nth_rewrite 2`.
- `Complex.abs_mul_exp_arg_mul_I` from older Mathlib versions does not exist. Lengths are written `‖z‖`.
- When a `have` states a complex fact, make sure it lives in `ℂ`: write `(x + y * Complex.I : ℂ)`.
- `linear_combination` reporting `ring failed` means that a multiple is wrong. The goal in the message is what is
  still left over.
- The target `(0, 0)` is in the ring when `l1 = l2`. Then both args are `arg 0 = 0`, and no case split is needed.
- Names `θ1`, `h₁`, `₀` are typed `\theta1`, `h\1`, `\0`; `‖` is `\norm`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `cos x cos y + sin x sin y → cos (x - y)` | `rw [← Real.cos_sub]` | R1 |
| `a + b - a → b` / `a - b + b → a` | `rw [add_sub_cancel_left]` / `rw [sub_add_cancel]` | R2, R20 |
| component of a pair-valued definition | `simp only [D]` | R3 |
| algebra that also needs `sin² + cos² = 1` or a fact `h` | `linear_combination c * Real.sin_sq_add_cos_sq x + h` | R4, R5 |
| `0 < a * b` | `mul_pos ha hb` | R6 |
| bounds on a cosine | `Real.neg_one_le_cos x`, `Real.cos_le_one x` | R7 |
| inequality or equation that is a sum of hypotheses | `linarith` | R8 |
| inequality with products | `nlinarith [facts]` | R9 |
| complex equation → two real ones | `refine Complex.ext ?_ ?_` | R10 |
| evaluate `.re`, `.im`, also of `e^(ia)` | `simp` | R11 |
| expand `cos (x + y)` / `sin (x + y)` | `rw [Real.cos_add]` / `rw [Real.sin_add]` | R12 |
| algebra with sines and cosines as unknowns | `ring` | R13 |
| `↑(a - b) → ↑a - ↑b` / `(a - b) * c → a * c - b * c` | `rw [Complex.ofReal_sub]` / `rw [sub_mul]` | R14, R15 |
| `‖z‖ * e^(i arg z) ↔ z` | `rw [Complex.norm_mul_exp_arg_mul_I]`, or with `←` | R16 |
| rewrite only one copy | `nth_rewrite 2 [h]` | R17 |
| `a * (b * c) → b * (a * c)` | `rw [mul_left_comm]` | R18 |
| `e^u * e^v → e^(u + v)` | `rw [← Complex.exp_add]` | R19 |
| `cos (arccos t) → t` | `rw [Real.cos_arccos]`, two side goals | R21 |
| cancel a denominator | `field_simp` | R22 |
| `a ≤ b / k` / `b / k ≤ a` | `rw [le_div_iff₀ hk]` / `rw [div_le_iff₀ hk]` | R23 |
| `‖z‖ = ‖w‖` → squares → coordinates | `rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]`, then `Complex.sq_norm`, `Complex.normSq_apply` | R24, R25 |
| chain `a = b` and `b = c` | `h₁.trans h₂` | R26 |
| pair equation → components | `refine Prod.ext ?_ ?_` | R27 |
| real part of a complex equation | `simpa using congrArg Complex.re h` | R27 |
| see the state | infoview | |
