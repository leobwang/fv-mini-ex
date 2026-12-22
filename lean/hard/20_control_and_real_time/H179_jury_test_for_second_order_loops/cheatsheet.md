# H179 · Jury test for second-order loops: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** real and imaginary parts and the norm of complex
numbers, products of inequalities, the matrix-vector product `*ᵥ`, and the stability of a control loop:

- The *plant* is a cart: position and velocity. The controller commands `u = -k1 * x 0 - k2 * x 1`. Together they
  move the state from `x` to `M k1 k2 *ᵥ x` in each time step.
- `μ` is an *eigenvalue* of a matrix with *eigenvector* `v ≠ 0` when the matrix sends `v` to `μ • v`. After `k` steps
  this motion is `μ ^ k • v`, so it dies out exactly when `‖μ‖ < 1`. A loop with all eigenvalues inside the unit
  circle is called *Schur stable*.
- The *Jury test* is a pair of inequalities on the coefficients of a real quadratic. If they hold, every root is
  inside the unit circle, and no root has to be computed. The converse is also true (if every root is inside, the
  inequalities hold), but you prove only the first direction here.
- The model has no noise, no limit on the command, and an exactly known state. That eigenvalues inside the unit
  circle bring every start to 0 is a further theorem, which is not part of this exercise.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `have` or `apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G (…)` is "the rest of your goal". The step changes only the part inside `G (…)`, wherever it sits in a larger goal.
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(a b : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `‖z‖` | the absolute value of the complex number `z`, a real number |
| `z.re`, `z.im` | the real and the imaginary part of `z`, both real numbers |
| `Complex.normSq z` | `‖z‖ ^ 2`, defined as `z.re * z.re + z.im * z.im` |
| `↑a1`, `↑(k2 - 2)` | a real number cast into `ℂ` |
| `Complex.re 0`, `(-4).im` | the real part of 0, the imaginary part of -4 |
| `v : Fin 2 → ℂ` | a vector with two complex coordinates, `v 0` and `v 1` |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d` |
| `M k1 k2 *ᵥ v` | matrix times column vector |
| `μ • v` | the number `μ` times every entry of `v` |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `0 0`, `0 i` | an entry of the zero vector, so the number 0 |

---

## Part 1 · `jury_test`

Statement: if `|a0| < 1` and `|a1| < 1 + a0`, then every complex `z` with `z ^ 2 + a1 * z + a0 = 0` has `‖z‖ < 1`.
Milestones 1–3 carry the work: the two real equations behind the complex one, `normSq z = a0` for a non-real root,
and `|x| < 1` for a real root. The theorem itself chooses between the last two.

### Milestone 1: one complex equation → two real ones

**R1 · `have hr := congrArg Complex.re h`** changes the **context**: equal complex numbers have equal real parts.
Write `Complex.im` for the imaginary parts. Placeholders: `(z w : ℂ) (h : z = w) (T : Prop)`.

| Before | After |
|---|---|
| `h : z = w ⊢ T` | `hr : z.re = w.re ⊢ T` |

**R2 · `simp [pow_two] at h`** changes the **context**: the real part of an expression becomes real arithmetic.
`simp` knows the rules for sums, products and casts, such as `(z * w).re = z.re * w.re - z.im * w.im`. `pow_two`
says `a ^ 2 = a * a`, so that `z ^ 2` becomes a product. Use `at h h'` for two hypotheses.
Placeholders: `(r : ℝ) (z : ℂ) (T : Prop)`.

| Before | After |
|---|---|
| `h : (z ^ 2 + ↑r * z).re = Complex.re 0 ⊢ T` | `h : z.re * z.re - z.im * z.im + r * z.re = 0 ⊢ T` |

**R3 · `linarith`** **closes** a goal that follows from the hypotheses by adding them and multiplying them by numbers. It
first multiplies everything out and then treats each product, such as `a * b`, as one unknown. So it also closes a goal that is
a hypothesis written differently. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : a * b + b * a + c * b = 0 ⊢ b * (2 * a + c) = 0` | no goals |

### Milestone 2: a non-real root

**R4 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: it replaces `h : A ∧ B` by its two parts. `h` can also be a
theorem with its arguments, `obtain ⟨ha, hb⟩ := my_theorem hz`. Write `-` for a part you do not need. Placeholders:
`(A B T : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ T` | `ha : A, hb : B ⊢ T` |

**R5 · `(mul_eq_zero.mp h).resolve_left ha`** is a proof of `b = 0`. `mul_eq_zero.mp` turns `a * b = 0` into an `∨`, and
`resolve_left` removes the left side, which `ha` excludes. Adding the results changes the **context**. Placeholders:
`(a b : ℝ) (h : a * b = 0) (ha : a ≠ 0) (T : Prop)`.

| Before | After `have h' := mul_eq_zero.mp h` | After `have hb := h'.resolve_left ha` |
|---|---|---|
| `h : a * b = 0, ha : a ≠ 0 ⊢ T` | `h' : a = 0 ∨ b = 0 ⊢ T` | `hb : b = 0 ⊢ T` |

**R6 · `rw [Complex.normSq_apply]`** changes the **goal**: it opens the definition of `normSq`. Placeholders:
`(z : ℂ) (G : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ G (Complex.normSq z)` | `⊢ G (z.re * z.re + z.im * z.im)` |

**R7 · `linear_combination c * h1 + d * h2`** **closes** an equation that is `c` times `h1` plus `d` times `h2`. You supply the
factors, and they may contain variables. Lean moves everything to one side and checks the rest with `ring`. To find
the factors on paper, ask which hypothesis can produce or remove a given term. It works in `ℝ` and in `ℂ`. Placeholders:
`(a b x : ℝ)`; here `linear_combination b * h1 + h2`.

| Before | After |
|---|---|
| `h1 : x + a = 3, h2 : a - b = 1 ⊢ x * b + a * b + a = 4 * b + 1` | no goals |

### Milestone 3: a real root

**R8 · `rw [abs_lt] at h`** changes the **context**. The lemma is `|a| < b ↔ -b < a ∧ a < b`. With `at *` it rewrites every
hypothesis and the goal. As terms, `(abs_lt.mp h).1` and `(abs_lt.mp h).2` are the two halves. Placeholders: `(a b : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `h : \|a\| < b ⊢ T` | `h : -b < a ∧ a < b ⊢ T` |

**R9 · `by_contra hc`, then `push Not at hc`** change the **goal and the context**: assume the opposite of the goal and look
for a contradiction. The second step writes `¬a < b` as `b ≤ a`. Placeholders: `(a b : ℝ)`.

| Before | After `by_contra hc` | After `push Not at hc` |
|---|---|---|
| `⊢ a < b` | `hc : ¬a < b ⊢ False` | `hc : b ≤ a ⊢ False` |

**R10 · `nlinarith`** **closes** a goal that follows after multiplying pairs of hypotheses. It is `linarith` with these products
added. In the example the product of `a - 3 ≥ 0` and `2 - b > 0` is the one needed. If it fails, add the product yourself,
as in W2. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 3 ≤ a, hb : b < 2, h : a ^ 2 - b * a = 1 ⊢ False` | no goals |

### The theorem: norms and the two cases

**R11 · `rw [← sq_lt_one_iff₀ hb]`** changes the **goal**. The lemma is `b ^ 2 < 1 ↔ b < 1` for `hb : 0 ≤ b`, used right to
left. For a norm, `hb` is `norm_nonneg w`. Placeholders: `(w : ℂ)`.

| Before | After `rw [← sq_lt_one_iff₀ (norm_nonneg w)]` |
|---|---|
| `⊢ ‖w‖ < 1` | `⊢ ‖w‖ ^ 2 < 1` |

**R12 · `rw [Complex.sq_norm]`** changes the **goal**. The lemma is `‖w‖ ^ 2 = normSq w`; it removes the square root in the
norm. Placeholders: `(w : ℂ) (G : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ G (‖w‖ ^ 2)` | `⊢ G (Complex.normSq w)` |

**R13 · `by_cases h : a = 0`** changes the **goal list**: the same goal twice, once with `h` and once with its negation. `¬a = 0`
and `a ≠ 0` are the same statement, so either is accepted for the other. Placeholders: `(a : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `⊢ T` | `h : a = 0 ⊢ T`, `h : ¬a = 0 ⊢ T` |

**R14 · `rw [h] at h'`** changes the **context**: it replaces the left side of `h : a = b` by the right side inside `h'`.
Without `at` it does this in the goal. `h` can be a theorem with its arguments. Placeholders: `(a b c : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `h : a = b, h' : c * a = 1 ⊢ T` | `h' : c * b = 1 ⊢ T` |

**R15 · `have hb := key r ha`** changes the **context**: it adds the conclusion of a theorem you already proved.
An argument that must first be adapted can be written `(by linarith)`; then state the type of the new fact,
`have hb : … := key ha (by linarith)`. Placeholders:
`(A B : ℝ → Prop) (key : ∀ a, A a → B a) (r : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `ha : A r ⊢ T` | `hb : B r ⊢ T` |

**R16 · `rw [← sq_lt_one_iff_abs_lt_one] at h`** changes the **context**. The lemma is `a ^ 2 < 1 ↔ |a| < 1`, used right to left.
Placeholders: `(a : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `h : \|a\| < 1 ⊢ T` | `h : a ^ 2 < 1 ⊢ T` |

### Worked combinations (on objects that are not the exercise's)

**W1: a non-real solution of `z ^ 2 = -4` has real part 0.** The imaginary part of the equation is a product (R1, R2, R3), and one
factor is not 0 (R5):

| Step | State |
|---|---|
| R1 with `Complex.im` | `him : (z ^ 2).im = (-4).im ⊢ z.re = 0` |
| R2 | `him : z.re * z.im + z.im * z.re = 0 ⊢ z.re = 0` |
| `have h2 : z.im * (2 * z.re) = 0 := by linarith` | `h2 : z.im * (2 * z.re) = 0 ⊢ z.re = 0` |
| R5 | `h3 : 2 * z.re = 0 ⊢ z.re = 0` |

**W2: naming the product.** `mul_nonneg` says that a product of two numbers `≥ 0` is `≥ 0`, and `sub_nonneg.mpr` turns `b ≤ a` into
`0 ≤ a - b`. After R9, `have hp := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hb.le)` adds the product that R10 needs:

| Before | After |
|---|---|
| `hb : b < 2, hc : 3 ≤ a ⊢ False` | `hp : 0 ≤ (a - 3) * (2 - b) ⊢ False` |

**W3: from a norm to the two parts of a number.** R11, R12, R6:

```lean-goal
⊢ ‖w‖ < 1
⊢ ‖w‖ ^ 2 < 1
⊢ Complex.normSq w < 1
⊢ w.re * w.re + w.im * w.im < 1
```

---

## Part 2 · `eigenvalue_is_root`

Statement: if `M k1 k2 *ᵥ v = μ • v` and `v ≠ 0`, then `μ ^ 2 + (k2 - 2) * μ + (1 - k2 + k1) = 0`. The vector equation is two
equations between numbers. Row 0 gives `v 1` in terms of `v 0` (milestone 4), and row 1 then gives the quadratic
times `v 0`. This part also uses R4, R7 and R14.

**R17 · `have hr := congrFun h i`** changes the **context**: it adds entry `i` of a vector equation `h`. Placeholders:
`(v w : Fin 2 → ℂ) (h : v = w) (T : Prop)`; the example uses `i = 0`.

| Before | After |
|---|---|
| `h : v = w ⊢ T` | `hr : v 0 = w 0 ⊢ T` |

**R18 · `simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h`** changes the **context**: one entry of a matrix-vector product
becomes numbers. `N` is the name of your matrix. `mulVec` is row times vector, `dotProduct` a sum over the coordinates, and
`Fin.sum_univ_two` writes that sum as two terms. Placeholders: `(v : Fin 2 → ℂ) (s : ℂ) (T : Prop)`, and `N` defined by
`def N : Matrix (Fin 2) (Fin 2) ℂ := !![5, 1; 3, 0]`.

| Before | After |
|---|---|
| `h : (N *ᵥ v) 0 = (s • v) 0 ⊢ T` | `h : 5 * v 0 + v 1 = s * v 0 ⊢ T` |

**R19 · `apply hv`, `ext i`, `fin_cases i`** change the **goal**, then the **goal list**. `hv : v ≠ 0` means `v = 0 → False`, so for the goal
`False` it is enough to show `v = 0`, and for that every entry must be 0. To reach the goal `False` from `v 0 ≠ 0`, start with
`intro hz`. Placeholders: `(v : Fin 2 → ℂ) (hv : v ≠ 0)`.

| Before | After `apply hv` | After `ext i` | After `fin_cases i` |
|---|---|---|---|
| `⊢ False` | `⊢ v = 0` | `i : Fin 2 ⊢ v i = 0 i` | `⊢ v ((fun i => i) ⟨0, ⋯⟩) = 0 ((fun i => i) ⟨0, ⋯⟩)`, `⊢ v ((fun i => i) ⟨1, ⋯⟩) = 0 ((fun i => i) ⟨1, ⋯⟩)` |

**R20 · `simp [h1, h0]`** **closes** an entry goal by substituting `h1`, then `h0`. It also reads the indices that `fin_cases`
leaves. Placeholders: `(v : Fin 2 → ℂ) (c : ℂ)`.

| Before | After |
|---|---|
| `h1 : v 1 = c * v 0, h0 : v 0 = 0 ⊢ v 1 = 0` | no goals |

**R21 · `apply mul_right_cancel₀ hc`** changes the **goal**: it multiplies both sides by a number that is not 0. The lemma is
`c ≠ 0 → a * c = b * c → a = b`. Placeholders: `(a b c : ℂ) (hc : c ≠ 0)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a * c = b * c` |

### Worked combination (on objects that are not the exercise's)

**W4: an equation for `s` from `N *ᵥ v = s • v`,** with `N` from R18 and `h0 : v 0 ≠ 0` given. Rows 0 and 1 (R17, R18), row 0 solved for
`v 1` (R7), that put into row 1 (R14), the factor `v 0` (R21), and R7 to finish:

| Step | State |
|---|---|
| R17, R18 | `ha : 5 * v 0 + v 1 = s * v 0, hb : 3 * v 0 = s * v 1 ⊢ 3 = s * (s - 5)` |
| `have hs : v 1 = (s - 5) * v 0 := by linear_combination ha` | `hs : v 1 = (s - 5) * v 0 ⊢ 3 = s * (s - 5)` |
| R14 | `hb : 3 * v 0 = s * ((s - 5) * v 0) ⊢ 3 = s * (s - 5)` |
| R21 | `⊢ 3 * v 0 = s * (s - 5) * v 0` |

---

## Part 3 · `loop_is_stable`

Statement: if `|1 - k2 + k1| < 1` and `|k2 - 2| < 2 - k2 + k1`, then every eigenvalue `μ` of `M k1 k2` has `‖μ‖ < 1`. This is the
Jury test applied to the quadratic of Part 2. It uses R15 once more, and R3 for the second inequality.

**R22 · `apply key r ha`** changes the **goal**: `key` proves the goal, and what remains is the hypothesis you did not give. An argument
can be `(by linarith)`. Placeholders: `(A B C : ℝ → Prop) (key : ∀ a, A a → B a → C a) (r : ℝ)`.

| Before | After |
|---|---|
| `ha : A r ⊢ C r` | `⊢ B r` |

**R23 · `push_cast`** changes the **goal**: it moves the cast `↑` from a whole expression to the variables in it. Placeholders:
`(r s : ℝ) (G : ℂ → Prop)`.

| Before | After |
|---|---|
| `⊢ G ↑(r - 3 + s)` | `⊢ G (↑r - 3 + ↑s)` |

---

## Traps

- `simp at hre` without `pow_two` stops at `(z ^ 2).re`, which `linarith` cannot open (R2).
- `rw [← sq_lt_one_iff₀]` without `(norm_nonneg z)` adds a second goal, `0 ≤ ‖z‖` (R11).
- `linarith` does not multiply hypotheses. The contradictions in milestone 3 need products: `nlinarith` (R10).
- If `linear_combination` fails with "ring failed", the goal it prints is what your factors leave over. A term that is
  there twice usually means a factor with the wrong sign.
- `simp [M] at hr` without the other three names stops at `vecHead v` and `vecHead (vecTail v)`, and `v 1` no longer
  matches (R18). If you are there already, `simp [Matrix.vecHead, Matrix.vecTail] at hr` repairs it.
- After `rw [hv1] at hr` every term has the factor `v 0`, but the goal has none. `linear_combination` cannot divide; use R21
  first.
- `↑(k2 - 2)` and `↑k2 - 2` are different text, so `exact` fails between them (R23). For the same reason, Lean cannot read
  `a1` and `a0` off the quadratic in `loop_is_stable`: give them to `jury_test` yourself.
- `rw [abs_lt] at *` changes every hypothesis. In `jury_test`, use `(abs_lt.mp h0).2`: milestone 3 still needs `h0` with `|…|`.
- "This simp argument is unused" is a harmless warning.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| real / imaginary part of an equation | `have hr := congrArg Complex.re h` / `Complex.im` | R1 |
| evaluate `(…).re`, `(…).im` | `simp [pow_two] at hr` | R2 |
| same equation, written differently | `linarith` | R3 |
| split `h : A ∧ B` | `obtain ⟨ha, hb⟩ := h` | R4 |
| `a * b = 0`, `a ≠ 0` → `b = 0` | `(mul_eq_zero.mp h).resolve_left ha` | R5 |
| `normSq z` → real and imaginary parts | `rw [Complex.normSq_apply]` | R6 |
| equation from equations, with factors | `linear_combination c * h1 + d * h2` | R7 |
| absolute value → two inequalities | `rw [abs_lt] at h` | R8 |
| prove an inequality by contradiction | `by_contra hc; push Not at hc` | R9 |
| products of inequalities | `nlinarith` | R10, W2 |
| `‖z‖ < 1` → `normSq z < 1` | `rw [← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm]` | R11, R12, W3 |
| two cases | `by_cases h : a = 0` | R13 |
| substitute in a hypothesis | `rw [h] at h'` | R14 |
| use a proved theorem | `have hb := key r ha` | R15 |
| absolute value below 1 → square below 1 | `rw [← sq_lt_one_iff_abs_lt_one] at h` | R16 |
| row `i` of a matrix equation | `have hr := congrFun h i` | R17, W4 |
| evaluate the row | `simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr` | R18 |
| contradiction with `hv : v ≠ 0` | `apply hv; ext i; fin_cases i` | R19 |
| close an entry | `simp [h1, h0]` | R20 |
| multiply both sides by `c ≠ 0` | `apply mul_right_cancel₀ hc` | R21 |
| reduce the goal to a theorem's hypothesis | `apply key r ha` | R22 |
| casts to the variables | `push_cast` | R23 |
| see the state | infoview | |
