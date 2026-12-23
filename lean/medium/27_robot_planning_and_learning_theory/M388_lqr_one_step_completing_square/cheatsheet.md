# M388 · Scalar LQR, one step: completing the square gives the Riccati update: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's algebra tactics over `ℝ` (`field_simp`,
`positivity`, `linarith`), and these words from control:

- *LQR* (linear-quadratic regulator): the next state is linear in the state `x` and the command `u`, and the cost
  is quadratic in both. The task is to choose the commands with the least total cost. *Scalar* means that `x` and
  `u` are single real numbers. Here `x` is the position relative to the target, so it can be negative.
- The *next state* is `a * x + b * u`. The real constants `a` and `b` describe the robot: `a` says how the state
  carries over to the next step, and `b` how strongly the command acts. Nothing is assumed about their signs.
- The *cost weights* are `q` for being away from the target, `r` for using the command, and `p` for the state that
  you move to. `p * (a * x + b * u) ^ 2` stands for everything that comes later.
- The *Riccati update* turns the weight `p` of the next state into the weight `riccati a b q r p` of the present
  state. Repeating it backward in time solves the problem with many steps.
- The *gain* is the constant in the best command, `u = -gain a b r p * x`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P (…)` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. The capital `P` has nothing to do with the cost weight `p`.
- `G : Prop` alone is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(m n t : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `a * x + b * u` | the next state, after the command `u` in state `x` |
| `q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2` | the total cost of the command `u` in state `x`: this step, then all later ones |
| `riccati a b q r p` | the number `q + a ^ 2 * p - (a * b * p) ^ 2 / (r + b ^ 2 * p)` |
| `gain a b r p` | the number `a * b * p / (r + b ^ 2 * p)` |
| `r + b ^ 2 * p` | the factor of `u ^ 2` in the total cost; positive because `0 < r` and `0 ≤ p` |
| `-gain a b r p * x` | `(-gain a b r p) * x` |
| `A ↔ B` | `A → B` and `B → A` |
| `case mp`, `case mpr` | the two halves of an `↔`: left to right, and right to left |

---

## Part 1 · `cost_eq_square`

Statement: the total cost equals `riccati a b q r p * x ^ 2 + (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2`. The
first summand does not contain `u`. The second is a positive number times a square.

**R3 · `unfold f`** changes the **goal**: every `f …` becomes its body. Several names work at once:
`unfold f g`. The guide's own function is `share m n = m / (m + n)`. Placeholders: `(m n : ℝ)`.

| Before | After `unfold share` |
|---|---|
| `⊢ P (share m n)` | `⊢ P (m / (m + n))` |

**R4 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/ d` is left. It needs
`d ≠ 0`, and it proves that itself when the signs of the parts of `d` are in the context (`0 < r`, `0 ≤ p`). It
may also reorder factors. Placeholders: `(a b c d : ℝ) (hd : 0 < d)`.

| Before | After |
|---|---|
| `⊢ a - b ^ 2 / d = c` | `⊢ a * d - b ^ 2 = d * c` |

**R5 · `ring`** **closes** an equation between polynomials. It multiplies everything out and compares. It does not
use hypotheses, and it cannot cancel `d / d`. Placeholders: `(a b d : ℝ)`.

| Before | After |
|---|---|
| `⊢ (a * d + b) ^ 2 = d * (a ^ 2 * d + 2 * a * b) + b ^ 2` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1: completing a square with a denominator.** Two sensors report `y` and `z` for the same length. An estimate `v`
costs `m * (v - y) ^ 2 + n * (v - z) ^ 2`. The best estimate is the weighted average
`fuse m n y z = (m * y + n * z) / (m + n)`, and
`rest m n y z = m * y ^ 2 + n * z ^ 2 - (m * y + n * z) ^ 2 / (m + n)` is the cost that no `v` avoids. The goal at
the start, after `unfold rest fuse`, and after `field_simp`:

```lean-goal
⊢ m * (v - y) ^ 2 + n * (v - z) ^ 2 = rest m n y z + (m + n) * (v - fuse m n y z) ^ 2
⊢ m * (v - y) ^ 2 + n * (v - z) ^ 2 = m * y ^ 2 + n * z ^ 2 - (m * y + n * z) ^ 2 / (m + n) + (m + n) * (v - (m * y + n * z) / (m + n)) ^ 2
⊢ (m * (v - y) ^ 2 + n * (v - z) ^ 2) * (m + n) = (m * y ^ 2 + n * z ^ 2) * (m + n) - (m * y + n * z) ^ 2 + (v * (m + n) - (m * y + n * z)) ^ 2
```

The last goal has no `/`, and `ring` closes it.

---

## Part 2 · `riccati_le_cost`

Statement: `riccati a b q r p * x ^ 2` is at most the total cost, for every command `u`. By Part 1 the two sides
differ by a positive number times a square.

**R6 · `rw [T hm hn]`** changes the **goal**: `T` is a theorem you have already proved, and its left side becomes
its right side. You give the hypotheses; Lean finds the remaining arguments by matching the goal. The guide's
theorem is `share_eq : share m n * y = y - n * y / (m + n)`, which needs `0 < m` and `0 ≤ n`. Placeholders:
`(m n z : ℝ) (hm : 0 < m) (hn : 0 ≤ n)`.

| Before | After `rw [share_eq hm hn]` |
|---|---|
| `⊢ P (share m n * z)` | `⊢ P (z - n * z / (m + n))` |

**R1 · `positivity`** **closes** a goal `0 < e` or `0 ≤ e`. It reads the sign off the shape of `e`: sums, products
and quotients of parts with known signs, and even powers. For single variables it uses the context. It gives up on
a `-` between two terms. Placeholders: `(m n t : ℝ)`.

| Before | After |
|---|---|
| `hm : 0 < m, hn : 0 ≤ n ⊢ 0 < m + n * t ^ 2` | no goals |

**R2 · `have h : 0 < d := by positivity`** changes the **context**: it adds a sign as a named fact. `0 ≤ e` works
the same way. Placeholders: `(m n t : ℝ) (G : Prop)`.

| Before | After `have h : 0 < m + n * t ^ 2 := by positivity` |
|---|---|
| `hm : 0 < m, hn : 0 ≤ n ⊢ G` | `h : 0 < m + n * t ^ 2 ⊢ G` |

**R7 · `linarith`** **closes** a goal `≤`, `<` or `=` that follows from the hypotheses by adding them up with
constant factors. It treats a product of variables as one unknown, so it does not know that a square is `≥ 0`; that
must be in the context. Placeholders: `(a m t : ℝ)`.

| Before | After |
|---|---|
| `h : 0 ≤ m * t ^ 2 ⊢ a ≤ a + m * t ^ 2` | no goals |
| `h : a + m * t ^ 2 = a ⊢ m * t ^ 2 = 0` | no goals |

---

## Part 3 · `cost_eq_riccati_iff`

Statement: the total cost equals `riccati a b q r p * x ^ 2` exactly when `u = -gain a b r p * x`. So the least cost
is reached, and by one command only. Start with R2 and R6.

**R8 · `constructor`** on `A ↔ B` changes the **goal list**: one goal per direction. `intro h` then moves the left
side of the arrow into the context. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R9 · `rw [mul_eq_zero] at h`** changes the **context**. The lemma is `a * b = 0 ↔ a = 0 ∨ b = 0`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `h : a * b = 0 ⊢ G` | `h : a = 0 ∨ b = 0 ⊢ G` |

**R10 · `h.resolve_left ha.ne'`** is a fact: in `h : a = 0 ∨ b = 0` the left case is impossible, so the right one
holds. `ha.ne'` turns `ha : 0 < a` into `a ≠ 0`. With `have` it changes the **context**. Placeholders:
`(a b : ℝ)`.

| Before | After `have h1 := h.resolve_left ha.ne'` |
|---|---|
| `ha : 0 < a, h : a = 0 ∨ b = 0 ⊢ G` | `h1 : b = 0 ⊢ G` |

**R11 · `rw [sq_eq_zero_iff] at h`** changes the **context**. The lemma is `t ^ 2 = 0 ↔ t = 0`. Placeholders:
`(t : ℝ)`.

| Before | After |
|---|---|
| `h : t ^ 2 = 0 ⊢ G` | `h : t = 0 ⊢ G` |

### Worked combination (W2, on objects that are not the exercise's)

**W2: a square that costs nothing is zero.** From `h : c + m * (s - 5 * t) ^ 2 = c` with `0 < m`, get `s = 5 * t`:

| Step | State after it |
|---|---|
| `have h0 : … := by linarith` (R7) | `h0 : m * (s - 5 * t) ^ 2 = 0 ⊢ s = 5 * t` |
| `rw [mul_eq_zero] at h0` (R9) | `h0 : m = 0 ∨ (s - 5 * t) ^ 2 = 0 ⊢ s = 5 * t` |
| `have h1 := h0.resolve_left hm.ne'` (R10) | `h1 : (s - 5 * t) ^ 2 = 0 ⊢ s = 5 * t` |
| `rw [sq_eq_zero_iff] at h1` (R11) | `h1 : s - 5 * t = 0 ⊢ s = 5 * t` |
| `linarith` (R7) | no goals |

---

## Part 4 · `riccati_nonneg`

Statement: if also `0 ≤ q`, then `0 ≤ riccati a b q r p`. The new weight is again a legal weight, so the update can be
repeated. This part uses R1 and R3–R5 again.

### Worked combination (W3, on objects that are not the exercise's)

**W3: the sign of a difference.** `positivity` fails on `0 ≤ m - m ^ 2 / (m + n)`. On paper, over the common
denominator: `m * (m + n) - m ^ 2 = m * n`. State that as
`hform : m - m ^ 2 / (m + n) = m * n / (m + n)`, prove it with `field_simp` and `ring`, and rewrite:

| Before | After `rw [hform]` | After `positivity` |
|---|---|---|
| `⊢ 0 ≤ m - m ^ 2 / (m + n)` | `⊢ 0 ≤ m * n / (m + n)` | no goals |

---

## Traps

- `field_simp` and `ring` do not open `riccati` or `gain`; they treat them as unknowns. Without `unfold` first,
  `ring` fails.
- `ring` right after `unfold` fails too. It leaves terms with `(r + p * b ^ 2)⁻¹`, because it does not know that the
  denominator is not 0. Run `field_simp` in between.
- `linarith` cannot prove `0 < r + b ^ 2 * p`, since `b ^ 2 * p` is one unknown to it. Use `positivity`.
- `linarith` in Part 2 fails without the sign of the last summand in the context.
- `linarith` cannot go from `h` to `u = -gain a b r p * x` directly, because `u` sits inside a square. Take the
  steps of W2.
- `grind` and `try?` are banned: after `unfold` and `field_simp`, `grind` proves the `↔` without the argument about a
  zero product, which is the point of Part 3.
- `r` must be positive. For `r = 0` and `b = 0` the denominator is 0, and Lean defines `y / 0 = 0`: then every `u`
  has the same cost, so the `↔` is false.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `0 < e` or `0 ≤ e` | `positivity` | R1 |
| a sign as a named fact | `have h : 0 < d := by positivity` | R2 |
| open definitions | `unfold f g` | R3 |
| clear `/ d` | `field_simp`, with the signs of the parts of `d` in the context | R4 |
| polynomial identity | `ring` | R5 |
| use a theorem you proved | `rw [T hm hn]` | R6 |
| linear goal from the hypotheses | `linarith` | R7 |
| prove `A ↔ B` | `constructor`, then `intro h` in each goal | R8 |
| `a * b = 0` with `0 < a` | `rw [mul_eq_zero] at h`, then `h.resolve_left ha.ne'` | R9, R10 |
| `t ^ 2 = 0 → t = 0` | `rw [sq_eq_zero_iff] at h` | R11 |
| put `h : u = …` into the goal | `rw [h]` | TACTIC_STATES |
| sign of a difference | prove `hform : (difference) = (no minus)`, `rw [hform]`, `positivity` | W3 |
| see the state | infoview | |
