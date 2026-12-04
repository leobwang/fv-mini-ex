# H158 · Gradient descent on a convex smooth loss: an O(1/k) rate: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `induction` on ℕ (E014) and `have` (E021);
`linarith` (E035), `positivity` (E037), `Finset` sums (E042) and `field_simp` (E045). M266 proved the
one-dimensional version of Part 1 (a gradient step `x - f' x / L` lowers `f` by `f' x ^ 2 / (2 * L)`).
**New here:** real inner product spaces (`⟪u, v⟫_ℝ`, `‖u‖`) and the lemmas that move `-`, `•` and squares
through them; a sequence defined by recursion and unfolded by Lean on its own; telescoping sums over
`range k` by induction; antitone (non-increasing) sequences; and "`k` times the smallest term is at most
the sum".

Why it matters: this is the textbook convergence proof for gradient descent with step `1 / L`. After `k`
steps the loss exceeds the loss at any point `xstar` by at most `L ‖x0 - xstar‖² / (2k)`; taking `xstar`
a minimizer, that bounds the gap to the minimum. The rate depends on the distance to the minimizer and on `L`, never on the dimension of `E`.

The objects, all frozen in the spec:

- `E` is a real inner product space: `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`. Examples: `ℝ`,
  `EuclideanSpace ℝ (Fin n)` (vectors with the dot product). `⟪u, v⟫_ℝ` is the inner product,
  `‖u‖` the norm with `‖u‖ ^ 2 = ⟪u, u⟫_ℝ`, `r • u` scales the vector `u` by the number `r`.
- `f : E → ℝ` is the loss and `g : E → E` its gradient, given as a first-order oracle: `g` is any function
  satisfying the two inequalities below (nothing says `g` is the derivative of `f`).
- `hconv` (convexity): `f x + ⟪g x, y - x⟫_ℝ ≤ f y`. The tangent plane at `x` lies below `f`.
- `hsmooth` (L-smoothness): `f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. A parabola with curvature
  `L` lies above `f`. `hL : 0 < L`.
- `gd g L x0 k` is gradient descent: `gd g L x0 0 = x0` and
  `gd g L x0 (k + 1) = gd g L x0 k - (1 / L) • g (gd g L x0 k)`.
- The theorem `gd_rate_one_over_k`: for `0 < k` and every `xstar`,
  `f (gd g L x0 k) - f xstar ≤ L * ‖x0 - xstar‖ ^ 2 / (2 * k)`.
- Milestones (yours to prove, change or skip): `sufficient_decrease`, `one_step`, `telescope`,
  `values_antitone`, `last_le_average`.

The guide's objects play these roles. `V` and `u v w` stand for `E` and its vectors. `descend a k`
(start at `a`, subtract the square each step) stands for `gd g L x0 k`: both are recursive sequences that
Lean unfolds at `k + 1` on its own. In W1 the step `u - (2 : ℝ) • v` stands for `x - (1 / L) • g x`. In W3,
`d i` stands for `f (gd g L x0 (i + 1)) - f xstar` and `u i` for `L / 2 * ‖gd g L x0 i - xstar‖ ^ 2`. In W5,
`u : ℕ → ℝ` stands for `fun i => f (gd g L x0 i)`. Every tactic behaves the same way on both.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have` or `apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal or hypothesis" (`P : ℝ → Prop` or `P : V → Prop`). The step changes only the
  part inside `P (…)`, wherever it sits. `G : Prop` is any goal; an entry that only adds a hypothesis
  shows the new hypothesis and leaves `⊢ G` alone, and `g : … → G` only finishes the example.
- Most rewrites in this exercise happen inside a hypothesis: `rw [lemma] at h`. Those entries show `h`
  changing and the goal staying put.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]`
  is any real inner product space (`ℝ`, `EuclideanSpace ℝ (Fin 3)`); entries that need only `-` and
  `‖·‖` ask for `[NormedAddCommGroup V]` alone.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `⟪u, v⟫_ℝ` | the real inner product of `u v : E`; needs `open scoped InnerProductSpace` to parse |
| `‖u‖` | the norm of the vector `u`; for a number `r`, `‖r‖` is its absolute value (R8) |
| `\|r\|` | the absolute value of the real number `r` |
| `r • u` | the vector `u` scaled by the number `r` |
| `gd g L x0 k` | the `k`-th gradient-descent iterate from `x0` |
| `∑ i ∈ range k, F i` | `F 0 + F 1 + … + F (k - 1)`; `range k = {0, …, k - 1}` |
| `#s` | the number of elements of the finset `s` (`Finset.card s`) |
| `n • c` with `n : ℕ` | `c + c + … + c`, `n` times (R25 turns it into `↑n * c`) |
| `↑k` | the natural number `k` cast to ℝ |
| `Antitone u` | `u` never increases: `i ≤ j → u j ≤ u i` |
| `i.succ` | `i + 1`; Lean prints it this way when a fact comes from `i < k` (R23) |
| `case zero`, `case succ` | the two goals of an induction on `k` (R17) |

---

## Part 1 · `sufficient_decrease`

Statement: one step `y = x - (1 / L) • g x` lowers the loss by at least `‖g x‖ ^ 2 / (2 * L)`. Take
smoothness at the pair `(x, y)`, simplify `y - x = -((1 / L) • g x)` inside it, and compare.

**R1 · `have h := hQ a b`** changes the **context**: a hypothesis that holds `∀ x y` is used at the points
you give. Write `have h := hsmooth x (x - (1 / L) • g x)`. Placeholders: `{V : Type} (Q : V → V → Prop)
(hQ : ∀ x y, Q x y) (a b : V)`.

| Before | After |
|---|---|
| `⊢ G` | `h : Q a b ⊢ G` |

**R2 · `rw [sub_sub_cancel_left] at h`** changes the **context**. The lemma is
`sub_sub_cancel_left : a - b - a = -b`. `rw` rewrites every copy of the same instance, so both `y - x` in `h`
change at once. Placeholders: `{V : Type} [NormedAddCommGroup V] (u v : V)`.

| Before | After |
|---|---|
| `h : P (u - v - u) ⊢ P (-v)` | `h : P (-v) ⊢ P (-v)` |

**R3 · `rw [inner_neg_right] at h`** changes the **context**: `⟪u, -v⟫_ℝ = -⟪u, v⟫_ℝ`. Placeholders:
`(u v : V)` in an inner product space.

| Before | After |
|---|---|
| `h : P ⟪u, -v⟫_ℝ ⊢ P (-⟪u, v⟫_ℝ)` | `h : P (-⟪u, v⟫_ℝ) ⊢ P (-⟪u, v⟫_ℝ)` |

**R4 · `rw [real_inner_smul_right] at h`** changes the **context**: `⟪u, r • v⟫_ℝ = r * ⟪u, v⟫_ℝ`.
Placeholders: `(u v : V) (r : ℝ)`.

| Before | After |
|---|---|
| `h : P ⟪u, r • v⟫_ℝ ⊢ P (r * ⟪u, v⟫_ℝ)` | `h : P (r * ⟪u, v⟫_ℝ) ⊢ P (r * ⟪u, v⟫_ℝ)` |

**R5 · `rw [real_inner_self_eq_norm_sq] at h`** changes the **context**: `⟪u, u⟫_ℝ = ‖u‖ ^ 2`.
Placeholders: `(u : V)`.

| Before | After |
|---|---|
| `h : P ⟪u, u⟫_ℝ ⊢ P (‖u‖ ^ 2)` | `h : P (‖u‖ ^ 2) ⊢ P (‖u‖ ^ 2)` |

**R6 · `rw [norm_neg] at h`** changes the **context**: `‖-v‖ = ‖v‖`. Placeholders: `(v : V)`.

| Before | After |
|---|---|
| `h : P ‖-v‖ ⊢ P ‖v‖` | `h : P ‖v‖ ⊢ P ‖v‖` |

**R7 · `rw [norm_smul] at h`** changes the **context**: `‖r • v‖ = ‖r‖ * ‖v‖`, where `‖r‖` is the norm of
the number `r`. Placeholders: `(v : V) (r : ℝ)`.

| Before | After |
|---|---|
| `h : P ‖r • v‖ ⊢ P (‖r‖ * ‖v‖)` | `h : P (‖r‖ * ‖v‖) ⊢ P (‖r‖ * ‖v‖)` |

R2–R7 go in one list, `rw [sub_sub_cancel_left, inner_neg_right, …, norm_smul] at h`, applied left to
right.

**R8 · `rw [Real.norm_eq_abs] at h`** changes the **context**: for a real number, `‖r‖ = |r|`.
Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `h : P ‖r‖ ⊢ P \|r\|` | `h : P \|r\| ⊢ P \|r\|` |

**R9 · `rw [abs_of_pos ha] at h`** changes the **context**. The lemma is `abs_of_pos : 0 < a → |a| = a`.
In the exercise write `abs_of_pos (by positivity)`: R10 proves `0 < 1 / L` from `hL`. Placeholders:
`(a : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `h : P \|a\| ⊢ P a` | `h : P a ⊢ P a` |

**R10 · `positivity`** **closes** `0 < e` or `0 ≤ e`. It builds the proof from the shape of `e` (squares and
norms are `≥ 0`, a quotient of positives is positive), and for a letter such as `L` or `k` it uses a
hypothesis `hL : 0 < L` or `hk : 0 < k` from the context. Without that hypothesis it can show only
`0 ≤ ↑k`, and nothing about `L`. Placeholders: `(L a : ℝ) (hL : 0 < L)`, `(k : ℕ) (hk : 0 < k)`.

| Before | After |
|---|---|
| `hL : 0 < L ⊢ 0 < 1 / L` | no goals |
| `hL : 0 < L ⊢ 0 ≤ a ^ 2 / (2 * L)` | no goals |
| `hk : 0 < k ⊢ 0 < 2 * ↑k` | no goals |

**R11 · `field_simp`** changes the **goal**: it multiplies an equation through by its denominators, so none
are left. It needs to know each denominator is nonzero and finds `0 < L` in the context for that.
Finish with `ring` (TACTIC_STATES). When the denominators cancel completely `field_simp` closes the goal
itself, as in the guide's second example. Placeholders: `(a L : ℝ) (hL : 0 < L)`.

| Before | After |
|---|---|
| `hL : 0 < L ⊢ a / L + a / (2 * L) = 3 * a / (2 * L)` | `⊢ a * (2 + 1) = a * 3` |
| `hL : 0 < L ⊢ a / L * L = a` | no goals |

**R12 · `linarith`** **closes** a goal that follows by adding multiples of hypotheses (`≤`, `<`, `=`). It
first multiplies out every expression, then treats each product of unknowns (`p * q`, `L * ‖v‖ ^ 2`,
`1 / L * ⟪D, g x⟫_ℝ`) as a single unknown; `p * q` and `q * p` are the same one. It does not use
`h : 0 ≤ ‖v‖ ^ 2` to bound `L * ‖v‖ ^ 2`: state the product you need (Part 6). Placeholders:
`(x y p q : ℝ)`.

| Before | After |
|---|---|
| `h1 : y ≤ x + -(p * q), h2 : 2 ≤ q * p ⊢ y ≤ x - 2` | no goals |

**W1: a step of size 2 inside the smoothness inequality** (R2–R7 in one `rw … at h`, then R8 and R9 with
R10, then `have e : (2 * ‖v‖) ^ 2 = 4 * ‖v‖ ^ 2 := by ring` and R12):

| Before | After R2–R7 | After R8, R9 |
|---|---|---|
| `h : y ≤ φ + ⟪v, u - 2 • v - u⟫_ℝ + ‖u - 2 • v - u‖ ^ 2 ⊢ y ≤ φ + 2 * ‖v‖ ^ 2` | `h : y ≤ φ + -(2 * ‖v‖ ^ 2) + (‖2‖ * ‖v‖) ^ 2 ⊢ y ≤ φ + 2 * ‖v‖ ^ 2` | `h : y ≤ φ + -(2 * ‖v‖ ^ 2) + (2 * ‖v‖) ^ 2 ⊢ y ≤ φ + 2 * ‖v‖ ^ 2` |

**W2: a scalar identity with `L` in denominators** (R11, then `ring`):

```lean-goal
⊢ L / 4 * (2 / L * a) ^ 2 = a ^ 2 / L
⊢ 2 ^ 2 * a ^ 2 = 4 * a ^ 2
```

---

## Part 2 · `one_step`

Statement: `f y - f xstar ≤ L / 2 * (‖x - xstar‖ ^ 2 - ‖y - xstar‖ ^ 2)` for the step `y`. Combine Part 1
with convexity at `xstar`, and expand `‖y - xstar‖ ^ 2 = ‖(x - xstar) - (1 / L) • g x‖ ^ 2`. Below, D is
`x - xstar`.

**R13 · `rw [← neg_sub] at h`** changes the **context**. The lemma is `neg_sub : -(a - b) = b - a`;
right to left it turns `xstar - x` into `-(x - xstar)`, and R3 then pulls the `-` out. Placeholders:
`{V : Type} [NormedAddCommGroup V] (u v : V)`.

| Before | After |
|---|---|
| `h : P (v - u) ⊢ P (-(u - v))` | `h : P (-(u - v)) ⊢ P (-(u - v))` |

**R14 · `rw [real_inner_comm] at h`** changes the **context**: `⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ`, applied to the first
inner product found. It turns `⟪g x, D⟫_ℝ` into `⟪D, g x⟫_ℝ`, the order the expanded square uses.
Placeholders: `(u v : V)`.

| Before | After |
|---|---|
| `h : P ⟪v, u⟫_ℝ ⊢ P ⟪u, v⟫_ℝ` | `h : P ⟪u, v⟫_ℝ ⊢ P ⟪u, v⟫_ℝ` |

**R15 · `rw [sub_right_comm]`** changes the **goal**: `a - b - c = a - c - b`. It turns
`x - (1 / L) • g x - xstar` into `x - xstar - (1 / L) • g x`, which is `D - (1 / L) • g x`. In the goal of
`one_step` this is the only difference of a difference, so the bare name finds it. Placeholders:
`(u v w : V)`.

| Before | After |
|---|---|
| `⊢ P (u - v - w)` | `⊢ P (u - w - v)` |

**R16 · `rw [norm_sub_sq_real w]`** changes the **goal**: `‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, v⟫_ℝ + ‖v‖ ^ 2`.
Give the first vector: the goal of `one_step` has two squares of differences, and a bare
`norm_sub_sq_real` expands the first one, `‖x - xstar‖ ^ 2`. Write `norm_sub_sq_real (x - xstar)`.
Placeholders: `(u v w : V)`.

| Before | After |
|---|---|
| `⊢ P (‖u - v‖ ^ 2) (‖w - v‖ ^ 2)` | `⊢ P (‖u - v‖ ^ 2) (‖w‖ ^ 2 - 2 * ⟪w, v⟫_ℝ + ‖v‖ ^ 2)` |

After R16, finish the goal's rewrite list with R4, R7, R8, R9 as in Part 1. The goal is then
`f y - f xstar ≤ L / 2 * (‖D‖ ^ 2 - (‖D‖ ^ 2 - 2 * (1 / L * ⟪D, g x⟫_ℝ) + (1 / L * ‖g x‖) ^ 2))`: prove that
the right side equals `⟪D, g x⟫_ℝ - ‖g x‖ ^ 2 / (2 * L)` with R11 and `ring`, then R12.

---

## Part 3 · `telescope`

Statement: `∑ i ∈ range k, (f (gd g L x0 (i + 1)) - f xstar) ≤ L / 2 * (‖x0 - xstar‖ ^ 2 - ‖gd g L x0 k - xstar‖ ^ 2)`.
Each term is at most a difference of consecutive squared distances (Part 2), so the sum collapses.

**R17 · `induction k with`** changes the **goal list**: one goal for `k = 0` and one for `k + 1`, where
`ih` is the statement for `k`. In the exercise write the alternatives with their proofs,
`| zero => …` and `| succ k ih => …`; the guide writes `?_` to show the two goals. Placeholders:
`(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P k` | `⊢ P 0`, `ih : P k ⊢ P (k + 1)` |

**R18 · `simp [descend]`** **closes** the case `0`: with the name of a recursive definition, `simp` uses its
equation at `0` (`descend a 0 = a`), and it knows `∑ i ∈ range 0, … = 0` and `a - a = 0`. In the exercise
write `simp [gd]`. Placeholders: `(u : ℕ → ℝ) (c a : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i ∈ range 0, u i ≤ c * (a - descend a 0)` | no goals |

**R19 · `rw [Finset.sum_range_succ]`** changes the **goal**. The lemma is
`∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`: the last term splits off. Placeholders:
`(f : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ range (n + 1), f x)` | `⊢ P (∑ x ∈ range n, f x + f n)` |

**R20 · `have h : T := e`** changes the **context**, where `e`'s type is `T` with a definition unfolded.
Lean checks types up to unfolding, and `descend a (k + 1)` unfolds to `descend a k - descend a k ^ 2`, so
`hP (descend a k) : P (descend a k - descend a k ^ 2)` is accepted as `P (descend a (k + 1))`. In the
exercise `gd g L x0 (k + 1)` unfolds to `gd g L x0 k - (1 / L) • g (gd g L x0 k)`, so `one_step` at
`gd g L x0 k` can be stated with `gd g L x0 (k + 1)`. That matches the goal and `ih` letter for letter,
which `linarith` needs. Placeholders: `(a : ℝ) (k : ℕ) (P : ℝ → Prop) (hP : ∀ x, P (x - x ^ 2))`.

| Before | After |
|---|---|
| `hP : ∀ (x : ℝ), P (x - x ^ 2) ⊢ P (descend a (k + 1))` | `h : P (descend a (k + 1)) ⊢ P (descend a (k + 1))` |

**W3: telescoping by induction** for any `u d : ℕ → ℝ` with `hstep : ∀ i, d i ≤ u i - u (i + 1)`
(R17; `simp` for the case `0`; R19, `have h := hstep k`, R12):

```lean-goal
⊢ ∑ i ∈ range k, d i ≤ u 0 - u k
```

---

## Part 4 · `values_antitone`

Statement: `Antitone (fun i => f (gd g L x0 i))`: the loss never goes up. By Part 1, each step lowers it
by `‖g‖ ^ 2 / (2 * L) ≥ 0`.

**R21 · `apply antitone_nat_of_succ_le`** changes the **goal**. The lemma is
`(∀ n, u (n + 1) ≤ u n) → Antitone u`: on ℕ, one step at a time is enough. Follow it with `intro i`.
Placeholders: `(u : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ Antitone u` | `⊢ ∀ (n : ℕ), u (n + 1) ≤ u n` |

Lean also applies the `fun`: after `intro i` in W4 the goal reads `descend a (i + 1) ≤ descend a i`.

**W4: `descend` is antitone** (R21, `intro i`, R20 with `le_refl`, R10, R12):

```lean-goal
⊢ Antitone fun i => descend a i
⊢ ∀ (n : ℕ), descend a (n + 1) ≤ descend a n
⊢ descend a (i + 1) ≤ descend a i
```

---

## Part 5 · `last_le_average`

Statement: `↑k * (f (gd g L x0 k) - f xstar) ≤ ∑ i ∈ range k, (f (gd g L x0 (i + 1)) - f xstar)`. The last
value is the smallest of the `k` values in the sum, so `k` copies of it are at most the sum.

**R22 · `rw [Finset.mem_range] at hi`** changes the **context**: `i ∈ range k ↔ i < k`. Placeholders:
`(i k : ℕ)`.

| Before | After |
|---|---|
| `hi : i ∈ range k ⊢ G` | `hi : i < k ⊢ G` |

**R23 · `have h : u k ≤ u (i + 1) := hanti hi`** changes the **context**. `hanti : Antitone u` is a function:
given `a ≤ b` it returns `u b ≤ u a`. On ℕ, `i < k` is by definition `i + 1 ≤ k`, so `hanti hi` works
directly. The written type is for readability only: a bare `have h := hanti hi` prints `u i.succ`, which
`linarith` still matches with `u (i + 1)` (unlike R20, where the type is required). Placeholders:
`(u : ℕ → ℝ) (hanti : Antitone u) (i k : ℕ) (hi : i < k)`.

| Before | After |
|---|---|
| `hi : i < k ⊢ G` | `h : u k ≤ u (i + 1) ⊢ G` |

**R24 · `have h := Finset.card_nsmul_le_sum s f c hc`** changes the **context**. The lemma is
`(∀ x ∈ s, c ≤ f x) → #s • c ≤ s.sum f`: if every term is at least `c`, then `#s` copies of `c` are at most
the sum. Pass `f` as a `fun` so the sum prints as `∑ i ∈ s, …`. Placeholders:
`(u : ℕ → ℝ) (k : ℕ) (c : ℝ) (hc : ∀ i ∈ range k, c ≤ u i)`.

| Before | After |
|---|---|
| `hc : ∀ i ∈ range k, c ≤ u i ⊢ G` | `h : #(range k) • c ≤ ∑ i ∈ range k, u i ⊢ G` |

**R25 · `rw [Finset.card_range, nsmul_eq_mul] at h`** changes the **context**: `#(range k) = k`, then
`n • c = ↑n * c`. Placeholders: `(k : ℕ) (c s : ℝ)`.

| Before | After |
|---|---|
| `h : #(range k) • c ≤ s ⊢ ↑k * c ≤ s` | `h : ↑k * c ≤ s ⊢ ↑k * c ≤ s` |

**W5: last value ≤ average, indices `0 … k - 1`** (R22, then `hanti hi.le`, R24, R25):

| After `hterm` | After R24 | After R25 |
|---|---|---|
| `hterm : ∀ i ∈ range k, u k ≤ u i ⊢ ↑k * u k ≤ ∑ i ∈ range k, u i` | `h : #(range k) • u k ≤ ∑ i ∈ range k, u i ⊢ ↑k * u k ≤ ∑ i ∈ range k, u i` | `h : ↑k * u k ≤ ∑ i ∈ range k, u i ⊢ ↑k * u k ≤ ∑ i ∈ range k, u i` |

---

## Part 6 · `gd_rate_one_over_k`

Statement: `f (gd g L x0 k) - f xstar ≤ L * ‖x0 - xstar‖ ^ 2 / (2 * ↑k)` for `0 < k`. Chain Part 5 and
Part 3, drop the `- ‖gd g L x0 k - xstar‖ ^ 2` term (it only helps), and divide by `2k`.

**R26 · `rw [le_div_iff₀ hc]`** changes the **goal**. The lemma is `0 < c → (a ≤ b / c ↔ a * c ≤ b)`.
Write `le_div_iff₀ (by positivity)`: R10 proves `0 < 2 * ↑k` from `hk`. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

Then R12 closes the goal from the two milestones and `h3 : 0 ≤ L * ‖gd g L x0 k - xstar‖ ^ 2`.

---

## Traps

- `norm_sub_sq_real` without an argument expands the first `‖_ - _‖ ^ 2` in the goal, which in `one_step`
  is `‖x - xstar‖ ^ 2`, not the one you want. Then `real_inner_smul_right` fails with "Did not find an
  occurrence of the pattern `⟪?x, ?r • ?y⟫_ℝ`". Write `norm_sub_sq_real (x - xstar)` (R16).
- `‖1 / L‖` is a norm of a number. It becomes `1 / L` only through `Real.norm_eq_abs` and
  `abs_of_pos (by positivity)` (R8, R9), and `positivity` needs `hL` in the context.
- `linarith` treats `L * ‖v‖ ^ 2` as one unknown, separate from `‖v‖ ^ 2`. In the final step
  `h3 : 0 ≤ ‖gd g L x0 k - xstar‖ ^ 2` is not enough. State `0 ≤ L * ‖gd g L x0 k - xstar‖ ^ 2`, which
  `positivity` proves from `hL` (R10, R12).
- `field_simp` needs `0 < L` (or `L ≠ 0`) in the context. Without it `a / L * L = a` stays as
  `a * L / L = a`.
- `one_step f g L (gd g L x0 k) …` has type `f (gd g L x0 k - (1 / L) • g (gd g L x0 k)) - … ≤ …`. To
  `linarith`, that is a different unknown from the goal's `f (gd g L x0 (k + 1))`. State the `have` with
  `gd g L x0 (k + 1)` (R20). `rw [← gd] at h` also folds it, but it prints `k.succ`.
- `have h := hanti hi` prints `i.succ` for `i + 1` (R23). `linarith` still matches it with `i + 1`, so
  writing the type out there is only for readability; at R20 it is required.
- `gd_rate_one_over_k` needs `0 < k`: at `k = 0` the right side is `… / 0 = 0` in Lean, and the claim would
  say `f x0 ≤ f xstar`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a `∀ x y` hypothesis at two points | `have h := hsmooth x y` | R1 |
| `x - c • v - x` → `-(c • v)` | `rw [sub_sub_cancel_left] at h` | R2 |
| pull `-` / `r •` out of `⟪u, _⟫_ℝ` | `rw [inner_neg_right, real_inner_smul_right] at h` | R3, R4 |
| `⟪u, u⟫_ℝ` → `‖u‖ ^ 2` | `rw [real_inner_self_eq_norm_sq] at h` | R5 |
| `‖-v‖` → `‖v‖`, `‖r • v‖` → `‖r‖ * ‖v‖` | `rw [norm_neg, norm_smul] at h` | R6, R7 |
| `‖r‖` → `r` for `0 < r` | `rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h` | R8, R9 |
| `0 < 1 / L`, `0 ≤ a ^ 2 / (2 * L)`, `0 < 2 * ↑k` | `positivity` | R10 |
| identity with `/ L` | `field_simp` then `ring` | R11 |
| combine inequalities | `linarith` | R12 |
| `v - u` → `-(u - v)` | `rw [← neg_sub] at h` | R13 |
| `⟪v, u⟫_ℝ` → `⟪u, v⟫_ℝ` | `rw [real_inner_comm] at h` | R14 |
| `x - c • v - xstar` → `x - xstar - c • v` | `rw [sub_right_comm]` | R15 |
| expand `‖w - v‖ ^ 2` | `rw [norm_sub_sq_real w]` | R16 |
| induction on `k` | `induction k with` and `\| zero => …`, `\| succ k ih => …` | R17 |
| case `0` of a sum of `gd` | `simp [gd]` | R18 |
| split off the last term | `rw [Finset.sum_range_succ]` | R19 |
| a milestone stated at `k + 1` | `have h : … (gd g L x0 (k + 1)) … := one_step …` | R20 |
| `Antitone u` → one step | `apply antitone_nat_of_succ_le`, then `intro i` | R21 |
| `i ∈ range k` → `i < k` | `rw [Finset.mem_range] at hi` | R22 |
| `u k ≤ u (i + 1)` from `i < k` | `have h : u k ≤ u (i + 1) := hanti hi` | R23 |
| `k` copies of a lower bound ≤ sum | `have h := Finset.card_nsmul_le_sum (range k) (fun i => …) _ hterm` | R24 |
| `#(range k) • c` → `↑k * c` | `rw [Finset.card_range, nsmul_eq_mul] at h` | R25 |
| `a ≤ b / c` → `a * c ≤ b` | `rw [le_div_iff₀ (by positivity)]` | R26 |
| arithmetic identity | `ring` | TACTIC_STATES |
