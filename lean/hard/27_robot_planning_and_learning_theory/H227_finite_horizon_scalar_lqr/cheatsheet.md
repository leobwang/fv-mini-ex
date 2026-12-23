# H227 · Finite-horizon scalar LQR: the Riccati recursion is the optimal cost: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). A good warm-up, not required, is
[M388](../../../medium/27_robot_planning_and_learning_theory/M388_lqr_one_step_completing_square/problem.lean): it
proves milestone 1 and the core of milestone 2 for a single step. **New here:** sums over `Finset.range`, induction
where the other arguments change, a witness built by induction, and these words from control:

- *LQR* (linear-quadratic regulator): the next state is linear in the state and the command, and the cost is
  quadratic in both. *Scalar* means that both are single real numbers. *Finite horizon* means a fixed number `N`
  of steps.
- The *cost weights* are `q` for being away from the target, `r` for using the command, and `qf` for the final
  distance.
- The *Riccati step* `riccati a b q r p` turns the weight `p` of the next state into the weight of the present
  state. `Pk a b q r qf k` is the weight with `k` steps to go.
- The *gain* is the constant in the best command `u = -gain a b r p * x`. Such a command is called *linear
  feedback*: it is computed from the present state.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `P` has nothing to do with the weights `Pk`.
- `G : Prop` alone is a goal that the step leaves alone. `Q n` and `Q n x` are statements about `n` and `x`.
- Placeholders are written as Lean binders, such as `(m n : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `traj a b x0 u k` | the state after `k` steps from `x0` with the commands `u 0, u 1, …` |
| `cost a b q r qf N x0 u` | the total cost of `N` steps, final cost included |
| `∑ k ∈ Finset.range N, f k` | `f 0 + f 1 + … + f (N - 1)`; it is `0` for `N = 0` |
| `Pk a b q r qf k` | the weight with `k` steps to go: `qf`, then `k` Riccati steps |
| `N - 1 - k` | the steps still to go after the step at time `k`. Subtraction on `ℕ` stops at 0, but here `k < N` |
| `fun j => u (j + 1)` | the commands `u 1, u 2, …`: the first one is dropped |
| `cost … N (…) fun j => u (j + 1)` | the same as `cost … N (…) (fun j => u (j + 1))`. Lean may print a last argument `fun` without parentheses |
| `fun j => v j` | the same as `v` |
| `-gain a b r p * x` | `(-gain a b r p) * x` |

An example with numbers: `a = b = q = r = 1` and `qf = 0`. The weights are `Pk 0 = 0`, `Pk 1 = 1` and
`Pk 2 = 1 + 1 - 1/2 = 3/2`. Start at `x0 = 1` with `N = 2`. At time 0 there is `N - 1 - 0 = 1` step to go afterwards, so
`u 0 = -gain (Pk 1) * 1 = -1/2` and the next state is `1/2`. Then `u 1 = -gain (Pk 0) * 1/2 = 0`. The cost is
`1 + 1/4 + 1/4 + 0 = 3/2 = Pk 2 * x0 ^ 2`.

---

## Part 1 · `one_step` (milestone 1)

Statement: `q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2` equals
`riccati a b q r p * x ^ 2 + (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2`. The first summand does not contain `u`. The
second is a positive number times a square, and one choice of `u` makes it 0.

**R1 · `unfold f`** changes the **goal**: every `f …` becomes its body. Several names work at once:
`unfold f g`. The guide's own function is `share m n = m / (m + n)`. Placeholders: `(m n : ℝ)`.

| Before | After `unfold share` |
|---|---|
| `⊢ P (share m n)` | `⊢ P (m / (m + n))` |

**R2 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/ d` is left. It needs
`d ≠ 0`, and it proves that itself when the signs of the parts of `d` are in the context (`0 < r`, `0 ≤ p`). It
may also reorder factors. Placeholders: `(y z w d : ℝ) (hd : 0 < d)`.

| Before | After |
|---|---|
| `⊢ y - z ^ 2 / d = w` | `⊢ y * d - z ^ 2 = d * w` |

**R3 · `ring`** **closes** an equation between polynomials. Anything it cannot compute with, such as a `∑` or
`traj …`, counts as one unknown. It does not use hypotheses. Placeholders: `(y z d : ℝ)`.

| Before | After |
|---|---|
| `⊢ (y * d + z) ^ 2 = d * (y ^ 2 * d + 2 * y * z) + z ^ 2` | no goals |

---

## Part 2 · `Pk_nonneg` (milestone 2)

Statement: `0 ≤ Pk a b q r qf k` for every `k`. Milestone 1 can only be used with a weight `p ≥ 0`, and this
supplies it.

The guide's recursive function is `save s 0 = s`, `save s (n + 1) = 2 * save s n + 1`.

**R4 · `induction n with`** changes the **goal list**: the goal at `0`, and the goal at `n + 1` with the claim for
`n` as `ih`. Write `| zero => …` and `| succ n ih => …` below it. Placeholders: `(Q : ℕ → Prop) (n : ℕ)`.

| Before | Goal `zero` | Goal `succ` |
|---|---|---|
| `⊢ Q n` | `⊢ Q 0` | `ih : Q n ⊢ Q (n + 1)` |

**R5 · `exact h`** **closes** the goal also when `h` and the goal only differ by definitions that compute.
Placeholders: `(s : ℝ)`.

| Before | After |
|---|---|
| `h : 0 ≤ s ⊢ 0 ≤ save s 0` | no goals |

**R6 · `rw [f]`** for a recursive `f` changes the **goal**: one step of the recursion. Placeholders:
`(s : ℝ) (n : ℕ)`.

| Before | After `rw [save]` |
|---|---|
| `⊢ P (save s (n + 1))` | `⊢ P (2 * save s n + 1)` |
| `⊢ P (save s 0)` | `⊢ P s` |

**R7 · `positivity`** **closes** a goal `0 ≤ e` or `0 < e`. It reads the sign off the shape of `e`: sums, products,
quotients, even powers. For a part like `save s n` it looks for the sign in the context. It gives up on a `-`
between two terms. Placeholders: `(s m t : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `hm : 0 < m, hn : 0 ≤ save s n ⊢ 0 ≤ (m + t ^ 2 * save s n) * t ^ 2` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1: the sign of a difference.** `positivity` fails on `0 ≤ m - m ^ 2 / (m + n)`. On paper, over the common
denominator: `m * (m + n) - m ^ 2 = m * n`. State that as `hform`, prove it with R2 and R3, and rewrite:

| Before | After `rw [hform]` | After `positivity` |
|---|---|---|
| `⊢ 0 ≤ m - m ^ 2 / (m + n)` | `⊢ 0 ≤ m * n / (m + n)` | no goals |

---

## Part 3 · `traj_shift` (milestone 3)

Statement: `traj a b x0 u (k + 1) = traj a b (a * x0 + b * u 0) (fun j => u (j + 1)) k`. The state after `k + 1` steps
from `x0` is the state after `k` steps from the *next* state, with the first command dropped. `traj` is defined by
its last step; this lemma gives you the first step. Uses R4 and R6 as well.

**R8 · `rfl`** **closes** an equation whose two sides compute to the same thing. Placeholders:
`(s : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ 2 * save s n + 1 = save s (n + 1)` | no goals |

---

## Part 4 · `cost_succ` (milestone 4)

Statement: the cost of `N + 1` steps is `q * x0 ^ 2 + r * u 0 ^ 2` plus the cost of `N` steps from `a * x0 + b * u 0` with
the commands `fun j => u (j + 1)`. Uses R1, R3 and R6 as well.

**R9 · `rw [Finset.sum_range_succ']`** changes the **goal**: the term for `0` leaves the sum, and the others are
counted from `0` again. The version without the prime, `Finset.sum_range_succ`, takes out the *last* term.
Placeholders: `(f : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ k ∈ Finset.range (n + 1), f k)` | `⊢ P (∑ k ∈ Finset.range n, f (k + 1) + f 0)` |

**R10 · `simp only [T]`** changes the **goal**: it rewrites with the equation `T` everywhere, also under `∑`, for
every `k`. `rw` cannot go under `∑`. `simp` may print the summation variable as `x`; its name means nothing. Placeholders: `(f g : ℕ → ℝ) (T : ∀ k, f (k + 1) = g k)`.

| Before | After |
|---|---|
| `⊢ P (∑ k ∈ Finset.range n, f (k + 1) ^ 2)` | `⊢ P (∑ x ∈ Finset.range n, g x ^ 2)` |

### Worked combination (W2, on objects that are not the exercise's)

**W2: the first term, and a rule for the others.** `T : ∀ k, f (k + 1) = g k` plays the role of milestone 3. The goal
at the start, after R9 and after R10; then `ring` closes it:

```lean-goal
⊢ ∑ k ∈ Finset.range (n + 1), f k ^ 2 + z = f 0 ^ 2 + (∑ k ∈ Finset.range n, g k ^ 2 + z)
⊢ ∑ k ∈ Finset.range n, f (k + 1) ^ 2 + f 0 ^ 2 + z = f 0 ^ 2 + (∑ k ∈ Finset.range n, g k ^ 2 + z)
⊢ ∑ x ∈ Finset.range n, g x ^ 2 + f 0 ^ 2 + z = f 0 ^ 2 + (∑ x ∈ Finset.range n, g x ^ 2 + z)
```

---

## Part 5 · `prepend` (milestone 5)

This is a function to write, not a proof: `prepend c v` is the sequence `c, v 0, v 1, …`.

**R11 · `| 0 => …` and `| k + 1 => …`** define a function on `ℕ` by its value at `0` and its value at `k + 1`. The
second line may use `k`. The guide's example is `bump w`, the sequence `7, 2 * w 0, 2 * w 1, …`:

```lean
noncomputable def bump (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 7
  | k + 1 => 2 * w k
```

---

## Part 6 · `riccati_lower_bound`

Statement: `Pk a b q r qf N * x0 ^ 2 ≤ cost a b q r qf N x0 u` for every command sequence `u`. Induction on `N`: pay for
the first step (milestone 4), bound the rest by `ih` at the next state, then use milestone 1. Uses R6 and R7 as
well.

**R12 · `induction n generalizing x with`** changes the **goal list** like R4, but `ih` holds for every `x`. List all
arguments that are different after one step: `generalizing x0 u`. Placeholders:
`(Q : ℕ → ℝ → Prop) (n : ℕ) (x : ℝ)`.

| Before | Goal `zero` | Goal `succ` |
|---|---|---|
| `⊢ Q n x` | `⊢ Q 0 x` | `ih : ∀ (x : ℝ), Q n x ⊢ Q (n + 1) x` |

**R13 · `simp [f, g]`** opens the named definitions and **closes** a goal that is then clear. A sum over
`Finset.range 0` becomes `0`. Placeholders: `(f : ℕ → ℝ) (s : ℝ)`.

| Before | After `simp [save]` |
|---|---|
| `⊢ ∑ k ∈ Finset.range 0, f k + save s 0 = s` | no goals |

**R14 · `rw [T]`** changes the **goal**: `T` is an equation you have proved, and its left side becomes its right side.
Lean finds the arguments of `T` by matching. The guide's theorem is
`save_step : save s (n + 1) = save (2 * s + 1) n`. Placeholders: `(s : ℝ) (n : ℕ)`.

| Before | After `rw [save_step]` |
|---|---|
| `⊢ P (save s (n + 1))` | `⊢ P (save (2 * s + 1) n)` |

**R15 · `have h := ih a w`** changes the **context**: it adds a `∀` fact at the values you choose. The same works for
any theorem: `have h := T a b hr hp x u`, with the arguments in the order of its statement. Placeholders:
`(ih : ∀ (x : ℝ) (w : ℕ → ℝ), Q x w)`.

| Before | After `have h := ih (y + w 0) (fun j => w (j + 1))` |
|---|---|
| `⊢ G` | `h : Q (y + w 0) fun j => w (j + 1) ⊢ G` |

**R16 · `linarith`** **closes** a goal `≤`, `<` or `=` that follows from the hypotheses by adding them up with constant
factors. It treats a product of variables, or `cost …`, as one unknown. So it does not know that a square is `≥ 0`;
that must be in the context. Placeholders: `(e c m t y : ℝ)`.

| Before | After |
|---|---|
| `h1 : m * y ^ 2 ≤ c, h2 : e + m * y ^ 2 = t + m * t ^ 2, h3 : 0 ≤ m * t ^ 2 ⊢ t ≤ e + c` | no goals |

### Worked combination (W3, on objects that are not the exercise's)

**W3: a lower bound by induction.** A cart starts at `x`, makes the moves `w 0, w 1, …` and then returns to `0`.
`drive n x w` is the distance it drives: `drive 0 x w = |x|` and
`drive (n + 1) x w = |w 0| + drive n (x + w 0) (fun j => w (j + 1))`. Claim: `|x| ≤ drive n x w`. The step case:

| Step | State after it |
|---|---|
| induction (R12) | `ih : ∀ (x : ℝ) (w : ℕ → ℝ), \|x\| ≤ drive n x w ⊢ \|x\| ≤ drive (n + 1) x w` |
| `rw [drive]` (R6) | `⊢ \|x\| ≤ \|w 0\| + drive n (x + w 0) fun j => w (j + 1)` |
| `have hnext := ih …` (R15) | `hnext : \|x + w 0\| ≤ drive n (x + w 0) fun j => w (j + 1) ⊢ \|x\| ≤ \|w 0\| + drive n (x + w 0) fun j => w (j + 1)` |
| `have hstep : …` (triangle inequality) | `hstep : \|x\| ≤ \|x + w 0\| + \|w 0\| ⊢ \|x\| ≤ \|w 0\| + drive n (x + w 0) fun j => w (j + 1)` |
| `linarith` (R16) | no goals |

---

## Part 7 · `riccati_attained`

Statement: there is a command sequence `u` that follows the feedback at every time `k < N`, and it costs exactly
`Pk a b q r qf N * x0 ^ 2`. Induction on `N` again. Here `ih` gives you a sequence `v` for the last `N` steps, and you
put the best first command in front of it. Uses R3, R6, R8, R12, R13 and R14 as well.

**R17 · `refine ⟨w, ?_, ?_⟩`** changes the **goal list**: you give the object `w`, and one goal is left for each
property. Placeholders: `(A B : (ℕ → ℝ) → Prop) (w : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ v, A v ∧ B v` | `⊢ A w`, `⊢ B w` |

**R18 · `intro k hk`** changes the **goal and the context**: it fixes one `k` and assumes the bound. Placeholders:
`(Q : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∀ k < n, Q k` | `k : ℕ, hk : k < n ⊢ Q k` |

**R19 · `omega`** **closes** goals about `ℕ` with `+`, `-`, `<`, `≤`, `=`. It knows that `ℕ` subtraction stops at 0. It
also closes any goal when the hypotheses about `ℕ` contradict each other. Placeholders: `(n k : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ n + 2 - 1 - (k + 1) = n - k` | no goals |
| `hk : k < 0 ⊢ G` | no goals |

**R20 · `obtain ⟨w, hw, hc⟩ := h`** changes the **context**: it unpacks an `∃ … ∧ …` into the object and its two
properties. `h` can also be `ih` at a value: `obtain ⟨w, hw, hc⟩ := ih (…)`. Placeholders:
`(A B : (ℕ → ℝ) → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∃ v, A v ∧ B v ⊢ G` | `w : ℕ → ℝ, hw : A w, hc : B w ⊢ G` |

**R21 · `cases k with`** changes the **goal list**: the goal at `0` and the goal at `k + 1`. Hypotheses about `k`
change too. There is no `ih`. Write `| zero => …` and `| succ k => …`. Placeholders:
`(Q : ℕ → Prop) (n k : ℕ)`.

| Before | Goal `zero` | Goal `succ` |
|---|---|---|
| `hk : k < n ⊢ Q k` | `hk : 0 < n ⊢ Q 0` | `hk : k + 1 < n ⊢ Q (k + 1)` |

**R22 · `simp only [f]`** for an `f` given by cases (R11) changes the **goal**: `f` at `0` and at `k + 1` become their
values, at all places at once. Placeholders: `(w : ℕ → ℝ)`.

| Before | After `simp only [bump]` |
|---|---|
| `⊢ P (bump w 0) fun j => bump w (j + 1)` | `⊢ P 7 fun j => 2 * w j` |

**R23 · `exact hv k (by omega)`** **closes** the goal with a fact about all `k < n`; `omega` proves the bound.
Placeholders: `(Q : ℕ → Prop) (n k : ℕ)`.

| Before | After |
|---|---|
| `hv : ∀ k < n, Q k, hk : k + 1 < n + 1 ⊢ Q k` | no goals |

**R24 · `rw [T hm hn]`** changes the **goal** like R14, for an equation `T` with hypotheses. You give their proofs, and
such a proof may itself be a theorem with arguments: `rw [T hm (T' hn k)]`. The guide's theorem is
`share_eq : share m n * y = y - n * y / (m + n)`, which needs `0 < m` and `0 ≤ n`. Placeholders:
`(m n z : ℝ) (hm : 0 < m) (hn : 0 ≤ n)`.

| Before | After `rw [share_eq hm hn]` |
|---|---|
| `⊢ P (share m n * z)` | `⊢ P (z - n * z / (m + n))` |

### Worked combination (W4, on objects that are not the exercise's)

**W4: a sequence built from the front.** Claim: some `w` has `w 0 = 7` and `w k = 7 * 2 ^ k` for all `k < n + 1`. In the
step, `ih` gives `w`, and the new sequence is `bump w`. The last goal, for `k < n + 2`:

| Step | State after it |
|---|---|
| `obtain ⟨w, hw0, hw⟩ := ih` (R20) | `hw : ∀ k < n + 1, w k = 7 * 2 ^ k ⊢ ∃ w, w 0 = 7 ∧ ∀ k < n + 1 + 1, w k = 7 * 2 ^ k` |
| `refine ⟨bump w, rfl, ?_⟩` (R17) | `⊢ ∀ k < n + 1 + 1, bump w k = 7 * 2 ^ k` |
| `intro k hk` (R18) | `hk : k < n + 1 + 1 ⊢ bump w k = 7 * 2 ^ k` |
| cases, `k = 0` (R21) | `⊢ bump w 0 = 7 * 2 ^ 0` |
| cases, `k + 1` (R21) | `hk : k + 1 < n + 1 + 1 ⊢ bump w (k + 1) = 7 * 2 ^ (k + 1)` |
| `simp only [bump]` (R22) | `⊢ 2 * w k = 7 * 2 ^ (k + 1)` |
| `rw [hw k (by omega)]` (R23) | `⊢ 2 * (7 * 2 ^ k) = 7 * 2 ^ (k + 1)` |
| `ring` (R3) | no goals |

---

## Traps

- `induction N with` without `generalizing` leaves an `ih` about the *old* `x0` and `u`. Then `ih (a * x0 + b * u 0)`
  is the error "Function expected".
- In `one_step`, `ring` right after `unfold` fails: it leaves terms with `(r + p * b ^ 2)⁻¹`. Run `field_simp` in
  between.
- `positivity` fails on `0 ≤ riccati …`, opened or not, because of the `-` in the formula. Prove `hform` first.
- `positivity` proves `0 ≤ (r + b ^ 2 * Pk a b q r qf N) * (…) ^ 2` only when `0 ≤ Pk a b q r qf N` is in the
  context.
- `Finset.sum_range_succ` (no prime) splits off the last step. You need the first one.
- In `cost_succ`, `rw [traj_shift]` changes only the final state outside the sum. Use `simp only`.
- `linarith` in the lower bound fails without `hsq`. The square is one unknown to it.
- `Pk` counts the steps to go, not the time. The first command uses `Pk … (N - 1)` and the last one `Pk … 0`.
- `rw [hcost]` does not find `cost … v` while the goal still says `prepend …`. Open `prepend` first. The printed
  `fun j => v j` that remains is no obstacle: Lean treats it as `v`.
- `hv k _` does not fit the goal while the index reads `N + 1 - 1 - (k + 1)`. Rewrite it with `hidx`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open definitions | `unfold f g` | R1 |
| clear `/ d` | `field_simp`, with the signs of the parts of `d` in the context | R2 |
| polynomial identity, or reorder summands | `ring` | R3 |
| induction on `n` | `induction n with`, `\| zero => …`, `\| succ n ih => …` | R4 |
| induction where `x` and `w` change | `induction n generalizing x w with` | R12 |
| one step of a recursive `f` | `rw [f]` | R6 |
| both sides compute to the same | `rfl`; for a known fact `exact h` | R8, R5 |
| `0 ≤ e` or `0 < e` | `positivity` | R7 |
| sign of a difference | prove `hform : (difference) = (no minus)`, `rw [hform]`, `positivity` | W1 |
| first term out of a sum | `rw [Finset.sum_range_succ']` | R9 |
| rewrite under `∑` | `simp only [T]` | R10 |
| a sequence by cases | `\| 0 => …` and `\| k + 1 => …`; open it with `simp only [f]` | R11, R22 |
| base case with `Finset.range 0` | `simp [f, g]` | R13 |
| use an equation you proved | `rw [T]`, or `rw [T hm hn]` | R14, R24 |
| `ih` at other values | `have h := ih a w` | R15 |
| add up inequalities | `linarith` | R16 |
| give a witness | `refine ⟨w, ?_, ?_⟩` | R17 |
| unpack a witness | `obtain ⟨w, hw, hc⟩ := h` | R20 |
| prove `∀ k < n, …` | `intro k hk`, then `cases k with` | R18, R21 |
| `ℕ` index equation, impossible `k < 0` | `omega` | R19 |
| use `hv : ∀ k < n, …` | `exact hv k (by omega)` | R23 |
| see the state | infoview | |
