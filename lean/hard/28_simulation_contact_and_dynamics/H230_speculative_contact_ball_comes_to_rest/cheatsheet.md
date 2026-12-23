# H230 · A speculative-contact ball never penetrates, never gains energy, and comes to rest: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). Good warm-ups, not required, are E035 (`linarith`) and E037
(`positivity`). **New here:** `max` with case splits, `nlinarith`, rounding up with `⌈…⌉₊`, induction that starts at a
given number, and these words from simulation:

- *Semi-implicit Euler*: a time step that first changes the velocity (`v - g * h`) and then moves the ball with the
  *new* velocity.
- *Penetration*: the height is negative, so the ball is inside the ground.
- *Speculative contact*: before the move, the step looks ahead. The velocity that lands exactly on the ground is
  `-(y / h)`. A smaller velocity would penetrate, so the step raises it to that value. This is the `max`.
- A *flight* is a step where the ground does nothing. A *contact* is a step where it does.
- *Energy per unit of mass*: `v ^ 2 / 2` (kinetic) plus `g * y` (potential).

The model does not check everything about a real ball: it has one dimension, no bounce (restitution 0), no friction,
and exact real numbers instead of floats.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal.
- `G : Prop` alone is a goal that the step leaves alone. `Q n` is a statement about `n`.
- Placeholders are written as Lean binders, such as `(a b : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The three main theorems end in a bare `sorry`. Replace it by `by` and indented tactics.

## Reading the goals

| You see | It means |
|---|---|
| `s.1`, `s.2` | the height and the velocity of the state `s` |
| `s.1 / h` | the speed that takes the ball from height `s.1` to the ground in one step |
| `max a b` | the larger of `a` and `b` |
| `run g h s0 k` | the state after `k` steps from `s0`; `(run g h s0 k).1` is its height |
| `⌈x⌉₊` | the real number `x` rounded up to a natural number (`0` for a negative `x`) |
| `↑n` | the natural number `n` as a real number |
| `∃ K ≤ N, …` | there is a `K` with `K ≤ N` and `…` |
| `∀ k ≥ K, …` | for every `k` with `K ≤ k`; so "from step `K` on" |

An example with numbers: `g = 1`, `h = 1`, start `(3, 0)`. The states are `(3, 0)`, `(2, -1)`, `(0, -2)`, `(0, 0)`, and
then `(0, 0)` forever. The energies are `3`, `5/2`, `2`, `0`. The first two steps are flights and cost `1/2` each. The
third step is a contact. The bound of the last theorem is `⌈2 * 3 / 1⌉₊ + 2 = 8`; the ball needs only 3 steps.

---

## Part 1 · `step_nonneg` (milestone 1)

Statement: the height after one step is `≥ 0`. The state before the step can be anything.

The guide's own function is a bill: `bill r c x = (x - max (r * x) c, max (r * x) c)`, written with a `let` as in the
exercise. The fee is the share `r` of the amount `x`, but at least `c`.

**R1 · `simp only [f]`** changes the **goal**: `f …` becomes its body. It also computes every `let` and every `.1` and
`.2` of a pair. Several names work at once: `simp only [f, g]`. Placeholders: `(r c x : ℝ)`.

| Before | After `simp only [bill]` |
|---|---|
| `⊢ P (bill r c x).1` | `⊢ P (x - max (r * x) c)` |

**R2 · `le_max_left`, `le_max_right`** change the **context**: `le_max_left a b : a ≤ max a b` and
`le_max_right a b : b ≤ max a b`. Write `have hmax : b ≤ max a b := le_max_right _ _`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `hmax : b ≤ max a b ⊢ G` |

**R3 · `mul_le_mul_of_nonneg_left h1 hc.le`** changes the **context**: it multiplies the inequality `h1` by `c` from the
left. It needs `0 ≤ c`, and `hc.le` makes that from `hc : 0 < c`. Placeholders: `(a b c : ℝ)`.

| Before | After `have hmul := mul_le_mul_of_nonneg_left h1 hc.le` |
|---|---|
| `h1 : a ≤ b, hc : 0 < c ⊢ G` | `hmul : c * a ≤ c * b ⊢ G` |

**R4 · `field_simp`** changes the **goal**: it cancels `/ c`, or multiplies an equation out until no `/ c` is left. It
needs `c ≠ 0`, and it finds that from `0 < c` in the context. If the result is obvious, it closes the goal; otherwise
finish with `ring` (R7). Placeholders: `(a b c d : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ c * (a / c) = a` | no goals |
| `⊢ a + b / c = d` | `⊢ a * c + b = c * d` |

**R5 · `linarith`** **closes** a linear goal (`≤`, `<`, `=`) by adding up hypotheses. A product of variables or a `max`
counts as one unknown. For the goal `False` it looks for a contradiction between the hypotheses. Placeholders:
`(a b c m : ℝ)`.

| Before | After |
|---|---|
| `h1 : c * a ≤ c * m, h2 : c * a = -b ⊢ 0 ≤ b + c * m` | no goals |
| `h1 : a ≤ b, h2 : b + 1 ≤ a ⊢ False` | no goals |

---

## Part 2 · `flight_energy` (milestone 2)

Statement: a flight lowers the energy by exactly `(g * h) ^ 2 / 2`. Uses R1 as well.

**R6 · `rw [max_eq_left h1]`, `rw [max_eq_right h1]`** change the **goal**: `max a b` becomes `a` when `h1 : b ≤ a`, and
`b` when `h1 : a ≤ b`. The proof can be written on the spot: `rw [max_eq_right (by linarith)]`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `h1 : b ≤ a ⊢ P (max a b)` | `h1 : b ≤ a ⊢ P a` |
| `h1 : a ≤ b ⊢ P (max a b)` | `h1 : a ≤ b ⊢ P b` |

**R7 · `ring`** **closes** an equation between polynomials. Anything it cannot compute with counts as one unknown. It
does not use hypotheses. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ (a - b) ^ 2 / 2 + a * b = a ^ 2 / 2 + b ^ 2 / 2` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1: a `max` inside a definition.** With `h1 : c ≤ r * x`:

| Step | State after it |
|---|---|
| start | `⊢ (bill r c x).1 = (1 - r) * x` |
| `simp only [bill]` (R1) | `⊢ x - max (r * x) c = (1 - r) * x` |
| `rw [max_eq_left h1]` (R6) | `⊢ x - r * x = (1 - r) * x` |
| `ring` (R7) | no goals |

---

## Part 3 · `contact_step` (milestone 3)

Statement: a contact lands exactly on the ground with velocity `-(s.1 / h)`, and it does not raise the energy.
This holds for every real `g`. Uses R1, R4, R6 and R7 as well.

**R8 · `positivity`** **closes** a goal `0 ≤ e` or `0 < e`. It reads the sign off the shape of `e`: sums, products,
quotients, even powers. For a letter, or a part like `p.1`, it looks for the sign in the context. It gives up on a `-`
between two terms. Placeholders: `(p : ℝ × ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `hp : 0 ≤ p.1, hc : 0 < c ⊢ 0 ≤ p.2 ^ 2 / 3 + p.1 / c` | no goals |

**R9 · `generalize t = w at *`** changes the **goal and the context**: every copy of the term `t` becomes the new variable
`w`. What `t` was is forgotten, so first collect the facts about `t` that you need. Placeholders:
`(a c : ℝ) (P Q : ℝ → Prop)`.

| Before | After `generalize a / c = w at *` |
|---|---|
| `h1 : Q (a / c) ⊢ P (a / c)` | `w : ℝ, h1 : Q w ⊢ P w` |

**R10 · `nlinarith [facts]`** **closes** an inequality with products. It multiplies hypotheses and facts in pairs, then
runs `linarith`. Good facts are squares, `sq_nonneg t : 0 ≤ t ^ 2`, and products of two nonnegative numbers,
`mul_nonneg h1 h2`. `sub_nonneg.mpr h` turns `h : a ≤ b` into `0 ≤ b - a`. Placeholders: `(a b c : ℝ)`.

| Before | Closed by |
|---|---|
| `ha : 0 ≤ a, h1 : a ≤ b ⊢ a ^ 2 ≤ a * b + c ^ 2` | `nlinarith [mul_nonneg ha (sub_nonneg.mpr h1), sq_nonneg c]` |
| `⊢ a * b ≤ (a ^ 2 + b ^ 2) / 2` | `nlinarith [sq_nonneg (a - b)]` |
| `hb : 0 ≤ b, h1 : a ≤ -b ⊢ b ^ 2 ≤ a ^ 2` | `nlinarith` |

To find the square, work backwards on paper: replace what a hypothesis bounds, bring everything to one side, and look
at what must be `≥ 0`. In the second row that is `(a ^ 2 - 2 * a * b + b ^ 2) / 2`.

---

## Part 4 · `rest_step` (milestone 4)

Statement: from height 0 with a velocity `≤ 0`, one step gives `(0, 0)`. Uses R1, R5, R6 and R8 as well.

**R11 · `rw [zero_div]`, `neg_zero`, `mul_zero`, `add_zero`** change the **goal**: `0 / c`, `-0`, `a * 0` and `a + 0`
become `0`, `0`, `0` and `a`. `rw` fails on a lemma that has nothing to rewrite, so list only those that occur in the
goal now. In `rest_step`, `mul_zero` and `add_zero` have nothing to do until the `max` is gone. Placeholders:
`(a c : ℝ)`.

| Before | After `rw [h1]` | After `rw [zero_div]` | After `rw [neg_zero]` |
|---|---|---|---|
| `h1 : a = 0 ⊢ P (-(a / c))` | `⊢ P (-(0 / c))` | `⊢ P (-0)` | `⊢ P 0` |

---

## Part 5 · `flight_count` (milestone 5)

Statement: if the steps `0, …, n - 1` are all flights, the energy after `n` steps is `E g s0 - n * ((g * h) ^ 2 / 2)`. Uses
R7 as well.

The guide's recursive function is `save x 0 = x`, `save x (n + 1) = 2 * save x n + 1`.

**R12 · `induction n with`** changes the **goal list**: the goal at `0`, and the goal at `n + 1` with the claim for `n` as
`ih`. Write `| zero => …` and `| succ n ih => …` below it. A hypothesis `hA` about `n` becomes one about `n + 1`, and `ih`
now starts with that hypothesis for `n`: prove it to use `ih`. Placeholders: `(Q A : ℕ → Prop) (n : ℕ)`.

| Before | Goal `zero` | Goal `succ` |
|---|---|---|
| `hA : A n ⊢ Q n` | `hA : A 0 ⊢ Q 0` | `ih : A n → Q n, hA : A (n + 1) ⊢ Q (n + 1)` |

**R13 · `rw [f]`** for a recursive `f` changes the **goal**: one step of the recursion. Placeholders: `(x : ℝ) (n : ℕ)`.

| Before | After `rw [save]` |
|---|---|
| `⊢ P (save x (n + 1))` | `⊢ P (2 * save x n + 1)` |

**R14 · `hA j (by omega)`** uses a fact about all `j < n + 1` at one `j`; `omega` proves the bound on `ℕ`. With
`fun j hj => …` in front it proves a whole `∀ j < n, …`. Both **close** a goal, and both can be an argument of a theorem.
Placeholders: `(Q : ℕ → Prop) (n : ℕ)`.

| Before | Closed by |
|---|---|
| `hA : ∀ j < n + 1, Q j ⊢ Q n` | `exact hA n (by omega)` |
| `hA : ∀ j < n + 1, Q j ⊢ ∀ j < n, Q j` | `exact fun j hj => hA j (by omega)` |

**R15 · `T _ h1`** is a theorem `T` with its hypotheses filled in, for `rw`, `exact` or `have`. For `_` Lean finds the value
itself. If `T` proves an `∧`, then `(T _ h1).1` and `(T _ h1).2` are its halves. `exact` also accepts a goal that differs
only by unfolding a definition: `save x (n + 1)` is `2 * save x n + 1`. The guide's theorems are `bill_min`, whose first
half is `bill r c x = (x - c, c)` for `r * x ≤ c`, and `double_nonneg`, `0 ≤ save x n → 0 ≤ 2 * save x n + 1`.

| Before | Step | After |
|---|---|---|
| `h1 : r * x ≤ c ⊢ P (bill r c x)` | `rw [(bill_min _ h1).1]` | `⊢ P (x - c, c)` |
| `hx : 0 ≤ save x n ⊢ 0 ≤ save x (n + 1)` | `exact double_nonneg _ hx` | no goals |

**R16 · `push_cast`** changes the **goal**: it moves the cast from `ℕ` to `ℝ` inwards. `push_cast at h1` does the same in a
hypothesis. Placeholders: `(n : ℕ) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (↑(n + 1) * a)` | `⊢ P ((↑n + 1) * a)` |

---

## Part 6 · `never_penetrates`

Statement: `0 ≤ (run g h s0 k).1` for every `k`, if it holds for `s0`. Uses R15 as well.

**R17 · `cases k with`** changes the **goal list**: the goal at `0` and the goal at `k + 1`. There is no `ih`. Write
`| zero => …` and `| succ k => …`. Placeholders: `(Q : ℕ → Prop) (k : ℕ)`.

| Before | Goal `zero` | Goal `succ` |
|---|---|---|
| `⊢ Q k` | `⊢ Q 0` | `⊢ Q (k + 1)` |

---

## Part 7 · `energy_le`

Statement: `E g (run g h s0 (k + 1)) ≤ E g (run g h s0 k)`, for every real `g`. Uses R5, R8, R13 and R15 as well.

**R18 · `rcases le_total a b with h1 | h1`** changes the **goal list**: two copies of the goal, one with `a ≤ b` and one
with `b ≤ a`. Handle each with `·`. Placeholders: `(a b : ℝ)`.

| Before | First goal | Second goal |
|---|---|---|
| `⊢ G` | `h1 : a ≤ b ⊢ G` | `h1 : b ≤ a ⊢ G` |

In `energy_le` the two numbers are the two arguments of the `max` in `step`, with `run g h s0 k` as the state.

### Worked combination (W2, on objects that are not the exercise's)

**W2: two cases with two different reasons.** Claim: `x ≤ max (x ^ 2) 1`. For a small `x` the `1` is the reason, for a
large `x` the square is.

| Step | State after it |
|---|---|
| start | `⊢ x ≤ max (x ^ 2) 1` |
| two facts about the `max` (R2) | `h2 : x ^ 2 ≤ max (x ^ 2) 1, h3 : 1 ≤ max (x ^ 2) 1 ⊢ x ≤ max (x ^ 2) 1` |
| `rcases le_total x 1 with h1 \| h1` (R18), first goal | `h1 : x ≤ 1 ⊢ x ≤ max (x ^ 2) 1` |
| `linarith` (R5) | no goals |
| second goal | `h1 : 1 ≤ x ⊢ x ≤ max (x ^ 2) 1` |
| `nlinarith` (R10) | no goals |

---

## Part 8 · `comes_to_rest`

Statement: there is a `K ≤ ⌈2 * E g s0 / (g * h) ^ 2⌉₊ + 2` such that the state is `(0, 0)` from step `K` on. Uses R1, R5,
R8 and R13–R16 as well.

**R19 · `generalize hM : t = M`** changes the **goal and the context**: `t` becomes the new variable `M` in the goal, and
`hM : t = M` remembers what it was. Use it to give a long term a short name. Placeholders: `(a : ℝ) (P : ℕ → Prop)`.

| Before | After `generalize hM : ⌈a⌉₊ = M` |
|---|---|
| `⊢ P ⌈a⌉₊` | `M : ℕ, hM : ⌈a⌉₊ = M ⊢ P M` |

**R20 · `by_contra! hno`** changes the **goal and the context**: the goal becomes `False`, and `hno` is the negated goal,
with `¬` pushed inside: `∃` becomes `∀`, and `≤` becomes a `<` the other way round. Placeholders:
`(a b : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ j ≤ n, a j ≤ b j` | `hno : ∀ j ≤ n, b j < a j ⊢ False` |

**R21 · `Nat.le_ceil a`** changes the **context**: rounding up does not make a number smaller. Placeholders: `(a : ℝ)`.

| Before | After `have hceil := Nat.le_ceil a` |
|---|---|
| `⊢ G` | `hceil : a ≤ ↑⌈a⌉₊ ⊢ G` |

**R22 · `rw [div_le_iff₀ hc]`** changes the **goal**, or a hypothesis with `at`: `a / c ≤ b` becomes `a ≤ b * c`, for
`hc : 0 < c`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a / c ≤ b` | `hc : 0 < c ⊢ a ≤ b * c` |

**R23 · `obtain ⟨j, hj, h1⟩ := h`** changes the **context**: it unpacks `∃ j ≤ n, Q j` into the number and its two
properties. Placeholders: `(Q : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `h : ∃ j ≤ n, Q j ⊢ G` | `j : ℕ, hj : j ≤ n, h1 : Q j ⊢ G` |

**R24 · `refine ⟨w, by omega, ?_⟩`** changes the **goal**: you give the `w` for `∃ m ≤ n, Q m`, `omega` proves the bound, and
`Q w` is left. Placeholders: `(Q : ℕ → Prop) (n i : ℕ)`.

| Before | After `refine ⟨i + 1, by omega, ?_⟩` |
|---|---|
| `hi : i ≤ n ⊢ ∃ m ≤ n + 1, Q m` | `hi : i ≤ n ⊢ Q (i + 1)` |

**R25 · `induction k, hk using Nat.le_induction with`** changes the **goal list**: like R12, but it starts at `m`. `hk` is
`k ≥ m`. Write `| base => …` and `| succ k hk ih => …`. Placeholders: `(Q : ℕ → Prop) (m k : ℕ)`.

| Before | Goal `base` | Goal `succ` |
|---|---|---|
| `hk : k ≥ m ⊢ Q k` | `⊢ Q m` | `hk : m ≤ k, ih : Q k ⊢ Q (k + 1)` |

**R26 · `rfl`, `le_rfl`, `neg_nonpos.mpr h1`** **close** a small goal: `rfl : a = a`, `le_rfl : a ≤ a`, and
`neg_nonpos.mpr h1 : -a ≤ 0` for `h1 : 0 ≤ a`. They compute `(a, b).1` and `(a, b).2` by themselves, so they also work
as arguments of a theorem about a pair (R15): `T _ rfl le_rfl`. Placeholders: `(a b : ℝ)`.

| Before | Closed by |
|---|---|
| `⊢ (3, a).1 = 3` | `exact rfl` |
| `⊢ (a, 3).2 ≤ 3` | `exact le_rfl` |
| `h1 : 0 ≤ a ⊢ (b, -a).2 ≤ 0` | `exact neg_nonpos.mpr h1` |

### Worked combinations (W3 and W4, on objects that are not the exercise's)

**W3: how many payments of `c` cover the debt `a`?** Round `a / c` up. After `refine ⟨⌈a / c⌉₊, ?_⟩`:

| Step | State after it |
|---|---|
| `have hceil := Nat.le_ceil (a / c)` (R21) | `hceil : a / c ≤ ↑⌈a / c⌉₊ ⊢ a ≤ ↑⌈a / c⌉₊ * c` |
| `rw [div_le_iff₀ hc] at hceil` (R22) | `hceil : a ≤ ↑⌈a / c⌉₊ * c ⊢ a ≤ ↑⌈a / c⌉₊ * c` |
| `exact hceil` | no goals |

**W4: if three numbers add up to at most 6, one of them is at most 2.**

| Step | State after it |
|---|---|
| start | `h1 : a 0 + a 1 + a 2 ≤ 6 ⊢ ∃ j ≤ 2, a j ≤ 2` |
| `by_contra! hno` (R20) | `hno : ∀ j ≤ 2, 2 < a j ⊢ False` |
| `have h2 := hno 0 (by omega)`, same for `1` and `2` (R14) | `h2 : 2 < a 0, h3 : 2 < a 1, h4 : 2 < a 2 ⊢ False` |
| `linarith` (R5) | no goals |

---

## Traps

- A plain `nlinarith` does not prove the last goal of `contact_step`: it does not find the square. Put the square in
  its list (R10). A split at `w = 2 * (g * h)` (R18) proves the small `w`, but for the large `w` a plain `nlinarith`
  still fails.
- `field_simp` alone does not close `s.1 + h * -(s.1 / h) = 0`; it leaves `s.1 * (1 + -1) = 0`. Put `ring` after it.
- `linarith` does not know that `h * -(s.1 / h)` is `-s.1`. Give it that equation as a fact.
- `ring` in `flight_energy` fails while the `max` is still there. Rewrite it first (R6).
- `ring` in `flight_count` fails on `↑(n + 1)`: to `ring` this cast is one unknown. Use `push_cast` first. The same holds
  for `linarith` and `hcount` in `comes_to_rest`.
- That last `linarith` in `comes_to_rest` also needs `hsq`. Without it, the budget could be used up exactly.
- `positivity` proves `0 ≤ (run g h s0 j).1 / h` only when `0 ≤ (run g h s0 j).1` is in the context. Get it from
  `never_penetrates`.
- `induction k with` in `comes_to_rest` starts at 0, where nothing is known. Its `ih` begins with `k ≥ j + 2 → …`, and you
  cannot prove that. Use `Nat.le_induction` (R25).
- With `K = j + 1` the proof gets stuck: after a contact the ball is on the ground, but its velocity is still
  `-(s.1 / h)`. The next step makes it 0.
- Naming the bound in `comes_to_rest` (R19) is optional: it only keeps the goals short. Without it, write out the
  whole `⌈…⌉₊` where the skeleton says `N`, and leave out `rw [hN]`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition with `let` | `simp only [f]` | R1 |
| a lower bound for a `max` | `le_max_left _ _`, `le_max_right _ _` | R2 |
| multiply an inequality by `c > 0` | `mul_le_mul_of_nonneg_left h1 hc.le` | R3 |
| cancel `/ c` | `field_simp`, then `ring` if something is left | R4, R7 |
| add up inequalities, or contradict them | `linarith` | R5 |
| replace a `max` by its larger argument | `rw [max_eq_left h1]`, `rw [max_eq_right h1]` | R6 |
| polynomial identity | `ring` | R7 |
| `0 ≤ e` or `0 < e` | `positivity` | R8 |
| name a term and forget what it was | `generalize t = w at *` | R9 |
| name a term and remember it | `generalize hM : t = M` | R19 |
| two cases | `rcases le_total a b with h1 \| h1` | R18 |
| an inequality with products | `nlinarith [mul_nonneg h1 h2, sq_nonneg t]` | R10 |
| clean up zeros | `rw [zero_div]`, `neg_zero`, `mul_zero`, `add_zero`: only those that occur now | R11 |
| induction from `0` / from `m` | `induction n with` / `induction k, hk using Nat.le_induction with` | R12, R25 |
| only the cases `0` and `k + 1` | `cases k with` | R17 |
| one step of a recursive `f` | `rw [f]` | R13 |
| use `∀ j < n + 1, …` | `hA j (by omega)` | R14 |
| use a theorem with hypotheses | `rw [T _ h1]`, `exact T _ h1`, `(T _ h1).1` | R15 |
| `↑(n + 1)` → `↑n + 1` | `push_cast`, `push_cast at h1` | R16 |
| suppose the goal is false | `by_contra! hno` | R20 |
| use `⌈a / c⌉₊` | `Nat.le_ceil (a / c)`, then `rw [div_le_iff₀ hc] at …` | R21, R22 |
| unpack / prove `∃ j ≤ n, …` | `obtain ⟨j, hj, h1⟩ := h` / `refine ⟨w, by omega, ?_⟩` | R23, R24 |
| `(0, a).1 = 0`, `(a, 0).2 ≤ 0` | `rfl`, `le_rfl` | R26 |
| `-a ≤ 0` from `0 ≤ a` | `neg_nonpos.mpr h1` | R26 |
| see the state | infoview | |
