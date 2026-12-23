# H226 · UCB1 with two arms: logarithmic pulls of the bad arm on the good event: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** counting with `Finset.filter` and `card`, induction that
starts at 2, inequalities with `Real.sqrt` and `Real.log`, and the bandit algorithm UCB1:

- A *bandit* is a repeated choice between *arms*. Each pull of arm `i` gives a random reward with mean `μ i`. The
  learner does not know the means, so it must pull the bad arm sometimes, to find out that it is bad.
- *UCB1* (upper confidence bound) gives each arm an *index*: the estimate `est i t` plus a *bonus*
  `√(2 log t / n)`, where `n` is the number of pulls of the arm so far. It pulls the arm with the larger index. The
  bonus is large for an arm with few pulls and shrinks when that arm is pulled. While the arm is not pulled, its bonus
  grows slowly with `log t`. So UCB1 keeps coming back to arm 1, and the bound on its count contains `log T` instead of
  being a constant.
- The *gap* is `μ 0 - μ 1`, the mean reward lost by one pull of arm 1. The *pseudo-regret* is the gap times the
  number of pulls of arm 1.
- The *good event* says that from round 2 on every estimate is within its bonus of the true mean. Here it is a
  hypothesis, so nothing in this file is random. The estimates are any functions that satisfy it; no sampling model
  connects them to rewards.
- The *probabilistic half*, not proved here, is about independent rewards in `[0, 1]` whose averages are the estimates.
  Hoeffding's inequality (a sample mean is rarely far from the true mean) then makes a violation in round `t` unlikely:
  its probability is of order `1 / t³`, after adding up over the possible counts `n < t`. The full UCB1 theorem sums
  such probabilities over the rounds, which adds a constant to the expected regret.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `have` or `apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(a b : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `pulls t = 1` | arm 1 is pulled in round `t` |
| `Finset.range t` | the finite set `{0, …, t - 1}` |
| `{s ∈ Finset.range t \| pulls s = i}` | the rounds before `t` in which arm `i` was pulled (a `Finset.filter`) |
| `s.card`, `s.Nonempty` | the number of elements of the finite set `s`; `s` has an element |
| `insert t s` | the set `s` with `t` added |
| `↑(cnt pulls 1 t)`, `↑t`, `↑2` | a natural number cast into `ℝ` |
| `↑(t + 1)` and `↑t + 1` | add in `ℕ`, then cast; cast, then add in `ℝ`. Equal, but different text (R20) |
| `√x`, `Real.log x` | the square root and the natural logarithm of the real number `x` |
| `\|est i t - μ i\|` | the absolute value: the error of the estimate |
| `index est pulls i t` | `est i t + bonus (cnt pulls i t) t` |
| `¬1 = 0` | in `Fin 2`, the two arms are different; `decide` closes it |

---

## Part 1 · `bad_pulls_le`

Statement: if `pulls` follows UCB1, the good event holds, `μ 1 < μ 0` and `2 ≤ T`, then arm 1 was pulled at most
`8 log T / (μ 0 - μ 1)² + 1` times before round `T`. Milestones 1–4 carry the work: how the count changes in one round, why
it is positive, how large the bonus of arm 1 must be when it is pulled, and what that says about its count. The
theorem itself is an induction on `T`.

### Milestone 1: one round changes a count by 0 or 1

**R1 · `unfold d`** changes the **goal**: it replaces a defined name by its body. `unfold d at h` changes the hypothesis
`h`. Placeholders: `d` defined by `def d (n : ℕ) : ℕ := n + 5`.

| Before | After |
|---|---|
| `⊢ P (d n)` | `⊢ P (n + 5)` |

**R2 · `rw [Finset.range_add_one]`** changes the **goal**. The lemma is `range (n + 1) = insert n (range n)`: the last
element comes out. Placeholders: `(n : ℕ) (P : Finset ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Finset.range (n + 1))` | `⊢ P (insert n (Finset.range n))` |

**R3 · `rw [Finset.filter_insert]`** changes the **goal**: filtering `insert a s` asks whether `a` passes the test, and
filters `s`. Placeholders: `(q : ℕ → Prop) [DecidablePred q] (a : ℕ) (s : Finset ℕ)`. The bracket says that `q` can be
tested by a program, as `pulls s = i` can.

| Before | After |
|---|---|
| `⊢ P (Finset.filter q (insert a s))` | `⊢ P (if q a then insert a (Finset.filter q s) else Finset.filter q s)` |

**R4 · `split_ifs with h`** changes the **goal list and the context**: one goal for each case of the `if`. Every `if` with
the same condition is resolved at once. Placeholders: `(c : Prop) [Decidable c] (x y : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (if c then x else y)` | `h : c ⊢ P x`, `h : ¬c ⊢ P y` |

**R5 · `rw [Finset.card_insert_of_notMem]`** changes the **goal list**. The lemma is `a ∉ s → (insert a s).card = s.card + 1`,
so the goal is rewritten and a side goal `a ∉ s` is added. `simp` closes the side goal when `s` is a filtered `range a`.
Placeholders: `(a : ℕ) (s : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ P (insert a s).card` | `⊢ P (s.card + 1)`, `⊢ a ∉ s` |

If the rewritten goal is an equation with the same two sides, `rw` closes it, and only the side goal is left.

### Milestone 2: arm 1 was pulled at least once

**R6 · `apply Finset.card_pos.mpr`** changes the **goal**. The lemma is `0 < s.card ↔ s.Nonempty`, and `.mpr` uses it from
right to left. In `ℕ`, `1 ≤ m` and `0 < m` are the same by definition, so it applies to both. Placeholders: `(s : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ 1 ≤ s.card` | `⊢ s.Nonempty` |

**R7 · `refine ⟨x, ?_⟩`, then `rw [Finset.mem_filter, Finset.mem_range]`** change the **goal**: you name an element, and its
membership becomes two facts. Placeholders: `(q : ℕ → Prop) [DecidablePred q] (n x : ℕ)`.

| Before | After `refine ⟨x, ?_⟩` | After `rw [Finset.mem_filter, Finset.mem_range]` |
|---|---|---|
| `⊢ (Finset.filter q (Finset.range n)).Nonempty` | `⊢ x ∈ Finset.filter q (Finset.range n)` | `⊢ x < n ∧ q x` |

**R8 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ`, using the hypotheses. It does not work in `ℝ`.
Write `by omega` for one part of a pair: `⟨by omega, h⟩`. Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `h : m + 3 ≤ n ⊢ m < n` | no goals |

**W1: a known element makes a count positive.** R6 → R7 → R8, with `4 ≤ n`:

```lean-goal
⊢ 1 ≤ {k ∈ Finset.range n | k * k = 9}.card
⊢ {k ∈ Finset.range n | k * k = 9}.Nonempty
⊢ 3 ∈ {k ∈ Finset.range n | k * k = 9}
⊢ 3 < n ∧ 3 * 3 = 9
```

### Milestone 3: what a pull of arm 1 says about the bonus

**R9 · parts of `h : A ∧ B ∧ C`, and `rw [← h.2.2 n hn]`.** The parts are `h.1`, `h.2.1` and `h.2.2`. This also works on
`hU : IsUCB pulls est`, whose definition is such an `∧`. The third part is a `∀`, so you give it a number and a proof, and get
an `↔`. `rw` with `←` changes the **goal**: the right side of the `↔` becomes the left side. Placeholders:
`(A B : Prop) (q r : ℕ → Prop) (P : Prop → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ ∀ (k : ℕ), 2 ≤ k → (q k ↔ r k), hn : 2 ≤ n ⊢ P (r n)` | `⊢ P (q n)` |

**R10 · `rw [← not_le]`** changes the **goal**: a strict inequality becomes a negated `≤`. Use it when a fact is known
only for the `≤`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a < b` | `⊢ ¬b ≤ a` |

**R11 · `have h' := abs_le.mp h`** changes the **context**. The lemma is `|a| ≤ b ↔ -b ≤ a ∧ a ≤ b`. `h` can be a
hypothesis with its arguments, such as `hG 0 t ht`. Placeholders: `(a b : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `h : \|a\| ≤ b ⊢ T` | `h' : -b ≤ a ∧ a ≤ b ⊢ T` |

**R12 · `linarith [e₁, e₂]`** **closes** an inequality in `ℝ` that you get by adding known inequalities, each times a number. It uses the
context and the extra facts `e₁, e₂`. It reads both halves of an `∧` hypothesis by itself, so passing the halves is optional; it shows
the reader which ones count. It treats each `√…`, each quotient by a variable and each product as one unknown, after multiplying out.
Placeholders: `(a b c : ℝ)`; here `linarith [h'.1, h'.2]`.

| Before | After |
|---|---|
| `h : a < b, h' : b ≤ c ∧ c ≤ 7 ⊢ 2 * a < 14` | no goals |

**W2: a switching rule read backwards.** A thermostat has `mode n = 0` (heater on) exactly when `temp n ≤ set n`. From
`hoff : mode n = 1` follows `set n < temp n`, by R10 → R9 → `rw [hoff]`, and `decide` closes the last goal:

```lean-goal
⊢ set n < temp n
⊢ ¬temp n ≤ set n
⊢ ¬mode n = 0
⊢ ¬1 = 0
```

### Milestone 4: solve for the count

**R13 · `sub_pos.mpr h`, `Nat.cast_pos.mpr h`, `pow_pos h 2`** are proofs of facts `0 < …`; adding them changes the
**context**. The lemmas are `0 < b - a ↔ a < b`, `(0 : ℝ) < ↑n ↔ 0 < n` and `0 < a → 0 < a ^ n`. In `ℕ`, `1 ≤ n` is accepted for
`0 < n`. `by positivity` (R19) also proves all three from the same hypotheses.
Placeholders: `(a b : ℝ) (n : ℕ) (T : Prop)`.

| Before | After the three `have`s |
|---|---|
| `hab : a < b, hn : 1 ≤ n ⊢ T` | `h1 : 0 < b - a, h2 : 0 < ↑n, h3 : 0 < (b - a) ^ 2 ⊢ T` |

**R14 · `rw [Real.lt_sqrt hx] at h`** changes the **context**. The lemma is `0 ≤ x → (x < √y ↔ x ^ 2 < y)`. The root must stand
alone on the right side: `x < 2 * √y` does not match. Write `Real.lt_sqrt (by linarith)` to prove `0 ≤ x` on the spot.
Placeholders: `(x y : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x, h : x < √y ⊢ T` | `h : x ^ 2 < y ⊢ T` |

**R15 · `rw [lt_div_iff₀ hc]`** changes the **goal**, or the hypothesis `h` with `at h`. The lemma is
`0 < c → (a < b / c ↔ a * c < b)`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a < b / c` | `⊢ a * c < b` |

**W3: solve `x < √(a / n)` for `n`.** R14, then R15 in `h`, then R15 in the goal with `pow_pos hx 2`. `linarith` finishes,
because it treats `x ^ 2 * n` and `n * x ^ 2` as the same unknown:

| Step | State |
|---|---|
| start | `h : x < √(a / n) ⊢ n < a / x ^ 2` |
| R14 | `h : x ^ 2 < a / n ⊢ n < a / x ^ 2` |
| R15 at `h` | `h : x ^ 2 * n < a ⊢ n < a / x ^ 2` |
| R15 | `h : x ^ 2 * n < a ⊢ n * x ^ 2 < a` |

### The induction

**R16 · `induction n, hn using Nat.le_induction with`** changes the **goal list and the context**. It proves `P n` for all
`n ≥ 2` from `P 2` and the step from `m` to `m + 1`. The start value is read off `hn : 2 ≤ n`. The step also gives you `2 ≤ m`. Write the cases as
`| base => …` and `| succ m hm ih => …`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`. In the table the step has the names that Lean invents.

| Before | After |
|---|---|
| `hn : 2 ≤ n ⊢ P n` | `⊢ P 2`, `hmn✝ : 2 ≤ n✝, a✝ : P n✝ ⊢ P (n✝ + 1)` |

**R17 · `apply Real.log_le_log`** changes the **goal list**. The lemma is `0 < x → x ≤ y → log x ≤ log y`.
Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ Real.log x ≤ Real.log y` | `⊢ 0 < x`, `⊢ x ≤ y` |

**R18 · `gcongr`** changes the **goal**: when both sides of `≤` have the same shape, only the part that differs is left. It
proves the side conditions itself, such as `0 ≤ c ^ 2`. If the remaining fact is in the context, no goal is left.
Placeholders: `(f : ℕ → ℝ) (m n : ℕ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ 5 * f m / c ^ 2 ≤ 5 * f n / c ^ 2` | `⊢ f m ≤ f n` |

**R19 · `positivity`** **closes** a goal `0 ≤ e` or `0 < e`. It works through the shape of `e`: it knows that squares are
nonnegative and that the logarithm of a natural number is nonnegative. For the parts of `e` it also uses comparisons in the
context: `3 ≤ n` gives `0 < ↑n`, and `a < b` gives `0 < b - a`. Without such a hypothesis these two goals fail. The
hypothesis must compare exactly these terms: `a + 1 < b` is not enough for `0 < b - a` (use `linarith`).
Placeholders: `(n : ℕ) (a b c : ℝ)`.

| Goal | Before | After |
|---|---|---|
| shape only | `⊢ 0 ≤ 3 * Real.log ↑n / c ^ 2` | no goals |
| a cast | `hn : 3 ≤ n ⊢ 0 < ↑n` | no goals |
| a difference | `h : a < b ⊢ 0 < b - a` | no goals |

**R20 · `rw [Nat.cast_add, Nat.cast_one]`** changes the **goal**: the cast moves inside the sum. The lemmas are
`↑(m + n) = ↑m + ↑n` and `↑1 = 1`. For an inequality between two casts, `apply Nat.cast_le.mpr` goes back to `ℕ`, where `Nat.le_succ m`
proves `m ≤ m + 1`. Placeholders: `(m n : ℕ) (P : ℝ → Prop)`.

| Step | Before | After |
|---|---|---|
| `rw [Nat.cast_add, Nat.cast_one]` | `⊢ P ↑(m + 1)` | `⊢ P (↑m + 1)` |
| `apply Nat.cast_le.mpr` | `⊢ ↑m ≤ ↑n` | `⊢ m ≤ n` |

**W4: induction from 3 with an `if` in the step.** `f (n + 1)` is 0 if `q n` holds, and `f n` otherwise. With
`f 3 = 1`, the claim is

```lean-goal
⊢ ↑(f n) ≤ Real.log ↑n + 1
```

The proof in `guide.lean` has the same outline as `bad_pulls_le`: the base case is R19 and R12. The step proves first that the
logarithm grows (R17), then rewrites with the equation for `f (n + 1)`, splits the `if` (R4), and closes each case.

---

## Part 2 · `regret_le`

Statement: the pseudo-regret `(μ 0 - μ 1) * cnt pulls 1 T` is at most `8 log T / (μ 0 - μ 1) + (μ 0 - μ 1)`. It is
`bad_pulls_le` multiplied by the gap: one factor `μ 0 - μ 1` cancels against the square in the denominator.

**R21 · `have h' := mul_le_mul_of_nonneg_left h hc.le`** changes the **context**: it multiplies `h` by `c` from the left.
The lemma needs `0 ≤ c`, and `hc.le` gets that from `hc : 0 < c`. `h` can be a theorem with its arguments. Placeholders:
`(a b c : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `h : a ≤ b, hc : 0 < c ⊢ T` | `h' : c * a ≤ c * b ⊢ T` |

**R22 · `field_simp`** **closes** or simplifies an equation with fractions: it cancels common factors and multiplies out the
denominators. It cancels `c` only if it can prove `c ≠ 0`, and a hypothesis `0 < c` in the context is enough. Placeholders: `(a c : ℝ)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ c * (a / c ^ 2) = a / c` | no goals |

---

## Traps

- **`ih` does not help when arm 1 is pulled.** The old count is at most `bound + 1`, so the new one is at most `bound + 2`,
  which is too much. In that round use milestone 4 for the old count instead.
- **`Real.log (t + 1)` is not `Real.log (t + 1 : ℕ)`.** The first is `log (↑t + 1)`, the second `log ↑(t + 1)`. `linarith` treats
  them as two unknowns and fails. After the induction the goal has `↑(t + 1)`, so write `(t + 1 : ℕ)` in your `have`s. For
  the same reason use `rw [Nat.cast_add, Nat.cast_one]` for the count: `push_cast` would change the logarithm too.
- `linarith` does not split `↑(cnt pulls 1 t + 1)` by itself. Do R20 first.
- Do not unfold `index` before you use the rule. `rw [← hU.2.2 t ht]` looks for `index est pulls 1 t ≤ index est pulls 0 t`.
- `induction T with` starts at 0. Its base case has the hypothesis `2 ≤ 0`, and its `ih` first asks for `2 ≤ t`. Use R16.
- In Lean `x / 0 = 0`, so the bonus of an arm that was never pulled is 0 and not infinite. The rule starts with one pull of
  each arm, so this never matters from round 2 on. Milestone 2 is the proof of that for arm 1.
- R14 needs the root alone. Divide `hgap` by 2 first (`linarith` does it).
- `field_simp` without `0 < μ 0 - μ 1` in the context cannot cancel, and leaves a goal with a fraction. Prove `hΔ` first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold cnt` / `unfold index at h` | R1 |
| take the last round out of a count | `rw [Finset.range_add_one]`, `rw [Finset.filter_insert]` | R2, R3 |
| cases of an `if` | `split_ifs with h` | R4 |
| size after adding a new element | `rw [Finset.card_insert_of_notMem]`, then `simp` for `a ∉ s` | R5 |
| `1 ≤ s.card` | `apply Finset.card_pos.mpr`, `refine ⟨x, ?_⟩` | R6, R7 |
| membership in a filter → two facts | `rw [Finset.mem_filter, Finset.mem_range]` | R7 |
| arithmetic in `ℕ` | `omega` | R8 |
| parts of `h : A ∧ B ∧ C` | `h.1`, `h.2.1`, `h.2.2` | R9 |
| right side of an `↔` → left side | `rw [← h]` | R9 |
| `a < b → ¬b ≤ a` | `rw [← not_le]` | R10 |
| `\|a\| ≤ b` → two inequalities | `abs_le.mp h` | R11 |
| add up inequalities | `linarith [h.1, h'.2]` | R12 |
| `0 < b - a`, `(0 : ℝ) < n`, `0 < c ^ 2` | `sub_pos.mpr h`, `Nat.cast_pos.mpr h`, `pow_pos hc 2` | R13 |
| `x < √y → x ^ 2 < y` | `rw [Real.lt_sqrt (by linarith)] at h` | R14 |
| `a < b / c → a * c < b` | `rw [lt_div_iff₀ hc]` | R15 |
| induction from 2 | `induction n, hn using Nat.le_induction with` | R16 |
| `log x ≤ log y` | `apply Real.log_le_log` | R17 |
| same shape on both sides of `≤` | `gcongr` | R18 |
| `0 ≤ e`, `0 < e`, also from `2 ≤ t` or `a < b` in the context | `positivity` | R19 |
| `↑(m + 1) → ↑m + 1` | `rw [Nat.cast_add, Nat.cast_one]` | R20 |
| `↑t ≤ ↑(t + 1)` | `Nat.cast_le.mpr (Nat.le_succ t)` | R20 |
| multiply an inequality by `c` | `mul_le_mul_of_nonneg_left h hc.le` | R21 |
| equation with fractions | `field_simp` | R22 |
| different arms, `¬1 = 0` | `decide` | |
| see the state | infoview | |
