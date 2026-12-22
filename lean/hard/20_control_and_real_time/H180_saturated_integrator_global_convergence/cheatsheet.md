# H180 · A saturated controller globally stabilizes the integrator: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E161 (saturation) is a good warm-up. **New here:** case splits for
`|…|`, `min` and `max` over `ℝ`, an induction whose claim is an "or", the round-up `⌈a⌉₊`, limits of sequences
(`Tendsto … atTop (𝓝 0)`), and the two-phase argument for a loop with a limited actuator:

- An *integrator* adds its command to its state. With the unlimited command `-K * x`, one step is
  `x ↦ (1 - K) * x`, so after `k` steps the state is `(1 - K) ^ k * x0`.
- With limits -1 and 1 this formula is only *local*: it holds while `|x| ≤ 1 / K`, the *linear region*. Example:
  `K = 1`, `x0 = 5`. The formula says 0 after one step; the real loop is at 4.
- *Phase 1, reaching:* outside the region each step takes exactly 1 off `|x|`, so the region is reached.
- *Phase 2, converging:* the region is never left again, and in it the formula holds.
- `K ≤ 1` is a simplifying assumption: it means that no step jumps over 0. Some assumption of this kind is needed:
  with `K = 2` and `x0 = 1 / 2` the state jumps between `1 / 2` and `-1 / 2` forever.
- Unchecked model assumptions: time is discrete, the state is measured exactly, and there is no disturbance.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change or matter.
- `G (…)` is "the rest of your goal". The step changes only the part inside `G (…)`, wherever it sits in a larger
  goal.
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders. Unless an entry says otherwise, `a b c r : ℝ`, `j m n : ℕ`, and
  `s : ℕ → ℝ` is a sequence.
- A lemma `P ↔ Q` is used in two ways: `h.mp` turns a proof of `P` into one of `Q`, and `h.mpr` goes back. In a name,
  `₀` marks the version for number systems with division, such as `ℝ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `loop K x0 k` | the state after `k` steps from `x0`, with gain `K` |
| `sat (-1) 1 u` | the command `u` cut to `[-1, 1]`: `max (-1) (min 1 u)` |
| `-K * y` | `(-K) * y`; `linarith` and `ring` treat it as `-(K * y)` |
| `\|y\|` | the absolute value of the real number `y` |
| `⌈a⌉₊` | the smallest natural number that is at least `a` (0 for a negative `a`) |
| `↑m` | the natural number `m` as a real number |
| `∃ N ≤ m, …` | there is an `N` with `N ≤ m` and `…`; it is stored as `∃ N, N ≤ m ∧ …` |
| `Tendsto s atTop (𝓝 0)` | the sequence `s 0, s 1, …` converges to 0 (`atTop`: the index goes to infinity; `𝓝 0`: near 0) |
| `fun n => s (n + N)` | the sequence `s` without its first `N` terms |

---

## Part 1 · `far_step` (milestone 1)

Statement: if `1 / K < |y|`, then one step from `y` lands at a point whose distance to 0 is `|y| - 1`. To start a
milestone, replace `sorry` with your tactics.

**R1 · `(div_lt_iff₀ hc).mp h`** adds a fact to the **context**. The lemma is `a / c < b ↔ a < b * c`, for
`hc : 0 < c`. Use `have h' := (div_lt_iff₀ hc).mp h`.

| Before | After |
|---|---|
| `h : a / c < b ⊢ T` | `h' : a < b * c ⊢ T` |

**R2 · `(one_le_div hc).mpr h`** adds a fact to the **context**. The lemma is `1 ≤ a / c ↔ c ≤ a`, for
`hc : 0 < c`. With `h : c ≤ 1` it gives `1 ≤ 1 / c`.

| Before | After |
|---|---|
| `h : c ≤ a ⊢ T` | `h' : 1 ≤ a / c ⊢ T` |

**R3 · `unfold capped`** changes the **goal**: a defined name becomes its body. Placeholders: `capped` defined by
`def capped (cap x : ℝ) : ℝ := min cap x`.

| Before | After |
|---|---|
| `⊢ G (capped cap x)` | `⊢ G (min cap x)` |

**R4 · `rcases le_total 0 a with h | h`** changes the **goal list**: the same goal twice, once per sign of `a`.
`le_total 0 a` is the fact `0 ≤ a ∨ a ≤ 0`.

| Before | After |
|---|---|
| `⊢ T` | `h : 0 ≤ a ⊢ T` and `h : a ≤ 0 ⊢ T` |

**R5 · `rw [abs_of_nonneg h] at h' ⊢`** changes the **context and the goal**: `|a|` becomes `a`, for `h : 0 ≤ a`.
List every place after `at`; `⊢` (typed `\|-`) is the goal. For an absolute value that is only in the goal, write
`rw [abs_of_nonneg (by linarith)]`: the first `|…|` in the goal is used, and `linarith` proves that its content is
not negative.

| Before | After |
|---|---|
| `h' : b < \|a\| ⊢ G \|a\|` | `h' : b < a ⊢ G a` |

**R6 · `rw [abs_of_nonpos h] at h' ⊢`** changes the **context and the goal**: `|a|` becomes `-a`, for `h : a ≤ 0`.

| Before | After |
|---|---|
| `h' : b < \|a\| ⊢ G \|a\|` | `h' : b < -a ⊢ G (-a)` |

**R7 · `rw [min_eq_left h]`, `rw [min_eq_right h]`** change the **goal**: a `min` becomes its smaller argument.
`min_eq_left` needs `h : a ≤ b` and keeps the left one; `min_eq_right` needs `h : b ≤ a` and keeps the right one.
In place of `h` you may write `(by linarith)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ G (min a b)` | `h : a ≤ b ⊢ G a` |
| `h : b ≤ a ⊢ G (min a b)` | `h : b ≤ a ⊢ G b` |

**R8 · `rw [max_eq_left h]`, `rw [max_eq_right h]`** change the **goal**: a `max` becomes its larger argument.
`max_eq_left` needs `h : b ≤ a`; `max_eq_right` needs `h : a ≤ b`.

| Before | After |
|---|---|
| `h : b ≤ a ⊢ G (max a b)` | `h : b ≤ a ⊢ G a` |
| `h : a ≤ b ⊢ G (max a b)` | `h : a ≤ b ⊢ G b` |

**R9 · `linarith`** **closes** a goal `≤`, `<`, `=` or `False` that follows by adding multiples of the hypotheses.
A product such as `a * c` counts as one unknown (`c * a` is the same one). It does not multiply hypotheses, and it
does not look inside `|…|`, `min` or `max`.

### Worked combinations (W1, W2)

**W1: a price kept between 0 and 10.** `clip x` is `min 10 (max 0 x)`, and `h : 12 < x`. After `unfold clip`, decide the
inner operation first, then the outer one:

```lean-goal
⊢ min 10 (max 0 x) - x = 10 - x
⊢ min 10 x - x = 10 - x
```

**W2: an equation with `|…|`.** `h : 4 < |x|`, goal `|x - x / 2| = |x| / 2`. After R4 and R5, one `|…|` is left:

```lean-goal
⊢ |x - x / 2| = x / 2
⊢ x - x / 2 = x / 2
```

---

## Part 2 · `near_step` (milestone 2)

Statement: if `|y| ≤ 1 / K`, then the pump delivers the whole command, and one step is `y ↦ (1 - K) * y`. Uses R3, R7,
R8 and R9 as well.

**R10 · `(le_div_iff₀ hc).mp h`** adds a fact to the **context**. The lemma is `a ≤ b / c ↔ a * c ≤ b`, for
`hc : 0 < c`.

| Before | After |
|---|---|
| `h : a ≤ b / c ⊢ T` | `h' : a * c ≤ b ⊢ T` |

**R11 · `rw [abs_mul, abs_of_pos hc]`** changes the **goal**: a positive factor leaves the absolute value.
`abs_mul` is `|a * b| = |a| * |b|`, and `abs_of_pos` is `0 < a → |a| = a`.

| Before | After `rw [abs_mul]` | After `rw [abs_of_pos hc]` |
|---|---|---|
| `⊢ G \|c * a\|` | `⊢ G (\|c\| * \|a\|)` | `⊢ G (c * \|a\|)` |

**R12 · `obtain ⟨hl, hr⟩ := abs_le.mp h`** changes the **context**. `abs_le` is `|a| ≤ b ↔ -b ≤ a ∧ a ≤ b`, and
`obtain ⟨hl, hr⟩ :=` names the two sides of an `∧`. It works for every `h : A ∧ B`.

| Before | After |
|---|---|
| `h : \|a\| ≤ b ⊢ T` | `hl : -b ≤ a, hr : a ≤ b ⊢ T` |

**W3: a bound on `c * x`.** From `h : |x| ≤ 2 / c`, R10 gives `h1`, and R11 with R9 gives `h2`. R12 splits it:

| Before R12 | After R12 |
|---|---|
| `h1 : \|x\| * c ≤ 2, h2 : \|c * x\| ≤ 2 ⊢ -2 ≤ c * x` | `hl : -2 ≤ c * x, hr : c * x ≤ 2 ⊢ -2 ≤ c * x` |

---

## Part 3 · `near_stays` (milestone 3)

Statement: if `|y| ≤ 1 / K`, then the next state `(1 - K) * y` also has absolute value at most `1 / K`. The factor
`1 - K` is not negative (it may be 0), so after `abs_mul` use R5 for it, not `abs_of_pos`.

**R13 · `nlinarith [abs_nonneg a]`** **closes** an inequality that needs a product of two hypotheses, here
`0 ≤ (1 - r) * |a|`. The list holds extra facts; `abs_nonneg a` is `0 ≤ |a|`. Before it, the state in the guide is

| State |
|---|
| `hr : r ≤ 1, h : \|a\| ≤ b ⊢ r * \|a\| ≤ b` |

---

## Part 4 · `entered_or_closer` (milestone 4)

Statement: for every `m`, either the state was in the linear region at some step `N ≤ m`, or
`|loop K x0 m| = |x0| - m`.

**R14 · `induction m with`** changes the **goal list and the context**: one goal for 0, and one for `m + 1` with the
hypothesis `ih` for `m`. Write the cases as `| zero => …` and `| succ m ih => …`. Placeholders: `(G : ℕ → Prop)`.

| Before | After |
|---|---|
| `m : ℕ ⊢ G m` | goal `G 0`; goal `G (m + 1)` with `ih : G m` |

**R15 · `left`, `right`** change the **goal**: they choose the side of an `∨` that you will prove. Placeholders:
`(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R16 · `rcases h with ⟨n, hn, h⟩ | h`** changes the **goal list and the context**: one goal per side of the `∨`, and
the `∃` on the left is opened into a number and its two properties. Placeholders: `(G : ℕ → Prop) (B : Prop)`.

| Before | After |
|---|---|
| `h : (∃ n ≤ m, G n) ∨ B ⊢ T` | `hn : n ≤ m, h : G n ⊢ T` and `h : B ⊢ T` |

**R17 · `refine ⟨n, ?_, ?_⟩`** changes the **goal**: you offer `n`, and prove its two properties. In one line:
`exact ⟨n, by omega, g⟩`. `omega` proves linear facts about `ℕ`, such as `n ≤ m + 1` from `n ≤ m`. `le_rfl` proves
`m ≤ m`. Placeholders: `(G : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ i ≤ m + 1, G i` | `⊢ n ≤ m + 1` and `⊢ G n` |

**R18 · `by_cases h : a ≤ b`, then `push Not at h`** changes the **goal list**: the same goal for `a ≤ b` and for the
negation. `push Not at h` moves the negation inside, so that `¬a ≤ b` becomes `b < a`.

| Before | After `by_cases h : a ≤ b` | Second goal after `push Not at h` |
|---|---|---|
| `⊢ T` | `h : a ≤ b ⊢ T` and `h : ¬a ≤ b ⊢ T` | `h : b < a ⊢ T` |

**R19 · `rw [tank]`** changes the **goal**: one step of a recursive definition is unfolded. The argument must have the
form `… + 1` (or be `0`). Placeholders: `tank u v` starts at `u`, and each step halves the level and adds `v`.

| Before | After |
|---|---|
| `⊢ G (tank u v (k + 1))` | `⊢ G (tank u v k / 2 + v)` |

**R20 · `push_cast`** changes the **goal**: the cast of a sum becomes a sum of casts, and `ring` can use it.

| Before | After |
|---|---|
| `⊢ G ↑(m + 1)` | `⊢ G (↑m + 1)` |

**W4: a countdown.** `s : ℕ → ℕ` drops in every step until it is 0. Claim: after `m` steps it has been 0 already, or it
has lost at least `m`. The case `m + 1` has three branches: done before (the old `n` still works), done now (offer `m`),
or one more step down, which `omega` adds up.

---

## Part 5 · `enters_linear_region`

Statement: from any `x0`, the state is in the linear region at some step `N ≤ ⌈|x0|⌉₊`. The number of steps is counted
by milestone 4; the rest is arithmetic (R9, R16, R17).

**R21 · `Nat.le_ceil a`** adds a fact to the **context**: rounding up does not go below `a`.

| Before | After |
|---|---|
| `⊢ T` | `h : a ≤ ↑⌈a⌉₊ ⊢ T` |

**R22 · `one_div_pos.mpr hc`** adds a fact to the **context**: `1 / c` is positive, for `hc : 0 < c`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ T` | `h : 0 < 1 / c ⊢ T` |

**W7: offering a rounded-up number.** Goal `∃ n : ℕ, a - 3 * n ≤ 0`. Offer `⌈a / 3⌉₊`, add R21, finish with R9:

| Before R21 | After R21 |
|---|---|
| `⊢ a - 3 * ↑⌈a / 3⌉₊ ≤ 0` | `h : a / 3 ≤ ↑⌈a / 3⌉₊ ⊢ a - 3 * ↑⌈a / 3⌉₊ ≤ 0` |

---

## Part 6 · `linear_after_entry` (milestone 5)

Statement: if the state is in the linear region at step `N`, then for every `j` the state at step `N + j` is
`(1 - K) ^ j * loop K x0 N`, and it is still in the region. Uses R12, R14 and R19 as well.

**R23 · `simpa using h`** **closes** the goal if the goal and `h` simplify to the same statement. `simp` knows
`m + 0 = m`, `a ^ 0 = 1` and `1 * b = b`. Placeholders: `(f : ℕ → ℝ)`.

| State it closes |
|---|
| `h : f m ≤ a ⊢ f (m + 0) = a ^ 0 * f m ∧ f (m + 0) ≤ a` |

**R24 · `rw [← Nat.add_assoc]`** changes the **goal**: it moves the parentheses to the left, so that the index has the
form `… + 1` that R19 needs.

| Before | After |
|---|---|
| `⊢ G (m + (j + 1))` | `⊢ G (m + j + 1)` |

**W5: a formula that needs a bound.** `s` halves only while `s k ≤ 10`. The claim is the formula **and** the bound; after
`obtain ⟨he, hb⟩ := ih`, the bound `hb` allows the next step, and the formula `he` is rewritten after it.

---

## Part 7 · `converges_to_zero`

Statement: `Tendsto (loop K x0) atTop (𝓝 0)`, for every start `x0`. The first `N` steps do not matter for a limit, and
milestone 5 gives a formula for the rest.

**R25 · `obtain ⟨n, _, h⟩ := e`** changes the **context**: it opens an `∃`. Write `_` for a part you do not need.
Placeholders: `(G : ℕ → Prop)`.

| Before | After |
|---|---|
| `e : ∃ n ≤ m, G n ⊢ T` | `h : G n ⊢ T` |

**R26 · `rw [← tendsto_add_atTop_iff_nat m]`** changes the **goal**: a sequence converges exactly when it does so
without its first `m` terms. The lemma is `Tendsto (fun n => s (n + m)) atTop l ↔ Tendsto s atTop l`.

| Before | After |
|---|---|
| `⊢ Tendsto s atTop (𝓝 0)` | `⊢ Tendsto (fun n => s (n + m)) atTop (𝓝 0)` |

**R27 · `funext n`** changes the **goal**: two functions are equal when their values are. Placeholders:
`(s r : ℕ → ℝ)`. Use it to prove an equation `hf` between sequences; `rw [hf]` then replaces the whole sequence.

| Before | After |
|---|---|
| `⊢ (fun n => s n) = fun n => r n` | `⊢ s n = r n` |

**R28 · `rw [Nat.add_comm n m]`** changes the **goal**: it swaps the two terms of a sum.

| Before | After |
|---|---|
| `⊢ G (n + m)` | `⊢ G (m + n)` |

**R29 · `tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1`** adds a fact to the **context**: powers of a number `r` with
`0 ≤ r` and `r < 1` go to 0. Write the statement after `have hp :`, and give the two bounds as `(by linarith)`.

| Before | After |
|---|---|
| `h0 : 0 ≤ r, h1 : r < 1 ⊢ T` | `h : Tendsto (fun n => r ^ n) atTop (𝓝 0) ⊢ T` |

**R30 · `h.mul_const c`** adds a fact to the **context**: a convergent sequence times a constant converges to the limit
times the constant. The limit is `0 * c`, not `0`; `simpa using h.mul_const c` repairs that (R23).

| Before | After |
|---|---|
| `h : Tendsto s atTop (𝓝 0) ⊢ T` | `h' : Tendsto (fun x => s x * c) atTop (𝓝 (0 * c)) ⊢ T` |

**W6: a formula from step 3 on.** `h : ∀ j, s (3 + j) = (1 / 2) ^ j * 7`. After R26, `hf` (R27, R28) and `rw [hf]`:

```lean-goal
⊢ Tendsto s atTop (𝓝 0)
⊢ Tendsto (fun n => s (n + 3)) atTop (𝓝 0)
⊢ Tendsto (fun n => (1 / 2) ^ n * 7) atTop (𝓝 0)
```

---

## Traps

- `linarith` fails inside a `rw [min_eq_… (by linarith)]`: you chose the wrong side, or a fact is missing. `linarith`
  needs `h1` (without division) to compare `K * y` with 1 or -1.
- In `far_step`, the last `|…|` needs `1 ≤ 1 / K`. Without it `linarith` cannot show that `y - 1` is not negative.
- `rw [abs_of_nonneg h]` changes only the goal. Without `at h1 hy ⊢`, the hypotheses still speak about `|y|`, and
  `linarith` treats `|y|` and `y` as unrelated.
- `rw [abs_of_pos hc]` needs `0 < c`. The factor `1 - K` can be 0, so use `abs_of_nonneg`.
- `rw [loop]` cannot unfold `loop K x0 (N + (j + 1))`: the index must end in `+ 1` at the top level (R24).
- The induction hypothesis of milestone 5 needs both parts. The formula alone does not say that the state is still in
  the linear region, so `near_step` does not apply.
- `tendsto_add_atTop_iff_nat` writes `n + N`, but milestone 5 is about `N + j` (R28).
- When `K = 1`, the base `1 - K` is 0: `0 ^ 0 = 1`, but every later power is 0, so the limit is still 0. This is why
  R29 asks only for `0 ≤ r`, not `0 < r`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a / c < b` → `a < b * c` | `(div_lt_iff₀ hc).mp h` | R1 |
| `a ≤ b / c` → `a * c ≤ b` | `(le_div_iff₀ hc).mp h` | R10 |
| `1 ≤ 1 / c`, `0 < 1 / c` | `(one_le_div hc).mpr h`, `one_div_pos.mpr hc` | R2, R22 |
| a definition's body | `unfold sat` | R3 |
| split on the sign | `rcases le_total 0 y with h \| h` | R4 |
| remove `\|a\|` | `rw [abs_of_nonneg h]`, `rw [abs_of_nonpos h]`, with `at …` for hypotheses | R5, R6 |
| decide a `min` or `max` | `rw [min_eq_left (by linarith)]`, `rw [max_eq_right (by linarith)]`, … | R7, R8 |
| linear arithmetic over `ℝ` | `linarith` | R9 |
| `\|c * a\|` → `c * \|a\|` | `rw [abs_mul, abs_of_pos hc]` | R11 |
| `\|a\| ≤ b` → two inequalities | `obtain ⟨hl, hr⟩ := abs_le.mp h` | R12 |
| a product of two inequalities | `nlinarith [abs_nonneg a]` | R13 |
| induction | `induction m with …` | R14 |
| prove or use an `∨` | `left` / `right`, `rcases h with ⟨n, hn, h⟩ \| h` | R15, R16 |
| prove `∃ i ≤ m, …` | `exact ⟨n, by omega, g⟩` | R17 |
| a comparison and its opposite | `by_cases h : a ≤ b`, `push Not at h` | R18 |
| one step of the loop | `rw [loop]`, after `rw [← Nat.add_assoc]` if needed | R19, R24 |
| `↑(m + 1)` → `↑m + 1` | `push_cast` | R20 |
| `a ≤ ↑⌈a⌉₊` | `Nat.le_ceil a` | R21 |
| goal and `h` differ by `simp` | `simpa using h` | R23 |
| open `∃ n ≤ m, …` | `obtain ⟨n, _, h⟩ := e` | R25 |
| drop the first `m` terms | `rw [← tendsto_add_atTop_iff_nat m]` | R26 |
| replace a sequence | `have hf : (fun n => …) = fun n => … := by funext n; …`, `rw [hf]` | R27, R28 |
| `r ^ n → 0` | `tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1` | R29 |
| limit times a constant | `simpa using hp.mul_const c` | R30 |
