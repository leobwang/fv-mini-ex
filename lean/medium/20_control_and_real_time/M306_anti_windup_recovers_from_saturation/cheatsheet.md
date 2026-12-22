# M306 · Anti-windup: clamped integrators recover, naive ones wind up: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E161 introduces the same `sat`; its entries are repeated here.
**New here:** a controller with memory, driven by an arbitrary input, and the failure called windup:

- An *integrator* is a running sum of the error, scaled by a gain `ki`. The controller uses it to remove a lasting
  error.
- The actuator is *saturated* when it sits at one of its limits. While it does, a naive integrator keeps adding,
  although the output can no longer change. This is *windup*: after the error flips sign, the stored excess must be
  undone before the output moves again.
- *Anti-windup by clamping* cuts the integrator itself to a range after every step. It then has no excess to undo.
- The model: time is a step number `k : ℕ`, all values are exact reals (never `Float`), and the error is a *trace*
  `e : ℕ → ℝ` that is given in advance. There is no plant in the loop, so the error does not react to the output.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`exact`/`apply`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop` or `P : ℕ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `T : Prop` is a goal that the step leaves alone.
- The guide's own objects stand in for the exercise's: `capped cap x = min cap x` (a price limit), and the water tank
  `tank u v` with `tank u v 0 = v` and `tank u v (n + 1) = tank u v n + u`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `sat lo hi u` | the command `u` cut to `[lo, hi]`; its body is `max lo (min hi u)` |
| `Set.Icc lo hi` | the closed interval; `x ∈ Set.Icc lo hi` means `lo ≤ x ∧ x ≤ hi` |
| `e : ℕ → ℝ`, `e k` | an error trace, and the error at step `k` |
| `flipAt N` | the trace that is `1` at the steps `k < N` and `-1` at the steps `k ≥ N` |
| `clamped M ki e k` | the clamped integrator after `k` steps with the errors `e 0, …, e (k - 1)` |
| `naive ki (flipAt N) (N + r)` | the naive integrator `r` steps after the flip |
| `↑k` | the natural number `k` cast into `ℝ` |
| `↑N - ↑r` | a subtraction of reals: it can be negative |
| `∀ r ≤ R, …` | `∀ r, r ≤ R → …`: `intro r hr` gives `r` and `hr : r ≤ R` |

---

## Part 1 · `clamped_safe`

Statement: for every trace `e` and every step `k`, `|clamped M ki e k| ≤ M`, and the output
`sat umin umax (kp * e k + clamped M ki e k)` is in `Set.Icc umin umax`. Prove once that `sat lo hi v` is in
`Set.Icc lo hi` (R1–R4), then use that fact for both halves (R9).

**R1 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, everywhere in the goal.
Placeholders: `(cap x : ℝ)`, with the guide's `capped`.

| Before | After |
|---|---|
| `⊢ P (capped cap x)` | `⊢ P (min cap x)` |

**R2 · `rw [Set.mem_Icc]`** changes the **goal**: membership in a closed interval becomes two inequalities.
Placeholders: `(a b x : ℝ)`.

| Before | After |
|---|---|
| `⊢ x ∈ Set.Icc a b` | `⊢ a ≤ x ∧ x ≤ b` |

**R3 · `exact le_max_left a b`** **closes** the goal. The lemma is `le_max_left a b : a ≤ max a b`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ max a b` | no goals |

**R4 · `apply max_le`** changes the **goal list**: to bound a `max` from above, bound each argument. The lemma is
`max_le : a ≤ c → b ≤ c → max a b ≤ c`. If the second argument is a `min` that starts with the bound,
`exact min_le_left c b` closes it: `min_le_left c b : min c b ≤ c`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ max a (min c b) ≤ c` | `⊢ a ≤ c`, `⊢ min c b ≤ c` |

**R5 · `rw [abs_le]`** changes the **goal**: a bound on an absolute value becomes two inequalities. The lemma is
`abs_le : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b`. `rw [abs_le] at h` does the same to a hypothesis and changes the **context**.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|a\| ≤ b` | `⊢ -b ≤ a ∧ a ≤ b` |
| `h : \|a\| ≤ b ⊢ T` | `h : -b ≤ a ∧ a ≤ b ⊢ T` |

**R6 · `cases n with | zero => … | succ n => …`** changes the **goal list**: one goal for `0`, one for `n + 1`. Unlike
`induction` (R14) it gives no induction hypothesis. That is enough when a step restores the property by itself.
Placeholders: `(P : ℕ → Prop) (n : ℕ)`. The guide writes `=> ?_` so that both goals show up; you may put the tactics right
after each `=>`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

**R7 · `rw [f]`, `f` a recursive function** changes the **goal**: one application of `f` is replaced by the defining
equation that fits its argument. The argument must be `0` or end in `+ 1`. Placeholders: `(u v : ℝ) (n : ℕ)`, with the
guide's `tank`.

| Before | After |
|---|---|
| `⊢ P (tank u v 0)` | `⊢ P v` |
| `⊢ P (tank u v (n + 1))` | `⊢ P (tank u v n + u)` |

**R8 · `linarith`** **closes** a goal `<`, `≤` or `=` that follows from the hypotheses by adding them up with
constant factors. It treats anything else, such as `1 / ki` or `clamped 1 ki e k`, as an unknown number. Placeholders:
`(a b c : ℝ)`. The example has `hab : a ≤ b` and `hc : 0 < c`.

| Before | After |
|---|---|
| `⊢ a + c * -1 < b` | no goals |

**R9 · `exact h _ _ (by tac)`** **closes** the goal with a general fact `h : ∀ a b, a ≤ b → Q a b`. Lean reads each
`_` off the goal, and `tac` proves the condition. Placeholders: `(Q : ℝ → ℝ → Prop) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ Q (-c) c` | no goals |

`exact` also accepts a proof of `x ∈ Set.Icc a b` for the goal `a ≤ x ∧ x ≤ b`: the first means the second by
definition.

**W1 · a bound that every step restores** (guide W1). `barrel cap q` is a tank that starts at `cap - 1`, gains `q n` in
step `n`, and loses whatever is above `cap`. To show that it never holds more than `cap`: R6, then R7 in each case. Then
R8 closes the first case (`cap - 1 ≤ cap`) and `min_le_left` (R4) the second. The level before the step does not matter.

```lean-goal
⊢ barrel cap q n ≤ cap
⊢ min cap (barrel cap q n + q n) ≤ cap
```

---

## Part 2 · `clamped_recovers`

Statement: `sat (-1) 1 (clamped 1 ki (flipAt N) (N + 1)) < 1`. One step after the flip the output is below its upper
limit, however long the error was positive. The integrator is at most 1 at time `N` (Part 1), and the step subtracts
`ki`.

**R10 · `obtain ⟨h₁, h₂⟩ := h n`** changes the **context**: a proved `∧`, here a general fact used at one value, is
added as its two halves. It also splits a hypothesis: `obtain ⟨h₁, h₂⟩ := h`. Write `_` for a half you do not need. A
theorem you have proved is used the same way, with its arguments after its name. Placeholders:
`(A B : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ T` | `h₁ : A n, h₂ : B n ⊢ T` |

**R11 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**: an `if` becomes its first branch when the condition
holds (`hc : n < m`), its second when it does not (`hc : ¬n < m`). For conditions on natural numbers, `(by omega)` in
place of `hc` proves the condition from the context. Placeholders: `(n m : ℕ) (a b : ℝ)`.

| Before | After `rw [if_pos hc]` | After `rw [if_neg hc]` |
|---|---|---|
| `⊢ P (if n < m then a else b)` | `⊢ P a` | `⊢ P b` |

To compute a value of a function defined by an `if`, unfold and choose the branch in one go: `rw [f, if_pos (by omega)]`
(guide W3).

**R12 · `apply max_lt`** changes the **goal list**. The lemma is `max_lt : a < c → b < c → max a b < c`, the strict
version of R4. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ max a b < c` | `⊢ a < c`, `⊢ b < c` |

**R13 · `apply min_lt_of_right_lt`** changes the **goal**. The lemma is `min_lt_of_right_lt : b < c → min a b < c`: a
`min` is below `c` as soon as one argument is. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ min a b < c` | `⊢ b < c` |

**W2 · a strict bound through `max` and `min`** (guide W2), given `hx : x ≤ 5` and `hd : 0 < d`: R12, then `norm_num` for
the numbers, R13, R8.

```lean-goal
⊢ max 2 (min 5 (x - d)) < 5
⊢ 2 < 5
⊢ min 5 (x - d) < 5
⊢ x - d < 5
```

---

## Part 3 · `naive_winds_up`

Statement: for every `R` there is an `N` such that `sat (-1) 1 (naive ki (flipAt N) (N + r)) = 1` for all `r ≤ R`. If the
error stays positive long enough, the output is stuck at its limit for as long as you like after the flip. The value up to
the flip is given and proved in `problem.lean`: `naive_before_flip ki N k h : naive ki (flipAt N) k = k * ki` for
`h : k ≤ N`. Find the exact value after the flip (R14–R17), then choose `N` (R18–R21).

### The exact value of a running sum

**R14 · `induction n with | zero => … | succ n ih => …`** changes the **goal list and the context**: one goal for `0`, one
for `n + 1`, where `ih` is the statement for `n`. If the goal is `n ≤ s → …`, then `ih` has the condition `n ≤ s` too:
`ih (by omega)` proves it. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `ih : P n ⊢ P (n + 1)` |

**R15 · `push_cast`** changes the **goal**: the cast of a sum becomes the sum of the casts, and casts of numerals such as
`↑0` become the numerals. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ↑(n + 1)` | `⊢ P (↑n + 1)` |

**R16 · `ring`** **closes** an identity between polynomials. It does not look inside a cast, so use R15 first.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ (a + b) * c + c = (a + (b + 1)) * c` | no goals |

**R17 · `rw [Nat.add_zero]`, `rw [← Nat.add_assoc]`** change the **goal**: they bring a time into a form that R7 or an
earlier fact can use. The lemmas are `n + 0 = n` and `n + m + k = n + (m + k)`, the second used right to left.
Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n + 0)` | `⊢ P n` |
| `⊢ P (n + (m + 1))` | `⊢ P (n + m + 1)` |

**W3 · a closed form up to a change** (guide W3). The given `naive_before_flip` is proved the same way. An odometer
`odo s` starts at 7 and adds `speed s n` in step `n`, which is 2 before step `s` and 0 from then on. For `n ≤ s` it
shows `7 + 2 * n`. In the step of the induction: first `hv : speed s n = 2` (R11), then `rw [odo, ih (by omega), hv]`,
then R15 and R16.

```lean-goal
⊢ odo s (n + 1) = 7 + 2 * ↑(n + 1)
⊢ 7 + 2 * ↑n + 2 = 7 + 2 * ↑(n + 1)
⊢ 7 + 2 * ↑n + 2 = 7 + 2 * (↑n + 1)
```

**W4 · the same from the change on** (guide W4). At time `s + r` the odometer shows `7 + 2 * s`. This is an induction on
`r`. The start `r = 0` is R17, then W3 at `n = s`. The step is R17, then `rw [odo, ih, hv]` with
`hv : speed s (s + r) = 0`, then R16.

```lean-goal
⊢ odo s (s + (r + 1)) = 7 + 2 * ↑s
⊢ 7 + 2 * ↑s + 0 = 7 + 2 * ↑s
```

### Choosing a large enough number

**R18 · `obtain ⟨n, hn⟩ := exists_nat_gt x`** changes the **context**: it adds a natural number `n` larger than the real
number `x`. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ T` | `n : ℕ, hn : x < ↑n ⊢ T` |

**R19 · `exact_mod_cast h`** **closes** a goal that says the same as `h` up to casts. Placeholders:
`(n m : ℕ) (h : n ≤ m)`.

| Before | After |
|---|---|
| `⊢ ↑n ≤ ↑m` | no goals |

**R20 · `rw [← div_le_iff₀ hc]`** changes the **goal**. The lemma is `div_le_iff₀ : 0 < c → (a / c ≤ b ↔ a ≤ b * c)`,
used right to left. It moves a positive factor to the other side, so that `linarith` can finish. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a ≤ b * c` | `⊢ a / c ≤ b` |

**R21 · `rw [min_eq_left hab]`** changes the **goal**. The lemma is `min_eq_left : a ≤ b → min a b = a`. Placeholders:
`(a b : ℝ) (hab : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ P (min a b)` | `⊢ P a` |

**W5 · a number of steps that is large enough** (guide W5). With `0 < c`, some `n : ℕ` has `d ≤ n * c`. On paper, `n` must
be at least `d / c`, so take `exists_nat_gt (d / c)` (R18). Then `refine ⟨n, ?_⟩`, R20 and R8.

```lean-goal
⊢ ∃ n, d ≤ ↑n * c
⊢ d ≤ ↑n * c
⊢ d / c ≤ ↑n
```

---

## Traps

- `grind` and `try?` are banned: `try?`, or `grind` with the right unfolding equations, finds Part 1. Plain `grind` does
  not.
- Parts 1 and 2 also have short proofs that the ban does not stop: a case split on the time (`k` or `N`), then `simp_all`
  with the definitions, and `linarith` for what is left in Part 2. They are accepted, but they hide the argument: do the
  steps by hand once. Part 3 needs the exact value and a choice of `N` in any case.
- `rw [clamped]` at a time `k`, or `rw [naive]` at `N + (r + 1)`, fails with "Failed to rewrite using equation theorems".
  The time must be `0` or end in `+ 1`: split on `k` first (R6), or use `rw [← Nat.add_assoc]` (R17).
- After `rw [← Nat.add_assoc]`, `rw [ih]` still fails: the goal is about `N + r + 1` and `ih` about `N + r`. Unfold one
  step in between (R7).
- `clamped_safe zero_le_one le_rfl 0 ki (flipAt N) N` fails with "don't know how to synthesize implicit argument": `le_rfl`
  does not say which limits you mean. `zero_le_one`, the proof of `0 ≤ 1`, does.
- `linarith` does not use a hypothesis `|a| ≤ 1` for `a ≤ 1`. Open it first (R5).
- `ring` alone fails on `↑(k + 1)` (R15). `linarith` alone fails on `1 ≤ (↑N - ↑r) * ki`, a product of unknowns (R20), and
  it does not use `hr : r ≤ R` for `↑r ≤ ↑R` (R19).
- In a `have` about the integrator, write `(N - r) * ki` with the product in `ℝ`, and Lean casts `N` and `r` one by one:
  `(↑N - ↑r) * ki`. Writing `((N - r : ℕ) : ℝ)` subtracts in `ℕ`, which stops at 0, and is a different statement.
- `apply max_le` does not fit a goal with `<`. Use R12.
- Part 2 alone does not separate the two integrators: with `N = 0` the naive output is below 1 after one step too. The
  difference is that Part 2 holds for every `N`, however long the error was positive.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace `sat` by its body | `unfold sat` | R1 |
| `x ∈ Set.Icc a b` → two inequalities | `rw [Set.mem_Icc]` | R2 |
| `a ≤ max a b` / `min a b ≤ a` | `exact le_max_left _ _` / `exact min_le_left _ _` | R3, R4 |
| `max a b ≤ c` / `max a b < c` | `apply max_le` / `apply max_lt` | R4, R12 |
| `min a b < c` from `b < c` | `apply min_lt_of_right_lt` | R13 |
| open an absolute value | `rw [abs_le]`, `rw [abs_le] at h` | R5 |
| split on `0` or `n + 1` | `cases n with …` / `induction n with …` | R6, R14 |
| one step of a recursion | `rw [f]` | R7 |
| linear inequality | `linarith` | R8 |
| use a general fact or a theorem | `exact h _ _ (by tac)`, `obtain ⟨h₁, h₂⟩ := h n` | R9, R10 |
| value of an `if` | `rw [f, if_pos (by omega)]`, `rw [f, if_neg (by omega)]` | R11 |
| `↑(n + 1)` in an identity | `push_cast`, then `ring` | R15, R16 |
| `n + 0`, `n + (m + 1)` | `rw [Nat.add_zero]`, `rw [← Nat.add_assoc]` | R17 |
| a natural number above a real | `obtain ⟨n, hn⟩ := exists_nat_gt x` | R18 |
| `n ≤ m` → `↑n ≤ ↑m` | `exact_mod_cast h` | R19 |
| `a ≤ b * c` → `a / c ≤ b` | `rw [← div_le_iff₀ hc]` | R20 |
| `min a b → a` when `a ≤ b` | `rw [min_eq_left hab]` | R21 |
| inequality or equation between numbers | `norm_num` | TACTIC_STATES |
| see the state | infoview | |
