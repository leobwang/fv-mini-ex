# H220 · How many RANSAC iterations are enough: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** counting with Mathlib's finite sets (`Finset`),
above all the set of functions `Fintype.piFinset`; moving an equation from `ℕ` to `ℝ` with `push_cast`; and
inequalities with `Real.log`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only` or `have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, for example). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. In an entry that changes the context, the goal is just `G`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on `α` (a
  *type class*): `[Fintype α]` means that α is finite, and `[DecidableEq α]` that equality on α can be computed.
  `Fin n` and the functions `Fin k → Fin n` meet both. `[DecidablePred p]` means that the condition `p` can be
  computed; the conditions in this exercise meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the numbers `0, …, n - 1` |
| `Fin n → Fin N` | a list of `n` choices among `N` points; repetition is allowed |
| `Finset α`, `univ` | a finite set of elements of `α`; the set of all of them |
| `#s` | `s.card`, the number of elements of `s` |
| `{x \| p x}`, `filter p univ` | `univ.filter p`: the elements with property `p` |
| `sᶜ` | the complement: the elements that are not in `s` |
| `Fintype.card α` | the number of elements of the type `α` |
| `Fintype.piFinset t` | the set of functions `f` with `f a ∈ t a` for every `a` |
| `fun x => s` | a constant function: the same set `s` for every argument |
| `↑a` | the natural number `a` cast into `ℝ`; `↑(#s)` is the size of `s` as a real number |
| `↑(a - b)` | a subtraction in `ℕ` (it stops at 0), cast afterwards |
| `↑a - ↑b` | a subtraction in `ℝ` |

---

## Part 1 · `card_clean` (milestone 1)

Statement: `(univ.filter fun s : Fin n → Fin N => ∀ j, s j ∈ I).card = I.card ^ n`. There are `I.card ^ n` clean
samples. Show that the filter is a `piFinset`, whose size Mathlib knows.

**R1 · `ext x`** changes the **goal and the context**: two finite sets are equal when they have the same members.
If the elements are functions, name the function: `ext s`. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s = t` | `x : α ⊢ x ∈ s ↔ x ∈ t` |

**R2 · `simp only [mem_filter, mem_univ, true_and]`** changes the **goal**: `x` is in the filter when `x` is in
`univ` (always true) and has property `p`. Placeholders:
`{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (x : α)`.

| Before | After |
|---|---|
| `⊢ P (x ∈ filter p univ)` | `⊢ P (p x)` |

**R3 · `rw [Fintype.mem_piFinset]`** changes the **goal**: `f` is in `piFinset t` when each value `f a` is in its
set `t a`. Placeholders: `{α : Type} (n : ℕ) (t : Fin n → Finset α) (f : Fin n → α)`.

| Before | After |
|---|---|
| `⊢ P (f ∈ Fintype.piFinset t)` | `⊢ P (∀ (a : Fin n), f a ∈ t a)` |

**R4 · `rw [Fintype.card_piFinset_const]`** changes the **goal**: with the same set `s` for each of the `n`
arguments, there are `#s ^ n` functions. Placeholders: `{α : Type} (s : Finset α) (n : ℕ)`. Here α can itself be
a type of functions, such as `Fin n → Fin N`.

| Before | After |
|---|---|
| `⊢ P #(Fintype.piFinset fun x => s)` | `⊢ P (#s ^ n)` |

---

## Part 2 · `card_fail` (milestone 2)

Statement: `(univ.filter fun r : Fin k → Fin n → Fin N => ¬ success I r).card = (N ^ n - I.card ^ n) ^ k`. A run
fails when each of its `k` samples is one of the `N ^ n - I.card ^ n` samples that are not clean. Use R1, R3, R4
again, one level up.

**R5 · `mem_compl`** changes the **goal**: being in the complement means not being in the set. Put it in the list
of R2 to do both at once. Placeholders: `{α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (x ∈ sᶜ)` | `⊢ P (x ∉ s)` |

**R6 · `rw [d]`** changes the **goal**: a defined name with its arguments is replaced by its body. `successProb`
in Part 3 is a `def`, so it needs this step. `success` is an `abbrev`, a name that `rw` sees through, so here
`rw [success]` is optional: it only makes the `∃` visible before R7.
Placeholders: `big`, defined by `def big (n : ℕ) : Prop := 100 < n`.

| Before | After |
|---|---|
| `⊢ P (big n)` | `⊢ P (100 < n)` |

**R7 · `rw [not_exists]`** changes the **goal**: "there is no `x` with `p x`" becomes "every `x` fails `p x`".
Placeholders: `{α : Type} (p : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P ¬∃ x, p x` | `⊢ P (∀ (x : α), ¬p x)` |

**R8 · `rw [card_compl]`** changes the **goal**: the complement has the remaining elements. The subtraction is in
`ℕ`. Placeholders: `{α : Type} [Fintype α] [DecidableEq α] (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ P #sᶜ` | `⊢ P (Fintype.card α - #s)` |

**R9 · `rw [Fintype.card_pi_const]`** changes the **goal**: `n` independent choices from `α` give a power. For
functions into functions, use it once per arrow. Placeholders: `{α : Type} [Fintype α] (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n → α))` | `⊢ P (Fintype.card α ^ n)` |

**R10 · `rw [Fintype.card_fin]`** changes the **goal**: `Fin n` has `n` elements. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

**W1: the same pattern on PIN codes.** A code of `d` digits is a function `Fin d → Fin 10`. The codes without the
digit 0 are a `piFinset` with the set `{0}ᶜ` for each digit. After `rw [h]` with R4, and after R8:

```lean-goal
⊢ #{c | ∀ (i : Fin d), c i ≠ 0} = (10 - 1) ^ d
⊢ #{0}ᶜ ^ d = (10 - 1) ^ d
⊢ (Fintype.card (Fin 10) - #{0}) ^ d = (10 - 1) ^ d
```

---

## Part 3 · `successProb_eq` (milestone 3)

Statement: `successProb I n k = 1 - (1 - ((I.card : ℝ) / N) ^ n) ^ k`. The exact success probability. Count in `ℕ`,
cast the equation to `ℝ`, then divide by the number of runs.

### The equation in ℕ

**R11 · `have hs := card_filter_add_card_filter_not (s := univ) p`** changes the **context**: the elements with
`p` and those without `p` are all elements. Give the property as a function, `fun r : … => …`, with the type of `r`
written out. Placeholders: `{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]`.

| Before | After |
|---|---|
| `⊢ G` | `hs : #(filter p univ) + #{a \| ¬p a} = #univ ⊢ G` |

**R12 · `rw [card_univ]`** changes the **goal** (or `hs`, with `at hs`): the size of `univ` is written
`Fintype.card`. Placeholders: `{α : Type} [Fintype α]`.

| Before | After |
|---|---|
| `⊢ P #univ` | `⊢ P (Fintype.card α)` |

**R13 · `have h := card_finset_fin_le s`** changes the **context**: a set of elements of `Fin n` has at most `n`
elements. Placeholders: `(n : ℕ) (s : Finset (Fin n))`.

| Before | After |
|---|---|
| `⊢ G` | `h : #s ≤ n ⊢ G` |

**R14 · `have hle := Nat.pow_le_pow_left h n`** changes the **context**: a larger base gives a larger power.
Placeholders: `(a b n : ℕ) (h : a ≤ b)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ G` | `hle : a ^ n ≤ b ^ n ⊢ G` |

### From ℕ to ℝ

**R15 · `have hr := congrArg (Nat.cast : ℕ → ℝ) h`** changes the **context**: equal natural numbers have equal
casts. Placeholders: `(a b : ℕ) (h : a = b)`.

| Before | After |
|---|---|
| `h : a = b ⊢ G` | `hr : ↑a = ↑b ⊢ G` |

**R16 · `push_cast [Nat.cast_sub h]`** changes the **goal** (or a hypothesis, with `at`): the cast moves inside
`+`, `*`, `^` and, because of the lemma in the brackets, inside this subtraction. The lemma is
`b ≤ a → ↑(a - b) = ↑a - ↑b`. Placeholders: `(a b n : ℕ) (h : b ≤ a)`.

| Before | After |
|---|---|
| `⊢ P ↑((a - b) ^ n)` | `⊢ P ((↑a - ↑b) ^ n)` |

**R17 · `eq_sub_of_add_eq h`** changes the **context**: it solves `a + b = c` for `a`. It can also go straight into
a rewrite, `rw [eq_sub_of_add_eq h]`, which replaces `a`. Placeholders: `(a b c : ℝ) (h : a + b = c)`.

| Before | After |
|---|---|
| `h : a + b = c ⊢ G` | `ha : a = c - b ⊢ G` |

**W2: R15, R16, R17 in a row.** From `hs : a + (c - b) ^ 2 = c ^ 2` in `ℕ`, with `hle : b ≤ c`:

| After R15 | After R16 `at hr` |
|---|---|
| `hr : ↑(a + (c - b) ^ 2) = ↑(c ^ 2) ⊢ ↑a = ↑c ^ 2 - (↑c - ↑b) ^ 2` | `hr : ↑a + (↑c - ↑b) ^ 2 = ↑c ^ 2 ⊢ ↑a = ↑c ^ 2 - (↑c - ↑b) ^ 2` |

R17 closes the goal.

### Simplifying the fraction

**R18 · `rw [sub_div]`** changes the **goal**: one fraction becomes two. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((a - b) / c)` | `⊢ P (a / c - b / c)` |

**R19 · `rw [div_self]`** changes the **goal list**: `a / a` becomes `1`, and a side goal `a ≠ 0` is added. Write
`rw [div_self (by positivity)]` to prove the side goal immediately. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / a)` | `⊢ P 1`, `⊢ a ≠ 0` |

**R20 · `positivity`** **closes** a goal `0 < e`, `0 ≤ e` or `e ≠ 0` by looking at how `e` is built. For a variable,
it looks for a hypothesis such as `0 < a`; for a cast `↑a`, a hypothesis about `a` in `ℕ` is enough. Placeholders:
`(a n : ℕ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `ha : 0 < a ⊢ ↑a ^ n ≠ 0` | closed |

**R21 · `rw [← div_pow]`** changes the **goal**. The lemma is `(a / b) ^ n = a ^ n / b ^ n`, used right to left.
Placeholders: `(a b : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ n / b ^ n)` | `⊢ P ((a / b) ^ n)` |

**W3: R18, R19, R21 in a row**, for `0 < a`:

```lean-goal
⊢ (a ^ 3 - b ^ 3) / a ^ 3 = 1 - (b / a) ^ 3
⊢ a ^ 3 / a ^ 3 - b ^ 3 / a ^ 3 = 1 - (b / a) ^ 3
⊢ 1 - b ^ 3 / a ^ 3 = 1 - (b / a) ^ 3
```

---

## Part 4 · `le_of_log_ratio_le` (milestone 4)

Statement: if `p < 1`, `0 < q < 1` and `Real.log (1 - p) / Real.log (1 - q) ≤ k`, then `p ≤ 1 - (1 - q) ^ k`. There is
no counting here, only real numbers.

**R22 · `have hneg := Real.log_neg h0 h1`** changes the **context**: the logarithm of a number between 0 and 1 is
negative. Placeholders: `(x : ℝ) (h0 : 0 < x) (h1 : x < 1)`.

| Before | After |
|---|---|
| `⊢ G` | `hneg : Real.log x < 0 ⊢ G` |

**R23 · `rw [div_le_iff_of_neg hc] at h`** changes the **context**: multiplying by a negative `c` turns the
inequality around, so `a` moves from the left to the right. Placeholders: `(a b c : ℝ) (hc : c < 0)`.

| Before | After |
|---|---|
| `h : a / c ≤ b ⊢ G` | `h : b * c ≤ a ⊢ G` |

**R24 · `rw [← Real.log_pow]`** changes the **goal** (or `h`, with `at h`). The lemma is
`Real.log (x ^ n) = n * Real.log x`, used right to left. Placeholders: `(n : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (↑n * Real.log x)` | `⊢ P (Real.log (x ^ n))` |

**R25 · `rw [Real.log_le_log_iff hx hy] at h`** changes the **context**: for positive numbers, comparing the
logarithms is comparing the numbers. Placeholders: `(x y : ℝ) (hx : 0 < x) (hy : 0 < y)`.

| Before | After |
|---|---|
| `h : Real.log x ≤ Real.log y ⊢ G` | `h : x ≤ y ⊢ G` |

**R26 · `linarith`** **closes** a linear equation or inequality over `ℝ` that follows from the context. It treats a
power such as `(1 - q) ^ k` as one unknown. Placeholders: `(a b : ℝ) (h : a ≤ 1 - b)`.

| Before | After |
|---|---|
| `h : a ≤ 1 - b ⊢ b ≤ 1 - a` | closed |

**W4: a cooling cup.** It keeps 9/10 of its excess heat each minute; after how many minutes is 1/100 left? R22 gives
`hneg`; then R23, R24 and R25 change `h` like this:

| After | State |
|---|---|
| R22 | `h : Real.log (1 / 100) / Real.log (9 / 10) ≤ ↑k, hneg : Real.log (9 / 10) < 0 ⊢ (9 / 10) ^ k ≤ 1 / 100` |
| R23 | `h : ↑k * Real.log (9 / 10) ≤ Real.log (1 / 100) ⊢ (9 / 10) ^ k ≤ 1 / 100` |
| R24 | `h : Real.log ((9 / 10) ^ k) ≤ Real.log (1 / 100) ⊢ (9 / 10) ^ k ≤ 1 / 100` |
| R25 | `h : (9 / 10) ^ k ≤ 1 / 100 ⊢ (9 / 10) ^ k ≤ 1 / 100` |

---

## Part 5 · `ransac_trials_enough`

Statement: with inlier ratio `w = I.card / N` strictly between 0 and 1, sample size `n ≥ 1` and confidence `p < 1`, if
`Real.log (1 - p) / Real.log (1 - w ^ n) ≤ k`, then `p ≤ successProb I n k`. Rewrite with milestone 3 and finish with
milestone 4. What is left are the bounds `0 < w ^ n` and `w ^ n < 1`.

**R27 · `omega`** **closes** a linear equation, inequality or `≠` over `ℕ` that follows from the context.
Placeholders: `(a b : ℕ) (h : a < b)`.

| Before | After |
|---|---|
| `h : a < b ⊢ b ≠ 0` | closed |

**R28 · `rw [div_lt_one hb]`** changes the **goal**: a fraction is below 1 when the numerator is below the
denominator. `(by positivity)` can stand for `hb`. Placeholders: `(a b : ℝ) (hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ a / b < 1` | `⊢ a < b` |

**R29 · `exact_mod_cast h`** **closes** a goal that is the hypothesis `h` with casts added. Placeholders:
`(a b : ℕ) (h : a < b)`.

| Before | After |
|---|---|
| `h : a < b ⊢ ↑a < ↑b` | closed |

**R30 · `pow_pos h0 n`, `pow_lt_one₀ h0.le h1 hn`** change the **context**: a power of a number between 0 and 1 stays
between 0 and 1. The second one needs `n ≠ 0`, since `a ^ 0 = 1`. `h0.le` is `0 ≤ a`. Placeholders:
`(a : ℝ) (n : ℕ) (h0 : 0 < a) (h1 : a < 1) (hn : n ≠ 0)`.

| Before | After |
|---|---|
| `⊢ G` | `hpos : 0 < a ^ n, hlt : a ^ n < 1 ⊢ G` |

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. (The milestones already end in
  `:= by`, so there only `sorry` is replaced.)
- **Subtraction in ℕ stops at 0** (W5: `3 - 5` is `0` in `ℕ` and `-2` in `ℝ`). Plain `push_cast` therefore leaves
  `↑(a - b)` as it is. Give it the proof that `b ≤ a` (R16).
- Write `(I.card : ℝ) / N`, not `((I.card / N : ℕ) : ℝ)`: the second divides in `ℕ`, which rounds down to 0 here.
  In the infoview the first is `↑(#I) / ↑N` and the second is `↑(#I / N)`.
- `card_filter_add_card_filter_not` without `(s := univ)` fails with `don't know how to synthesize implicit
  argument`.
- `div_le_iff₀` is the lemma for a positive denominator. Here the denominator is negative, so its side goal cannot
  be proved. Use `div_le_iff_of_neg` (R23).
- `Fintype.card (Fin k → Fin n → Fin N)` has two arrows before the last type. After one R9, `rw [Fintype.card_fin]`
  finds nothing to rewrite; use R9 again first.
- `positivity` proves `0 < (N : ℝ)` only if `0 < N` is in the context. Add `hN` first (R27).
- `rw` tries `rfl` at the end, and that closes `A ↔ A` and `a = a`. A `rfl` typed after it fails with
  `No goals to be solved`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| finite sets equal → same members | `ext x` | R1 |
| member of a filter → the condition | `simp only [mem_filter, mem_univ, true_and]` | R2 |
| all values of `f` in given sets | `rw [Fintype.mem_piFinset]` | R3 |
| count functions with all values in `s` | `rw [Fintype.card_piFinset_const]` | R4 |
| member of a complement; its size | `mem_compl`; `rw [card_compl]` | R5, R8 |
| unfold a definition | `rw [d]` | R6 |
| `¬∃` → `∀ ¬` | `rw [not_exists]` | R7 |
| count all functions | `rw [Fintype.card_pi_const, Fintype.card_fin]` | R9, R10 |
| with + without = all | `card_filter_add_card_filter_not (s := univ) (fun x : … => …)` | R11, R12 |
| `s.card ≤ n`, then powers | `Nat.pow_le_pow_left (card_finset_fin_le s) n` | R13, R14 |
| equation in ℕ → equation in ℝ | `have hr := congrArg (Nat.cast : ℕ → ℝ) h`, `push_cast [Nat.cast_sub hle] at hr` | R15, R16 |
| solve `a + b = c` for `a` | `eq_sub_of_add_eq h` | R17 |
| `(a - b) / a → 1 - b / a` | `rw [sub_div, div_self (by positivity)]` | R18–R20 |
| quotient of powers → power | `rw [← div_pow]` | R21 |
| `log x < 0` | `Real.log_neg h0 h1` | R22 |
| clear a negative denominator | `rw [div_le_iff_of_neg hneg] at h` | R23 |
| `k * log x → log (x ^ k)` | `rw [← Real.log_pow] at h` | R24 |
| drop the logarithms | `rw [Real.log_le_log_iff hx hy] at h` | R25 |
| linear facts over ℝ / over ℕ | `linarith` / `omega` | R26, R27 |
| `a / b < 1` | `rw [div_lt_one (by positivity)]` | R28 |
| a fact in ℕ, wanted in ℝ | `exact_mod_cast h` | R29 |
| bounds on a power | `pow_pos h0 n`, `pow_lt_one₀ h0.le h1 hn` | R30 |
