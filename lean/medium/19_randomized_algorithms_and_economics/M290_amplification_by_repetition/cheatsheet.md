# M290 · Amplifying a one-sided Monte Carlo test: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's discrete distributions (`PMF`) with
`PMF.pure` and `PMF.bind`, a distribution defined by recursion, sums over `Bool`, and powers in `ℝ≥0∞`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ENNReal`, `ℝ≥0∞` | the real numbers `≥ 0` together with `∞`; the type of a PMF's probabilities |
| `PMF β` | a discrete probability distribution on `β`: weights in `ℝ≥0∞` that add up to 1 |
| `p b` or `(repeatOr test k) false` | the probability that the distribution gives to that value |
| `PMF.pure a` | the distribution that always outputs `a` |
| `p.bind f` | draw `a` from `p`, then draw the output from `f a` |
| `if b = true then … else …` | how Lean prints `if b then … else …` for `b : Bool` |
| `∑' (a : α), g a` | an infinite sum (`tsum`), here over the two values of `Bool` |
| `ih` | the induction hypothesis: the statement for `k`, while you prove it for `k + 1` |

---

## Part 1 · `miss`

Statement: `repeatOr test k false = test false ^ k`. The repeated test rejects exactly when all `k` runs
reject. The runs are independent, so the probabilities multiply.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

### Induction and recursive definitions

**R1 · `induction k with`** changes the **goal list**: one goal for `0` and one for `k + 1`. The second one also
gains the induction hypothesis `ih` in its **context**. Write the two cases as `| zero => …` and
`| succ k ih => …`. Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `k : ℕ, ih : P k ⊢ P (k + 1)` |

**R2 · `rw [f]`** changes the **goal**: a recursive function applied to `0` or to `k + 1` becomes the matching
line of its definition. Placeholders: `left`, defined by `left a 0 = 1` and `left a (k + 1) = a * left a k`,
with `(a : ENNReal) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (left a 0)` | `⊢ P 1` |
| `⊢ P (left a (k + 1))` | `⊢ P (a * left a k)` |

### Probabilities

**R3 · `rw [PMF.pure_apply]`** changes the **goal**. The lemma is `PMF.pure a b = if b = a then 1 else 0`: the
value you ask about is on the **left** of `=`. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.pure a) b)` | `⊢ P (if b = a then 1 else 0)` |

**R4 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**: an `if` becomes its first branch when
`hc` proves the condition, and its second branch when `hc` proves its negation. Placeholders:
`{α : Type} (x y : α)`. `rfl` proves `true = true`, and `Bool.false_ne_true` proves `¬false = true`. For another
false condition on concrete values, write `(by decide)`.

| Step | Before | After |
|---|---|---|
| `rw [if_pos rfl]` | `⊢ P (if true = true then x else y)` | `⊢ P x` |
| `rw [if_neg Bool.false_ne_true]` | `⊢ P (if false = true then x else y)` | `⊢ P y` |
| `rw [if_neg (by decide)]` | `⊢ P (if true = false then x else y)` | `⊢ P y` |

**R5 · `rw [pow_zero]`** changes the **goal**: a power with exponent 0 becomes 1. Placeholders: `(a : ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (a ^ 0)` | `⊢ P 1` |

**R6 · `rw [PMF.bind_apply]`** changes the **goal**: the probability of `b` after two draws is a sum over the
result `a` of the first draw, (probability of `a`) times (probability of `b` given `a`). Placeholders:
`{α β : Type} (p : PMF α) (f : α → PMF β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((p.bind f) b)` | `⊢ P (∑' (a : α), p a * (f a) b)` |

**R7 · `rw [tsum_bool]`** changes the **goal**: a sum over `Bool` becomes two terms, the one for `false` first.
Placeholders: `(g : Bool → ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (∑' (b : Bool), g b)` | `⊢ P (g false + g true)` |

### Arithmetic

**R8 · `rw [mul_zero]`, `rw [zero_mul]`, `rw [add_zero]`** change the **goal**: a product with a factor 0 becomes
0, and adding 0 disappears. Placeholders: `(a b : ENNReal)`.

| Step | Before | After |
|---|---|---|
| `rw [mul_zero]` | `⊢ P (a + b * 0)` | `⊢ P (a + 0)` |
| `rw [add_zero]` | `⊢ P (a + 0)` | `⊢ P a` |
| `rw [zero_mul]` | `⊢ P (0 * b)` | `⊢ P 0` |

**R9 · `rw [ih]`** changes the **goal**: the left side of the induction hypothesis becomes its right side.
Placeholders: `(a : ENNReal) (f : ℕ → ENNReal) (k : ℕ)`.

| Before | After |
|---|---|
| `ih : f k = a ^ k ⊢ P (a * f k)` | `ih : f k = a ^ k ⊢ P (a * a ^ k)` |

**R10 · `rw [pow_succ']`** changes the **goal**: one factor is split off a power, on the **left**. Without the
prime, `pow_succ` puts it on the right: `a ^ k * a`. Placeholders: `(a : ENNReal) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ (k + 1))` | `⊢ P (a * a ^ k)` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: one draw, then an `if`.** Flip `coin`; on heads (`true`) output 5, on tails draw the output from `q`. What
is the probability of 7? Apply R6, R7, R4 twice, R3, R4, R8, one step per line:

```lean-goal
⊢ (coin.bind fun b => if b = true then PMF.pure 5 else q) 7 = coin false * q 7
⊢ ∑' (a : Bool), coin a * (if a = true then PMF.pure 5 else q) 7 = coin false * q 7
⊢ coin false * (if false = true then PMF.pure 5 else q) 7 + coin true * (if true = true then PMF.pure 5 else q) 7 = coin false * q 7
⊢ coin false * q 7 + coin true * (if true = true then PMF.pure 5 else q) 7 = coin false * q 7
⊢ coin false * q 7 + coin true * (PMF.pure 5) 7 = coin false * q 7
⊢ (coin false * q 7 + coin true * if 7 = 5 then 1 else 0) = coin false * q 7
⊢ coin false * q 7 + coin true * 0 = coin false * q 7
⊢ coin false * q 7 + 0 = coin false * q 7
```

After the last `rw [add_zero]` both sides are the same, and `rw` closes the goal by `rfl`.

**W2: the same with `simp`.** After R6 and R7, plain `simp` decides the `if`s, evaluates `PMF.pure` and removes
the zero term by itself. It does not use `ih` unless you give it (`simp [ih]`).

**W3: a recursive function is a power.** Prove `left a k = a ^ k` with R1. The case `zero` is R2, R5. The case
`succ` is R2, R9, R10:

```lean-goal
⊢ left a (k + 1) = a ^ (k + 1)
⊢ a * left a k = a ^ (k + 1)
⊢ a * a ^ k = a ^ (k + 1)
```

---

## Part 2 · `miss_le`

Statement: `repeatOr test k false ≤ (1 / 2) ^ k`, given `h : test false ≤ 1 / 2`. An error of at most 1/2 per run
becomes at most `(1/2) ^ k` after `k` runs. Part 1 gives the exact error, so only an inequality between
powers is left.

**R11 · `rw [thm]`** changes the **goal**: a theorem you proved earlier is used like a library lemma, left side
to right side. Placeholders: `(f g : ℕ → ENNReal) (thm : ∀ n, f n = g n) (k : ℕ) (c : ENNReal)`.

| Before | After |
|---|---|
| `⊢ f k ≤ c` | `⊢ g k ≤ c` |

**R12 · `gcongr`** changes the **goal**: when both sides of `≤` have the same shape, only the parts that differ
are compared. If that smaller goal is a hypothesis, `gcongr` closes it too. Placeholders:
`(a b : ENNReal) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ^ k ≤ b ^ k` | `⊢ a ≤ b` |

**R13 · `exact ENNReal.pow_le_pow_left h`** **closes** the goal `a ^ n ≤ b ^ n` when `h : a ≤ b`. This is the lemma
behind R12 in `ℝ≥0∞`. The exponent `n` is implicit: do not write it.

**W4: an exact value gives a bound.** `left a k ≤ (1 / 3) ^ k`, given `h : a ≤ 1 / 3`. Apply R11 with the theorem
from W3, then R12:

```lean-goal
⊢ left a k ≤ (1 / 3) ^ k
⊢ a ^ k ≤ (1 / 3) ^ k
```

---

## Part 3 · `no_false_pos`

Statement: `repeatOr test k true = 0`, given `h : test true = 0`. If one run never accepts, repeating it
does not create false accepts: the error stays one-sided. The proof has the shape of Part 1 (R1–R4, R6–R9). At
the end `h` is used as well, with `rw [h]`.

**R14 · `simp [h1, h2]`** **closes** a goal made of `if`s with concrete conditions and of products with a factor
0, when `h1` and `h2` say which factors are 0. It replaces R4 and R8. Placeholders: `(a b x y : ENNReal)`.

| Before | After |
|---|---|
| `h1 : x = 0, h2 : b = 0 ⊢ (a * if false = true then y else x) + b * y = 0` | no goals |

---

## Traps

- `rw [repeatOr]` needs `0` or `k + 1`. Before the induction, `k` is a variable and Lean says
  `Failed to rewrite using equation theorems for 'repeatOr'`.
- With `pow_succ` in place of `pow_succ'`, `rw` stops at `a * a ^ k = a ^ k * a`. Use the primed lemma, or
  finish with `rw [mul_comm]`.
- `rw [if_pos rfl]` directly after `PMF.bind_apply` fails with `Did not find an occurrence of the pattern`:
  the condition still contains the bound variable of `∑'`. Split the sum first (R7).
- `gcongr` before `rw [miss]` fails with `gcongr did not make progress`: the left side is not a power yet.
- `pow_le_pow_left` does not exist in this Mathlib. `pow_le_pow_left₀` does, but it also wants a proof of
  `0 ≤ a`. In `ℝ≥0∞` use R12 or R13.
- `linarith` does not prove `a ^ k ≤ (1 / 2) ^ k` from `a ≤ 1 / 2`: this step is not linear.
- `try?` is banned because it prints a finished proof of `no_false_pos`: an induction followed by `simp_all`.
  The ban only stops the search. Such a one-line proof is accepted if you write it yourself, and with
  `pow_succ'` added a similar line proves `miss`. It hides the split on the first run, which is what this
  exercise is about, so do the steps of the SKELETON first and shorten the proof afterwards.
- `miss` is about one distribution `test`. Which inputs should be accepted is not part of the model: `miss_le`
  is for those that should, `no_false_pos` for those that should not.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the number of runs | `induction k with`, then `\| zero => …` and `\| succ k ih => …` | R1 |
| unfold a recursive function at `0` or `k + 1` | `rw [f]` | R2 |
| probability under `PMF.pure` → `if` | `rw [PMF.pure_apply]` | R3 |
| decide an `if` | `rw [if_pos rfl]` / `rw [if_neg Bool.false_ne_true]` / `rw [if_neg (by decide)]` | R4 |
| probability under `bind` → two terms | `rw [PMF.bind_apply, tsum_bool]` | R6, R7 |
| remove a term with a factor 0 | `rw [mul_zero, add_zero]` / `rw [zero_mul]` | R8 |
| R3, R4 and R8 at once, after R7 | `simp` | W2 |
| use the induction hypothesis | `rw [ih]` | R9 |
| `a ^ 0` / `a ^ (k + 1)` | `rw [pow_zero]` / `rw [pow_succ']` | R5, R10 |
| use an earlier theorem | `rw [thm]` | R11 |
| `a ^ k ≤ b ^ k` from `a ≤ b` | `gcongr` / `exact ENNReal.pow_le_pow_left h` | R12, R13 |
| only `if`s and zeros are left | `simp [h, ih]` | R14 |
| see the state | infoview | |
