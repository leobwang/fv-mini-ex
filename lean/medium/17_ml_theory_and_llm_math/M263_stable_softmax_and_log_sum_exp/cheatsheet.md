# M263 · Max-subtracted softmax and log-sum-exp: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `funext` (E022), `have` (E021), `obtain`
and `refine ⟨?_, ?_⟩`. `positivity` (R6) and `linarith` (R22) come from later easy problems (E037, E035)
and are explained here. E151 introduced `softmax` (`softmax x i = exp (x i) / ∑ j, exp (x j)`), `unfold`
and `Finset.sum_div`; this problem reuses them. **New here:** log-sum-exp `lse x = log (∑ j, exp (x j))`;
the maximum of a vector as `Finset.univ.sup' Finset.univ_nonempty x`; and the Mathlib lemmas that move a shift
through `exp` and `log` (`Real.exp_sub`, `Real.log_div`, `Real.log_exp`) and compare a sum with its terms
(`Finset.single_le_sum`, `Finset.sum_le_sum`).

Why it matters: a softmax or log-sum-exp kernel first computes `M`, the largest logit, and works with
`x i - M`. Then every exponent is `≤ 0` (no overflow), the denominator is at least `1` (no division by a
tiny number), and the answer is unchanged. Parts 1–3 prove those three facts over ℝ; Part 4 proves that
`lse` is a "smooth max", within `log (n + 1)` of `M`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a hypothesis shows
  the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite index type (`Fin 3`,
  `Fin (n + 1)`, `Bool`), which is what a `∑ j` over all indices needs. `Fin (m + 1)` is an index type
  with at least one element, which a maximum needs.
- The guide's `nrm f i = f i / ∑ j, f j` (rescale scores so they sum to 1) plays the role of
  `softmax` and `lse` for `unfold`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin (n + 1) → ℝ` | a real vector with indices `0, …, n`: at least one entry |
| `rexp t`, `log t` | `Real.exp t` (`e^t`) and `Real.log t` (natural log); you type `exp`, `log` under `open Real` |
| `∑ j, f j` | the sum of `f j` over every index `j`; `∑ j ∈ univ, f j` is the same sum |
| `∑ x, f x` | the same sum; after a rewrite Lean may rename the bound variable to `x` or `i` |
| `∑ _j, 1` | a sum of the constant `1`, once per index |
| `univ.sup' ⋯ x` | the largest entry `M = max_i x i` (`Finset.sup'` over all indices); `⋯` hides the proof that there is at least one index |
| `(fun i => x i - c) j` | `x j - c`, not yet simplified (R1); `simp only` and `linarith` see through it |
| `↑n + 1` | the natural number `n` cast to ℝ, plus one: the number of logits |
| `a / b` | real division; Lean defines `a / 0 = 0` and `log 0 = 0`, so lemmas about `/` and `log` ask for `≠ 0` or `0 <` |

---

## Part 1 · `softmax_sub_const`

Statement: for every constant `c`, `softmax (fun i => x i - c) = softmax x`. Subtracting the same number
from every logit does not change the probabilities. Start with `funext i` (TACTIC_STATES), which turns the
equality of functions into `softmax (fun i => x i - c) i = softmax x i`.

**R1 · `unfold nrm`** changes the **goal**: the defined name is replaced by its body, applied to `i`.
An argument that is itself a `fun` stays unapplied inside the body: `(fun j => f j + c) i` means
`f i + c`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P (nrm (fun j => f j + c) i)` | `⊢ P ((fun j => f j + c) i / ∑ j, (fun j => f j + c) j)` |

**R2 · `simp only [Real.exp_sub]`** changes the **goal**. The lemma is `rexp (x - y) = rexp x / rexp y`.
`simp only` rewrites every occurrence, also under the binder `∑ j` where `rw` cannot reach, and it applies
the leftover `(fun i => …) j` first. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, rexp ((fun i => f i - c) j))` | `⊢ P (∑ x, rexp (f x) / rexp c)` |

**R3 · `rw [← Finset.sum_div]`** changes the **goal**. The lemma is
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`, and `←` uses it right to left: a common
denominator moves out of the sum. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i / c)` | `⊢ P ((∑ i, f i) / c)` |

**R4 · `have h := (Real.exp_pos a).ne'`** changes the **context**. `Real.exp_pos a : 0 < rexp a`, and
`.ne'` turns `0 < b` into `b ≠ 0`. (`.le` turns it into `0 ≤ b`, which Part 3 needs.) You can also write
`(exp_pos c).ne'` directly as a lemma argument. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : rexp a ≠ 0 ⊢ G` |

**R5 · `rw [div_div_div_cancel_right₀ h]`** changes the **goal**. The lemma is
`c ≠ 0 → a / c / (b / c) = a / b`: dividing top and bottom by the same nonzero `c` cancels. Placeholders:
`(a b c : ℝ) (h : c ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (a / c / (b / c))` | `⊢ P (a / b)` |

**W1: a common shift cancels in a ratio** (R2, then R5 with R4's `(Real.exp_pos 2).ne'`, which closes the goal):

```lean-goal
⊢ rexp (a - 2) / rexp (b - 2) = rexp a / rexp b
⊢ rexp a / rexp 2 / (rexp b / rexp 2) = rexp a / rexp b
```

---

## Part 2 · `lse_sub_const`

Statement: `lse x = c + lse (fun i => x i - c)`. Shifting every logit by `c` shifts log-sum-exp by `c`.
The steps of Part 1 bring the right side to `log ((∑ j, exp (x j)) / exp c)`; this part adds the log rules.

**R6 · `positivity`** **closes** `0 < e` when `e` is built from positive pieces. It knows `exp t > 0` and
that a sum of positive terms over a nonempty index type such as `Fin (m + 1)` is positive. Placeholders:
`{m : ℕ} (y : Fin (m + 1) → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < ∑ j, rexp (y j - c)` | no goals |

**R7 · `rw [Real.log_div hx hy]`** changes the **goal**. The lemma is
`x ≠ 0 → y ≠ 0 → log (x / y) = log x - log y`. Get `hx` from a positivity fact with `.ne'` (R4).
Placeholders: `(x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (log (x / y))` | `⊢ P (log x - log y)` |

**R8 · `rw [Real.log_exp]`** changes the **goal**: `log (exp a) = a`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (log (rexp a))` | `⊢ P a` |

What remains is arithmetic in the unknowns `c` and `log (…)`, which `ring` closes (TACTIC_STATES).

**W2: a shift by 2 inside a sum becomes one common divisor** (R2, then R3, which closes the goal):

```lean-goal
⊢ ∑ j, rexp (y j - 2) = (∑ j, rexp (y j)) / rexp 2
⊢ ∑ x, rexp (y x) / rexp 2 = (∑ j, rexp (y j)) / rexp 2
```

**W3: dividing a positive `y` by `exp 2` subtracts 2 from its log** (R7 with `hy.ne'` and R4's
`(Real.exp_pos 2).ne'`, then R8, then `ring`). In `lse_sub_const`, `y` is the sum, and R6 gives its `0 <`.

```lean-goal
⊢ log (y / rexp 2) + 2 = log y
⊢ log y - log (rexp 2) + 2 = log y
⊢ log y - 2 + 2 = log y
```

---

## Part 3 · `shifted_exp_bounds`

Statement: with `M = univ.sup' univ_nonempty x`, every `exp (x i - M) ≤ 1`, and
`1 ≤ ∑ j, exp (x j - M) ≤ n + 1`. The first fact is used twice, so prove it before splitting.

### Every term is at most 1

**R9 · `rw [Real.exp_le_one_iff]`** changes the **goal**: `rexp a ≤ 1 ↔ a ≤ 0`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ rexp a ≤ 1` | `⊢ a ≤ 0` |

**R10 · `rw [sub_nonpos]`** changes the **goal**: `a - b ≤ 0 ↔ a ≤ b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a - b ≤ 0` | `⊢ a ≤ b` |

**R11 · `exact Finset.le_sup' f (Finset.mem_univ i)`** **closes** the goal "an entry is at most the max".
The lemma is `Finset.le_sup' f : b ∈ s → f b ≤ s.sup' ⋯ f`, and `Finset.mem_univ i : i ∈ univ`.
Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1))`.

| Before | After |
|---|---|
| `⊢ f i ≤ univ.sup' ⋯ f` | no goals |

**W4: the same chain for the MIN over a nonempty finset `s`** (R9 → R10, then
`exact Finset.inf'_le f hi`, the mirror of R11: `Finset.inf'_le f : b ∈ s → s.inf' ⋯ f ≤ f b`):

```lean-goal
⊢ rexp (s.inf' hs f - f i) ≤ 1
⊢ s.inf' hs f - f i ≤ 0
⊢ s.inf' hs f ≤ f i
```

### The sum is at least 1: the term at the max

**R12 · `obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' univ_nonempty f`** changes the **context**: it adds
an index `k` where the max is attained. The lemma is `Finset.exists_mem_eq_sup' H f : ∃ i ∈ s, s.sup' H f = f i`;
the `-` drops the fact `k ∈ univ`. Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `k : Fin (m + 1), hk : univ.sup' ⋯ f = f k ⊢ G` |

**R13 · `have h := Finset.single_le_sum hg (Finset.mem_univ k)`** changes the **context**. The lemma is
`Finset.single_le_sum : (∀ i ∈ s, 0 ≤ f i) → a ∈ s → f a ≤ ∑ x ∈ s, f x`: one term of a sum of nonnegative
terms is at most the sum. For exponentials, pass `hg` as `fun j _ => (Real.exp_pos (…)).le` with the term
written out (Traps). Placeholders: `{m : ℕ} (g : Fin (m + 1) → ℝ) (hg : ∀ j ∈ univ, 0 ≤ g j) (k : Fin (m + 1))`.

| Before | After |
|---|---|
| `⊢ G` | `h : g k ≤ ∑ x, g x ⊢ G` |

**R14 · `rw [hk] at h ⊢`** changes the **context and the goal**: it rewrites in the hypothesis `h` and in
the goal (`⊢`) in one step. Placeholders: `(a b : ℝ) (hk : a = b)`, `(P Q : ℝ → Prop)`.

| Before | After |
|---|---|
| `h : P a ⊢ Q a` | `h : P b ⊢ Q b` |

**R15 · `rw [sub_self, Real.exp_zero] at h`** changes the **context**: `sub_self a : a - a = 0` and
`Real.exp_zero : rexp 0 = 1`. Placeholders: `(a S : ℝ)`.

| Before | After `rw [sub_self] at h` | After `rw [Real.exp_zero] at h` |
|---|---|---|
| `h : rexp (a - a) ≤ S ⊢ 1 ≤ S` | `h : rexp 0 ≤ S ⊢ 1 ≤ S` | `h : 1 ≤ S ⊢ 1 ≤ S` |

**W5: the max of nonnegative scores is at most their sum** (R12, R13, then `rw [hk]` on the goal only):

```lean-goal
⊢ univ.sup' ⋯ f ≤ ∑ j, f j
⊢ f k ≤ ∑ j, f j
```

### The sum is at most n + 1: add the term bounds

**R16 · `have h := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hle j)`** changes the **context**. The lemma
is `Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → s.sum f ≤ s.sum g`. The binder `(_ : j ∈ univ)` tells Lean
which finset to sum over. Placeholders: `{m : ℕ} (g : Fin (m + 1) → ℝ) (hle : ∀ j, g j ≤ 1)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ∑ i, g i ≤ ∑ i, 1 ⊢ G` |

**R17 · `simp at h`** changes the **context**: `simp` counts the terms of a constant sum
(`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`) and simplifies the cast. Placeholders:
`{m : ℕ} (S : ℝ)`.

| Before | After |
|---|---|
| `h : S ≤ ∑ _j, 1 ⊢ S ≤ ↑m + 1` | `h : S ≤ ↑m + 1 ⊢ S ≤ ↑m + 1` |

With the constant `1` there is no product, so `h` is exactly the goal and `exact h` closes it. A
constant other than `1` gets a product, count first (W6), and then needs `linarith`.

**W6: a bound of 2 per term** (R16, R17, then `linarith`, because `simp` writes the count first):

```lean-goal
⊢ ∑ j, g j ≤ 2 * (↑m + 1)
```

| After R16 | After R17 |
|---|---|
| `h : ∑ i, g i ≤ ∑ i, 2 ⊢ ∑ j, g j ≤ 2 * (↑m + 1)` | `h : ∑ i, g i ≤ (↑m + 1) * 2 ⊢ ∑ j, g j ≤ 2 * (↑m + 1)` |

---

## Part 4 · `lse_between_max`

Statement: `M ≤ lse x ∧ lse x ≤ M + log (n + 1)`. Use the earlier theorems: `lse_sub_const` at `c := M`
writes `lse x` as `M + log (∑ j, exp (x j - M))`, and `shifted_exp_bounds` puts that sum in `[1, n + 1]`.

**R18 · `obtain ⟨-, hb, hc⟩ := h`** changes the **context**: it splits `h : A ∧ B ∧ C` into its parts and
`-` drops the first. Write `obtain ⟨-, hlo, hhi⟩ := shifted_exp_bounds x` to get the parts of a theorem.
Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ G` | `hb : B, hc : C ⊢ G` |

**R19 · `rw [hF a]`** changes the **goal**. `hF : ∀ c, F = c + G c` holds for every `c`; giving the argument
`a` picks the instance to rewrite with, and every `F` in the goal becomes `a + G a`. A theorem such as
`lse_sub_const x c` is used the same way. Placeholders: `(F a : ℝ) (G : ℝ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P F` | `⊢ P (a + G a)` |

**R20 · `have h := Real.log_nonneg hx`** changes the **context**. The lemma is `1 ≤ x → 0 ≤ log x`.
Placeholders: `(x : ℝ) (hx : 1 ≤ x)`.

| Before | After |
|---|---|
| `hx : 1 ≤ x ⊢ G` | `h : 0 ≤ log x ⊢ G` |

**R21 · `have h := Real.log_le_log hx hxy`** changes the **context**. The lemma is
`0 < x → x ≤ y → log x ≤ log y` (`log` is monotone on positive numbers). When `x` is a sum of exponentials,
write `(by positivity)` for `hx` (R6). Placeholders: `(x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)`.

| Before | After |
|---|---|
| `hxy : x ≤ y ⊢ G` | `h : log x ≤ log y ⊢ G` |

**R22 · `linarith`** **closes** a goal that is a linear consequence of the hypotheses. It treats `log (…)`,
`rexp (…)` and `univ.sup' ⋯ x` as unknowns. Two unknowns that differ only by an unapplied
`(fun i => …) j` count as the same one, so after `unfold lse` in Part 4 the goal's
`rexp ((fun i => x i - M) j)` matches the `rexp (x j - M)` in your `have` facts with no `simp` step.
Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c M L : ℝ)`.

| Before | After |
|---|---|
| `h : L ≤ log (∑ j, rexp (f j - c)) ⊢ M + L ≤ M + log (∑ j, rexp ((fun i => f i - c) j))` | no goals |

**W7: two-sided bound on `a - log S` from `1 ≤ S ≤ m + 1`** (`constructor`, then R21 or R20, each with R22):

```lean-goal
⊢ a - log (↑m + 1) ≤ a - log S ∧ a - log S ≤ a
⊢ a - log (↑m + 1) ≤ a - log S
⊢ a - log S ≤ a
```

---

## Traps

- `rw [Real.exp_sub]` cannot rewrite under the binder `∑ j`. In `lse_sub_const` every `exp (… - c)` sits
  under `∑`, so it fails at once ("Did not find an occurrence of the pattern `rexp (?x - ?y)`"). In
  `softmax_sub_const` it succeeds, but only on the numerator: the sum keeps `rexp ((fun i => x i - c) j)`,
  and the next step, `rw [← Finset.sum_div]`, is the one that fails. Use `simp only [Real.exp_sub]` (R2).
- After `unfold`, a shifted argument shows as `(fun i => x i - c) j` (R1). It means `x j - c`: `simp only`
  turns it into that, and `linarith` sees through it, so it needs no step of its own.
- `Real.log_div`, `div_div_div_cancel_right₀` need `≠ 0` facts and `Real.log_le_log` needs `0 <`: Lean's
  `a / 0 = 0` and `log 0 = 0` make the lemmas false without them. Get them from `positivity` and `.ne'` (R4, R6).
- `Finset.single_le_sum (fun j _ => (exp_pos _).le) …` fails with "don't know how to synthesize implicit
  argument `f`": write the term out, `(exp_pos (x j - univ.sup' univ_nonempty x)).le`, so Lean knows what is summed.
- The lower bound `1 ≤ ∑ …` needs the index where the max is *attained* (R12). Knowing only that every
  entry is `≤ M` gives upper bounds, never this one.
- `linarith` does not unfold definitions: after `rw [lse_sub_const …]`, `unfold lse` so it sees the `log`
  that your `have` facts mention.
- `simp` writes a constant sum as `(↑m + 1) * 2`, count first (W6). `exact` then fails against
  `2 * (↑m + 1)`; finish with `linarith`. For the constant `1` there is no product, and `exact` works (R17).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| function equality → one index | `funext i` | TACTIC_STATES |
| expose a definition | `unfold softmax` / `unfold lse` | R1 |
| `exp (a - b)` → `exp a / exp b`, under `∑` | `simp only [Real.exp_sub]` | R2 |
| `∑ i, f i / c` → `(∑ i, f i) / c` | `rw [← Finset.sum_div]` | R3 |
| `exp a ≠ 0`, `0 ≤ exp a` | `(Real.exp_pos a).ne'`, `(Real.exp_pos a).le` | R4 |
| `a / c / (b / c)` → `a / b` | `rw [div_div_div_cancel_right₀ hc]` | R5 |
| `0 < ∑ j, exp (…)` | `positivity` | R6 |
| `log (x / y)` → `log x - log y` | `rw [Real.log_div hx hy]` | R7 |
| `log (exp a)` → `a` | `rw [Real.log_exp]` | R8 |
| `exp a ≤ 1` → `a ≤ 0` → `a' ≤ b'` | `rw [Real.exp_le_one_iff, sub_nonpos]` | R9, R10 |
| entry ≤ max | `exact Finset.le_sup' f (Finset.mem_univ i)` | R11 |
| index of the max | `obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' univ_nonempty f` | R12 |
| one term ≤ the sum | `have h := Finset.single_le_sum hg (Finset.mem_univ k)` | R13 |
| rewrite a fact and the goal | `rw [hk] at h`, ending with ⊢ to rewrite the goal too | R14 |
| `exp (a - a)` → `1` | `rw [sub_self, Real.exp_zero] at h` | R15 |
| termwise bound → sum bound | `have h := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hle j)` | R16 |
| `∑ _j : Fin (m + 1), 1` → `↑m + 1` | `simp at h` | R17 |
| parts of `A ∧ B ∧ C` | `obtain ⟨-, hb, hc⟩ := h` | R18 |
| rewrite with a theorem at a chosen `c` | `rw [thm x c]` | R19 |
| `1 ≤ x` → `0 ≤ log x` | `Real.log_nonneg hx` | R20 |
| `x ≤ y` → `log x ≤ log y` | `Real.log_le_log (by positivity) hxy` | R21 |
| finish a linear goal | `linarith` | R22 |
| arithmetic identity | `ring` | TACTIC_STATES |
