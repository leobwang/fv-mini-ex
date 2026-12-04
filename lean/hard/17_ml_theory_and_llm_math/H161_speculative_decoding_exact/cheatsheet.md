# H161 · Speculative decoding samples exactly from the target model: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `have` (E021) and `by_cases` (E013,
here R22). `rcases` comes from E006 (here R2, R10), `rw … at h` from E050, `linarith` from E035 (here R21) and
`unfold` from E151 (here R1, R23). **New here:** distributions on a finite type as `V → ℝ` with `∑ = 1`;
`min`/`max` case analysis (`le_total`, `min_eq_left`, `max_eq_right`, …); how Lean's `a / 0 = 0` makes
`accept` and `resid` total, and the case splits that handle it; picking one term out of a sum
(`Finset.sum_ite_eq'`); a zero sum of nonnegative terms (`Finset.sum_eq_zero_iff_of_nonneg`); and `|a - b|`
through `max a b - min a b`.

Why it matters: in speculative decoding (Leviathan et al. 2023; Chen et al. 2023) a small draft model `q`
proposes a token and the large target model `p` only checks it. A token the target likes less than the
draft is rejected with probability `1 - p x / q x`, and a rejection resamples from the leftover mass
`max (p x - q x) 0`, normalised by `Z`. Part 6 proves that the output law is exactly `p`: the speed-up costs
no accuracy. Part 7 proves that a proposal is accepted with probability `1 - TV(p, q)`, where
`TV(p, q) = (1/2) ∑ |p y - q y|` is the total-variation distance. The closer the draft is to the target,
the more tokens are accepted per target call.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only`, `have` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds or changes a
  hypothesis shows that hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite index type (`Fin 3`,
  `Bool`, your vocabulary `V`), which is what a `∑ j` over all indices needs. `[DecidableEq ι]` lets Lean
  decide `j = k`, which an `if j = k then … else …` needs.
- Roles. The guide's `ι` plays `V`, `f g : ι → ℝ` play `p q`, and the fixed index `k` plays the token `x`.
  `ratio f g j = f j / g j` plays `accept`, `resid` and `specLaw` for `unfold` (R1). `posMass f = ∑ j, max (f j) 0`
  plays `Z p q` (R23, R24). In R15 and R18, `thm : ∀ j, 0 ≤ f j → f j * g j = g j` plays a milestone
  such as `q_mul_accept`, and `hf` plays `hp`/`hq`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `p q : V → ℝ` | two distributions on the vocabulary `V`: `p y` and `q y` are the probabilities of token `y` |
| `inst✝ : Fintype V` | the hidden hypothesis "`V` is finite", which every `∑ y` over all tokens needs |
| `∑ y, f y` | the sum of `f y` over every token `y`; `∑ y ∈ univ, f y` is the same sum |
| `∑ x_1, f x_1`, `∑ i, f i` | the same sum after a rewrite: Lean renames the bound variable, often to `x`, `x_1` or `i` |
| `if x' = x then 1 else 0` | the indicator: `1` when the draft token `x'` is `x`, else `0` |
| `min a b`, `max a b` | the smaller and the larger of two reals |
| `max (p y - q y) 0` | the positive part of `p y - q y`: the mass the target has at `y` beyond the draft |
| `\|a\|` | the absolute value of `a` |
| `a / 0` | `0`: Lean defines division by zero, so `p x / q x` and `… / Z p q` are always real numbers |
| `x ∈ univ` | `x` belongs to the set of all tokens; always true (`Finset.mem_univ x`) |
| `∀ i ∈ univ, F i` | `F i` for every token `i` |
| `¬a = 0` | `a ≠ 0`, written the way `by_cases` prints it |

---

## Part 1 · `q_mul_accept` (milestone)

Statement: `q x * accept p q x = min (p x) (q x)` when `0 ≤ p x` and `0 ≤ q x`. The draft proposes `x` with
probability `q x` and keeps it with probability `accept p q x`, so this is the mass with which `x` comes out
accepted. When `q x = 0` both sides are `0`.

### Opening a definition

**R1 · `unfold ratio`** changes the **goal**: the defined name is replaced by its body. Use
`unfold accept`, `unfold specLaw`, `unfold resid` and `unfold Z` the same way. Placeholders:
`{ι : Type} (f g : ι → ℝ) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P (ratio f g k)` | `⊢ P (f k / g k)` |

### A number that may be zero

**R2 · `rcases h.eq_or_lt with h0 | hpos`** changes the **goal list** and the **context**. The lemma is
`LE.le.eq_or_lt : a ≤ b → a = b ∨ a < b`. From `h : 0 ≤ a` you get one goal with `h0 : 0 = a` and one with
`hpos : 0 < a`. The equation has the `0` on the left. Placeholders: `(a : ℝ) (h : 0 ≤ a)`.

| Before | After |
|---|---|
| `h : 0 ≤ a ⊢ P a` | `h0 : 0 = a ⊢ P a`, `hpos : 0 < a ⊢ P a` |

**R3 · `rw [← h0]`** with `h0 : 0 = a` changes the **goal**: every `a` becomes `0`, including the one under
`/`. `b / 0` is still a real number, since Lean defines it to be `0`, so nothing breaks. `rw [h0]` without the
`←` fails: it looks for `0` in the goal. Placeholders: `(a b : ℝ) (h0 : 0 = a)`.

| Before | After |
|---|---|
| `⊢ P (a * (b / a))` | `⊢ P (0 * (b / 0))` |

**R4 · `rw [zero_mul]`, then `rw [mul_one]`** change the **goal**. The lemmas are `zero_mul : 0 * a = 0` and
`mul_one : a * 1 = a`. `zero_mul` removes the `b / 0` without your having to evaluate it. Placeholders:
`(b c : ℝ)`.

| Before | After `rw [zero_mul]` | After `rw [mul_one]` |
|---|---|---|
| `⊢ P (0 * b + c * 1)` | `⊢ P (0 + c * 1)` | `⊢ P (0 + c)` |

### min and max

**R5 · `rw [min_eq_right h]`, `rw [min_eq_left h]`** change the **goal**: `min a b` becomes the smaller
argument. `min_eq_right : b ≤ a → min a b = b`, `min_eq_left : a ≤ b → min a b = a`. Placeholders:
`(a b : ℝ)`, with `h : b ≤ a` or `h : a ≤ b`.

| Before | After |
|---|---|
| `h : b ≤ a ⊢ P (min a b)` | `⊢ P b` |
| `h : a ≤ b ⊢ P (min a b)` | `⊢ P a` |

**R6 · `rw [max_eq_left (by linarith)]`, `rw [max_eq_right h]`** change the **goal**: `max a b` becomes the
larger argument. `max_eq_left : b ≤ a → max a b = a`, `max_eq_right : a ≤ b → max a b = b`. When the fact
the lemma needs is not a hypothesis as written (`0 ≤ b - a`, from `h : a ≤ b`), prove it in place with
`(by linarith)`. Placeholders: `(a b : ℝ) (h : a ≤ b)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ P (max (b - a) 0)` | `⊢ P (b - a)` |
| `h : a ≤ b ⊢ P (max a b)` | `⊢ P b` |

**R7 · `rw [mul_min_of_nonneg _ _ ha]`** changes the **goal**: a factor `a ≥ 0` moves into both arguments of
`min`. The lemma is `mul_min_of_nonneg (b c) : 0 ≤ a → a * min b c = min (a * b) (a * c)`; the two `_` are
`b` and `c`, which `rw` finds itself. Placeholders: `(a b c : ℝ) (ha : 0 ≤ a)`.

| Before | After |
|---|---|
| `⊢ P (a * min b c)` | `⊢ P (min (a * b) (a * c))` |

**R8 · `rw [mul_div_cancel₀ _ hb]`** changes the **goal**: `b * (a / b)` becomes `a`. The lemma is
`mul_div_cancel₀ (a) : b ≠ 0 → b * (a / b) = a`. It needs `b ≠ 0` because `b * (a / 0) = 0`, not `a`.
From `hpos : 0 < b` write `hpos.ne'`. A hypothesis `hb : ¬b = 0`, as `by_cases` gives it (R22), already
is `b ≠ 0`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hpos : 0 < b ⊢ P (b * (a / b))` | `⊢ P a` |
| `hb : ¬b = 0 ⊢ P (b * (a / b))` | `⊢ P a` |

**R9 · `rw [min_comm]`** **closes** the goal `min b a = min a b`. The lemma is `min_comm : min a b = min b a`.
`rw` rewrites the first `min` it finds, the one on the left. Then the two sides are the same, and `rw`
closes such a goal by itself. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ min b a = min a b` | no goals |

**W1: a cap of 2 instead of 1.** For `hb : 0 < b`, `b * min 2 (a / b) = min (b * 2) a` takes R7 (with
`hb.le`) and then R8 (with `hb.ne'`), and R8's `rw` closes the goal:

```lean-goal
⊢ b * min 2 (a / b) = min (b * 2) a
⊢ min (b * 2) (b * (a / b)) = min (b * 2) a
```

In `q_mul_accept` the cap is `1`, so between R7 and R8 you also need R4's `mul_one`, and the arguments end
up in the wrong order for the right side, which is what R9 is for.

---

## Part 2 · `min_add_excess` (milestone)

Statement: `min a b + max (a - b) 0 = a`. In words, the part of `p x` the draft covers plus the part it
misses is all of `p x`.

**R10 · `rcases le_total a b with h | h`** changes the **goal list** and the **context**. The lemma is
`le_total a b : a ≤ b ∨ b ≤ a`, so you get one goal per order, each with its `h`. Do this first: R5 and R6
each need one of the two orders. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P` | `h : a ≤ b ⊢ P`, `h : b ≤ a ⊢ P` |

Then, in each case, R5 for the `min`, R6 with `(by linarith)` for the `max`, and `ring` (TACTIC_STATES) for
what is left (`a + 0 = a`, `b + (a - b) = a`).

**W3: `max a b = b + max (a - b) 0`.** R10, then R6 twice in each case, then `ring`. The two cases:

| After R10 |
|---|
| `h : a ≤ b ⊢ max a b = b + max (a - b) 0` |
| `h : b ≤ a ⊢ max a b = b + max (a - b) 0` |

---

## Part 3 · `specLaw_split` (milestone)

Statement: `specLaw p q x = min (p x) (q x) + (∑ x', q x' * (1 - accept p q x')) * resid p q x`. This is the
total-probability step: the accepted branch contributes only for `x' = x`, and the rejected branch
contributes the total rejection mass times `resid p q x`.

**R11 · `simp only [mul_add, mul_ite, mul_one, mul_zero]`** changes the **goal**: a factor is multiplied
into a `+` and into an `if`, under `∑` too. The lemmas are `mul_add : a * (b + c) = a * b + a * c`,
`mul_ite : (a * if P then b else c) = if P then a * b else a * c`, `mul_one`, `mul_zero`, and (second row)
`mul_sub : a * (b - c) = a * b - a * c`. `rw [mul_add]` fails here with "Did not find an occurrence of the
pattern": the product sits under the binder `∑ j`, where `rw` cannot reach. `simp only` can. Placeholders:
`{ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (c : ℝ) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, f j * ((g j * if j = k then 1 else 0) + c))` | `⊢ P (∑ x, ((if x = k then f x * g x else 0) + f x * c))` |
| `⊢ P (∑ j, f j * (1 - g j))` | `⊢ P (∑ x, (f x - f x * g x))` |

The second row is `simp only [mul_sub, mul_one]`.

**R12 · `rw [Finset.sum_add_distrib]`** changes the **goal**: a sum of sums splits in two. The lemma is
`Finset.sum_add_distrib : ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i`. With `←` it joins two sums
into one (second row). Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, (f j + g j))` | `⊢ P (∑ x, f x + ∑ x, g x)` |
| `⊢ P (∑ j, f j + ∑ j, g j)` | `⊢ P (∑ x, (f x + g x))` |

**R13 · `rw [Finset.sum_ite_eq']`** changes the **goal**: in a sum whose terms are `0` except at `j = k`, only
that term survives, guarded by a test `k ∈ univ`. The lemma is
`Finset.sum_ite_eq' s a b : (∑ x ∈ s, if x = a then b x else 0) = if a ∈ s then b a else 0`. The test must
read `j = k`, the bound index first. For `k = j` the lemma is `Finset.sum_ite_eq`, and `sum_ite_eq'` fails
with "Did not find an occurrence of the pattern". Placeholders:
`{ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, if j = k then f j else 0)` | `⊢ P (if k ∈ univ then f k else 0)` |

**R14 · `rw [if_pos (Finset.mem_univ k)]`** changes the **goal**: an `if` whose test is true becomes its
`then` branch. `if_pos : c → (if c then t else e) = t`, and `Finset.mem_univ k : k ∈ univ` proves the test.
Placeholders: `{ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (if k ∈ univ then a else b)` | `⊢ P a` |

**R15 · `rw [thm k (hf k)]`** changes the **goal**: it rewrites with an earlier theorem at chosen arguments.
`thm k (hf k)` is the theorem's equation at `k`, with its hypothesis `0 ≤ f k` taken from `hf : ∀ j, 0 ≤ f j`.
In the exercise, `q_mul_accept p q x (hp x) (hq x)` is used this way, and Part 6 chains four milestones in
one `rw [...]`. Placeholders: `{ι : Type} (f g : ι → ℝ) (thm : ∀ j, 0 ≤ f j → f j * g j = g j)
(hf : ∀ j, 0 ≤ f j) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P (f k * g k)` | `⊢ P (g k)` |

**R16 · `rw [Finset.sum_mul]`** changes the **goal**: a factor outside a sum moves into every term. The lemma
is `Finset.sum_mul s f a : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a`. With `←` it pulls a common factor out.
Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((∑ j, f j) * c)` | `⊢ P (∑ i, f i * c)` |

**R17 · `simp only [mul_assoc]`** **closes** a goal whose sides differ only in how products are grouped,
under `∑` too. The lemma is `mul_assoc : a * b * c = a * (b * c)`. `simp only` regroups both sides the same
way; then they are equal, and it closes the goal. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ) (a c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a + ∑ j, f j * (g j * c) = a + ∑ j, f j * g j * c` | no goals |

**W2: total probability with one marked index `k`.** `∑ j, f j * ((if j = k then c else 0) + d) =
f k * c + (∑ j, f j) * d` takes R11, R12, R13, R14, and then R16, whose `rw` closes the goal:

```lean-goal
⊢ ∑ j, f j * ((if j = k then c else 0) + d) = f k * c + (∑ j, f j) * d
⊢ ∑ x, ((if x = k then f x * c else 0) + f x * d) = f k * c + (∑ j, f j) * d
⊢ (∑ x, if x = k then f x * c else 0) + ∑ x, f x * d = f k * c + (∑ j, f j) * d
⊢ (if k ∈ univ then f k * c else 0) + ∑ x, f x * d = f k * c + (∑ j, f j) * d
⊢ f k * c + ∑ x, f x * d = f k * c + (∑ j, f j) * d
```

In `specLaw_split` the marked term is `q x * accept p q x`, which R15 turns into `min (p x) (q x)` before
R16. The other sum keeps a product of three factors, `q i * ((1 - a) * r)`, so R16 alone leaves the two
sides grouped differently, and R17 finishes.

---

## Part 4 · `rejection_mass` (milestone)

Statement: `∑ x', q x' * (1 - accept p q x') = Z p q`. The total probability of a rejection is exactly the
normaliser of the residual distribution.

**R18 · `have h1 : ∀ j, F j = G j := fun j => thm j (hf j)`** changes the **context**: it adds a fact for
every index at once, built from a theorem and a hypothesis about every index. Placeholders: as in R15.

| Before | After |
|---|---|
| `⊢ G` | `h1 : ∀ (j : ι), f j * g j = g j ⊢ G` |

**R19 · `simp only [h1]`** with `h1 : ∀ j, F j = G j` changes the **goal**: every `F j` becomes `G j`, under
`∑` too. `rw [h1]` fails here with "Did not find an occurrence of the pattern", because the `j` inside `∑ j` is
bound. A proved theorem works the same way: `simp only [min_add_excess]` rewrites every
`min a b + max (a - b) 0` under a sum. Placeholders: `{ι : Type} [Fintype ι] (f g d : ι → ℝ)`.

| Before | After |
|---|---|
| `h1 : ∀ (j : ι), f j * g j = d j ⊢ P (∑ j, (f j - f j * g j))` | `⊢ P (∑ x, (f x - d x))` |

**R20 · `rw [Finset.sum_sub_distrib]`** changes the **goal**: the sum of a difference becomes a difference of
sums. The lemma is `Finset.sum_sub_distrib : ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x`.
Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, (f j - g j))` | `⊢ P (∑ x, f x - ∑ x, g x)` |

**R21 · `linarith`** **closes** a linear goal from the hypotheses in the context. It does not look inside a
sum, a `min`, a `max` or `|·|`: each counts as one unknown number. So `1 - ∑ j, f j = c` follows from
`h : ∑ j, f j + c = 1`, with `∑ j, f j` as the unknown. Facts that relate `min`, `max` and `|·|` must
be in the context (R26). Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `h : ∑ j, f j + c = 1 ⊢ 1 - ∑ j, f j = c` | no goals |

In `rejection_mass`, `h2 : ∑ y, min (p y) (q y) + Z p q = 1` plays the role of `h`. Prove it with R1 on `Z`,
R12 with `←`, R19 with `min_add_excess`, then `exact hp1`.

---

## Part 5 · `Z_mul_resid` (milestone)

Statement: `Z p q * resid p q x = max (p x - q x) 0`, with no hypothesis at all. If `Z p q ≠ 0` it is a
cancellation (R8). If `Z p q = 0` the left side is `0 * …`, and the right side is `0` too, because a zero
sum of nonnegative terms has every term zero.

**R22 · `by_cases h : a = 0`** changes the **goal list** and the **context**: one goal with `h : a = 0`, one
with `h : ¬a = 0`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P` | `h : a = 0 ⊢ P`, `h : ¬a = 0 ⊢ P` |

**R23 · `unfold posMass at h`** changes the **context**: R1, but inside the hypothesis `h`. Use
`unfold Z at hZ`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ)`.

| Before | After |
|---|---|
| `h : posMass f = 0 ⊢ G` | `h : ∑ j, max (f j) 0 = 0 ⊢ G` |

**R24 · `rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right _ _)] at h`** changes the
**context**: a zero sum of terms `≥ 0` becomes "every term is zero". The lemma is
`Finset.sum_eq_zero_iff_of_nonneg : (∀ i ∈ s, 0 ≤ f i) → (∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0)`. Its argument
proves that every term is `≥ 0`. Here `le_max_right a b : b ≤ max a b` with `b = 0` gives
`0 ≤ max (f j) 0`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ)`.

| Before | After |
|---|---|
| `h : ∑ j, max (f j) 0 = 0 ⊢ G` | `h : ∀ i ∈ univ, max (f i) 0 = 0 ⊢ G` |

**R25 · `exact (h k (Finset.mem_univ k)).symm`** **closes** `0 = F k` from `h : ∀ i ∈ univ, F i = 0`.
`h k (Finset.mem_univ k) : F k = 0` is the fact at `k`, and `.symm` turns it around. Placeholders:
`{ι : Type} [Fintype ι] (f : ι → ℝ) (k : ι)`.

| Before | After |
|---|---|
| `h : ∀ i ∈ univ, max (f i) 0 = 0 ⊢ 0 = max (f k) 0` | no goals |

**W4: a zero sum of squares.** From `h : ∑ j, f j ^ 2 = 0`, R24 with `sq_nonneg (f j)` as the argument, then
`exact h k (Finset.mem_univ k)` (no `.symm`: the goal `f k ^ 2 = 0` already has the `0` on the right):

| Before | After R24 |
|---|---|
| `h : ∑ j, f j ^ 2 = 0 ⊢ f k ^ 2 = 0` | `h : ∀ i ∈ univ, f i ^ 2 = 0 ⊢ f k ^ 2 = 0` |

---

## Part 6 · `specLaw_eq_target`

Statement: for every token `x`, `specLaw p q x = p x`. Speculative decoding outputs exactly the target
distribution. After `intro x`, this proof only chains the milestones with R15, in one `rw [...]`. A
milestone with hypotheses must be given them, as R15 shows; read each milestone's statement to see which of
`hp hq hp1 hq1` it takes. The SKELETON lists the goal after each rewrite. The last one leaves `p x = p x`,
which `rw` closes.

---

## Part 7 · `acceptance_rate`

Statement: `∑ y, q y * accept p q y = 1 - (1 / 2) * ∑ y, |p y - q y|`. The probability that the proposal is
kept is one minus the total-variation distance between `p` and `q`. By `q_mul_accept` it is
`∑ y, min (p y) (q y)`. What remains is a fact about `min` and `|·|`, and then sums.

**R26 · `have e1 := max_sub_min_eq_abs' a b`, `have e2 := min_add_max a b`** change the **context**: they add
two equations that link `min`, `max` and `|·|`. The lemmas are `max_sub_min_eq_abs' a b : max a b - min a b = |a - b|`
and `min_add_max a b : min a b + max a b = a + b`. With both in the context, `linarith` (R21) solves for
`min a b`, or for `max a b`, treating `min a b`, `max a b` and `|a - b|` as three unknowns. Placeholders:
`(a b : ℝ)`.

| Before | After `have e1` | After `have e2` |
|---|---|---|
| `⊢ G` | `e1 : max a b - min a b = \|a - b\| ⊢ G` | `e1 : max a b - min a b = \|a - b\|, e2 : min a b + max a b = a + b ⊢ G` |

**R27 · `rw [← Finset.sum_div]`** changes the **goal**: a common divisor moves out of the sum. The lemma is
`Finset.sum_div s f a : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`, used right to left. Placeholders:
`{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, f j / c)` | `⊢ P ((∑ i, f i) / c)` |

**W5: `max a b = (a + b + |a - b|) / 2`.** R26, then R21 closes it:

```lean-goal
⊢ max a b = (a + b + |a - b|) / 2
```

**W6: averaging two distributions gives a distribution.** With `hf : ∑ j, f j = 1` and `hg : ∑ j, g j = 1`:
R27, R12, `rw [hf, hg]`, then `norm_num` (TACTIC_STATES) closes the last goal:

```lean-goal
⊢ ∑ j, (f j + g j) / 2 = 1
⊢ (∑ i, (f i + g i)) / 2 = 1
⊢ (∑ x, f x + ∑ x, g x) / 2 = 1
⊢ (1 + 1) / 2 = 1
```

In `acceptance_rate` the summand also has `- |p x - q x|`, so R20 comes between R27 and R12, and `ring`
replaces `norm_num` because a sum of `|·|` is left over.

---

## Traps

- `rcases h.eq_or_lt` gives `h0 : 0 = q x`, with the `0` on the left. Rewrite with `rw [← h0]`. `rw [h0]`
  looks for `0` in the goal and fails with "Did not find an occurrence of the pattern" (R3).
- Lean's `a / 0 = 0`: `accept p q x = min 1 0 = 0` when `q x = 0`, and `resid p q x = 0` when `Z p q = 0`.
  The statements stay true, but cancellation lemmas such as `mul_div_cancel₀` need `≠ 0`, so split first
  (R2, R22) and handle the zero case on its own.
- `rw` cannot rewrite under `∑` when the pattern mentions the bound variable (`mul_add`, `h1 y`,
  `min_add_excess`). The error is "Did not find an occurrence of the pattern". Use `simp only [...]` (R11, R19).
- `Finset.sum_ite_eq'` wants `if j = k` (bound index first); for `if k = j` use `Finset.sum_ite_eq` (R13).
- After `simp only` or `rw`, a sum's bound variable may be renamed (`∑ x_1`, `∑ i`). It is the same sum. Do
  not try to match the name.
- An `if x' = x` or `if k ∈ univ` needs `[DecidableEq V]`. The spec gives it to `specLaw`; a helper lemma
  of yours that mentions such an `if` needs the bracket too.
- `linarith` does not know what `min`, `max` or `|·|` mean. Put the linking equations in the context first
  (R26), or pass them as `linarith [e]`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| expose a definition | `unfold accept` / `unfold specLaw` / `unfold resid` | R1 |
| expose a definition in a hypothesis | `unfold Z at hZ` | R23 |
| `0 ≤ a` → cases `0 = a`, `0 < a` | `rcases h.eq_or_lt with h0 \| hpos` | R2 |
| substitute `0` for `a` (from `h0 : 0 = a`) | `rw [← h0]` | R3 |
| `0 * b` → `0`, `c * 1` → `c` | `rw [zero_mul, mul_one]` | R4 |
| `min a b` → the smaller | `rw [min_eq_left h]` / `rw [min_eq_right h]` | R5 |
| `max a b` → the larger | `rw [max_eq_left (by linarith)]` / `rw [max_eq_right h]` | R6 |
| `a * min b c` → `min (a * b) (a * c)` | `rw [mul_min_of_nonneg _ _ ha]` | R7 |
| `b * (a / b)` → `a` | `rw [mul_div_cancel₀ _ hpos.ne']` | R8 |
| close `min b a = min a b` | `rw [min_comm]` | R9 |
| split on the order of `a`, `b` | `rcases le_total a b with h \| h` | R10 |
| multiply into `+`, `-`, `if`, under `∑` | `simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero]` | R11 |
| split / join `∑ (f + g)` | `rw [Finset.sum_add_distrib]` / `rw [← Finset.sum_add_distrib]` | R12 |
| keep the one term of `∑ j, if j = k then f j else 0` | `rw [Finset.sum_ite_eq']` | R13 |
| drop a true `k ∈ univ` test | `rw [if_pos (Finset.mem_univ k)]` | R14 |
| rewrite with a milestone at `x` | `rw [q_mul_accept p q x (hp x) (hq x)]` | R15 |
| `(∑ f) * c` → `∑ f * c` | `rw [Finset.sum_mul]` | R16 |
| sides differ only in grouping | `simp only [mul_assoc]` | R17 |
| a milestone at every index | `have h1 : ∀ y, … := fun y => thm … (hp y) (hq y)` | R18 |
| rewrite under `∑` with a `∀` fact | `simp only [h1]` / `simp only [min_add_excess]` | R19 |
| `∑ (f - g)` → `∑ f - ∑ g` | `rw [Finset.sum_sub_distrib]` | R20 |
| finish a linear goal with sums as unknowns | `linarith` | R21 |
| split on `a = 0` | `by_cases hZ : Z p q = 0` | R22 |
| zero sum of terms `≥ 0` → each term `0` | `rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => le_max_right _ _)] at hZ` | R24 |
| the term at `x`, flipped | `exact (hZ x (Finset.mem_univ x)).symm` | R25 |
| `min`, `max`, `\|·\|` linked | `have e1 := max_sub_min_eq_abs' a b`, `have e2 := min_add_max a b` | R26 |
| `∑ f / c` → `(∑ f) / c` | `rw [← Finset.sum_div]` | R27 |
| arithmetic identity | `ring` | TACTIC_STATES |
