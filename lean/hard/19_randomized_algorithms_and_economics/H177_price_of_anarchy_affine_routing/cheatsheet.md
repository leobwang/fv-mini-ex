# H177 · Selfish routing: price of anarchy 4/3: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, real numbers and inequalities. **New here:** bounding finite sums
term by term, moving factors in and out of a sum, `nlinarith` with a hint, computing with vectors
`![x, y]`, and these notions from the theory of routing games:

- **Flow:** one unit of traffic consists of very many small drivers, so `f i` is a real number, not a
  count. The total is fixed to 1.
- **Affine latency:** link `i` takes time `a i * f i + c i` when `f i` traffic uses it.
- **Wardrop equilibrium:** no driver can save time by switching. Link `i` has drivers only if
  `0 < f i`, so the condition speaks only about used links. An unused link may be slower.
- **Price of anarchy:** the cost of the worst equilibrium divided by the cost of the best flow. `poa`
  bounds it by `4/3` for these networks, and `pigou_tight` shows that no smaller constant works.

This is the Roughgarden–Tardos bound for parallel links only, not for general networks.

**Holes:** in the two spec theorems, replace `sorry` with `by`, and write the tactics indented below it.
The milestones already have their `by`. They are optional: change or delete them if your plan differs.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`. In
  entries that act on a hypothesis, the goal is a plain `G : Prop`, because it does not change.
- `{ι : Type} [Fintype ι]` is any finite type, for you `Fin n`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `∑ i, f i` | the sum over all `i : Fin n` (the bound variable may print as `x`) |
| `∑ i, f i * lat a c f k` | a sum in which the second factor is the same in every term |
| `i ∈ Finset.univ` | always true: `Finset.univ` contains every element |
| `a✝ : i ∈ Finset.univ` | that fact, left unnamed by `intro i _` |
| `![x, y]` | the vector with entry `x` at index 0 and `y` at index 1 |
| `lat ![0, 1] ![1, 0] f i` | latencies with slopes `0, 1` and constants `1, 0` |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `Fin (Nat.succ 0).succ` | `Fin 2` |
| `case inl`, `case inr` | the first and the second case after `rcases` |

---

## Part 1 · `exists_used`

Statement: a feasible flow has a link `k` with `0 < f k`. Otherwise all amounts are at most 0, and so is
their sum, which is 1.

**R1 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a hypothesis that is an `∧` becomes its two
parts. It looks through a definition, so no `unfold` is needed. Patterns nest: `⟨⟨h1, h2⟩, h3⟩`. Write `-`
for a part you do not need. Placeholders: `(x y : ℝ)`; the guide's own definition is
`def Budget (x y : ℝ) : Prop := 0 ≤ x ∧ x + y = 10`.

| Before | After |
|---|---|
| `h : Budget x y ⊢ G` | `h1 : 0 ≤ x, h2 : x + y = 10 ⊢ G` |

**R2 · `by_contra h`** changes the **goal and the context**: it assumes that the goal is false. What is
left is to find a contradiction. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `h : ¬A ⊢ False` |

**R3 · `push Not at h`** changes the **context**: it moves `¬` inwards. `¬∃ k, …` becomes `∀ k, ¬…`, and
`¬5 < s k` becomes `s k ≤ 5`. Placeholders: `(s : ι → ℝ)`.

| Before | After |
|---|---|
| `h : ¬∃ k, 5 < s k ⊢ G` | `h : ∀ (k : ι), s k ≤ 5 ⊢ G` |

**R4 · `have hs : ∑ i, s i ≤ 0 := Finset.sum_nonpos fun i _ => h i`** changes the **context**: a sum of
terms that are `≤ 0` is `≤ 0`. The lemma wants a function of `i` and of a proof of `i ∈ Finset.univ`; the
`_` ignores that proof. Placeholders: `(s : ι → ℝ)`.

| Before | After |
|---|---|
| `h : ∀ (i : ι), s i ≤ 0 ⊢ G` | `h : ∀ (i : ι), s i ≤ 0, hs : ∑ i, s i ≤ 0 ⊢ G` |

**R5 · `linarith`** **closes** a goal that follows from the hypotheses by adding them up with numeric
factors. It also closes `False` from contradictory hypotheses. Anything it does not understand, such as a
whole sum `∑ i, f i`, counts as one unknown. Placeholders: `(x y z : ℝ)`.

| Before | After |
|---|---|
| `h1 : x ≤ y + 1 / 5 * z, h2 : z ≤ x ⊢ x ≤ 5 / 4 * y` | no goal left |

---

## Part 2 · `variational`

Statement: `cost a c f ≤ ∑ i, g i * lat a c f i`. If the latencies are frozen at those of the equilibrium
`f`, no feasible flow `g` is cheaper. The right side has the traffic of `g` but the latencies of `f`, so it
is *not* `cost a c g`. The proof compares both sides with the latency of one used link `k`.

**R6 · `obtain ⟨k, hk⟩ := e`** changes the **context**: an `∃` gives a witness `k` and its property `hk`.
`e` can also be a lemma applied to its arguments, such as a milestone. Placeholders: `(A : ι → Prop)`.

| Before | After |
|---|---|
| `e : ∃ k, A k ⊢ G` | `k : ι, hk : A k ⊢ G` |

**R7 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, everywhere.
Placeholders: `(s : Fin n → ℝ)`; the guide's own definition is `total s := ∑ i, s i`.

| Before | After |
|---|---|
| `⊢ P (total s)` | `⊢ P (∑ i, s i)` |

**R8 · `apply Finset.sum_le_sum`** changes the **goal**: for `≤` between two sums over the same set, it is
enough to have `≤` for every term. Both sides must be a single sum. Placeholders: `(s t : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, s i ≤ ∑ i, t i` | `⊢ ∀ i ∈ Finset.univ, s i ≤ t i` |

**R9 · `intro i _`** changes the **goal and the context**: it names the variable. The `_` stands for the
useless hypothesis `i ∈ Finset.univ`. For a goal `∀ i j, …` write `intro i j`. Placeholders:
`(s t : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∀ i ∈ Finset.univ, s i ≤ t i` | `i : ι ⊢ s i ≤ t i` |

**R10 · `rcases h.eq_or_lt with h0 | hpos`** changes the **goal list**: `0 ≤ x` splits into `0 = x` and
`0 < x`. For `h : ∀ i, 0 ≤ s i`, write `(h i).eq_or_lt`. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `h : 0 ≤ x ⊢ G` | `h0 : 0 = x ⊢ G`, `hpos : 0 < x ⊢ G` |

**R11 · `rw [← h0]`, then `rw [zero_mul]`** change the **goal**. `h0 : 0 = x` has `0` on the left, so `←`
is needed to turn `x` into `0`. Then `zero_mul : 0 * y = 0`. Placeholders: `(x y : ℝ)`.

| Before | After `rw [← h0]` | After `rw [zero_mul]` |
|---|---|---|
| `h0 : 0 = x ⊢ P (x * y)` | `⊢ P (0 * y)` | `⊢ P 0` |

**R12 · `exact mul_le_mul_of_nonneg_left hxy hw`** **closes** an inequality between two products with the
same left factor. The inequality comes first, then the sign of the factor. Placeholders: `(w x y : ℝ)`.

| Before | After |
|---|---|
| `hxy : x ≤ y, hw : 0 ≤ w ⊢ w * x ≤ w * y` | no goal left |

**R13 · `rw [← Finset.sum_mul] at h`** changes the **context**. The lemma is
`(∑ i, w i) * M = ∑ i, w i * M`. Right to left it pulls a common right factor out of the sum, so the factor
must not depend on `i`. Placeholders: `(w : ι → ℝ) (M : ℝ)`.

| Before | After |
|---|---|
| `h : P (∑ i, w i * M) ⊢ G` | `h : P ((∑ i, w i) * M) ⊢ G` |

**R14 · `rw [hs, one_mul] at h`** changes the **context**: the sum is replaced by its known value 1, and
`one_mul : 1 * M = M` removes the factor. Placeholders: `(w : ι → ℝ) (M : ℝ)`, `hs : ∑ i, w i = 1`.

| Before | After `rw [hs] at h` | After `rw [one_mul] at h` |
|---|---|---|
| `h : P ((∑ i, w i) * M) ⊢ G` | `h : P (1 * M) ⊢ G` | `h : P M ⊢ G` |

**W1: a weighted average is at most `M` if every score is.** Weights `w i ≥ 0` with sum 1. First
`have h` with R8, R9, R12, then R13 and R14. The goal stays; `h` changes like this:

| Step | State |
|---|---|
| the `have` | `h : ∑ i, w i * score i ≤ ∑ i, w i * M ⊢ ∑ i, w i * score i ≤ M` |
| R13 | `h : ∑ i, w i * score i ≤ (∑ i, w i) * M ⊢ ∑ i, w i * score i ≤ M` |
| R14 | `h : ∑ i, w i * score i ≤ M ⊢ ∑ i, w i * score i ≤ M` |

---

## Part 3 · `pointwise`

Statement: `g * (a * f + c) ≤ g * (a * g + c) + 1 / 4 * (a * f ^ 2)` for real numbers with `0 ≤ a`. Here
`f` and `g` are single numbers, the traffic on one link. `g ≥ 0` is not needed.

**R15 · `nlinarith [e]`** **closes** an inequality with products. It multiplies everything out, treats each
product of variables as an unknown, and then works like `linarith`, with `e` as an extra hypothesis. It
also multiplies pairs of hypotheses and hints by itself, so instead of a product you can often give its two
factors, `0 ≤ b` and `0 ≤ x`. Do not count on it to guess the right square. Placeholders: `(b x y : ℝ)`.

| Before | After |
|---|---|
| `e : 0 ≤ b * (x - y) ^ 2 ⊢ 2 * (b * x * y) ≤ b * x ^ 2 + b * y ^ 2` | no goal left |

**R16 · `mul_nonneg`, `sq_nonneg`** are the usual hints. `sq_nonneg x : 0 ≤ x ^ 2` holds for every `x`, and
`mul_nonneg hb hx : 0 ≤ b * x` needs `hb : 0 ≤ b` and `hx : 0 ≤ x`. As a `have` they change the
**context**; you can also write the term directly into `nlinarith [ … ]`. Placeholders: `(b x : ℝ)`.

| Before | After `have e := mul_nonneg hb (sq_nonneg x)` |
|---|---|
| `hb : 0 ≤ b ⊢ G` | `hb : 0 ≤ b, e : 0 ≤ b * x ^ 2 ⊢ G` |

**W2: finding the hint.** Subtract the two sides of this goal on paper:

```lean-goal
⊢ 6 * (b * x * y) ≤ 9 * (b * x ^ 2) + b * y ^ 2
```

Right minus left is `b * (9 * x ^ 2 - 6 * x * y + y ^ 2)`, and the bracket is `(3 * x - y) ^ 2`. So the hint
is `mul_nonneg hb (sq_nonneg (3 * x - y))`.

---

## Part 4 · `sum_bound`

Statement: `∑ i, a i * f i ^ 2 ≤ cost a c f`. The cost is this sum plus `∑ i, c i * f i`, which is not
negative. The entries are R7, R8, R9 for the sums and R16, R15 for one term. Unfold `lat` before
R15: `nlinarith` does not look inside a definition, while R8 and `exact` do. Read the signs off the
hypotheses with an index: `hc i : 0 ≤ c i`. As `hf : Feasible f` is an `∧`, `hf.1 i : 0 ≤ f i`.

---

## Part 5 · `poa`

Statement: `cost a c f ≤ 4 / 3 * cost a c g` for an equilibrium `f` and any feasible `g`. Milestone 2
changes `f` into `g` in the traffic, milestone 3 changes it in the latencies, and milestone 4 pays for the
difference. `hf : Wardrop a c f` contains the feasibility of `f` as `hf.1`.

**R17 · `rw [Finset.mul_sum]`** changes the **goal**. The lemma is `r * ∑ i, s i = ∑ i, r * s i`: a
constant factor moves into the sum. Placeholders: `(s : ι → ℝ) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (r * ∑ i, s i)` | `⊢ P (∑ i, r * s i)` |

**R18 · `rw [← Finset.sum_add_distrib]`** changes the **goal**: a sum plus a sum becomes one sum. Lean may
rename the bound variable to `x`. Placeholders: `(s t : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, s i + ∑ i, t i)` | `⊢ P (∑ x, (s x + t x))` |

**W3: a termwise bound, summed.** From `h : ∀ i, s i ≤ t i + 2 * u i`, with R17, R18, R8, R9:

```lean-goal
⊢ ∑ i, s i ≤ ∑ i, t i + 2 * ∑ i, u i
⊢ ∑ i, s i ≤ ∑ i, t i + ∑ i, 2 * u i
⊢ ∑ i, s i ≤ ∑ x, (t x + 2 * u x)
⊢ ∀ i ∈ Finset.univ, s i ≤ t i + 2 * u i
⊢ s i ≤ t i + 2 * u i
```

---

## Part 6 · `pigou_tight`

Statement: with slopes `![0, 1]` and constants `![1, 0]`, the flow `![0, 1]` is an equilibrium, the flow
`![1 / 2, 1 / 2]` is feasible, and the first costs exactly `4 / 3` times the second. All goals are
computations with vectors of length 2. Proving them one by one is practice for R19–R22. The shortcut is R22
with all four names, `norm_num [Wardrop, Feasible, cost, lat]`: it proves the whole theorem in one line.

**R19 · `refine ⟨⟨?_, ?_⟩, ?_⟩`** changes the **goal list**: one goal per `?_`. The brackets follow the
nesting of `∧`, and like R1 they look through definitions. `Wardrop` is `Feasible` (itself an `∧`) `∧` a
`∀`. Placeholders: `(x y : ℝ) (C : Prop)`, with `Budget` from R1.

| Before | After |
|---|---|
| `⊢ Budget x y ∧ C` | `⊢ 0 ≤ x`, `⊢ x + y = 10`, `⊢ C` |

**R20 · `fin_cases i`** changes the **goal list and the context**: one goal per value of `i : Fin 2`. Use
`<;>` to continue in every goal, and `fin_cases i <;> fin_cases j` for two indices. Placeholders:
`(x y : ℝ)`.

| Before | After |
|---|---|
| `i : Fin 2 ⊢ P (![x, y] i)` | `⊢ P (![x, y] ((fun i => i) ⟨0, ⋯⟩))`, `⊢ P (![x, y] ((fun i => i) ⟨1, ⋯⟩))` |

**R21 · `rw [Fin.sum_univ_two]`** changes the **goal**: a sum over `Fin 2` becomes two terms. Before R22 it
is optional, because `norm_num` expands such sums itself; use it to see the terms. Placeholders:
`(s : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, s i)` | `⊢ P (s 0 + s 1)` |

**R22 · `norm_num [D]`** **closes** a goal about concrete numbers: it unfolds `D`, reads the entries of
`![x, y]` and computes. Without definitions to unfold, plain `norm_num` is enough. The guide's own
definition is `dist v t i := v i * t i` (distance = speed times hours on day `i`).

| Before | After |
|---|---|
| `⊢ dist ![3, 4] ![1 / 3, 2] 0 < dist ![3, 4] ![1 / 3, 2] 1` | no goal left |

**W4: a concrete two-day trip.** `∀ i, 1 ≤ dist …` is R9 (without the `_`), R20, R22. The total is R21, R22:

```lean-goal
⊢ ∑ i, dist ![3, 4] ![1 / 3, 2] i = 9
⊢ dist ![3, 4] ![1 / 3, 2] 0 + dist ![3, 4] ![1 / 3, 2] 1 = 9
```

---

## Traps

- **An unused link.** `hw i k` needs a proof of `0 < f i`. From `0 ≤ f i` alone you do not get it, so split
  with R10. For `f i = 0` both products are 0.
- **Which index comes first?** `hw i j` bounds the latency of the *used* link `i` by that of `j`. For `h1`
  the used link is the one you sum over; for `h2` it is `k`.
- **`zero_mul` twice.** After `rw [← h0]` the goal has two products, `0 * … ≤ 0 * …`. One `zero_mul`
  leaves `0 ≤ 0 * …`.
- **`rw [← Finset.sum_mul]` with the wrong sum.** On `∑ i, g i * lat a c f i` it fails with "Did not find an
  occurrence of the pattern `∑ i ∈ ?s, ?f i * ?a`", because the second factor depends on `i`. It works only
  when the latency is that of the fixed link `k`.
- **`Finset.sum_le_sum` needs a sum on both sides.** On `… ≤ cost a c g + 1 / 4 * ∑ …` it fails with
  "could not unify the conclusion". Use R7, R17, R18 first, in this order: before R17, R18 finds no
  sum plus sum.
- **`nlinarith` without the right square.** On milestone 3 it fails with "linarith failed to find a
  contradiction". The obvious first guess, the square of `g - f`, fails too. Subtract the sides on paper, as
  in W2.
- **`nlinarith` does not use a `∀`.** The hint `ha : ∀ i, 0 ≤ a i` does nothing. Give it `ha i`.
- **`decide` is useless on `ℝ`.** On `∀ i, 0 ≤ ![1 / 2, 1 / 2] i` it reports that its instance "did not
  reduce to `isTrue` or `isFalse`". Use `norm_num`.
- **One-shot automation.** `simp`, `aesop`, `grind`, `nlinarith`, `exact?` and `try?` all fail on both spec
  theorems as stated. `pigou_tight` is only a computation, though: given the names of the four
  definitions, `norm_num` finishes it in one line (Part 6). The work is in `poa`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take an `∧` or `∃` apart | `obtain ⟨h1, h2⟩ := h` / `obtain ⟨k, hk⟩ := e` | R1, R6 |
| proof by contradiction | `by_contra h`, then `push Not at h` | R2, R3 |
| all terms `≤ 0`, so the sum is | `Finset.sum_nonpos fun i _ => h i` | R4 |
| linear arithmetic | `linarith` | R5 |
| replace a name by its body | `unfold D` | R7 |
| compare two sums term by term | `apply Finset.sum_le_sum`, then `intro i _` | R8, R9 |
| `0 ≤ x`: zero or positive | `rcases h.eq_or_lt with h0 \| hpos` | R10 |
| a factor that is 0 | `rw [← h0, zero_mul]` | R11 |
| `w * x ≤ w * y` | `mul_le_mul_of_nonneg_left hxy hw` | R12 |
| common right factor out of a sum | `rw [← Finset.sum_mul] at h` | R13 |
| a sum that is 1 | `rw [hs, one_mul] at h` | R14 |
| inequality with products | `nlinarith [mul_nonneg hb (sq_nonneg (…))]` | R15, R16 |
| factor into a sum / two sums into one | `rw [Finset.mul_sum]` / `rw [← Finset.sum_add_distrib]` | R17, R18 |
| split nested `∧` | `refine ⟨⟨?_, ?_⟩, ?_⟩` | R19 |
| every index of `Fin 2` | `fin_cases i <;> …` | R20 |
| sum over `Fin 2` (optional before R22) | `rw [Fin.sum_univ_two]` | R21 |
| compute with `![x, y]` | `norm_num [D]` | R22 |
