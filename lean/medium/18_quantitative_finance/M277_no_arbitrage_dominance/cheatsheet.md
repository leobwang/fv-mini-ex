# M277 · Dominance pricing: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean): the one-period market of topic 18 (`Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`) and `Or.inr` with a witness. **New here:** one-asset
portfolios `Pi.single`, sums `∑ x, …` over all of `Fin n` for any `n` (not just `n = 2`), and proof by
contradiction that builds an arbitrage.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type}` is any type. A bracket such as `[DecidableEq ι]`
  is a requirement on `ι` (a *type class*): here, that `=` on `ι` can be decided, which holds for `Fin n`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M : Market Ω n` | a market with `n` assets (numbered by `Fin n = {0, …, n-1}`) and states `ω : Ω` |
| `M.price i`, `M.payoff i ω` | what asset `i` costs today, and what it pays tomorrow in state `ω` |
| `θ : Fin n → ℝ` | a portfolio: `θ i` units of asset `i` (negative = sold short) |
| `cost M θ`, `value M θ ω` | `∑ i, θ i * M.price i` and `∑ i, θ i * M.payoff i ω` |
| `∑ x, f x` | the sum of `f x` over every `x` of a finite type (here `Fin n`) |
| `Pi.single j 1` | the portfolio with 1 unit of asset `j` and nothing else (R2) |
| `Pi.single j 1 - Pi.single i 1` | long one unit of `j`, short one unit of `i` (R3) |
| `if x = j then a else 0` | `a` when `x` is `j`, else `0` |
| `Finset.univ`, `i ∈ Finset.univ` | the set of all elements of a finite type; every `i` is in it (R7) |
| `¬A` | `A → False` |
| `case refine_2` | the second goal that `refine` produced |

---

## Part 1 · `dominance_price_le`

Statement: with no arbitrage, if asset `j` pays at least as much as asset `i` in every state, then
`M.price i ≤ M.price j`. The idea: otherwise "buy one `j`, sell one `i`" earns money today and never loses
tomorrow.

### Unfolding definitions

**R1 · `unfold f`** changes the **goal**: the name `f` applied to its arguments is replaced by its body.
`simp [f]` does the same as part of its work. Placeholders: `bill` (a guide-only `def`), `(q w : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (bill q w)` | `⊢ P (∑ x, w x * q x)` |

### One-asset portfolios: `Pi.single`

**R2 · `Pi.single_apply`** changes the **goal**. The lemma is
`Pi.single i a k = if k = i then a else 0`: the function `Pi.single i a` is `a` at `i` and `0` elsewhere.
Placeholders: `{ι : Type} [DecidableEq ι] (i k : ι) (a : ℝ)`. `simp` does **not** use it by itself: name it.

| Before | After |
|---|---|
| `⊢ P (Pi.single i a k)` | `⊢ P (if k = i then a else 0)` |

**R3 · `Pi.sub_apply`** changes the **goal**: `(f - g) k = f k - g k`, subtraction of functions is
pointwise. `simp` applies it by itself. Placeholders: `{ι : Type} (f g : ι → ℝ) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f - g) k)` | `⊢ P (f k - g k)` |

### Sums of differences and of `if`s

**R4 · `sub_mul`** changes the **goal**: `(a - b) * c = a * c - b * c`. `simp` does **not** use it by
itself: name it. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((a - b) * c)` | `⊢ P (a * c - b * c)` |

**R5 · `Finset.sum_sub_distrib`** changes the **goal**: `∑ x, (f x - g x) = ∑ x, f x - ∑ x, g x`.
`simp` applies it by itself. Placeholders: `(f g : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, (f x - g x))` | `⊢ P (∑ x, f x - ∑ x, g x)` |

**R6 · `ite_mul`** changes the **goal**: `(if p then a else b) * c = if p then a * c else b * c`. `simp`
applies it by itself, and then `1 * c = c`, `0 * c = 0`. Placeholders: `(p : Prop) [Decidable p] (a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((if p then a else b) * c)` | `⊢ P (if p then a * c else b * c)` |

**R7 · `Finset.sum_ite_eq'`, then `if_pos (Finset.mem_univ i)`** change the **goal**. The lemma is
`∑ x ∈ s, (if x = i then f x else 0) = if i ∈ s then f i else 0`: in the sum only the term `x = i`
survives. Over all of `Fin n` the condition `i ∈ Finset.univ` holds, and `if_pos` drops the `if`. `simp`
does both by itself. Placeholders: `(i : Fin n) (f : Fin n → ℝ)`.

| Before | After `rw [Finset.sum_ite_eq']` | After `rw [if_pos (Finset.mem_univ i)]` |
|---|---|---|
| `⊢ P (∑ x, if x = i then f x else 0)` | `⊢ P (if i ∈ Finset.univ then f i else 0)` | `⊢ P (f i)` |

**W1: the whole computation at once.** In the guide, `bill q w` is the bill for `w x` units of each item at
unit price `q x`. `simp [bill, Pi.single_apply, sub_mul]` proves
`bill q (Pi.single a 3 - Pi.single b 2) = 3 * q a - 2 * q b`: it unfolds `bill` (R1), and applies R3, R2,
R4, R5, R6, R7.

**W2: what `simp` leaves when you forget a lemma.** `simp [bill, sub_mul]`, without R2, cannot look inside
`Pi.single`:

```lean-goal
⊢ ∑ x, Pi.single a 3 x * q x - ∑ x, Pi.single b 2 x * q x = 3 * q a - 2 * q b
```

`simp [bill, Pi.single_apply]`, with R2 but without R4, leaves the `if`s stuck inside a product with a
difference:

```lean-goal
⊢ ∑ x, ((if x = a then 3 else 0) - if x = b then 2 else 0) * q x = 3 * q a - 2 * q b
```

### Facts for every state

**R8 · `intro x`** changes the **goal and the context**: a goal `∀ x, Q x` loses its `∀`, and `x` joins the
context. Use it to start `hval`, which holds for every state. Placeholders: `{α : Type} (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), Q x` | `x : α ⊢ Q x` |

### Contradiction: building an arbitrage

**R9 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

**R10 · `rw [not_le] at h`** changes the **context**: `not_le : ¬a ≤ b ↔ b < a`, so `h` reads as the
strict inequality it means. In the strict version use `not_lt : ¬a < b ↔ b ≤ a`. The step is for
readability only: `linarith` (R13) also accepts `¬a ≤ b` and `¬a < b` as they are.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a ≤ b ⊢ b < a` | `h : b < a ⊢ b < a` |

**R11 · `apply hN x`** changes the **goal**: with `hN : ∀ x, ¬A x`, the term `hN x` turns a proof of
`A x` into `False`, so the goal `False` becomes `A x`. `hM : NoArbitrage M` has this shape once its
`def` is unfolded, and `apply` unfolds it for you. Placeholders: `{α : Type} (A : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `⊢ False` | `⊢ A x` |

**R12 · `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩`** changes the **goal list**: the three parts of
`A ∧ (∀ ω, B ω) ∧ (C ∨ D)` become three goals. `fun ω => ?_` puts `ω` into the second goal's context, and
`Or.inl ?_` chooses the left side `C` of the `∨`. `refine` sees through a `def` such as `IsArbitrage`.
Placeholders: `{Ω : Type} (A C D : Prop) (B : Ω → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ (∀ (ω : Ω), B ω) ∧ (C ∨ D)` | `⊢ A`, `ω : Ω ⊢ B ω`, `⊢ C` |

**R13 · `linarith [h x]`** **closes** a goal `<`, `≤` or `=` that follows linearly from the hypotheses.
It treats `M.price j`, `value M θ ω` and the like as unknowns. It does not instantiate a `∀` hypothesis,
so pass the instance you need in brackets. Placeholders: `{α : Type} (f g : α → ℝ) (h : ∀ x, f x ≤ g x)`.

| Before | After |
|---|---|
| `⊢ f x < c` | no goal |

**W3: a violated inequality gives a free lunch.** In the guide, `FreeLunch c v` says a deal costing `c`
today and paying `v` tomorrow is free money. From `hN : ∀ k, ¬FreeLunch (k * (a - b)) 0`, prove `b ≤ a`:
R9, R10, `apply hN 1` (R11), then `refine` (R12) and `linarith` (R13) on

```lean-goal
⊢ FreeLunch (1 * (a - b)) 0
⊢ 1 * (a - b) ≤ 0
⊢ 1 * (a - b) < 0
```

---

## Part 2 · `dominance_price_lt`

Statement: if moreover `j` pays strictly more than `i` in some state, then `M.price i < M.price j`. The same
portfolio works, but now the contradiction hypothesis only gives `M.price j ≤ M.price i`: the cost may be
exactly 0. The strict part of the arbitrage must come from a state where the portfolio pays a positive amount.

### A state where the payoff is positive

**R14 · `obtain ⟨w, hw⟩ := h`** changes the **context**: `h : ∃ ω, D ω` is replaced by a witness `w` and
the fact `hw : D w`. Placeholders: `{Ω : Type} (D : Ω → Prop)`.

| Before | After |
|---|---|
| `h : ∃ ω, D ω ⊢ G` | `w : Ω, hw : D w ⊢ G` |

**R15 · `refine Or.inr ⟨w, ?_⟩`** changes the **goal**: it chooses the right side of `C ∨ ∃ ω, D ω` with
witness `w`, as in E156. Inside R12's pattern, write `Or.inr ⟨w, ?_⟩` in the third slot instead of `Or.inl ?_`.
Placeholders: `{Ω : Type} (C : Prop) (D : Ω → Prop) (w : Ω)`.

| Before | After |
|---|---|
| `⊢ C ∨ ∃ ω, D ω` | `⊢ D w` |

---

## Traps

- `simp [cost]` alone cannot see inside `Pi.single j 1 x`, and `simp [cost, Pi.single_apply]` stops at a
  product of a difference of `if`s (W2). Name both `Pi.single_apply` and `sub_mul`.
- `hval` is about every state: state it with `∀ ω`, and start its proof with `intro ω` (R8). Use it as
  `rw [hval]` in a goal about one state.
- `linarith` does not use `hdom : ∀ ω, …` by itself: write `linarith [hdom ω]` (R13).
- In the strict version, `Or.inl` (cost `< 0`) is not available: from `h : M.price j ≤ M.price i` the cost
  is only `≤ 0`. Take `Or.inr` with the state from `hstrict`, and destructure `hstrict` (R14) first.
- `i = j` needs no special case: then the portfolio is `0`, and the computations still hold.
- `have hcost : … := by` needs its proof indented further than `have`; a `have` belongs to one proof, so
  the second theorem needs its own `hcost` and `hval` (or a helper lemma outside the spec).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `unfold f`, or `simp [f]` | R1 |
| cost/value of a one-asset portfolio | `simp [cost, Pi.single_apply, sub_mul]` | R2–R7, W1 |
| evaluate `Pi.single i a k` | `rw [Pi.single_apply]` | R2 |
| `(f - g) k`, `(a - b) * c`, `∑ (f - g)` | `Pi.sub_apply`, `sub_mul`, `Finset.sum_sub_distrib` | R3–R5 |
| sum where only `x = i` survives | `Finset.sum_ite_eq'`, `if_pos (Finset.mem_univ i)` | R7 |
| goal `∀ ω, …` | `intro ω` | R8 |
| proof by contradiction | `by_contra h` | R9 |
| `¬a ≤ b` / `¬a < b` | `rw [not_le] at h` / `rw [not_lt] at h` | R10 |
| `False` from `hN : ∀ x, ¬A x` | `apply hN x` | R11 |
| build an arbitrage, cost `< 0` side | `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` | R12 |
| build an arbitrage, positive-payoff side | `refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₀, ?_⟩⟩` | R12, R15 |
| use `∃ ω, …` | `obtain ⟨ω₀, hω₀⟩ := h` | R14 |
| linear (in)equality | `linarith [hdom ω]` | R13 |
| see the state | infoview | |
