# M283 · Complete markets: unique state prices and Arrow securities: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033),
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean) (the one-period market of topic 18: `Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`) and
[M277](../M277_no_arbitrage_dominance/problem.lean) (`Pi.single` portfolios, `Pi.single_apply`, building
an arbitrage by contradiction).

**New here:** Mathlib's matrix-vector products `*ᵥ` and `ᵥ*`, the dot product `⬝ᵥ`, and the inverse
matrix `A⁻¹`. The finance notions:

- **State price** `ψ ω`: today's price of a claim that pays 1 tomorrow if state `ω` occurs and 0
  otherwise. A vector `ψ` *prices the assets* when every asset costs the sum of its payoffs weighted by
  the state prices: `M.price i = ∑ ω, ψ ω * M.payoff i ω`. A **state-price vector** (`IsStatePrice`)
  does this with every `ψ ω > 0`.
- **Payoff matrix** `A`: row `i` lists what asset `i` pays in each state, `A i ω = M.payoff i ω`. With as
  many assets as states it is square.
- **Complete market**: every payoff profile tomorrow can be bought as a portfolio. For a square market
  this means `A` is invertible, written `IsUnit A.det` (the determinant is a unit, i.e. nonzero).
- **Arrow security** for state `ω`: the claim that pays 1 in state `ω` and 0 in every other state. In a
  complete market it is the portfolio `Pi.single ω 1 ᵥ* A⁻¹`, row `ω` of `A⁻¹`. Its cost is the state
  price of `ω`; that is why a state price `≤ 0` would be an arbitrage.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal": `P : ℝ → Prop` around a number, `P : (Fin k → ℝ) → Prop` around a
  vector, `P : Matrix (Fin k) (Fin k) ℝ → Prop` around a matrix (R7, R8). The step changes only the part
  inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `B : Matrix (Fin k) (Fin k) ℝ` is a
  `k × k` real matrix, `u v w : Fin k → ℝ` are vectors.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M : Market (Fin n) n` | a market with `n` assets and `n` states, both numbered by `Fin n = {0, …, n-1}` |
| `A : Matrix (Fin n) (Fin n) ℝ`, `A i ω` | an `n × n` real matrix; the entry in row `i`, column `ω` |
| `A.det`, `IsUnit A.det` | the determinant of `A`; it has an inverse (is nonzero), so `A` is invertible |
| `A⁻¹` | the inverse matrix (Mathlib defines it for every square matrix; it is the true inverse only when `IsUnit A.det`) |
| `A *ᵥ v` | `A` times the column vector `v`: entry `i` is `∑ x, A i x * v x` (R1) |
| `v ᵥ* A` | the row vector `v` times `A`: entry `ω` is `∑ x, v x * A x ω` (R16) |
| `v ⬝ᵥ w` | the dot product `∑ x, v x * w x` |
| `A *ᵥ B *ᵥ v` | `A *ᵥ (B *ᵥ v)`: `*ᵥ` groups to the right |
| `v ᵥ* A ᵥ* B` | `(v ᵥ* A) ᵥ* B`: `ᵥ*` groups to the left |
| `v ᵥ* A ⬝ᵥ w`, `v ⬝ᵥ A *ᵥ w` | `(v ᵥ* A) ⬝ᵥ w` and `v ⬝ᵥ (A *ᵥ w)`: the products bind tighter than `⬝ᵥ` |
| `(A * B)`, `1` | the matrix product, and the identity matrix |
| `Pi.single ω 1` | the vector that is `1` at `ω` and `0` elsewhere (M277) |
| `if ω' = ω then 1 else 0` | the payoff of the Arrow security for `ω`, in state `ω'` |
| `case refine_2` | the second goal that `refine` produced |

---

## Part 1 · `state_prices_unique`

Statement: in a complete market, two vectors `ψ`, `ψ'` that both price every asset are equal. In matrix
form a pricing vector solves `A *ᵥ ψ = M.price`, and an invertible `A` has only one solution.

### Sums as matrix-vector products

**R1 · `simp [mulVec, dotProduct]`** changes the **goal**: entry `j` of `B *ᵥ u` becomes the sum
`∑ x, B j x * u x`. `mulVec` is the name behind `*ᵥ` and `dotProduct` the name behind `⬝ᵥ`; giving both to
`simp` unfolds them. Placeholders: `(B : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) (j : Fin k)`.

| Before | After |
|---|---|
| `⊢ P ((B *ᵥ u) j)` | `⊢ P (∑ x, B j x * u x)` |

**R2 · `mul_comm` inside `simp`** **closes** a goal whose two sides differ only in the order of the factors
in each product. `simp [mul_comm]` puts every product in one fixed order. The lemma is
`mul_comm : a * b = b * a`. `rw [mul_comm]` would swap only the first product it finds, and not under
`∑`. Placeholders: `(u v : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ x, u x * v x = ∑ x, v x * u x` | no goal |

**R3 · `intro x`** changes the **goal and the context**: a goal `∀ x, Q x` loses its `∀`, and `x` joins the
context. Use it to start `hpr` (`intro φ i`) and `hval`. Placeholders: `{α : Type} (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), Q x` | `x : α ⊢ Q x` |

**R4 · `ext i`** changes the **goal and the context**: two vectors (functions) are equal when they agree at
every index. Placeholders: `(u v : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ u = v` | `i : Fin k ⊢ u i = v i` |

**W2: what `simp` leaves without R2.** On `∑ x, u x * B j x = (B *ᵥ u) j`, `simp [mulVec, dotProduct]`
unfolds the right side, but the factors are the other way round:

```lean-goal
⊢ ∑ x, u x * B j x = ∑ x, B j x * u x
```

Then `simp [mul_comm]` closes it. In the exercise `hpr` also needs `hA` in the `simp` list, to turn
`M.payoff i x` into `A i x`.

### Cancelling an invertible matrix

**R5 · `rw [l] at h`** changes the **context**: it rewrites the hypothesis `h` instead of the goal.
Placeholders: `(a b c : ℝ) (l : a = b)`.

| Before | After |
|---|---|
| `h : a = c ⊢ b = c` | `h : b = c ⊢ b = c` |

**R6 · `Matrix.mulVec_mulVec`** changes the **goal**: `B *ᵥ (C *ᵥ v) = (B * C) *ᵥ v`, two products with a
vector in a row are one product with the matrix `B * C`. Placeholders:
`(B C : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (B *ᵥ C *ᵥ v)` | `⊢ P ((B * C) *ᵥ v)` |

**R7 · `Matrix.nonsing_inv_mul B hB`** changes the **goal**: `B⁻¹ * B = 1`. The lemma needs
`hB : IsUnit B.det`, because Mathlib's `B⁻¹` exists for every square matrix (it is `0` for a singular
one). Placeholders: `(B : Matrix (Fin k) (Fin k) ℝ) (hB : IsUnit B.det)`.

| Before | After |
|---|---|
| `⊢ P (B⁻¹ * B)` | `⊢ P 1` |

**R8 · `Matrix.mul_nonsing_inv B hB`** changes the **goal**: `B * B⁻¹ = 1`, the other order. Same
placeholders.

| Before | After |
|---|---|
| `⊢ P (B * B⁻¹)` | `⊢ P 1` |

**R9 · `Matrix.one_mulVec`** changes the **goal**: `1 *ᵥ v = v`. Placeholders: `(v : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 *ᵥ v)` | `⊢ P v` |

**W1: solving `B *ᵥ u = c`.** First `have h2 : B⁻¹ *ᵥ (B *ᵥ u) = B⁻¹ *ᵥ c := by rw [hu]` (multiply both
sides by `B⁻¹`), then simplify `h2` with R5: `rw [mulVec_mulVec, nonsing_inv_mul B hB] at h2`, then
`rw [one_mulVec] at h2`, and `exact h2`.

| `h2` made | After R6, R7 | After R9 |
|---|---|---|
| `h2 : B⁻¹ *ᵥ B *ᵥ u = B⁻¹ *ᵥ c ⊢ u = B⁻¹ *ᵥ c` | `h2 : 1 *ᵥ u = B⁻¹ *ᵥ c ⊢ u = B⁻¹ *ᵥ c` | `h2 : u = B⁻¹ *ᵥ c ⊢ u = B⁻¹ *ᵥ c` |

In the exercise both sides of `h2` start with `A⁻¹ *ᵥ (A *ᵥ …)`, so R6 and R9 are needed twice each.

*Library shortcut* (after the route above, not instead of it): `Matrix.mulVec_injective_iff_isUnit` with
`Matrix.isUnit_iff_isUnit_det` says `B *ᵥ ·` is injective when `IsUnit B.det`:
`Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det B).2 hB) h` turns
`h : B *ᵥ u = B *ᵥ v` into `u = v`.

---

## Part 2 · `complete_market_state_price`

Statement: in a complete market with no arbitrage, `A⁻¹ *ᵥ M.price` is a state-price vector: every entry
is strictly positive, and it prices every asset. The positivity comes from the Arrow securities: the
Arrow security for `ω` costs exactly `(A⁻¹ *ᵥ M.price) ω`, and if that were `≤ 0` it would be an
arbitrage (it never pays a negative amount and pays 1 in state `ω`).

### Splitting a conjunction of two `∀`s

**R10 · `refine ⟨fun x => ?_, fun y => ?_⟩`** changes the **goal list**: `(∀ x, A x) ∧ ∀ y, C y` becomes
two goals, each with its variable in the context. `refine` sees through the `def` `IsStatePrice`.
Placeholders: `{α β : Type} (A : α → Prop) (C : β → Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (x : α), A x) ∧ ∀ (y : β), C y` | `x : α ⊢ A x`, `y : β ⊢ C y` |

### The cost of a row of the inverse

**R11 · `have e : receipt p w = w ⬝ᵥ p := rfl`** changes the **context**, then `rw [e]` changes the
**goal**. `receipt p w` (a guide-only `def`, `∑ x, w x * p x`) and `w ⬝ᵥ p` unfold to the same sum, so
`rfl` proves the equation. `cost M θ` and `θ ⬝ᵥ M.price` are related in the same way. Placeholders:
`(p w : Fin k → ℝ)`.

| Before | After `have e …` | After `rw [e]` |
|---|---|---|
| `⊢ P (receipt p w)` | `e : receipt p w = w ⬝ᵥ p ⊢ P (receipt p w)` | `⊢ P (w ⬝ᵥ p)` |

**R12 · `rw [← Matrix.dotProduct_mulVec]`** changes the **goal**. The lemma is
`v ⬝ᵥ (B *ᵥ w) = (v ᵥ* B) ⬝ᵥ w`: a matrix can move from one side of a dot product to the other. Right to
left (`←`) it moves `B` onto the vector `w`. Placeholders:
`(v w : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ᵥ* B ⬝ᵥ w)` | `⊢ P (v ⬝ᵥ B *ᵥ w)` |

**R13 · `single_dotProduct`** changes the **goal**: `Pi.single j a ⬝ᵥ v = a * v j`, dotting with a vector
that is `a` at `j` and `0` elsewhere picks out entry `j`. Placeholders:
`(v : Fin k → ℝ) (a : ℝ) (j : Fin k)`.

| Before | After |
|---|---|
| `⊢ P (Pi.single j a ⬝ᵥ v)` | `⊢ P (a * v j)` |

**R14 · `one_mul`** changes the **goal**: `1 * a = a`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 * a)` | `⊢ P a` |

**W3: the bill for `Pi.single j 2 ᵥ* B`** (twice row `j` of `B`). `have e … := rfl` (R11), then `rw [e]`,
`rw [← dotProduct_mulVec]` (R12), `rw [single_dotProduct]` (R13), which also closes the goal:

```lean-goal
⊢ receipt p (Pi.single j 2 ᵥ* B) = 2 * (B *ᵥ p) j
⊢ Pi.single j 2 ᵥ* B ⬝ᵥ p = 2 * (B *ᵥ p) j
⊢ Pi.single j 2 ⬝ᵥ B *ᵥ p = 2 * (B *ᵥ p) j
```

### The payoff of a row of the inverse

**R15 · `simp only [f, hR]`** changes the **goal**: it unfolds the `def` `f` and rewrites with
`hR : ∀ x m, R x m = B x m` everywhere, also inside `∑ x, …`, where `rw [hR]` fails (the term mentions
the bound variable `x`). Placeholders: `output` (a guide-only `def`, `∑ x, w x * R x m`),
`(R B : Fin k → Fin k → ℝ) (w : Fin k → ℝ) (m : Fin k)`.

| Before | After |
|---|---|
| `⊢ P (output R w m)` | `⊢ P (∑ x, w x * B x m)` |

**R16 · `rfl`** **closes** `∑ x, w x * B x m = (w ᵥ* B) m`: entry `m` of `w ᵥ* B` unfolds to exactly this
sum. Placeholders: `(w : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (m : Fin k)`.

| Before | After |
|---|---|
| `⊢ ∑ x, w x * B x m = (w ᵥ* B) m` | no goal |

**R17 · `Matrix.vecMul_vecMul`** changes the **goal**: `v ᵥ* B ᵥ* C = v ᵥ* (B * C)`, the row-vector
version of R6. Placeholders: `(v : Fin k → ℝ) (B C : Matrix (Fin k) (Fin k) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ᵥ* B ᵥ* C)` | `⊢ P (v ᵥ* (B * C))` |

**R18 · `Matrix.vecMul_one`** changes the **goal**: `v ᵥ* 1 = v`. Placeholders: `(v : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ᵥ* 1)` | `⊢ P v` |

**R19 · `Pi.single_apply`** changes the **goal**: `Pi.single j a m = if m = j then a else 0` (M277).
Placeholders: `(j m : Fin k) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Pi.single j a m)` | `⊢ P (if m = j then a else 0)` |

**W4: machine levels `Pi.single j 2 ᵥ* B⁻¹` make 2 units of good `j` and nothing else.** With
`hR : ∀ x m, R x m = B x m` and `hB : IsUnit B.det`: `have e : output R (Pi.single j 2 ᵥ* B⁻¹) m =
(Pi.single j 2 ᵥ* B⁻¹ ᵥ* B) m := by simp only [output, hR]; rfl` (R15, R16), then `rw [e]` and one `rw`
each for R17, R7, R18, R19:

```lean-goal
⊢ (Pi.single j 2 ᵥ* B⁻¹ ᵥ* B) m = if m = j then 2 else 0
⊢ (Pi.single j 2 ᵥ* (B⁻¹ * B)) m = if m = j then 2 else 0
⊢ (Pi.single j 2 ᵥ* 1) m = if m = j then 2 else 0
⊢ Pi.single j 2 m = if m = j then 2 else 0
```

### Contradiction: building an arbitrage (as in M277)

**R20 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

**R21 · `rw [not_lt] at h`** changes the **context**: `not_lt : ¬a < b ↔ b ≤ a`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a < b ⊢ b ≤ a` | `h : b ≤ a ⊢ b ≤ a` |

**R22 · `apply hN x`** changes the **goal**: with `hN : ∀ x, ¬A x`, the goal `False` becomes `A x`.
`hM : NoArbitrage M` has this shape once its `def` is unfolded, and `apply` unfolds it for you.
Placeholders: `{α : Type} (A : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `⊢ False` | `⊢ A x` |

**R23 · `refine ⟨?_, fun ω => ?_, Or.inr ⟨w, ?_⟩⟩`** changes the **goal list**: the three parts of
`A ∧ (∀ ω, D ω) ∧ (C ∨ ∃ ω, E ω)` become three goals; `Or.inr ⟨w, ?_⟩` takes the right side of the `∨`
with witness `w`. `refine` sees through `IsArbitrage`. Placeholders:
`{Ω : Type} (A C : Prop) (D E : Ω → Prop) (w : Ω)`.

| Before | After |
|---|---|
| `⊢ A ∧ (∀ (ω : Ω), D ω) ∧ (C ∨ ∃ ω, E ω)` | `⊢ A`, `ω : Ω ⊢ D ω`, `⊢ E w` |

### Closing goals about `if … then 1 else 0`

**R24 · `positivity`** **closes** `0 ≤ if p then 1 else 0`: it checks that both branches are `≥ 0`.
Placeholders: `(j m : Fin k)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ if m = j then 1 else 0` | no goal |

**R25 · `simp`** **closes** `0 < if j = j then 1 else 0`: the condition `j = j` holds, so the `if` is `1`,
and `0 < 1`. Placeholders: `(j : Fin k)`.

| Before | After |
|---|---|
| `⊢ 0 < if j = j then 1 else 0` | no goal |

---

## Traps

- **Index orientation.** The pricing sum is `∑ ω, ψ ω * A i ω` (state prices on the left), while
  `(A *ᵥ ψ) i` unfolds to `∑ x, A i x * ψ x`. Without `mul_comm` (R2) `simp` stops there (W2).
  Portfolios act from the other side: the value of `θ` in state `ω` is `(θ ᵥ* A) ω`, a row vector times
  `A`, and its cost is `θ ⬝ᵥ M.price`.
- `B⁻¹ * B = 1` is not a `simp` fact: Mathlib's `B⁻¹` is defined for every matrix. Pass `hdet` to the
  lemma: `nonsing_inv_mul A hdet` (R7), `mul_nonsing_inv A hdet` (R8).
- `rw [hA]` fails under `∑` (the term mentions the summation variable). Use `simp only [value, hA]` (R15) or
  put `hA` in a `simp` list (R1).
- In the positivity part the arbitrage hypothesis only gives `h : (A⁻¹ *ᵥ M.price) ω ≤ 0`: the cost may be
  exactly 0, so `Or.inl` (cost `< 0`) is not available. Take `Or.inr` with the state `ω` itself (R23).
- `*ᵥ`, `ᵥ*` and `⬝ᵥ` are notations of `open Matrix`; the problem file already opens it. Lemma names can then
  be written short (`mulVec_mulVec`).
- After `rw [mulVec_mulVec] at h2`, only the first matching product is rewritten. The two sides of `h2`
  have different vectors, so write the lemma twice.
- A `have` belongs to one proof: the second theorem needs its own `hpr`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a pricing sum as `(A *ᵥ φ) i` | `simp [mulVec, dotProduct, hA, mul_comm]` | R1, R2 |
| goal `∀ x, …` | `intro x` | R3 |
| equality of vectors | `ext i` | R4 |
| rewrite a hypothesis | `rw [l] at h` | R5 |
| `B *ᵥ (C *ᵥ v)` → `(B * C) *ᵥ v` | `rw [mulVec_mulVec]` | R6 |
| `B⁻¹ * B` / `B * B⁻¹` → `1` | `rw [nonsing_inv_mul B hB]` / `rw [mul_nonsing_inv B hB]` | R7, R8 |
| `1 *ᵥ v` → `v` | `rw [one_mulVec]` | R9 |
| cancel `B` in `B *ᵥ u = c` | `have h2 : B⁻¹ *ᵥ (B *ᵥ u) = B⁻¹ *ᵥ c`, then R6, R7, R9 at `h2` | W1 |
| split `(∀ x, A x) ∧ ∀ y, C y` | `refine ⟨fun x => ?_, fun y => ?_⟩` | R10 |
| a sum `∑ x, w x * p x` as `w ⬝ᵥ p` | `have e : … = w ⬝ᵥ p := rfl` | R11 |
| move a matrix across `⬝ᵥ` | `rw [← dotProduct_mulVec]` | R12 |
| `Pi.single j a ⬝ᵥ v` → `a * v j` | `rw [single_dotProduct]` | R13 |
| `1 * a` → `a` | `rw [one_mul]` | R14 |
| rewrite under `∑` with a `∀` hypothesis | `simp only [f, hR]` | R15 |
| `∑ x, w x * B x m` as `(w ᵥ* B) m` | `rfl` | R16 |
| `v ᵥ* B ᵥ* C` → `v ᵥ* (B * C)`; `v ᵥ* 1` → `v` | `rw [vecMul_vecMul]`, `rw [vecMul_one]` | R17, R18 |
| `Pi.single j a m` → `if m = j then a else 0` | `rw [Pi.single_apply]` | R19 |
| proof by contradiction, `¬a < b` | `by_contra h`, `rw [not_lt] at h` | R20, R21 |
| `False` from `hM : NoArbitrage M` | `apply hM θ` | R22 |
| build an arbitrage with a positive-payoff state | `refine ⟨?_, fun ω' => ?_, Or.inr ⟨ω, ?_⟩⟩` | R23 |
| `0 ≤ if … then 1 else 0` / `0 < if ω = ω then 1 else 0` | `positivity` / `simp` | R24, R25 |
| see the state | infoview | |
