# H169 · The fundamental theorem of asset pricing (finite, one period): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean): the one-period market of topic 18 (`Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`); and
[M280](../../../medium/18_quantitative_finance/M280_state_prices_imply_no_arbitrage/problem.lean): state
prices rule out arbitrage. Milestone 1 here is that proof, so Part 1 repeats its entries briefly.
[H163](../H163_ftap_one_risky_asset/problem.lean) proves the same theorem for one stock and a bond by
hand; it is not needed here.

**New here:** linear maps (`→ₗ[ℝ]`) and how to build one; the vector space `Option Ω → ℝ`; the
standard simplex; subspaces (`Submodule`) and the range of a linear map; continuous linear functionals
(`StrongDual`); the separating hyperplane theorem (Hahn-Banach); and these notions:

| Term | Meaning |
|---|---|
| state-price vector | `ψ : Ω → ℝ` with every `ψ ω > 0` and `M.price i = ∑ ω, ψ ω * M.payoff i ω` for every asset `i`: `ψ ω` is today's price of 1 unit of money paid in state `ω` only (an *Arrow security*) |
| fundamental theorem of asset pricing (FTAP) | no arbitrage ⟺ a state-price vector exists. With a bond that costs 1 today and pays `1 + r` in every state (`r` is the riskless interest rate), `q ω := (1 + r) * ψ ω` is a probability (it adds up to 1) with all weights `> 0`, under which every asset's expected payoff is `(1 + r)` times its price: a risk-neutral probability |
| gain of a portfolio | what `θ` gives you at each date and state: `-cost M θ` today (you pay the cost) and `value M θ ω` tomorrow in state `ω`. Here it is one vector `gain M θ : Option Ω → ℝ`, coordinate `none` for today and `some ω` for state `ω` |
| arbitrage, in this picture | a gain vector with every coordinate `≥ 0` and at least one `> 0` |
| standard simplex `stdSimplex ℝ ι` | the vectors `x : ι → ℝ` with every `x i ≥ 0` and `∑ i, x i = 1`. Scaling an arbitrage's gain so its coordinates add up to 1 puts it in the simplex, so "no arbitrage" is "no gain lies in the simplex" |
| linear map `E →ₗ[ℝ] F` | a function with `g (x + y) = g x + g y` and `g (c • x) = c • g x` |
| subspace `Submodule ℝ E` | a set containing 0 and closed under `+` and scalar multiples; `LinearMap.range g` (the set of all `g x`) is one |
| functional `StrongDual ℝ E` | a continuous linear map `E →L[ℝ] ℝ`, e.g. `x ↦ ∑ i, a i * x i` on `ι → ℝ` |
| separating hyperplane theorem | a convex compact set and a disjoint convex closed set lie on the two sides of a hyperplane `{x \| f x = c}`: there are `f` and `u < v` with `f < u` on the first and `v < f` on the second |
| unit vector `Pi.single j 1` | the vector with 1 at `j` and 0 elsewhere; it lies in the simplex |

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type}` is any type. A bracket such as `[Fintype ι]` is a
  requirement on `ι` (a *type class*): `[Fintype ι]` says `ι` is finite, so `∑ x, …` over it makes sense
  (`Fin k`, `Bool`, `Option Ω` qualify); `[DecidableEq ι]` says `x = y` can be decided, which `Pi.single`
  needs.
- The guide's own objects are not the exercise's: `tally w f` and `bulk f` (weighted and plain totals),
  `PosWeights w t` (positive weights adding up to `t`), `Windfall c v` (a deal costing `c` now and paying
  `v x` in case `x` is free money), `NoWindfall c v`, and the linear map `swing k : ℝ →ₗ[ℝ] (Option Bool → ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Option Ω` | `Ω` plus one extra point: `none`, and `some ω` for each `ω : Ω` |
| `Option Ω → ℝ` | vectors with one coordinate per date and state: `none` (today), `some ω` (tomorrow in `ω`) |
| `o.elim a g`, `none.elim a g`, `(some x).elim a g` | `a` if `o = none`, `g x` if `o = some x` (R15) |
| `(Fin n → ℝ) →ₗ[ℝ] (Option Ω → ℝ)` | linear maps from portfolios to gain vectors |
| `(gain M) θ`, `(gain M) θ x` | the gain vector of `θ`, and its coordinate `x` |
| `↑(gain M).range`, `(gain M).range` | the range of `gain M` (all gain vectors), as a set and as a subspace |
| `stdSimplex ℝ (Option Ω)` | the standard simplex of `Option Ω → ℝ` |
| `Disjoint s t` | `s` and `t` have no point in common |
| `∀ ⦃a : α⦄, a ∈ s → a ∉ t` | the same, as R18 states it (`⦃a⦄`: `a` is filled in from `a ∈ s`) |
| `f : StrongDual ℝ (Option Ω → ℝ)` | a functional on gain vectors; `f x` is a real number |
| `Pi.single j 1` | the unit vector at `j` |
| `x i • Pi.single i 1` | the number `x i` times the unit vector at `i` |
| `(RingHom.id ℝ) c` | just `c` (how `map_smul'` writes the scalar; `simp` removes it) |
| `val✝` | the state in the `some` case of `cases o`, a name you cannot type (R14) |
| `(fun ω => e) ω` | a function applied to `ω` that has not been simplified yet (R37, R39) |
| `case mp`, `case mpr` | the `→` and `←` goals of an `↔` (R32) |
| `case refine_1`, `case refine_2` | the goals left by the `?_` of a `refine`, in order |

---

## Part 1 · `no_arbitrage_of_state_price` (milestone 1)

Statement: a state-price vector rules out arbitrage. This is M280: price every portfolio by the state
prices (`hlin`); an arbitrage's payoffs are then `≥ 0` and its cost is a sum of terms `ψ ω * value ≥ 0`.

### Unfolding and rewriting inside sums

**R1 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two parts. It
sees through a `def` whose body is an `∧` (`PosWeights`, `IsStatePrice`). Placeholders:
`{ι : Type} [Fintype ι] (w : ι → ℝ) (t : ℝ)`.

| Before | After |
|---|---|
| `h : PosWeights w t ⊢ G` | `hpos : ∀ (x : ι), 0 < w x, hsum : ∑ x, w x = t ⊢ G` |

**R2 · `unfold f g`** changes the **goal**: each name is replaced by its body. Placeholders: `tally`,
`bulk` (guide `def`s), `{k : ℕ} (w f : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (tally w f) (bulk f)` | `⊢ P (∑ x, w x * f x) (∑ x, f x)` |

**R3 · `simp only [h, Finset.mul_sum]`** changes the **goal**: with `h : ∀ i, p i = …` every `p i`
is rewritten, even under `∑ i` where `rw [h]` cannot reach; `Finset.mul_sum : a * ∑ j, f j = ∑ j, a * f j`
pushes each outer factor into the inner sum. Placeholders: `{k m : ℕ} (c p : Fin k → ℝ)
(g : Fin k → Fin m → ℝ)`. Lean renames the bound variables.

| Before | After |
|---|---|
| `⊢ P (∑ i, c i * p i)` | `⊢ P (∑ x, ∑ i, c x * g x i)` |

**R4 · `rw [Finset.sum_comm]`** changes the **goal**: the first double sum it meets has its two sums
swapped. Placeholders: `{α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, ∑ y, f x y)` | `⊢ P (∑ y, ∑ x, f x y)` |

**R5 · `simp only [mul_left_comm]`** **closes** a goal whose two sides agree up to the order of factors,
under `∑` too. `mul_left_comm : a * (b * c) = b * (a * c)`.

### Assuming an arbitrage, signs of sums

**R6 · `rintro a ⟨hc, hv, hs⟩`** changes the **goal and the context**: a goal `∀ a, ¬(A ∧ B ∧ C)` (here
hidden in `NoWindfall`/`Windfall`, in the exercise in `NoArbitrage`/`IsArbitrage`) becomes `False`, with
`a` and the three parts in the context. `rintro ⟨w, hw⟩` takes an `∃` apart the same way (step 10 of the
main SKELETON). Placeholders: `{α ι : Type} (c : α → ℝ) (v : α → ι → ℝ)`, `{ι : Type} [Fintype ι] (t : ℝ)`.

| Before | After |
|---|---|
| `⊢ NoWindfall c v` | `a : α, hc : c a ≤ 0, hv : ∀ (x : ι), 0 ≤ v a x, hs : c a < 0 ∨ ∃ x, 0 < v a x ⊢ False` |
| `⊢ (∃ w, PosWeights w t) → G` | `w : ι → ℝ, hw : PosWeights w t ⊢ G` |

**R7 · `mul_nonneg`, `mul_pos`, `h.le`** **close** sign goals of a product:
`mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`, `mul_pos : 0 < a → 0 < b → 0 < a * b`, and
`(h : 0 < a).le : 0 ≤ a`.

**R8 · `Finset.sum_nonneg`** changes the **context** when used in a `have`: from
`h : ∀ i ∈ Finset.univ, 0 ≤ f i` it gives `0 ≤ ∑ i, f i`. Placeholders: `{α : Type} [Fintype α] (f : α → ℝ)`.

| Before | After `have hs := Finset.sum_nonneg h` |
|---|---|
| `h : ∀ i ∈ Finset.univ, 0 ≤ f i ⊢ G` | `hs : 0 ≤ ∑ i, f i ⊢ G` |

**R9 · `Finset.sum_pos' h ⟨w, Finset.mem_univ w, hw⟩`** changes the **context** the same way: terms `≥ 0`
and one term `hw : 0 < f w` give `0 < ∑ i, f i`.

| Before | After |
|---|---|
| `hw : 0 < f w ⊢ G` | `hs : 0 < ∑ i, f i ⊢ G` |

**R10 · `rcases h with hc | ⟨w, hw⟩`** changes the **goal list and the context**: one goal per side of
`h : C ∨ ∃ x, D x`. Placeholders: `(C G : Prop) (D : ι → Prop)`.

| Before | After |
|---|---|
| `h : C ∨ ∃ x, D x ⊢ G` | `hc : C ⊢ G`, `w : ι, hw : D w ⊢ G` |

**R11 · `linarith [e]`** **closes** a linear goal or `False` from the context plus the facts `e`. It
never instantiates a `∀` by itself (`linarith [h 3]`, `linarith [hlin θ]`), and it treats a sum or a
value such as `f (Pi.single j 1)` as one unknown.

---

## Part 2 · `gain` (milestone 2)

Definition: `toFun θ o := o.elim (-cost M θ) (value M θ)` is given. The holes are the two proofs that
make it a linear map.

**R12 · a linear map is a function plus two proofs** changes the **goal list**. In the guide,
`refine { toFun := g, map_add' := ?_, map_smul' := ?_ }` shows the two obligations; in the exercise the
same structure is written with `where`, and `map_add' θ η := by …` starts from the first obligation with
`θ η` already introduced. Placeholders: `(g : ℝ → Bool → ℝ)`.

| Before | After |
|---|---|
| `⊢ ℝ →ₗ[ℝ] Bool → ℝ` | `⊢ ∀ (x y : ℝ), g (x + y) = g x + g y`, `⊢ ∀ (m x : ℝ), g (m • x) = (RingHom.id ℝ) m • g x` |

**R13 · `funext o`** changes the **goal and the context**: an equation between functions becomes one
coordinate. Placeholders: `{α : Type} (F G : α → ℝ)`.

| Before | After |
|---|---|
| `⊢ F = G` | `o : α ⊢ F o = G o` |

**R14 · `cases o`** with `o : Option α` changes the **goal list**: one goal for `none`, one for
`some val✝`. Placeholders: `(P : Option α → Prop)`.

| Before | After |
|---|---|
| `o : Option α ⊢ P o` | `⊢ P none`, `val✝ : α ⊢ P (some val✝)` |

**R15 · `simp` on `Option.elim` and pointwise `+`, `•`** changes the **goal**: `none.elim a g` is `a`,
`(some x).elim a g` is `g x`, `(F + G) o` is `F o + G o`, `((RingHom.id ℝ) c • F) o` is `c * F o`. `simp`
does all of these without being told. Placeholders: `(a c : ℝ) (g F G : α → ℝ) (x o : α)`.

| Before | After |
|---|---|
| `⊢ P (none.elim a g) ((some x).elim a g) ((F + G) o) (((RingHom.id ℝ) c • F) o)` | `⊢ P a (g x) (F o + G o) (c * F o)` |

**R16 · `add_mul`, `Finset.sum_add_distrib`** change the **goal**: `(a + b) * c = a * c + b * c` and
`∑ (f + g) = ∑ f + ∑ g`. `simp` uses neither by itself: name them. Placeholders: `(a b c : Fin k → ℝ)`.

| Before | After `simp only [add_mul, Finset.sum_add_distrib]` |
|---|---|
| `⊢ P (∑ x, (a x + b x) * c x)` | `⊢ P (∑ x, a x * c x + ∑ x, b x * c x)` |

**R17 · `mul_assoc`, `Finset.mul_sum`** change the **goal**: `mul_assoc : a * b * c = a * (b * c)`, and
R3's `Finset.mul_sum` moves `c` into the sum, so both forms meet. Placeholders: `(a b : Fin k → ℝ) (c : ℝ)`.

| Before | After `simp only [mul_assoc, Finset.mul_sum]` |
|---|---|
| `⊢ P (∑ x, c * a x * b x) (c * ∑ x, a x * b x)` | `⊢ P (∑ x, c * (a x * b x)) (∑ i, c * (a i * b i))` |

**W1: the linearity of `swing`'s formula** (`-t` at `none`, `k b * t` at `some b`), steps R13, R14,
then `simp [mul_add]` in both goals. The `some` goal closes; the `none` goal is left as an equation of
sums in a different order, which `ring` closes:

```lean-goal
⊢ (fun o => o.elim (-(s + t)) fun b => k b * (s + t)) = (fun o => o.elim (-s) fun b => k b * s) + fun o => o.elim (-t) fun b => k b * t
⊢ (o.elim (-(s + t)) fun b => k b * (s + t)) = ((fun o => o.elim (-s) fun b => k b * s) + fun o => o.elim (-t) fun b => k b * t) o
⊢ -t + -s = -s + -t
```

In the exercise the `none` goal is left as
`-∑ x, η x * M.price x + -∑ x, θ x * M.price x = -∑ x, θ x * M.price x + -∑ x, η x * M.price x`.

---

## Part 3 · `disjoint_simplex_gain` (milestone 3)

Statement: under no arbitrage, no gain vector lies in the simplex of `Option Ω → ℝ`. A gain in the
simplex has every coordinate `≥ 0` (cost `≤ 0`, payoffs `≥ 0`) and coordinates adding up to 1, so some
coordinate is `> 0`: an arbitrage.

**R18 · `rw [Set.disjoint_left]`** changes the **goal**: `Disjoint s t` becomes "every point of `s` is not
in `t`". Placeholders: `{α : Type} (s t : Set α)`.

| Before | After |
|---|---|
| `⊢ Disjoint s t` | `⊢ ∀ ⦃a : α⦄, a ∈ s → a ∉ t` |

**R19 · `rintro x ⟨hx0, hx1⟩ ⟨t, rfl⟩`** changes the **goal and the context**. `x ∈ stdSimplex ℝ ι` is
`(∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1`, split into `hx0`, `hx1`; `x ∉ S` is `x ∈ S → False`, and
`x ∈ LinearMap.range g` is `∃ t, g t = x`, whose `rfl` replaces `x` by `g t` everywhere. Placeholders:
`{ι : Type} [Fintype ι] (g : ℝ →ₗ[ℝ] (ι → ℝ))`.

| Before | After |
|---|---|
| `⊢ ∀ ⦃a : ι → ℝ⦄, a ∈ stdSimplex ℝ ι → a ∉ ↑g.range` | `t : ℝ, hx0 : ∀ (x : ι), 0 ≤ g t x, hx1 : ∑ x, g t x = 1 ⊢ False` |

**R20 · `simp [g] at h`, `simpa [g] using e`** change the **context** (and close the goal for `simpa`):
naming a linear map built with `where` lets `simp` read its `toFun`, then R15 evaluates the coordinate.
`simpa [g] using e` simplifies the fact `e` and the goal the same way and closes the goal with `e`.
Placeholders: `swing` (guide `def`), `(k : Bool → ℝ) (t : ℝ)`.

| Before | After `simp [swing] at h` |
|---|---|
| `h : 0 ≤ (swing k) t none ⊢ t ≤ 0 ∧ 0 ≤ k true * t` | `h : t ≤ 0 ⊢ t ≤ 0 ∧ 0 ≤ k true * t` |

| Before | After `have h2 : 0 ≤ k true * t := by simpa [swing] using h1 true` |
|---|---|
| `h1 : ∀ (b : Bool), 0 ≤ (swing k) t (some b) ⊢ t ≤ 0 ∧ 0 ≤ k true * t` | `h2 : 0 ≤ k true * t ⊢ t ≤ 0 ∧ 0 ≤ k true * t` |

**R21 · `rw [Fintype.sum_option] at h`** changes the **context**: a sum over `Option α` becomes the
`none` term plus a sum over `α`. Placeholders: `{α : Type} [Fintype α] (F : Option α → ℝ)`.

| Before | After |
|---|---|
| `h : ∑ o, F o = 1 ⊢ G` | `h : F none + ∑ i, F (some i) = 1 ⊢ G` |

**R22 · `apply hN a`** changes the **goal**: with `hN : NoWindfall c v` (in the exercise
`hM : NoArbitrage M`), `hN a : ¬Windfall (c a) (v a)` turns the goal `False` into `Windfall (c a) (v a)`.
`refine ⟨hc, hv, ?_⟩` then splits the `def`'s `∧`s. Placeholders: `(c : α → ℝ) (v : α → ι → ℝ) (a : α)`.

| Before | After |
|---|---|
| `hN : NoWindfall c v ⊢ False` | `⊢ Windfall (c a) (v a)` |

**R23 · `by_contra h`** changes the **goal and the context**: the goal `A` becomes `False`, with
`h : ¬A`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `h : ¬A ⊢ False` |

**R24 · `push Not at h`** changes the **context**: `¬` moves inward. `¬(A ∨ B)` becomes `¬A ∧ ¬B`,
`¬∃ x, Q x` becomes `∀ x, ¬Q x`, and `¬a < b` becomes `b ≤ a`. Placeholders: `(c : ℝ) (v : ι → ℝ)`.

| Before | After |
|---|---|
| `h : ¬(c < 0 ∨ ∃ x, 0 < v x) ⊢ G` | `h : 0 ≤ c ∧ ∀ (x : ι), v x ≤ 0 ⊢ G` |

**R25 · `Finset.sum_nonpos`** changes the **context** in a `have`: from terms `≤ 0` it gives sum `≤ 0`.
Write the `have`'s type: from `fun x _ => h x` alone Lean cannot tell which sum is meant ("don't know how
to synthesize implicit argument `s`"). Placeholders: `(f : α → ℝ)`.

| Before | After `have hs : ∑ x, f x ≤ 0 := Finset.sum_nonpos (fun x _ => h x)` |
|---|---|
| `h : ∀ (x : α), f x ≤ 0 ⊢ G` | `hs : ∑ x, f x ≤ 0 ⊢ G` |

---

## Part 4 · `eq_zero_of_lt_on_submodule` (milestone 4)

Statement: if a functional `f` is above `v` on a subspace `L`, it is 0 on `L`. If `f b ≠ 0`, the point
`((v - 1) / f b) • b` is in `L` and `f` takes the value `v - 1 < v` there.

R23 starts the proof (after `intro b hb`). Then:

**R26 · `L.smul_mem c hb`** (`Submodule.smul_mem`) **closes** `c • b ∈ L` from `hb : b ∈ L`: a subspace
contains every multiple of its points. Placeholders: `(L : Submodule ℝ (ι → ℝ)) (b : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `hb : b ∈ L ⊢ c • b ∈ L` | closed by `exact L.smul_mem c hb` |

**R27 · `map_smul`, then `smul_eq_mul`** change the **goal** (or a hypothesis, with `at`): a linear map
takes scalars out, `f (c • b) = c • f b`, and for a real number `c • y` is `c * y`. Placeholders:
`(f : StrongDual ℝ (ι → ℝ)) (c : ℝ) (b : ι → ℝ)`.

| Before | After `rw [map_smul]` | After `rw [smul_eq_mul]` |
|---|---|---|
| `⊢ P (f (c • b))` | `⊢ P (c • f b)` | `⊢ P (c * f b)` |

**R28 · `rw [div_mul_cancel₀ _ hb]`** changes the **goal**: `a / b * b = a` when `hb : b ≠ 0`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ P (a / b * b)` | `⊢ P a` |

**W2: the mirror image (a functional below `w` on `L` is 0 there),** with the point `((w + 1) / f b) • b`:
R23, then R26 inside the `have`, R27 and R28 at `hlt`, then `linarith`:

```lean-goal
⊢ ∀ b ∈ L, f b = 0
⊢ f b = 0
⊢ False
```

The hypothesis goes from `hlt : f (((w + 1) / f b) • b) < w` to `hlt : w + 1 < w`.

---

## Part 5 · `apply_eq_sum_single` (milestone 5)

Statement: `f x = ∑ j, x j * f (Pi.single j 1)`: write `x` as a combination of unit vectors and use
linearity.

**R29 · `nth_rw 1 [pi_eq_sum_univ' x]`** changes the **goal**: `pi_eq_sum_univ' x : x = ∑ i, x i • Pi.single i 1`.
`rw` would rewrite every `x`, the ones inside `x i` too; `nth_rw 1` rewrites only the first occurrence.
Placeholders: `{ι : Type} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ) (x : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (F x) x` | `⊢ P (F (∑ i, x i • Pi.single i 1)) x` |

**R30 · `rw [map_sum]`** changes the **goal**: a linear map applied to a sum is the sum of its values.
Placeholders: `(f : StrongDual ℝ (ι → ℝ)) (y : ι → ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (f (∑ i, y i))` | `⊢ P (∑ x, f (y x))` |

Then `simp only [map_smul, smul_eq_mul]` (R27) turns each `f (x i • Pi.single i 1)` into
`x i * f (Pi.single i 1)`.

---

## Part 6 · `ftap_finite_general`

Statement: `NoArbitrage M ↔ ∃ ψ, IsStatePrice M ψ`. (←) is milestone 1. (→): separate the simplex from
the range `L` of `gain M` (milestone 3 says they are disjoint) by `f`, `u < v`. As `0 ∈ L`, `v < 0`, so
`f < u < 0` on the simplex, in particular at every unit vector. By milestone 4, `f = 0` on `L`. The gain of
"one unit of asset `i`" is `-M.price i` at `none` and `M.payoff i ω` at `some ω`; by milestone 5,
`f` of it is `-M.price i * f (Pi.single none 1) + ∑ ω, M.payoff i ω * f (Pi.single (some ω) 1) = 0`, so
`ψ ω := f (Pi.single (some ω) 1) / f (Pi.single none 1)` prices asset `i` (both values are negative, so
`ψ ω > 0`).

### Setting up

**R31 · `classical`** changes nothing you can see: from here on every proposition is decidable.
`Pi.single (some ω) 1` needs to decide `o = some ω`, and the theorem gives no `DecidableEq Ω`; without
`classical`, `hneg` (step 5) and the witness (step 7) fail with "failed to synthesize instance of type
class DecidableEq (Option Ω)".

**R32 · `constructor`** on `↔` changes the **goal list**. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

### Separation

**R33 · `geometric_hahn_banach_compact_closed hs₁ hs₂ ht₁ ht₂ hd`** changes the **context** (with
`obtain ⟨f, u, v, hfu, huv, hfv⟩ := …`). Its arguments: `s` convex (`convex_stdSimplex ℝ _`) and compact
(`isCompact_stdSimplex ℝ _`), `t` convex (`L.convex`) and closed (`L.closed_of_finiteDimensional`: a
subspace of a finite-dimensional space is closed), and `hd : Disjoint s t`. Placeholders:
`{ι : Type} [Fintype ι] (L : Submodule ℝ (ι → ℝ))`.

| Before | After |
|---|---|
| `hd : Disjoint (stdSimplex ℝ ι) ↑L ⊢ G` | `f : StrongDual ℝ (ι → ℝ), u v : ℝ, hfu : ∀ a ∈ stdSimplex ℝ ι, f a < u, huv : u < v, hfv : ∀ b ∈ ↑L, v < f b ⊢ G` |

**R34 · `L.zero_mem`, then `simpa using h0`**: `0 ∈ L` for a subspace, so `hfv 0 L.zero_mem : v < f 0`;
`simpa` knows `f 0 = 0` (`map_zero`) and closes `v < 0`. Placeholders: `(f : StrongDual ℝ (ι → ℝ))
(L : Submodule ℝ (ι → ℝ)) (v : ℝ)`.

| Before | After `have h0 := hfv 0 L.zero_mem` |
|---|---|
| `hfv : ∀ b ∈ L, v < f b ⊢ v < 0` | `h0 : v < f 0 ⊢ v < 0` |

**R35 · `single_mem_stdSimplex ℝ j`** proves `Pi.single j 1 ∈ stdSimplex ℝ ι`, so `hfu` applies to it.
Placeholders: `[DecidableEq ι] (f : StrongDual ℝ (ι → ℝ)) (u : ℝ) (j : ι)`.

| Before | After `have hj := hfu _ (single_mem_stdSimplex ℝ j)` |
|---|---|
| `hfu : ∀ a ∈ stdSimplex ℝ ι, f a < u ⊢ G` | `hj : f (Pi.single j 1) < u ⊢ G` |

**R36 · `LinearMap.mem_range_self g t`** **closes** `g t ∈ g.range` (in the exercise: the gain of a
portfolio is a gain). Placeholders: `(g : ℝ →ₗ[ℝ] (Bool → ℝ)) (t : ℝ)`.

| Before | After |
|---|---|
| `⊢ g t ∈ g.range` | closed by `exact LinearMap.mem_range_self g t` |

### The state prices

**R37 · `refine ⟨fun x => e, fun x => ?_, ?_⟩`** changes the **goal list**: the witness of the `∃` is a
function given by a formula, and the two `?_` are the two parts of the `∧` that the `def` hides (for
`IsStatePrice`: positivity `fun ω => ?_` and pricing `fun i => ?_`). The goals show the witness unreduced.
Placeholders: `(a : ι → ℝ) (b t : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ w, PosWeights w t` | `x : ι ⊢ 0 < (fun x => a x / b) x`, `⊢ ∑ x, (fun x => a x / b) x = t` |

**R38 · `div_pos_of_neg_of_neg`** **closes** `0 < a / b` from `a < 0` and `b < 0` (it sees through
`(fun x => …) x`).

**R39 · `field_simp`** changes the **goal**: it applies `(fun x => e) x` and moves the division by `b`
to the end of each term. With no `b ≠ 0` fact in the context it cannot clear `/ b`, and it leaves it.
Placeholders: `(a c : Fin k → ℝ) (b p : ℝ)`.

| Before | After |
|---|---|
| `⊢ P p (∑ x, (fun x => a x / b) x * c x)` | `⊢ P p (∑ x, a x * c x / b)` |

**R40 · `rw [← Finset.sum_div]`** changes the **goal**. `Finset.sum_div : (∑ x, f x) / b = ∑ x, f x / b`,
used right to left. Placeholders: `(f : Fin k → ℝ) (b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, f x / b)` | `⊢ P ((∑ i, f i) / b)` |

**R41 · `rw [eq_div_iff hb]`** changes the **goal**: `c = a / b` becomes `c * b = a`, given `hb : b ≠ 0`.
`(h : b < 0).ne : b ≠ 0`. Placeholders: `(a b c : ℝ)`.

| Before | After `rw [eq_div_iff hb.ne]` |
|---|---|
| `⊢ c = a / b` | `⊢ c * b = a` |

**R42 · `simp only [mul_comm (F _)]`** changes the **goal**: every product `F x * y` becomes `y * F x`.
Fixing the first factor of `mul_comm` to a value of `F` turns only those products around. In the exercise
`F` is `f` and the goal then has the same terms as `h`. Placeholders: `(F c : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, F x * c x)` | `⊢ P (∑ x, c x * F x)` |

**W3: solving `-(p * b) + ∑ c * a = 0` for `p`, with `b < 0`.** R39, R40 with R41, R42, then R11 (with the
hypothesis `h` in the context, plain `linarith`):

```lean-goal
⊢ p = ∑ x, (fun x => a x / b) x * c x
⊢ p = ∑ x, a x * c x / b
⊢ p * b = ∑ i, a i * c i
⊢ p * b = ∑ x, c x * a x
```

---

## Traps

- `rw [hp]` with `hp : ∀ i, M.price i = …` cannot reach `M.price i` under `∑ i`: the `i` is bound. Use
  `simp only [hp, …]` (R3).
- `simp` does not distribute `(a + b) * c` or split `∑ (f + g)` by itself: name `add_mul` and
  `Finset.sum_add_distrib` (R16), or `map_add'` stays stuck at `∑ x, (θ x + η x) * …`.
- In `map_add'`, the `none` goal is not closed by `simp`: it is left with the two sums in swapped order.
  Finish it with `ring` (W1).
- `Finset.sum_nonpos (fun ω _ => h.2 ω)` with no type fails ("don't know how to synthesize implicit
  argument `s`"): write `have hsum : ∑ ω, value M θ ω ≤ 0 := …` (R25).
- Write `((v - 1) / f b) • b` with the parentheses: `(v - 1) / f b • b` parses as `(v - 1) / (f b • b)`,
  a division by a vector ("failed to synthesize instance of type class HDiv ℝ (ι → ℝ) (ι → ℝ)").
- `rw [pi_eq_sum_univ' x]` rewrites every `x`, also inside the `x j` on the right side; use `nth_rw 1`
  (R29).
- `Pi.single j 1` with `j : Option Ω` needs `DecidableEq (Option Ω)`, which the theorem does not provide.
  Start the main proof with `classical` (R31).
- `simp [gain, cost, value] at h` without `Pi.single_apply` leaves `Pi.single i 1 x` inside the sums:
  `simp` does not use `Pi.single_apply` by itself. Name it.
- `field_simp` cannot clear `/ f (Pi.single none 1)`: the fact `f (Pi.single none 1) ≠ 0` is not in the
  context (only `hneg`, a `∀`). Do it by hand with R40 and R41, and give R41 `(hneg none).ne`.
- `linarith` (R11) reads only the context and the terms in brackets, and never instantiates a `∀`:
  `linarith [hfu _ (single_mem_stdSimplex ℝ j)]`, `linarith [hlin θ]`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split a `def` that is a conjunction | `obtain ⟨hpos, hp⟩ := hψ` | R1 |
| unfold definitions | `unfold cost value` | R2 |
| rewrite under `∑`, push a factor in | `simp only [hp, Finset.mul_sum]` | R3 |
| swap a double sum | `rw [Finset.sum_comm]` | R4 |
| same up to the order of factors | `simp only [mul_left_comm]` | R5 |
| goal `NoArbitrage M` / hypothesis `∃ ψ, …` | `rintro θ ⟨hc, hv, hs⟩` / `rintro ⟨ψ, hψ⟩` | R6 |
| product `≥ 0` / `> 0` | `mul_nonneg h.le h'` / `mul_pos h h'` | R7 |
| sum `≥ 0` / `> 0` | `Finset.sum_nonneg hnn` / `Finset.sum_pos' hnn ⟨ω₀, Finset.mem_univ ω₀, h⟩` | R8, R9 |
| case on `C ∨ ∃ x, D x` | `rcases h with hc \| ⟨w, hw⟩` | R10 |
| linear (in)equality, with an instance of a `∀` | `linarith [h x]` | R11 |
| build a linear map | `where toFun … map_add' θ η := by … map_smul' c θ := by …` | R12 |
| function equation → one coordinate | `funext o` | R13 |
| case on `o : Option α` | `cases o` | R14 |
| evaluate `Option.elim`, pointwise `+`, `•` | `simp` | R15 |
| distribute in `simp` | `simp [add_mul, Finset.sum_add_distrib]` / `simp [mul_assoc, Finset.mul_sum]` | R16, R17 |
| `Disjoint s t` → pointwise | `rw [Set.disjoint_left]` | R18 |
| a simplex point that is a gain | `rintro x ⟨hx0, hx1⟩ ⟨θ, rfl⟩` | R19 |
| evaluate your linear map | `simp [gain] at h` / `simpa [gain] using e` | R20 |
| sum over `Option Ω` | `rw [Fintype.sum_option] at h` | R21 |
| use no-arbitrage at `θ` | `apply hM θ` | R22 |
| suppose the goal fails | `by_contra h` | R23 |
| move `¬` inward | `push Not at h` | R24 |
| sum `≤ 0` | `have hs : ∑ x, f x ≤ 0 := Finset.sum_nonpos (fun x _ => h x)` | R25 |
| multiple of a subspace point | `L.smul_mem c hb` | R26 |
| scalar out of a linear map | `rw [map_smul, smul_eq_mul]` | R27 |
| `a / b * b = a` | `rw [div_mul_cancel₀ _ hb]` | R28 |
| `x` as a sum of unit vectors (first `x` only) | `nth_rw 1 [pi_eq_sum_univ' x]` | R29 |
| linear map of a sum | `rw [map_sum]` | R30 |
| decidable equality of states | `classical` | R31 |
| split `↔` | `constructor` | R32 |
| separate simplex and subspace | `obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _) L.convex L.closed_of_finiteDimensional hd` | R33 |
| `0 ∈ L`, `f 0 = 0` | `simpa using hfv 0 L.zero_mem` | R34 |
| unit vector in the simplex | `single_mem_stdSimplex ℝ j` | R35 |
| `g t` is in the range | `LinearMap.mem_range_self g t` | R36 |
| give a function as witness and split | `refine ⟨fun ω => e, fun ω => ?_, fun i => ?_⟩` | R37 |
| `0 < a / b` from two negatives | `div_pos_of_neg_of_neg ha hb` | R38 |
| apply `(fun x => e) x`, move `/` out | `field_simp` | R39 |
| `∑ f / b → (∑ f) / b` | `rw [← Finset.sum_div]` | R40 |
| `c = a / b → c * b = a` | `rw [eq_div_iff hb.ne]` | R41 |
| turn products `f _ * y` around | `simp only [mul_comm (f _)]` | R42 |
| see the state | infoview | |
