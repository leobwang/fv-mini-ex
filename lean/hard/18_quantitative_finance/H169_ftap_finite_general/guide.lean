/- Guide for H169 (The fundamental theorem of asset pricing (finite, one period)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `tally w f`        the total of `f x` weighted by `w x`, over all `x : Fin k`;
  `bulk f`           the plain total of `f x` over all `x : Fin k`;
  `PosWeights w t`   the weights `w x` are all positive and add up to `t`;
  `Windfall c v`     a deal that costs `c` now and pays `v x` later in case `x` is free money;
  `NoWindfall c v`   no choice `a` makes the deal (`c a`, `v a`) a windfall;
  `swing k`          the linear map `t ↦ (-t at none, k b * t at some b)` into `Option Bool → ℝ`.
Part W: worked combinations on these objects and on plain sums.
Assumed: Lean basics (E001–E033), E156 (the one-period market of topic 18), and M280 (state
prices rule out arbitrage: milestone 1 here is that proof).
-/
import Mathlib

namespace H169Guide

/-- The total of `f x` weighted by `w x`, over every `x : Fin k`. -/
def tally {k : ℕ} (w f : Fin k → ℝ) : ℝ := ∑ x, w x * f x

/-- The plain total of `f x` over every `x : Fin k`. -/
def bulk {k : ℕ} (f : Fin k → ℝ) : ℝ := ∑ x, f x

/-- The weights `w x` are all positive and add up to `t`. -/
def PosWeights {ι : Type} [Fintype ι] (w : ι → ℝ) (t : ℝ) : Prop :=
  (∀ x, 0 < w x) ∧ ∑ x, w x = t

/-- A deal that costs `c` now and pays `v x` later in case `x`: it never costs anything, never
pays a negative amount, and is strictly good somewhere. -/
def Windfall {ι : Type} (c : ℝ) (v : ι → ℝ) : Prop :=
  c ≤ 0 ∧ (∀ x, 0 ≤ v x) ∧ (c < 0 ∨ ∃ x, 0 < v x)

/-- No choice `a` turns the deal into a windfall. -/
def NoWindfall {α ι : Type} (c : α → ℝ) (v : α → ι → ℝ) : Prop :=
  ∀ a, ¬ Windfall (c a) (v a)

/-- A linear map from `ℝ` into `Option Bool → ℝ`: `-t` at `none`, `k b * t` at `some b`. -/
def swing (k : Bool → ℝ) : ℝ →ₗ[ℝ] (Option Bool → ℝ) where
  toFun t o := o.elim (-t) (fun b => k b * t)
  map_add' s t := by
    funext o
    cases o
    all_goals simp [mul_add]
    ring
  map_smul' c t := by
    funext o
    cases o
    all_goals simp [mul_left_comm]

/-! # Part R · Reference entries -/

/-! ## Milestone 1 (as in M280): unfolding, rewriting inside sums -/

/-! ### R1. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` → `ha : A`, `hb : B`
It works through a `def` whose body is an `∧`, such as `PosWeights` (or `IsStatePrice`). -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (t : ℝ) (h : PosWeights w t) (G : Prop)
    (hG : (∀ x, 0 < w x) → ∑ x, w x = t → G) : G := by
  obtain ⟨hpos, hsum⟩ := h
  exact hG hpos hsum

/-! ### R2. `unfold f g` · goal: both names → their bodies, wherever they occur -/
example {k : ℕ} (w f : Fin k → ℝ) (P : ℝ → ℝ → Prop) (h : P (∑ x, w x * f x) (∑ x, f x)) :
    P (tally w f) (bulk f) := by
  unfold tally bulk
  exact h

/-! ### R3. `simp only [h, Finset.mul_sum]` · goal: each `p i` → its sum, and `c * ∑` → `∑ c *`
`h : ∀ i, p i = …` rewrites under `∑ i` too, where `rw [h]` cannot reach (the `i` is bound).
`Finset.mul_sum : a * ∑ j, f j = ∑ j, a * f j` pushes the factor into the inner sum. -/
example {k m : ℕ} (c p : Fin k → ℝ) (g : Fin k → Fin m → ℝ) (h : ∀ i, p i = ∑ j, g i j)
    (P : ℝ → Prop) (hP : P (∑ i, ∑ j, c i * g i j)) : P (∑ i, c i * p i) := by
  simp only [h, Finset.mul_sum]
  exact hP

/-! ### R4. `rw [Finset.sum_comm]` · goal: `∑ x, ∑ y, f x y` → `∑ y, ∑ x, f x y`
It swaps the first double sum it meets, i.e. the one on the left of `=`. -/
example {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) (P : ℝ → Prop)
    (h : P (∑ y, ∑ x, f x y)) : P (∑ x, ∑ y, f x y) := by
  rw [Finset.sum_comm]
  exact h

/-! ### R5. `simp only [mul_left_comm]` · closes a goal equal up to the order of factors
`mul_left_comm : a * (b * c) = b * (a * c)`; `simp` puts products in one fixed order, on both
sides and under `∑`. -/
example {k : ℕ} (a c : Fin k → ℝ) (b : ℝ) :
    ∑ x, a x * (b * c x) = ∑ x, b * (a x * c x) := by
  simp only [mul_left_comm]

/-! ## Milestone 1: assuming an arbitrage, signs of sums -/

/-! ### R6. `rintro a ⟨hc, hv, hs⟩` · goal `∀ a, ¬(A ∧ B ∧ C)` → `False`, context gains the parts
`¬X` is `X → False`, so `rintro` takes the hypothesis and splits it. It works through `def`s
(`NoWindfall`, `Windfall`, or `NoArbitrage`, `IsArbitrage`). `rintro ⟨x, hx⟩` splits an `∃`. -/
example {α ι : Type} (c : α → ℝ) (v : α → ι → ℝ)
    (hW : ∀ a, c a ≤ 0 → (∀ x, 0 ≤ v a x) → (c a < 0 ∨ ∃ x, 0 < v a x) → False) :
    NoWindfall c v := by
  rintro a ⟨hc, hv, hs⟩
  exact hW a hc hv hs

example {ι : Type} [Fintype ι] (t : ℝ) (G : Prop) (hG : ∀ w : ι → ℝ, PosWeights w t → G) :
    (∃ w : ι → ℝ, PosWeights w t) → G := by
  rintro ⟨w, hw⟩
  exact hG w hw

/-! ### R7. `mul_nonneg`, `mul_pos`, `h.le` · signs of a product
`mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`, `mul_pos : 0 < a → 0 < b → 0 < a * b`, and
`(h : 0 < a).le : 0 ≤ a`. -/
example (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) : 0 ≤ a * b ∧ 0 < a * c := by
  exact ⟨mul_nonneg ha.le hb, mul_pos ha hc⟩

/-! ### R8. `Finset.sum_nonneg` · `(∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∑ i ∈ s, f i`
Here `s` is `Finset.univ`, all of a finite type, and `∑ i ∈ Finset.univ, f i` prints as `∑ i, f i`. -/
example {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ i ∈ Finset.univ, 0 ≤ f i) (G : Prop)
    (hG : 0 ≤ ∑ i, f i → G) : G := by
  have hs := Finset.sum_nonneg h
  exact hG hs

/-! ### R9. `Finset.sum_pos'`, `Finset.mem_univ` · terms `≥ 0` and one term `> 0` → sum `> 0`
The second argument is `⟨w, Finset.mem_univ w, hw⟩`: the index, the proof it is in `s`, and
`hw : 0 < f w`. -/
example {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ i ∈ Finset.univ, 0 ≤ f i) (w : α)
    (hw : 0 < f w) (G : Prop) (hG : 0 < ∑ i, f i → G) : G := by
  have hs := Finset.sum_pos' h ⟨w, Finset.mem_univ w, hw⟩
  exact hG hs

/-! ### R10. `rcases h with hc | ⟨w, hw⟩` · `h : C ∨ ∃ x, D x` → two goals -/
example {ι : Type} (C G : Prop) (D : ι → Prop) (h : C ∨ ∃ x, D x) (h1 : C → G)
    (h2 : ∀ x, D x → G) : G := by
  rcases h with hc | ⟨w, hw⟩
  · exact h1 hc
  · exact h2 w hw

/-! ### R11. `linarith [e]` · closes a linear goal (or `False`) from the context and the facts `e`
It never instantiates a `∀` by itself: pass the instance, `linarith [h 3]`. It treats a whole sum
or a function value such as `f (Pi.single j 1)` as one unknown. -/
example (e : ℕ → ℝ) (S : ℝ) (h : ∀ k, e k = S) (h0 : 0 ≤ S) (h1 : e 3 < 0) : False := by
  linarith [h 3]

/-! ## Milestone 2: building a linear map -/

/-! ### R12. `refine { toFun := g, map_add' := ?_, map_smul' := ?_ }` · goal → two goals
A linear map `E →ₗ[ℝ] F` is a function `toFun` plus two proofs. In the exercise the same
structure is written with `where`, and `map_add' θ η := by …` starts from the first goal below
after `intro θ η`. -/
example (g : ℝ → Bool → ℝ) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (c x : ℝ), g (c • x) = (RingHom.id ℝ) c • g x) : ℝ →ₗ[ℝ] (Bool → ℝ) := by
  refine { toFun := g, map_add' := ?_, map_smul' := ?_ }
  exacts [hadd, hsmul]

/-! ### R13. `funext o` · goal `F = G` (functions) → `F o = G o` for a new `o` -/
example {α : Type} (F G : α → ℝ) (h : ∀ o, F o = G o) : F = G := by
  funext o
  exact h o

/-! ### R14. `cases o` (`o : Option α`) · goal → one goal for `none`, one for `some val✝`
`val✝` is a name Lean made up; `rcases o with _ | ω` names it `ω` instead. -/
example {α : Type} (P : Option α → Prop) (h0 : P none) (h1 : ∀ a, P (some a)) (o : Option α) :
    P o := by
  cases o
  · exact h0
  · exact h1 _

/-! ### R15. `simp` on `Option.elim` and on pointwise `+`, `•` · goal
`none.elim a g = a`, `(some x).elim a g = g x`, `(F + G) o = F o + G o`, `(c • F) o = c * F o`
(`(RingHom.id ℝ) c` is just `c`). `simp` does all of these by itself. -/
example {α : Type} (a c : ℝ) (g F G : α → ℝ) (x o : α) (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (h : P a (g x) (F o + G o) (c * F o)) :
    P (none.elim a g) ((some x).elim a g) ((F + G) o) (((RingHom.id ℝ) c • F) o) := by
  simp
  exact h

/-! ### R16. `add_mul`, `Finset.sum_add_distrib` · goal: `∑ (a + b) * c` → `∑ a * c + ∑ b * c`
`add_mul : (a + b) * c = a * c + b * c`, `Finset.sum_add_distrib : ∑ (f + g) = ∑ f + ∑ g`.
`simp` uses neither by itself: name them. -/
example {k : ℕ} (a b c : Fin k → ℝ) (P : ℝ → Prop) (h : P (∑ x, a x * c x + ∑ x, b x * c x)) :
    P (∑ x, (a x + b x) * c x) := by
  simp only [add_mul, Finset.sum_add_distrib]
  exact h

/-! ### R17. `mul_assoc`, `Finset.mul_sum` · goal: `∑ c * a * b` and `c * ∑ a * b` → one form
`mul_assoc : a * b * c = a * (b * c)`; with R3's `Finset.mul_sum` both sides become
`∑ x, c * (a x * b x)`. -/
example {k : ℕ} (a b : Fin k → ℝ) (c : ℝ) (P : ℝ → ℝ → Prop)
    (h : P (∑ x, c * (a x * b x)) (∑ x, c * (a x * b x))) :
    P (∑ x, c * a x * b x) (c * ∑ x, a x * b x) := by
  simp only [mul_assoc, Finset.mul_sum]
  exact h

/-! ## Milestone 3: the simplex misses the gains -/

/-! ### R18. `rw [Set.disjoint_left]` · goal: `Disjoint s t` → every point of `s` is not in `t` -/
example {α : Type} (s t : Set α) (h : ∀ a, a ∈ s → a ∉ t) : Disjoint s t := by
  rw [Set.disjoint_left]
  exact fun a ha => h a ha

/-! ### R19. `rintro x ⟨hx0, hx1⟩ ⟨t, rfl⟩` · a point of the simplex that is in a range
`x ∈ stdSimplex ℝ ι` unfolds to `(∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1`. `x ∈ LinearMap.range g` unfolds
to `∃ t, g t = x`, and the pattern `rfl` replaces `x` by `g t` everywhere. `x ∉ S` is
`x ∈ S → False`, so the goal becomes `False`. -/
example {ι : Type} [Fintype ι] (g : ℝ →ₗ[ℝ] (ι → ℝ))
    (hg : ∀ t, (∀ i, 0 ≤ g t i) → ∑ i, g t i = 1 → False) :
    ∀ ⦃a : ι → ℝ⦄, a ∈ stdSimplex ℝ ι → a ∉ (LinearMap.range g : Set (ι → ℝ)) := by
  rintro x ⟨hx0, hx1⟩ ⟨t, rfl⟩
  exact hg t hx0 hx1

/-! ### R20. `simp [g] at h` and `simpa [g] using e` · evaluate a linear map built with `where`
Naming the map lets `simp` read its `toFun` (it also uses R15). `simpa [g] using e` simplifies the
fact `e` and the goal the same way, then closes the goal with `e`. -/
example (k : Bool → ℝ) (t : ℝ) (h : 0 ≤ swing k t none) (h1 : ∀ b, 0 ≤ swing k t (some b)) :
    t ≤ 0 ∧ 0 ≤ k true * t := by
  simp [swing] at h
  have h2 : 0 ≤ k true * t := by simpa [swing] using h1 true
  exact ⟨h, h2⟩

/-! ### R21. `rw [Fintype.sum_option] at h` · `∑ o : Option α, F o` → `F none + ∑ a, F (some a)` -/
example {α : Type} [Fintype α] (F : Option α → ℝ) (h : ∑ o, F o = 1) (G : Prop)
    (hG : F none + ∑ a, F (some a) = 1 → G) : G := by
  rw [Fintype.sum_option] at h
  exact hG h

/-! ### R22. `apply hN a` · goal `False` → the statement that `hN a` refutes
With `hN : NoWindfall c v`, `hN a : ¬Windfall (c a) (v a)`, i.e. `Windfall (c a) (v a) → False`. -/
example {α ι : Type} (c : α → ℝ) (v : α → ι → ℝ) (hN : NoWindfall c v) (a : α)
    (hw : Windfall (c a) (v a)) : False := by
  apply hN a
  exact hw

/-! ### R23. `by_contra h` · goal `A` → goal `False`, context gains `h : ¬A` -/
example (A : Prop) (hA : ¬A → False) : A := by
  by_contra h
  exact hA h

/-! ### R24. `push Not at h` · context: `¬` moved inward
`¬(A ∨ B)` becomes `¬A ∧ ¬B`, `¬∃ x, Q x` becomes `∀ x, ¬Q x`, and `¬a < b` becomes `b ≤ a`. -/
example {ι : Type} (c : ℝ) (v : ι → ℝ) (h : ¬(c < 0 ∨ ∃ x, 0 < v x)) (G : Prop)
    (hG : (0 ≤ c ∧ ∀ x, v x ≤ 0) → G) : G := by
  push Not at h
  exact hG h

/-! ### R25. `Finset.sum_nonpos` · `(∀ i ∈ s, f i ≤ 0) → ∑ i ∈ s, f i ≤ 0`
Write the type of the `have`: from `fun x _ => …` alone Lean cannot tell which sum you mean. -/
example {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ x, f x ≤ 0) (G : Prop)
    (hG : ∑ x, f x ≤ 0 → G) : G := by
  have hs : ∑ x, f x ≤ 0 := Finset.sum_nonpos (fun x _ => h x)
  exact hG hs

/-! ## Milestone 4: a functional bounded below on a subspace -/

/-! ### R26. `L.smul_mem c hb` (`Submodule.smul_mem`) · `b ∈ L → c • b ∈ L`
A subspace (`Submodule ℝ E`) contains every multiple of its points. -/
example {ι : Type} (L : Submodule ℝ (ι → ℝ)) (b : ι → ℝ) (hb : b ∈ L) (c : ℝ) : c • b ∈ L := by
  exact L.smul_mem c hb

/-! ### R27. `map_smul`, `smul_eq_mul` · goal: `f (c • b)` → `c • f b` → `c * f b`
`f : StrongDual ℝ E` is a continuous linear map `E →L[ℝ] ℝ` (a functional). -/
example {ι : Type} (f : StrongDual ℝ (ι → ℝ)) (c : ℝ) (b : ι → ℝ) (P : ℝ → Prop)
    (h : P (c * f b)) : P (f (c • b)) := by
  rw [map_smul]
  rw [smul_eq_mul]
  exact h

/-! ### R28. `div_mul_cancel₀` · `a / b * b = a` when `hb : b ≠ 0`; `rw [div_mul_cancel₀ _ hb]` -/
example (a b : ℝ) (hb : b ≠ 0) (P : ℝ → Prop) (h : P a) : P (a / b * b) := by
  rw [div_mul_cancel₀ _ hb]
  exact h

/-! ## Milestone 5: a functional in coordinates -/

/-! ### R29. `nth_rw 1 [pi_eq_sum_univ' x]` · the first `x` → `∑ i, x i • Pi.single i 1`
`pi_eq_sum_univ' x : x = ∑ i, x i • Pi.single i 1` (`Pi.single i 1` is the unit vector: 1 at `i`,
0 elsewhere). `rw` would rewrite every `x`; `nth_rw 1` rewrites only the first one. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (P : ℝ → (ι → ℝ) → Prop) (h : P (F (∑ i, x i • Pi.single i 1)) x) : P (F x) x := by
  nth_rw 1 [pi_eq_sum_univ' x]
  exact h

/-! ### R30. `rw [map_sum]` · goal: `f (∑ i, y i)` → `∑ i, f (y i)` for a linear `f` -/
example {ι : Type} [Fintype ι] (f : StrongDual ℝ (ι → ℝ)) (y : ι → ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, f (y i))) : P (f (∑ i, y i)) := by
  rw [map_sum]
  exact h

/-! ## The theorem: separation and state prices -/

/-! ### R31. `classical` · makes every proposition decidable for the rest of the proof
The goal does not change. `Pi.single a 1` needs to decide `a = b`; for a state type with no
`DecidableEq` instance, `classical` provides one. -/
example {α : Type} (a : α) : ∃ v : α → ℝ, v a = 1 := by
  classical
  exact ⟨Pi.single a 1, by simp⟩

/-! ### R32. `constructor` on `↔` · goal `A ↔ B` → goals `A → B` (case `mp`), `B → A` (`mpr`) -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R33. `geometric_hahn_banach_compact_closed` · context gains a separating functional
For a convex compact `s` and a convex closed `t` that are disjoint, there are a functional `f`
and numbers `u < v` with `f < u` on `s` and `v < f` on `t`. Here `s` is the simplex
(`convex_stdSimplex`, `isCompact_stdSimplex`) and `t` a subspace `L` (`L.convex`, and
`L.closed_of_finiteDimensional`: a subspace of `ι → ℝ` is closed). -/
example {ι : Type} [Fintype ι] (L : Submodule ℝ (ι → ℝ))
    (hd : Disjoint (stdSimplex ℝ ι) (L : Set (ι → ℝ))) (G : Prop)
    (hG : ∀ (f : StrongDual ℝ (ι → ℝ)) (u v : ℝ), (∀ a ∈ stdSimplex ℝ ι, f a < u) → u < v →
      (∀ b ∈ (L : Set (ι → ℝ)), v < f b) → G) : G := by
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _) L.convex L.closed_of_finiteDimensional hd
  exact hG f u v hfu huv hfv

/-! ### R34. `L.zero_mem`, then `simpa using h0` · `0 ∈ L`, and `f 0` simplifies to `0` -/
example {ι : Type} (f : StrongDual ℝ (ι → ℝ)) (L : Submodule ℝ (ι → ℝ)) (v : ℝ)
    (hfv : ∀ b ∈ L, v < f b) : v < 0 := by
  have h0 := hfv 0 L.zero_mem
  simpa using h0

/-! ### R35. `single_mem_stdSimplex ℝ j` · the unit vector `Pi.single j 1` is in the simplex -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (f : StrongDual ℝ (ι → ℝ)) (u : ℝ)
    (hfu : ∀ a ∈ stdSimplex ℝ ι, f a < u) (j : ι) (G : Prop) (hG : f (Pi.single j 1) < u → G) :
    G := by
  have hj := hfu _ (single_mem_stdSimplex ℝ j)
  exact hG hj

/-! ### R36. `LinearMap.mem_range_self g t` · `g t ∈ LinearMap.range g` -/
example (g : ℝ →ₗ[ℝ] (Bool → ℝ)) (t : ℝ) : g t ∈ LinearMap.range g := by
  exact LinearMap.mem_range_self g t

/-! ### R37. `refine ⟨fun x => e, fun x => ?_, ?_⟩` · goal `∃ w, A w ∧ B w` → two goals
The witness is a function, given by a formula; the two `?_` are the parts of the `∧` (which the
`def` `PosWeights` hides). The goals show the witness as `(fun x => e) x`. -/
example {ι : Type} [Fintype ι] (a : ι → ℝ) (b t : ℝ) (h1 : ∀ x, 0 < a x / b)
    (h2 : ∑ x, a x / b = t) : ∃ w : ι → ℝ, PosWeights w t := by
  refine ⟨fun x => a x / b, fun x => ?_, ?_⟩
  · exact h1 x
  · exact h2

/-! ### R38. `div_pos_of_neg_of_neg` · `a < 0 → b < 0 → 0 < a / b` -/
example (a b : ℝ) (ha : a < 0) (hb : b < 0) : 0 < a / b := by
  exact div_pos_of_neg_of_neg ha hb

/-! ### R39. `field_simp` · goal: applies `(fun x => e) x`, moves `/ b` to the end of each term
With no `b ≠ 0` in the context it cannot clear `/ b`; it still tidies the goal. -/
example {k : ℕ} (a c : Fin k → ℝ) (b p : ℝ) (P : ℝ → ℝ → Prop)
    (h : P p (∑ x, a x * c x / b)) : P p (∑ x, (fun x => a x / b) x * c x) := by
  field_simp
  exact h

/-! ### R40. `rw [← Finset.sum_div]` · goal: `∑ x, f x / b` → `(∑ x, f x) / b` -/
example {k : ℕ} (f : Fin k → ℝ) (b : ℝ) (P : ℝ → Prop) (h : P ((∑ x, f x) / b)) :
    P (∑ x, f x / b) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R41. `rw [eq_div_iff hb]` · goal `c = a / b` → `c * b = a`, when `hb : b ≠ 0`
`(h : b < 0).ne : b ≠ 0` gives the side condition. -/
example (a b c : ℝ) (hb : b < 0) (h : c * b = a) : c = a / b := by
  rw [eq_div_iff hb.ne]
  exact h

/-! ### R42. `simp only [mul_comm (F _)]` · goal: every `F x * y` → `y * F x`
`mul_comm (F _)` is `mul_comm` with its first factor fixed to a value of `F`, so only those
products turn around. -/
example {k : ℕ} (F c : Fin k → ℝ) (P : ℝ → Prop) (h : P (∑ x, c x * F x)) :
    P (∑ x, F x * c x) := by
  simp only [mul_comm (F _)]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Linearity of `swing`'s formula, coordinate by coordinate: R13, R14, R15 -/
example (k : Bool → ℝ) (s t : ℝ) :
    (fun o : Option Bool => o.elim (-(s + t)) (fun b => k b * (s + t))) =
      (fun o => o.elim (-s) (fun b => k b * s)) + fun o => o.elim (-t) (fun b => k b * t) := by
  funext o
  cases o
  all_goals simp [mul_add]
  ring

/-! ### W2. The mirror image of milestone 4: bounded above on a subspace → 0: R23, R26–R28 -/
example {ι : Type} (f : StrongDual ℝ (ι → ℝ)) (L : Submodule ℝ (ι → ℝ)) (w : ℝ)
    (h : ∀ b ∈ L, f b < w) : ∀ b ∈ L, f b = 0 := by
  intro b hb
  by_contra hne
  have hlt := h (((w + 1) / f b) • b) (L.smul_mem _ hb)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
  linarith

/-! ### W3. Solving `-(p * b) + ∑ c * a = 0` for `p`, with `b < 0`: R39–R42, R11 -/
example (a c : Fin 3 → ℝ) (b p : ℝ) (hb : b < 0) (h : -(p * b) + ∑ x, c x * a x = 0) :
    p = ∑ x, (fun x => a x / b) x * c x := by
  field_simp
  rw [← Finset.sum_div, eq_div_iff hb.ne]
  simp only [mul_comm (a _)]
  linarith

end H169Guide
