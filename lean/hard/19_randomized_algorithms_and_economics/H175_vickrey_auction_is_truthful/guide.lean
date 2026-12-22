/- Guide for H175 (Vickrey auction with n bidders).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Entries that act on a hypothesis use a goal `G : Prop`, which does not change, and a `g` to finish.
Part W: worked combinations on objects that are NOT the exercise's (sums, shops, a late fee).
Assumed: Lean basics.
-/
import Mathlib

namespace H175Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding, maxima over a set, and updated functions -/

/-- The guide's own definition: the smaller of two numbers, plus one. -/
def bump (a c : ℕ) : ℕ := min a c + 1

/-! ### R1. `unfold D` · goal: the name `D` → its body -/
example (a c : ℕ) (P : ℕ → Prop) (h : P (min a c + 1)) : P (bump a c) := by
  unfold bump
  exact h

/-! ### R2. `apply Finset.sup_congr rfl` · goal: equal maxima → equal functions on the set -/
example {ι : Type} (s : Finset ι) (f g : ι → ℕ) (h : ∀ x ∈ s, f x = g x) : s.sup f = s.sup g := by
  apply Finset.sup_congr rfl
  exact h

/-! ### R3. `intro j hj` · goal and context: names the variable of a `∀` and its hypothesis -/
example {ι : Type} (A B : ι → Prop) (h : ∀ j, A j → B j) : ∀ j, A j → B j := by
  intro j hj
  exact h j hj

/-! ### R4. `Finset.ne_of_mem_erase hj` · context: `j ∈ s.erase i` gives `j ≠ i` -/
example {ι : Type} [DecidableEq ι] (s : Finset ι) (i j : ι) (G : Prop) (hj : j ∈ s.erase i)
    (g : j ≠ i → G) : G := by
  have hne := Finset.ne_of_mem_erase hj
  exact g hne

/-! ### R5. `rw [Function.update_of_ne hne]` · goal: an update elsewhere is invisible at `j` -/
example {ι : Type} [DecidableEq ι] (f : ι → ℕ) (i j : ι) (x : ℕ) (P : ℕ → Prop) (hne : j ≠ i)
    (h : P (f j)) : P (Function.update f i x j) := by
  rw [Function.update_of_ne hne]
  exact h

/-! ### R6. `rw [Function.update_self]` · goal: the updated function at `i` → the new value -/
example {ι : Type} [DecidableEq ι] (f : ι → ℕ) (i : ι) (x : ℕ) (P : ℕ → Prop) (h : P x) :
    P (Function.update f i x i) := by
  rw [Function.update_self]
  exact h

/-! ## Comparing two statements of the same shape -/

/-! ### R7. `refine and_congr ?_ ?_` · goal list: `↔` between two `∧` → one `↔` per part -/
example (A B C D : Prop) (h1 : A ↔ C) (h2 : B ↔ D) : A ∧ B ↔ C ∧ D := by
  refine and_congr ?_ ?_
  exacts [h1, h2]

/-! ### R8. `refine forall₂_congr fun j hj => ?_` · goal and context: `↔` under a `∀ j` and a hypothesis -/
example {ι : Type} (A B C : ι → Prop) (h : ∀ j, A j → (B j ↔ C j)) :
    (∀ j, A j → B j) ↔ ∀ j, A j → C j := by
  refine forall₂_congr fun j hj => ?_
  exact h j hj

/-! ### R9. `hj.ne`, `hj.ne'` · context: `<` gives `≠`, in the direction you need -/
example {n : ℕ} (i j : Fin n) (G : Prop) (hj : j < i) (g : j ≠ i → i ≠ j → G) : G := by
  have h1 := hj.ne
  have h2 := hj.ne'
  exact g h1 h2

/-! ## Contradiction, and bounds on a maximum -/

/-! ### R10. `by_contra hc` · goal and context: the negated goal becomes `hc`, the goal `False` -/
example (a c : ℕ) (h : ¬ a ≤ c → False) : a ≤ c := by
  by_contra hc
  exact h hc

/-! ### R11. `apply h` with `h : ¬A` · goal: `False` → `A` -/
example (A : Prop) (h : ¬A) (ha : A) : False := by
  apply h
  exact ha

/-! ### R12. `rw [e]`, `rw [e] at h` with `e : A ↔ B` · goal or context: `A` → `B` -/
example (A B : Prop) (e : A ↔ B) (hb : B) : A := by
  rw [e]
  exact hb

example (A B G : Prop) (e : A ↔ B) (h : A) (g : B → G) : G := by
  rw [e] at h
  exact g h

/-! ### R13. `Finset.le_sup hj` · context: one value is at most the maximum -/
example {ι : Type} (s : Finset ι) (f : ι → ℕ) (j : ι) (G : Prop) (hj : j ∈ s)
    (g : f j ≤ s.sup f → G) : G := by
  have hle : f j ≤ s.sup f := Finset.le_sup hj
  exact g hle

/-! ### R14. `Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩` · context: a membership from `j ≠ i` -/
example {n : ℕ} (i j : Fin n) (G : Prop) (hj : j ≠ i) (g : j ∈ Finset.univ.erase i → G) : G := by
  have hmem := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  exact g hmem

/-! ### R15. `omega` · closes linear arithmetic over `ℕ`, `ℤ`, `Fin n`, casts `ℕ → ℤ` included -/
example (a c p : ℕ) (hc : ¬ a ≤ p) (hle : c ≤ p) : c < a := by
  omega

example (a p : ℕ) (h1 : a ≤ p) : (a : ℤ) - p ≤ 0 := by
  omega

example {n : ℕ} (i j : Fin n) (hj : j < i) (hle : i ≤ j) : False := by
  omega

/-! ### R16. `refine ⟨fun j hj => ?_, fun j hj => ?_⟩` · goal list: `∧` of two `∀`, variables named -/
example {ι : Type} (A B C D : ι → Prop) (h1 : ∀ j, A j → B j) (h2 : ∀ j, C j → D j) :
    (∀ j, A j → B j) ∧ ∀ j, C j → D j := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  exacts [h1 j hj, h2 j hj]

/-! ### R17. `h.le` · context: `<` gives `≤` -/
example (a c : ℕ) (G : Prop) (h : a < c) (g : a ≤ c → G) : G := by
  have hle := h.le
  exact g hle

/-! ### R18. `obtain ⟨h1, h2⟩ := h` · context: an `∧`, or an `∃`, is taken apart -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

example {ι : Type} (A B : ι → Prop) (G : Prop) (h : ∃ w, A w ∧ B w) (g : ∀ w, A w → B w → G) : G := by
  obtain ⟨w, h1, h2⟩ := h
  exact g w h1 h2

/-! ### R19. `apply Finset.sup_le` · goal: maximum ≤ `c` → every value ≤ `c` -/
example {ι : Type} (s : Finset ι) (f : ι → ℕ) (c : ℕ) (h : ∀ x ∈ s, f x ≤ c) : s.sup f ≤ c := by
  apply Finset.sup_le
  exact h

/-! ### R20. `rcases lt_or_gt_of_ne hne with hlt | hgt` · goal list: `j ≠ i` → two cases -/
example {n : ℕ} (i j : Fin n) (G : Prop) (hne : j ≠ i) (g1 : j < i → G) (g2 : i < j → G) : G := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  exacts [g1 hlt, g2 hgt]

/-! ## Splitting `if`s -/

/-! ### R21. `split_ifs with hp hq hq` · goal list: two `if`s → four goals, no `if` left -/
example (p q : Prop) [Decidable p] [Decidable q] (s t : ℤ) (h1 : p → q → s ≤ t) (h2 : p → ¬q → s ≤ 0)
    (h3 : ¬p → q → 0 ≤ t) : (if p then s else 0) ≤ if q then t else 0 := by
  split_ifs with hp hq hq
  exacts [h1 hp hq, h2 hp hq, h3 hp hq, le_rfl]

/-! ## Choosing an element of a finite set -/

/-! ### R22. `Finset.exists_max_image s f hs` · context: an element where `f` is largest -/
example {ι : Type} (s : Finset ι) (f : ι → ℕ) (G : Prop) (hs : s.Nonempty)
    (g : ∀ m ∈ s, (∀ x' ∈ s, f x' ≤ f m) → G) : G := by
  obtain ⟨m, hms, hm⟩ := Finset.exists_max_image s f hs
  exact g m hms hm

/-! ### R23. `Finset.exists_min_image s id hs` · context: the smallest element of `s` -/
example {n : ℕ} (s : Finset (Fin n)) (G : Prop) (hs : s.Nonempty)
    (g : ∀ w ∈ s, (∀ x' ∈ s, w ≤ x') → G) : G := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image s id hs
  exact g w hw hmin

/-! ### R24. `Finset.mem_filter` · membership in `s.filter p` ↔ `x ∈ s ∧ p x`; `.mpr` builds, `.mp` reads -/
example {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (x : ι) (G : Prop) (hx : x ∈ s)
    (hp : p x) (g : x ∈ s.filter p → G) : G := by
  have hmem := Finset.mem_filter.mpr ⟨hx, hp⟩
  exact g hmem

example {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (x : ι) (G : Prop)
    (hw : x ∈ s.filter p) (g : p x → G) : G := by
  have h1 := (Finset.mem_filter.mp hw).2
  exact g h1

/-! ## Exactly one -/

/-! ### R25. `refine ⟨w, hw, ?_⟩` on `∃!` · goal: only uniqueness is left -/
example {ι : Type} (A : ι → Prop) (w : ι) (hw : A w) (h : ∀ y, A y → y = w) : ∃! i, A i := by
  refine ⟨w, hw, ?_⟩
  exact h

/-! ### R26. `rcases lt_trichotomy y w with h | h | h` · goal list: `<`, `=`, `>` -/
example {n : ℕ} (y w : Fin n) (G : Prop) (g1 : y < w → G) (g2 : y = w → G) (g3 : w < y → G) : G := by
  rcases lt_trichotomy y w with h | h | h
  exacts [g1 h, g2 h, g3 h]

/-- The guide's own definition with two parts: `c` lies between all of `f` and all of `g`. -/
def Separates {ι : Type} (f g : ι → ℕ) (c : ℕ) : Prop := (∀ j, f j < c) ∧ ∀ j, c ≤ g j

/-! ### R27. `h.1 j`, `h.2 j` · context: use one part of a defined `∧` at a value; no `unfold` needed -/
example {ι : Type} (f g : ι → ℕ) (c : ℕ) (j : ι) (G : Prop) (h : Separates f g c)
    (k : f j < c → c ≤ g j → G) : G := by
  have h1 := h.1 j
  have h2 := h.2 j
  exact k h1 h2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A sum over "everyone but `i`" ignores a change at `i`: R3, R4, R5 -/
example {n : ℕ} (f : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    ∑ j ∈ Finset.univ.erase i, Function.update f i x j = ∑ j ∈ Finset.univ.erase i, f j := by
  apply Finset.sum_congr rfl
  intro j hj
  have hne := Finset.ne_of_mem_erase hj
  rw [Function.update_of_ne hne]

/-! ### W2. From a failed `∀` to a large maximum: R10, R11, R3, R13, R15 -/
example {ι : Type} (s : Finset ι) (f : ι → ℕ) (c : ℕ) (h : ¬ ∀ j ∈ s, f j ≤ c) : c < s.sup f := by
  by_contra hc
  apply h
  intro j hj
  have hle : f j ≤ s.sup f := Finset.le_sup hj
  omega

/-! ### W3. An `if` with a cast subtraction: R21, R15. A late fee `c` is taken off a deposit `a`. -/
example (late : Prop) [Decidable late] (a c : ℕ) (hfee : late → c ≤ a) :
    0 ≤ if late then (a : ℤ) - c else a := by
  split_ifs with hl
  have h1 := hfee hl
  omega
  omega

/-! ### W4. Exactly one nearest shop, if all distances `d` differ: R22's twin for minima, R25, R3, R15 -/
example {n : ℕ} [NeZero n] (d : Fin n → ℕ) (hd : ∀ i j, d i = d j → i = j) :
    ∃! i, ∀ j, d i ≤ d j := by
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image Finset.univ d ⟨0, Finset.mem_univ 0⟩
  refine ⟨w, fun j => hw j (Finset.mem_univ j), ?_⟩
  intro y hy
  have h1 := hy w
  have h2 := hw y (Finset.mem_univ y)
  exact hd y w (by omega)

end H175Guide
