/- Guide for M276 (Intervals on the line have VC dimension 2).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P`, `Q`, `R` stand for "the rest of your goal": the step changes only the part shown inside them. A
hypothesis `h` or `g` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (half-lines instead of intervals,
the one-point set `{5}` and the pair `{2, 5}` instead of `{0, 1}`, a finset of naturals).
Assumed: Lean basics (E001–E033), `linarith` (E035), `norm_num` (E036), `by_contra` (E065).
-/
import Mathlib

namespace M276Guide

/-! # Part R · Reference entries -/

/-- `AllSub S P`: every subset `T` of `S` has the property `P`. -/
def AllSub (S : Finset ℝ) (P : Finset ℝ → Prop) : Prop :=
  ∀ T ⊆ S, P T

/-- `rays`: the half-lines `[a, ∞)`, each written as the predicate `fun x => a ≤ x`. -/
def rays : Set (ℝ → Prop) :=
  {c | ∃ a : ℝ, c = fun x => a ≤ x}

/-! ## Cutting out every subset: four cases, four intervals -/

/-! ### R1. `intro T hT` · goal `∀ T ⊆ S, P T` → context gains `T` and `hT : T ⊆ S`
`∀ T ⊆ S, P T` means `∀ T, T ⊆ S → P T`, so `intro` takes two names. It works even when the
`∀` hides behind a defined name such as `AllSub S P`: `intro` unfolds the name by itself. -/
example (S : Finset ℝ) (P : Finset ℝ → Prop) (h : ∀ T ⊆ S, P T) : AllSub S P := by
  intro T hT
  exact h T hT

/-! ### R2. `by_cases h : a ∈ T` · goal list: one goal → two, with `h : a ∈ T` and `h : a ∉ T` -/
example (a : ℝ) (T : Finset ℝ) (G : Prop) (g1 : a ∈ T → G) (g2 : a ∉ T → G) : G := by
  by_cases h : a ∈ T
  · exact g1 h
  · exact g2 h

/-! ### R3. `refine ⟨fun x => 2 ≤ x, ⟨2, rfl⟩, ?_⟩` · goal `∃ c ∈ rays, Q c` → `Q fun x => 2 ≤ x`
`∃ c ∈ C, Q c` means `∃ c, c ∈ C ∧ Q c`: give the witness, a proof that it lies in `C`, and `?_`.
Membership in a set written `{c | ∃ a, c = …}` is proved by the anonymous constructor: `⟨2, rfl⟩`
says "take `a := 2`; then `c = fun x => 2 ≤ x` holds by `rfl`". -/
example (Q : (ℝ → Prop) → Prop) (h : Q fun x => 2 ≤ x) : ∃ c ∈ rays, Q c := by
  refine ⟨fun x => 2 ≤ x, ⟨2, rfl⟩, ?_⟩
  exact h

/-! ### R4. `simp` · goal `∀ x ∈ {p, q}, R x` → `R p ∧ R q`
`simp` checks a bounded `∀` over a literal finset point by point, and applies `(fun x => …) p`. -/
example (T : Finset ℝ) (h : (3 ≤ (2 : ℝ) ↔ 2 ∈ T) ∧ (3 ≤ (5 : ℝ) ↔ 5 ∈ T)) :
    ∀ x ∈ ({2, 5} : Finset ℝ), ((fun x => 3 ≤ x) x ↔ x ∈ T) := by
  simp
  exact h

/-! ### R5. `norm_num [h2, h5]` · closes the point-by-point check, given the membership facts
`h2`, `h5` settle the right sides `2 ∈ T`, `5 ∈ T`; `norm_num` settles numeral comparisons such as
`3 ≤ 2`. -/
example (T : Finset ℝ) (h2 : (2 : ℝ) ∉ T) (h5 : (5 : ℝ) ∈ T) :
    ∀ x ∈ ({2, 5} : Finset ℝ), ((fun x => 3 ≤ x) x ↔ x ∈ T) := by
  norm_num [h2, h5]

/-! Plain `simp [h2, h5]` instead gets as far as `2 < 3 ∧ 3 ≤ 5` and stops: it leaves comparisons
of numerals over `ℝ` such as `2 < 3` open. `norm_num` finishes them. -/
example (T : Finset ℝ) (h2 : (2 : ℝ) ∉ T) (h5 : (5 : ℝ) ∈ T) :
    ∀ x ∈ ({2, 5} : Finset ℝ), ((fun x => 3 ≤ x) x ↔ x ∈ T) := by
  simp [h2, h5]
  norm_num

/-! ## No set of three points is shattered -/

/-! ### R6. `by_contra hc` · goal `G` → `False`, context gains `hc : ¬G` -/
example (n : ℕ) (h : ¬n ≤ 2 → False) : n ≤ 2 := by
  by_contra hc
  exact h hc

/-! ### R7. `Finset.card_pos` · `0 < s.card ↔ s.Nonempty`; context gains `hne : s.Nonempty`
`.mp` reads the `↔` left to right. `omega` proves `0 < s.card` from `hc : ¬s.card ≤ 2`. -/
example (s : Finset ℝ) (hc : ¬s.card ≤ 2) (G : Prop) (g : s.Nonempty → G) : G := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  exact g hne

/-! ### R8. `Finset.min'_mem s hne`, `Finset.max'_mem s hne` · context gains: the min and the max lie in `s`
`s.min' hne` and `s.max' hne` are the smallest and largest element of a nonempty finset `s`. -/
example (s : Finset ℝ) (hne : s.Nonempty) (G : Prop)
    (g : s.min' hne ∈ s → s.max' hne ∈ s → G) : G := by
  have hm := Finset.min'_mem s hne
  have hM := Finset.max'_mem s hne
  exact g hm hM

/-! ### R9. `Finset.min'_le s b hb`, `Finset.le_max' s b hb` · context gains `s.min' ⋯ ≤ b`, `b ≤ s.max' ⋯`
The `⋯` is the proof `hne`; Lean hides it. It is the same min and max as in R8. -/
example (s : Finset ℝ) (hne : s.Nonempty) (b : ℝ) (hb : b ∈ s) (G : Prop)
    (g : s.min' hne ≤ b → b ≤ s.max' hne → G) : G := by
  have h1 := Finset.min'_le s b hb
  have h2 := Finset.le_max' s b hb
  exact g h1 h2

/-! ### R10. `rw [Finset.card_erase_of_mem ha]` · goal: `(s.erase a).card` → `s.card - 1`
`s.erase a` is `s` without `a`. `Finset.card_erase_of_mem : a ∈ s → (s.erase a).card = s.card - 1`.
`omega` cannot see inside `(s.erase a).card`, so rewrite first. -/
example (s : Finset ℝ) (a : ℝ) (ha : a ∈ s) (P : ℕ → Prop) (h : P (s.card - 1)) :
    P (s.erase a).card := by
  rw [Finset.card_erase_of_mem ha]
  exact h

/-! ### R11. `obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hs a` · context gains `b ∈ s`, `b ≠ a`
`Finset.exists_mem_ne : 1 < s.card → ∀ a, ∃ b ∈ s, b ≠ a`: two or more elements, so one of them is
not `a`. -/
example (s : Finset ℝ) (hs : 1 < s.card) (a : ℝ) (G : Prop) (g : ∀ b ∈ s, b ≠ a → G) : G := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hs a
  exact g b hb hba

/-! ### R12. `rw [Finset.mem_erase] at hb` · context: `hb : b ∈ s.erase a` → `hb : b ≠ a ∧ b ∈ s` -/
example (s : Finset ℝ) (a b : ℝ) (hb : b ∈ s.erase a) (G : Prop) (g : b ≠ a ∧ b ∈ s → G) : G := by
  rw [Finset.mem_erase] at hb
  exact g hb

/-! ### R13. `rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]` · goal `{a, b} ⊆ s` → `a ∈ s ∧ b ∈ s` -/
example (s : Finset ℝ) (a b : ℝ) (h : a ∈ s ∧ b ∈ s) : {a, b} ⊆ s := by
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact h

/-! ### R14. `obtain ⟨c, ⟨a, rfl⟩, hc⟩ := h` · context: `h : ∃ c ∈ rays, Q c` → `a : ℝ`, `hc : Q fun x => a ≤ x`
The pattern `rfl` uses the equation `c = fun x => a ≤ x` to replace `c` everywhere, so `c` itself
disappears. -/
example (Q : (ℝ → Prop) → Prop) (h : ∃ c ∈ rays, Q c) (G : Prop)
    (g : ∀ a : ℝ, (Q fun x => a ≤ x) → G) : G := by
  obtain ⟨c, ⟨a, rfl⟩, hc⟩ := h
  exact g a hc

/-! ### R15. `(hc b hb).mpr hbT` · context gains `R b` from `hc : ∀ x ∈ s, (R x ↔ x ∈ T)`
`hc b hb` is the `↔` at the point `b`; `.mpr` goes right to left (`b ∈ T` gives `R b`), `.mp`
left to right. -/
example (R : ℝ → Prop) (s T : Finset ℝ) (hc : ∀ x ∈ s, (R x ↔ x ∈ T)) (b : ℝ) (hb : b ∈ s)
    (hbT : b ∈ T) (G : Prop) (g : R b → G) : G := by
  have h := (hc b hb).mpr hbT
  exact g h

/-! ### R16. `by simp` · proves `p ∈ {p, q}` (also `q ∈ {p, q}`) on the spot -/
example (p q : ℝ) (G : Prop) (g : p ∈ ({p, q} : Finset ℝ) → G) : G := by
  have h : p ∈ ({p, q} : Finset ℝ) := by simp
  exact g h

/-! ### R17. `h1.1`, `linarith` · work through `(fun x => …) a` without simplifying it first
`h1 : (fun x => lo ≤ x ∧ x ≤ 7) a` means `lo ≤ a ∧ a ≤ 7`: `h1.1` is `lo ≤ a`. `linarith` also
reads a goal `(fun x => lo ≤ x) b` as `lo ≤ b`. -/
example (lo a b : ℝ) (ha : lo ≤ a ∧ a ≤ 7) (hab : a ≤ b) : (fun x => lo ≤ x) b := by
  have h1 : (fun x => lo ≤ x ∧ x ≤ 7) a := ha
  have h := h1.1
  linarith

/-! ### R18. `simp [hbp, hbq] at h` · closes the goal: `h : b ∈ {p, q}` becomes `b = p ∨ b = q`, then `False` -/
example (b p q : ℝ) (hbp : b ≠ p) (hbq : b ≠ q) (h : b ∈ ({p, q} : Finset ℝ)) : False := by
  simp [hbp, hbq] at h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Half-lines cut out both subsets of `{5}`: R1, R2, then R3 and R5 in each case.
For `T = ∅` the half-line must start to the right of 5. -/
example : ∀ T ⊆ ({5} : Finset ℝ), ∃ c ∈ rays, ∀ x ∈ ({5} : Finset ℝ), (c x ↔ x ∈ T) := by
  intro T _
  by_cases h : (5 : ℝ) ∈ T
  · refine ⟨fun x => 5 ≤ x, ⟨5, rfl⟩, ?_⟩
    norm_num [h]
  · refine ⟨fun x => 6 ≤ x, ⟨6, rfl⟩, ?_⟩
    norm_num [h]

/-! ### W2. Half-lines do not cut out `{2}` from `{2, 5}`: R14, R15 with R16, R17.
A half-line that holds 2 holds 5 too, so 5 would be in `{2}`. -/
example : ¬∀ T ⊆ ({2, 5} : Finset ℝ), ∃ c ∈ rays, ∀ x ∈ ({2, 5} : Finset ℝ), (c x ↔ x ∈ T) := by
  intro h
  obtain ⟨c, ⟨a, rfl⟩, hc⟩ := h {2} (by simp)
  have h2 := (hc 2 (by simp)).mpr (by simp)
  have h5 := (hc 5 (by simp)).mp (by linarith)
  simp at h5

/-! ### W3. An element other than `p` and `q`, in a finset of at least 3 naturals: R10, R11, R12 -/
example (s : Finset ℕ) (hs : 3 ≤ s.card) (p q : ℕ) (hp : p ∈ s) : ∃ b ∈ s, b ≠ p ∧ b ≠ q := by
  have hcard : 1 < (s.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨b, hb, hbq⟩ := Finset.exists_mem_ne hcard q
  rw [Finset.mem_erase] at hb
  exact ⟨b, hb.2, hb.1, hbq⟩

end M276Guide
