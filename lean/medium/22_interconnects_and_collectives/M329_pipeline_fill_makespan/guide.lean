/- Guide for M329 (Pipeline fill: m microbatches on p stages need m + p − 1 cycles).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` and `Q` stand for "the rest of your goal": the step changes only the part shown. A hypothesis `h`
in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (pigeons in holes, a bus
timetable with departures at least 2 minutes apart).
Assumed: Lean basics.
-/
import Mathlib

namespace M329Guide

/-! # Part R · Reference entries -/

/-! ## Proof by contradiction and pigeonhole -/

/-! ### R1. `by_contra! h` · goal `∃ i < n, c ≤ f i` → `False`; context gains the negation, pushed
`!` pushes the `¬` inside: `¬ ∃ i < n, c ≤ f i` arrives as `∀ i < n, f i < c`. -/
example (n c : ℕ) (f : ℕ → ℕ) (hf : (∀ i < n, f i < c) → False) : ∃ i < n, c ≤ f i := by
  by_contra! h
  exact hf h

/-! ### R2. `Finset.card_le_card_of_injOn f hmaps hinj` · context gains `s.card ≤ t.card`
If `f` maps the finite set `s` into `t` (`hmaps`) and is injective on `s` (`hinj`), then `s` has at
most as many elements as `t`: the pigeonhole principle. Name the target with `(t := …)`. -/
example (n c : ℕ) (f : ℕ → ℕ) (hmaps : Set.MapsTo f ↑(Finset.range n) ↑(Finset.range c))
    (hinj : Set.InjOn f ↑(Finset.range n)) (G : Prop) (h : n ≤ c → G) : G := by
  have hc := Finset.card_le_card_of_injOn (t := Finset.range c) f hmaps hinj
  simp at hc
  exact h hc

/-! ### R3. Proving `Set.MapsTo f ↑(Finset.range n) ↑(Finset.range c)`: `intro`, then `simp at hi ⊢`
`Set.MapsTo f s t` unfolds to `∀ ⦃i⦄, i ∈ s → f i ∈ t`, so `intro` works on it. `simp` rewrites
membership in a range to `<`: `Finset.coe_range` turns `↑(Finset.range n)` into `Set.Iio n`, then
`Set.mem_Iio` (`simp?` prints these two). -/
example (n c : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < c) :
    Set.MapsTo f ↑(Finset.range n) ↑(Finset.range c) := by
  intro i hi
  simp at hi ⊢
  exact h i hi

/-! ### R4. `Finset.card_range` · `(Finset.range n).card = n`; `simp at hc` uses it by itself -/
example (n c : ℕ) (hc : (Finset.range n).card ≤ (Finset.range c).card) : n ≤ c := by
  rw [Finset.card_range, Finset.card_range] at hc
  exact hc

/-! ## Facts with their own proof, and structures -/

/-! ### R5. `obtain ⟨i, hi, hq⟩ : ∃ i < n, Q i := by …` · goal list: first prove the `∃`; then the
context gains `i`, `hi : i < n`, `hq : Q i` for the rest of the proof -/
example (n : ℕ) (Q : ℕ → Prop) (q : ∀ i, Q i) (G : Prop) (h : ∀ i, i < n → Q i → G) (hn : 0 < n) :
    G := by
  obtain ⟨i, hi, hq⟩ : ∃ i < n, Q i := ⟨0, hn, q 0⟩
  exact h i hi hq

/-- A bus timetable for `n` departures `d 0, d 1, …`: consecutive departures are at least 2
minutes apart, and the first one leaves no earlier than minute 1. -/
structure Timetable (n : ℕ) (d : ℕ → ℕ) : Prop where
  gap : ∀ i, i + 1 < n → d i + 2 ≤ d (i + 1)
  first : 1 ≤ d 0

/-! ### R6. A field of a structure hypothesis: `hd.gap i hi` · context gains that field's fact
`hd : Timetable n d` bundles both fields; `hd.gap` is the first one, applied like a function. -/
example (n : ℕ) (d : ℕ → ℕ) (hd : Timetable n d) (i : ℕ) (hi : i + 1 < n) (G : Prop)
    (h : d i + 2 ≤ d (i + 1) → G) : G := by
  have h1 := hd.gap i hi
  exact h h1

/-! ## Induction and arithmetic -/

/-! ### R7. `induction i with | zero => … | succ j ih => …` · goal list: the case `0` and the step
A hypothesis about `i` (`hi : i < n`) is carried into both cases, and the induction hypothesis `ih`
gets it as a premise: `ih : j < n → Q j`. -/
example (n : ℕ) (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ j, Q j → Q (j + 1)) (i : ℕ) (hi : i < n) :
    Q i := by
  induction i with
  | zero => ?_
  | succ j ih => ?_
  · exact h0
  · exact hs j (ih (by omega))

/-! ### R8. `omega` · closes linear arithmetic over `ℕ` and `ℤ` from the hypotheses
It knows that `ℕ` subtraction stops at 0 (`2 - 5 = 0`). Applications such as `d i` are unknowns to it:
unfold a definition first (R12). -/
example (a b c : ℕ) (h1 : a + 2 ≤ b) (h2 : c - 1 ≤ a) (hc : 1 ≤ c) : c + 1 ≤ b := by
  omega

/-! ### R9. `refine ⟨i, hi, j, ?_, ?_⟩` · goal `∃ i < n, ∃ j < q, Q i j` → the bound `j < q` and `Q i j`
`∃ i < n, R` means `∃ i, i < n ∧ R`, so the pattern lists the witness, then the bound. -/
example (n q : ℕ) (Q : ℕ → ℕ → Prop) (hn : 0 < n) (hq : 2 ≤ q) (h : Q 0 (q - 1)) :
    ∃ i < n, ∃ j < q, Q i j := by
  refine ⟨0, hn, q - 1, ?_, ?_⟩
  · omega
  · exact h

/-! ## Proving a structure and an injectivity -/

/-! ### R10. `refine ⟨⟨?_, ?_⟩, ?_⟩` · goal `S ∧ B`, `S` a structure with two fields → three goals
A structure is built like a pair: `⟨?_, ?_⟩` asks for its fields in order. -/
example (n : ℕ) (d : ℕ → ℕ) (B : Prop) (hg : ∀ i, i + 1 < n → d i + 2 ≤ d (i + 1)) (hf : 1 ≤ d 0)
    (hb : B) : Timetable n d ∧ B := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hg
  · exact hf
  · exact hb

/-! ### R11. Proving `Set.InjOn f s`: `intro a ha b hb hab` · goal → `a = b`
`Set.InjOn f s` unfolds to `∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → f a = f b → a = b`. -/
example (s : Set ℕ) (f : ℕ → ℕ) (h : ∀ a b, f a = f b → a = b) : Set.InjOn f s := by
  intro a ha b hb hab
  exact h a b hab

/-! ### R12. `simp only [D] at h ⊢` · unfold the definition `D` in `h` and in the goal
`at h ⊢` names the places: hypothesis `h` and the goal. `(fun i => …) a` is evaluated on the way. -/
def D (i : ℕ) : ℕ := 3 * i
example (a b : ℕ) (h : (fun i => D i) a = (fun i => D i) b) : D a = D b := by
  simp only [D] at h ⊢
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Five pigeons, four holes: R3, R2 (with R4 inside `simp`); `simp at hc` sees `5 ≤ 4` is false -/
example (f : ℕ → ℕ) (hinj : Set.InjOn f ↑(Finset.range 5)) (h : ∀ i < 5, f i < 4) : False := by
  have hmaps : Set.MapsTo f ↑(Finset.range 5) ↑(Finset.range 4) := by
    intro i hi
    simp at hi ⊢
    exact h i hi
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  simp at hc

/-! ### W2. Gaps add up along the timetable: R7 with R6 and R8 -/
example (n : ℕ) (d : ℕ → ℕ) (hd : Timetable n d) : ∀ i, i < n → d 0 + 2 * i ≤ d i := by
  intro i hi
  induction i with
  | zero => simp
  | succ j ih =>
    have h1 := hd.gap j hi
    have h2 := ih (by omega)
    omega

/-! ### W3. The timetable `d i = 2 * i + 1` is valid: R10; R12 and R8 for `gap`, `simp` for `first`, R11, R12, R8 for injectivity -/
def odd (i : ℕ) : ℕ := 2 * i + 1
example (n : ℕ) : Timetable n odd ∧ Set.InjOn odd ↑(Finset.range n) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i _
    simp only [odd]
    omega
  · simp [odd]
  · intro a _ b _ hab
    simp only [odd] at hab
    omega

end M329Guide
