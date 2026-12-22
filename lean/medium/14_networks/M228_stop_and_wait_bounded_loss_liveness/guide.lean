/- Guide for M228 (Stop-and-wait delivers everything under bounded loss).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Entries that need a concrete state use a toy lift; entries that need a run use a toy rain barrel.
Part W: worked combinations on those toys (NOT the exercise's protocol).
Assumed: Lean basics.
-/
import Mathlib

namespace M228Guide

/-- Toy state: a lift's current floor, and the log of the floors where it stopped. -/
structure Lift where
  floor : ℕ
  log : List ℕ

/-- Toy invariant: the lift stays below the top, and logs at most one stop per floor. -/
def LiftOk (top : ℕ) (e : Lift) : Prop := e.floor ≤ top ∧ e.log.length ≤ e.floor

/-- Toy round: on day `t`, a barrel holding `w` litres gains one litre if it rains. -/
def day (rain : ℕ → Bool) (t w : ℕ) : ℕ := if rain t then w + 1 else w

/-- Toy run: the litres in the barrel after `t` days. -/
def level (rain : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => day rain t (level rain t)

/-- A given toy fact: the barrel never loses water. The entries use only the statement. -/
theorem level_mono {rain : ℕ → Bool} {a b : ℕ} (hab : a ≤ b) : level rain a ≤ level rain b :=
  monotone_nat_of_le_succ (fun t => by simp only [level, day]; split_ifs <;> omega) hab

/-- Toy fairness: among any `K + 1` consecutive days, it rains on at least one. -/
def Wet (K : ℕ) (rain : ℕ → Bool) : Prop := ∀ t, ∃ u, t ≤ u ∧ u ≤ t + K ∧ rain u

/-! # Part R · Reference entries -/

/-! ## Opening one round -/

/-! ### R1. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` → `ha : A`, `hb : B`
It also works when `h` is stated with a definition that unfolds to an `∧`. -/
example (top : ℕ) (e : Lift) (G : Prop) (g : e.floor ≤ top → e.log.length ≤ e.floor → G)
    (h : LiftOk top e) : G := by
  obtain ⟨hf, hl⟩ := h
  exact g hf hl

/-! ### R2. `unfold f` · goal: the name `f` → its body -/
example (rain : ℕ → Bool) (t w : ℕ) (P : ℕ → Prop) (h : P (if rain t then w + 1 else w)) :
    P (day rain t w) := by
  unfold day
  exact h

/-! ### R3. `split`, then `rename_i x hx` · goal: a `match` → one goal per case
`split` leaves the new names unusable (`x✝`, `heq✝`). `rename_i` names the last ones, in order. -/
example {β : Type} (l : List β) (n : ℕ) (a : β) (f : β → β) (P : β → Prop)
    (h0 : l[n]? = none → P a) (h1 : ∀ x, l[n]? = some x → P (f x)) :
    P (match l[n]? with | none => a | some x => f x) := by
  split
  · rename_i hx
    exact h0 hx
  rename_i x hx
  exact h1 x hx

/-! ## Prefixes -/

/-! ### R4. `List.prefix_iff_eq_take` · goal and context: `l₁ <+: l₂` → `l₁ = List.take l₁.length l₂` -/
example {β : Type} (l₁ l₂ l : List β) (g : l₁ = List.take l₁.length l → l₂ = List.take l₂.length l)
    (hp : l₁ <+: l) : l₂ <+: l := by
  rw [List.prefix_iff_eq_take] at hp ⊢
  exact g hp

/-! ### R5. `List.length_append`, `List.length_singleton` · goal: `(l ++ [a]).length` → `l.length + 1` -/
example {β : Type} (l : List β) (a : β) (P : ℕ → Prop) (h : P (l.length + 1)) :
    P (l ++ [a]).length := by
  rw [List.length_append]
  rw [List.length_singleton]
  exact h

/-! ### R6. `List.take_add_one` · goal: `take (n + 1)` → `take n`, then the element at `n` if there is one
`l[n]?` is an `Option`: `some a` if `n < l.length`, else `none`. `Option.toList` is `[a]` or `[]`. -/
example {β : Type} (l : List β) (n : ℕ) (P : List β → Prop)
    (h : P (List.take n l ++ l[n]?.toList)) : P (List.take (n + 1) l) := by
  rw [List.take_add_one]
  exact h

/-! ### R7. `rfl` · closes `l ++ [a] = l ++ (some a).toList`: both sides compute to the same list -/
example {β : Type} (l : List β) (a : β) : l ++ [a] = l ++ (some a).toList := by
  rfl

/-! ## The branches of a round -/

/-! ### R8. `split_ifs with h1 h2 h2` · goal → one goal per combination of the conditions
Give one name per condition, in the order in which the goals meet them. -/
example {β : Type} (A B : Prop) [Decidable A] [Decidable B] (a b c : β) (P : β → Prop)
    (ha : P a) (hb : P b) (hc : P c) : P (if A then (if B then a else b) else c) := by
  split_ifs with h1 h2
  · exact ha
  · exact hb
  · exact hc

/-! When the inner `if` stands in both branches, its name is needed twice. -/
example (A B : Prop) [Decidable A] [Decidable B] (a b c d : ℕ) (P : ℕ → ℕ → Prop)
    (h : P a c ∧ P a d ∧ P b c ∧ P b d) :
    P (if A then a else b) (if B then c else d) := by
  split_ifs with h1 h2 h2
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-! ### R9. `simp only [D, lemmas]` · goal: unfolds `D`, evaluates the fields of a literal, rewrites
`{ floor := a, log := l }.floor` becomes `a`. -/
example (top k : ℕ) (e : Lift) (h : e.floor + 1 ≤ top ∧ e.log.length + 1 ≤ e.floor + 1) :
    LiftOk top { floor := e.floor + 1, log := e.log ++ [k] } := by
  simp only [LiftOk, List.length_append, List.length_singleton]
  exact h

/-! ### R10. `exact ⟨h, by omega, by omega⟩` · closes an `∧`, one part after the other
`omega` proves linear arithmetic over `ℕ` from the hypotheses that are `=`, `≤`, `<` or `¬` of these.
It takes `l.length` for an unknown number. -/
example {β : Type} (A : Prop) (l : List β) (i : ℕ) (h : A) (h1 : i ≤ l.length)
    (h2 : l.length ≤ i + 1) (h3 : ¬l.length = i) : A ∧ i + 1 ≤ l.length ∧ l.length ≤ i + 1 + 1 := by
  exact ⟨h, by omega, by omega⟩

/-! ## Rounds that come later -/

/-! ### R11. `obtain ⟨u, h1, h2, h3⟩ := h t` · context: applies a `∀ … ∃` fact, and names what it gives -/
example (K t : ℕ) (rain : ℕ → Bool) (G : Prop) (g : ∀ u, t ≤ u → u ≤ t + K → rain u = true → G)
    (h : Wet K rain) : G := by
  obtain ⟨u, htu, huK, hr⟩ := h t
  exact g u htu huK hr

/-! ### R12. `have h : f a ≤ f b := mono (by omega)` · context gains `h`
The stated type tells Lean which `a` and `b` are meant, and `by omega` proves `a ≤ b`. -/
example (f : ℕ → ℕ) (mono : ∀ {a b : ℕ}, a ≤ b → f a ≤ f b) (t u K : ℕ) (G : Prop)
    (g : f (u + 1) ≤ f (t + (K + 1)) → G) (huK : u ≤ t + K) : G := by
  have h : f (u + 1) ≤ f (t + (K + 1)) := mono (by omega)
  exact g h

/-! ### R13. `by_cases h : A` · goal → two goals, one with `h : A` and one with `h : ¬A` -/
example (A G : Prop) (h1 : A → G) (h2 : ¬A → G) : G := by
  by_cases h : A
  · exact h1 h
  · exact h2 h

/-! ### R14. `simp [f, h]` · closes a goal by running a definition, when `h` decides its conditions -/
example (rain : ℕ → Bool) (t : ℕ) (hr : rain t = true) :
    level rain (t + 1) = level rain t + 1 := by
  simp [level, day, hr]

/-! It also decides a `match` on `l[n]?`, given `h : n < l.length`. -/
example (l : List ℕ) (n a : ℕ) (h : n < l.length) :
    (match l[n]? with | none => a | some _ => a + 1) = a + 1 := by
  simp [h]

/-! ## Many windows, and the final comparison -/

/-! ### R15. `Nat.add_one_mul` · goal: `(n + 1) * k` → `n * k + k` -/
example (n k : ℕ) (P : ℕ → Prop) (h : P (n * k + k)) : P ((n + 1) * k) := by
  rw [Nat.add_one_mul]
  exact h

/-! ### R16. `List.prefix_of_prefix_length_le h1 h2 ?_` · goal: `l₁ <+: l₂` → compare the lengths
Two prefixes of the same list `l`: the shorter one is a prefix of the longer one. -/
example {β : Type} (l₁ l₂ l : List β) (h1 : l₁ <+: l) (h2 : l₂ <+: l) (h : l₁.length ≤ l₂.length) :
    l₁ <+: l₂ := by
  refine List.prefix_of_prefix_length_le h1 h2 ?_
  exact h

/-! `List.take_prefix n l` proves `List.take n l <+: l`. -/
example {β : Type} (l : List β) (n : ℕ) : List.take n l <+: l := by
  exact List.take_prefix n l

/-! ### R17. `List.length_take` · goal: `(List.take n l).length` → `min n l.length`, which `omega` knows -/
example {β : Type} (l : List β) (n k : ℕ) (h : min n l.length ≤ k) : (List.take n l).length ≤ k := by
  rw [List.length_take]
  omega

/-! # Part W · Worked combinations (the lift and the barrel, not the exercise's protocol) -/

/-! ### W1. A round with an `if` keeps an invariant: R1, R8, then R9 and R10 in each goal -/
example (top : ℕ) (e : Lift) (h : LiftOk top e) :
    LiftOk top (if e.floor < top then { floor := e.floor + 1, log := e.log ++ [e.floor] } else e) := by
  obtain ⟨hf, hl⟩ := h
  split_ifs with hlt
  · simp only [LiftOk, List.length_append, List.length_singleton]
    exact ⟨by omega, by omega⟩
  · exact ⟨hf, hl⟩

/-! ### W2. `K + 1` days bring at least one litre: R11, R12 twice, R14 -/
theorem level_window {K : ℕ} {rain : ℕ → Bool} (hw : Wet K rain) (t : ℕ) :
    level rain t + 1 ≤ level rain (t + (K + 1)) := by
  obtain ⟨u, htu, huK, hr⟩ := hw t
  have h1 : level rain t ≤ level rain u := level_mono htu
  have h2 : level rain (u + 1) ≤ level rain (t + (K + 1)) := level_mono (by omega)
  have h3 : level rain (u + 1) = level rain u + 1 := by
    simp [level, day, hr]
  omega

/-! ### W3. `n` windows bring at least `n` litres: induction on `n`, R15, then W2
First the `succ` case on its own, then the whole induction. -/
example (K : ℕ) (rain : ℕ → Bool) (hw : Wet K rain) (n : ℕ) (ih : n ≤ level rain (n * (K + 1))) :
    n + 1 ≤ level rain ((n + 1) * (K + 1)) := by
  rw [Nat.add_one_mul]
  have h := level_window hw (n * (K + 1))
  omega

example (K : ℕ) (rain : ℕ → Bool) (hw : Wet K rain) (n : ℕ) : n ≤ level rain (n * (K + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_one_mul]
    have h := level_window hw (n * (K + 1))
    omega

end M228Guide
