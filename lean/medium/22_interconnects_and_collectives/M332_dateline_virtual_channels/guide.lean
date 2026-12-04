/- Guide for M332 (Dateline virtual channels break the ring's dependency cycle).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a wrap-around counter, a
skip-by-two relation on `Nat`).
Assumed: Lean basics, and `Relation.TransGen` as built in E173.
-/

namespace M332Guide

/-! # Part R · Reference entries -/

/-! ## Unpacking a hypothesis and bounding a `%` -/

/-! ### R1. `obtain ⟨x, hx, rfl⟩ := h` · context: `h : ∃ x, Q x ∧ c = e x` → `x`, `hx`, and `c`
replaced by `e x` everywhere (`rfl` as a pattern substitutes the equation) -/
example (Q P : Nat → Prop) (c : Nat) (h : ∃ x, Q x ∧ c = x + 1) (hP : ∀ x, Q x → P (x + 1)) :
    P c := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hP x hx

/-! ### R2. `Nat.mod_lt _ (Fin.pos i)` · a proof of `a % n < n`; context gains it with `have`
`Fin.pos i : 0 < n` holds for any `i : Fin n` (an element of `Fin n` exists only when `n > 0`). -/
example {n : Nat} (i : Fin n) (a : Nat) (G : Prop) (h : a % n < n → G) : G := by
  have hd : a % n < n := Nat.mod_lt _ (Fin.pos i)
  exact h hd

/-! ## Evaluating a pair built with `⟨…⟩` and `if` -/

/-! ### R3. `simp only [D₁, D₂]` · goal: unfold the names AND reduce `.1`, `.2`, `.val` of the
literal pair and the literal `⟨x, proof⟩` they produce -/
def tag {n : Nat} (i : Fin n) (m : Nat) : Fin n × Nat := (⟨m % n, Nat.mod_lt _ (Fin.pos i)⟩, m / n)
def flat {n : Nat} (p : Fin n × Nat) : Nat := p.2 * n + p.1.val
example {n : Nat} (i : Fin n) (m : Nat) (P : Nat → Prop) (h : P (m / n * n + m % n)) :
    P (flat (tag i m)) := by
  simp only [flat, tag]
  exact h

/-! ### R4. `by_cases h : p` · goal list: one goal → two, with `h : p` and with `h : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases h : p
  · exact h1 h
  · exact h2 h

/-! ### R5. `rw [if_pos h]`, `rw [if_neg h]` · goal: `if p then a else b` → `a` (from `h : p`)
or `b` (from `h : ¬p`) -/
example {α : Type} (p : Prop) [Decidable p] (a b : α) (P : α → Prop) (h : p) (ha : P a) :
    P (if p then a else b) := by
  rw [if_pos h]
  exact ha

example {α : Type} (p : Prop) [Decidable p] (a b : α) (P : α → Prop) (h : ¬p) (hb : P b) :
    P (if p then a else b) := by
  rw [if_neg h]
  exact hb

/-! ## Removing `%` by a variable -/

/-! ### R6. `Nat.mod_eq_sub_mod` · `n ≤ a → a % n = (a - n) % n` · goal: subtract one lap -/
example (a n : Nat) (h : n ≤ a) (P : Nat → Prop) (hp : P ((a - n) % n)) : P (a % n) := by
  rw [Nat.mod_eq_sub_mod h]
  exact hp

/-! ### R7. `Nat.mod_eq_of_lt` · `a < n → a % n = a` · goal: drop the `%`
Write `rw [Nat.mod_eq_of_lt (by omega)]` to prove `a < n` on the spot. -/
example (a n : Nat) (h : a < n) (P : Nat → Prop) (hp : P a) : P (a % n) := by
  rw [Nat.mod_eq_of_lt h]
  exact hp

/-! ### R8. `Fin.val_one`, `Fin.val_zero` · goal: the number `↑1`, `↑0` of `1 0 : Fin 2` → `1`, `0` -/
example (P : Nat → Prop) (h : P 1) : P (1 : Fin 2).val := by
  rw [Fin.val_one]
  exact h

example (P : Nat → Prop) (h : P 0) : P (0 : Fin 2).val := by
  rw [Fin.val_zero]
  exact h

/-! ### R9. `omega` · closes linear arithmetic over `Nat`/`Int` from the hypotheses in context
`+`, `-` (truncated), `*` by a numeral, `<`, `≤`. `x % n` with a variable `n` is an unknown to it. -/
example (a b n : Nat) (h : a < n) (hb : b + 1 < a) : 1 * n + (b + 1 - 1) > b := by
  omega

/-! ## Chains of dependencies -/

/-! ### R10. `intro c hc` on a definition whose body is `∀ c, ¬ …` · context gains `c` and the
negated fact; goal → `False` (`intro` looks through the definition, and `¬ A` is `A → False`) -/
def NoSelfLoop {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ r c c
example {C : Type} (r : C → C → Prop) (h : ∀ c, r c c → False) : NoSelfLoop r := by
  intro c hc
  exact h c hc

/-! ### R11. `induction h` on `h : Relation.TransGen r a b` · goal list: one goal per constructor.
`single`: one hop `r a b`. `tail`: a shorter chain `a → b'` (with its induction hypothesis) and a
last hop `r b' b`. `case single b h1 => …` and `case tail b c _ h2 ih => …` name every made-up
variable, the ends included. `induction h with | single h1 => … | tail _ h2 ih => …` (W2) names only
the explicit fields (hop, shorter chain, `ih`); the ends stay `b✝`, `c✝`. -/
example {C : Type} (r : C → C → Prop) (Q : C → C → Prop) (one : ∀ a b, r a b → Q a b)
    (more : ∀ a b c, Q a b → r b c → Q a c) (a b : C) (h : Relation.TransGen r a b) : Q a b := by
  induction h
  case single b h1 => exact one _ _ h1
  case tail b c _ h2 ih => exact more _ _ _ ih h2

/-! ### R12. `Nat.lt_trans` · `a < b → b < c → a < c` -/
example (a b c : Nat) (h1 : a < b) (h2 : b < c) : a < c := by
  exact Nat.lt_trans h1 h2

/-! ### R13. `Nat.lt_irrefl` · `¬ a < a`: a proof of `a < a` gives `False` -/
example (a : Nat) (h : a < a) : False := by
  exact Nat.lt_irrefl a h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A wrap-around counter equals `%` below two laps: R3, R4, R5, R6, R7, R9 -/
def wrap (n m : Nat) : Nat := if n ≤ m then m - n else m
example (n m : Nat) (hm : m < 2 * n) : wrap n m = m % n := by
  simp only [wrap]
  by_cases h : n ≤ m
  · rw [if_pos h]
    rw [Nat.mod_eq_sub_mod h]
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h]
    rw [Nat.mod_eq_of_lt (by omega)]

/-! ### W2. A measure that grows along every hop grows along every chain: R11, R12
`simp only [skip2] at h1` is R3 on a hypothesis: it turns `h1 : skip2 a b` into `h1 : b = a + 2`. -/
def skip2 (a b : Nat) : Prop := b = a + 2
example (a b : Nat) (h : Relation.TransGen skip2 a b) : a < b := by
  induction h with
  | single h1 =>
    simp only [skip2] at h1
    omega
  | tail _ h2 ih =>
    simp only [skip2] at h2
    exact Nat.lt_trans ih (by omega)

end M332Guide
