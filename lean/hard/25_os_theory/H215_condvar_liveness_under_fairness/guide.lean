/- Guide for H215 (Under fair scheduling the waiter always wakes).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a system with steps use the guide's own toy, a flower bed with two gardeners.
Part W: worked combinations on that toy or on plain numbers, NOT on the exercise's threads.
Assumed: Lean basics.
-/

namespace H215Guide

/-- Toy: the two gardeners. -/
inductive Who | ana | ben

/-- Toy state: what grows in the bed (0 nothing, 1 a seed, 2 a flower), and whether the can is full. -/
structure Bed where
  stage : Nat
  can : Bool

/-- Toy start: nothing sown, the can is empty. -/
def bare : Bed := { stage := 0, can := false }

/-- Toy actions. Ana sows (0), then waters the seed with the whole can, if it is full (1). Ben fills the can. -/
def act (x : Who) (t : Bed) : Bed :=
  match x with
  | .ana => match t.stage with
    | 0 => { t with stage := 1 }
    | 1 => if t.can = true then { stage := 2, can := false } else t
    | _ => t
  | .ben => { t with can := true }

/-- Toy run: the bed after `n` turns, when `turns k` acts at time `k`. -/
def go (turns : Nat → Who) : Nat → Bed
  | 0 => bare
  | n + 1 => act (turns n) (go turns n)

/-- A toy invariant: the stage is never more than 2. -/
def Small (t : Bed) : Prop := t.stage ≤ 2

/-! # Part R · Reference entries -/

/-! ## A fact about every time -/

/-! ### R1. `induction n with | zero => … | succ n ih => …` · goal → two goals -/
example (P : Nat → Prop) (n : Nat) (k0 : P 0) (k : ∀ m, P m → P (m + 1)) : P n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact k0
  · exact k n ih

/-! ### R2. `simp only [go]` · goal: the state at time `n + 1` → one action on the state at time `n` -/
example (turns : Nat → Who) (n : Nat) (P : Bed → Prop) (k : P (act (turns n) (go turns n))) :
    P (go turns (n + 1)) := by
  simp only [go]
  exact k

/-! ### R3. `generalize e = t at *` · goal and context: every copy of the term `e` → a new variable `t` -/
example (turns : Nat → Who) (n : Nat) (P : Bed → Prop) (ih : P (go turns n))
    (k : ∀ t, P t → P (act .ben t)) : P (act .ben (go turns n)) := by
  generalize go turns n = t at *
  exact k t ih

/-! ## One action, case by case -/

/-! ### R4. `cases e` · goal → one goal per constructor; `e` may be a term such as `turns n` -/
example (turns : Nat → Who) (n : Nat) (t : Bed) (P : Bed → Prop) (k : ∀ x, P (act x t)) :
    P (act (turns n) t) := by
  cases turns n
  · exact k .ana
  · exact k .ben

/-! ### R5. `simp only [act]` · goal: `act` applied to a known constructor → that branch of its body -/
example (t : Bed) (P : Bed → Prop) (k : P { stage := t.stage, can := true }) : P (act .ben t) := by
  simp only [act]
  exact k

/-! ### R6. `split` · goal: a `match` → one goal per branch; the context says which branch it is -/
example (t : Bed) (a b : Nat) (P : Nat → Prop) (k0 : t.stage = 0 → P a)
    (k1 : (t.stage = 0 → False) → P b) : P (match t.stage with | 0 => a | _ => b) := by
  split
  · next h0 => exact k0 h0
  · next h1 => exact k1 h1

/-! ### R7. `grind [D]` · closes a goal: unfolds `D`, splits every `if`, `∧`, `∨`, uses the hypotheses -/
example (t : Bed) (h : Small t) : Small (if t.can = true then { stage := 2, can := false } else t) := by
  grind [Small]

/-! ### R8. `s <;> try u` · goal list: runs `u` on every goal that `s` makes; keeps those where `u` fails -/
example (n : Nat) (Q : Nat → Prop) (k : Q n) : n + 0 = n ∧ Q n := by
  constructor <;> try rfl
  exact k

/-! ### R9. `simp [D, a]` · closes a goal about a concrete state: unfolds the names, then computes -/
example (turns : Nat → Who) : Small (go turns 0) := by
  simp [Small, go, bare]

/-! ## Who can move? -/

/-! ### R10. `obtain ⟨n, c⟩ := t` · context: a state `t` → its fields; goal: `t.stage` → `n` -/
example (t : Bed) (P : Nat → Bool → Prop) (k : ∀ n c, P n c) : P t.stage t.can := by
  obtain ⟨n, c⟩ := t
  exact k n c

/-! ### R11. `match o with | none => … | some .ana => … | some .ben => …` · one goal per pattern -/
example (o : Option Who) (P : Option Who → Prop) (k0 : P none) (k1 : P (some .ana))
    (k2 : P (some .ben)) : P o := by
  match o with
  | none => ?_
  | some .ana => ?_
  | some .ben => ?_
  · exact k0
  · exact k1
  · exact k2

/-! ### R12. `by_cases h : A` · two goals: one with `h : A`, one with `h : ¬A` -/
example (A G : Prop) (k1 : A → G) (k2 : ¬A → G) : G := by
  by_cases h : A
  · exact k1 h
  · exact k2 h

/-! ## Descent -/

/-! ### R13. `induction v using Nat.strongRecOn with | _ v ih => …` · `ih` holds for EVERY smaller number -/
example (P : Nat → Prop) (v : Nat) (k : ∀ v, (∀ m, m < v → P m) → P v) : P v := by
  induction v using Nat.strongRecOn with
  | _ v ih => ?_
  exact k v ih

/-! ### R14. `induction hj with | refl => … | @step j hj ih => …` · induction that starts at `n`
`hj : n ≤ j` is itself the thing to do induction on. The `@` lets you name the number `j`. -/
example (P : Nat → Prop) (n j : Nat) (hj : n ≤ j) (k0 : P n) (k : ∀ j, n ≤ j → P j → P (j + 1)) :
    P j := by
  induction hj with
  | refl => ?_
  | @step j hj ih => ?_
  · exact k0
  · exact k j hj ih

/-! ### R15. `obtain ⟨m, hm, rfl⟩ := hf x n` · uses a "for all … there is …" fact at `x` and `n`
`rfl` replaces `x` by `turns m` everywhere. -/
example (turns : Nat → Who) (hf : ∀ x n, ∃ m ≥ n, turns m = x) (x : Who) (n : Nat) (P : Who → Prop)
    (k : ∀ m, m ≥ n → P (turns m)) : P x := by
  obtain ⟨m, hm, rfl⟩ := hf x n
  exact k m hm

/-! ### R16. `rcases h with h1 | h2` · goal → two goals, one for each side of `h : A ∨ B` -/
example (A B G : Prop) (h : A ∨ B) (k1 : A → G) (k2 : B → G) : G := by
  rcases h with h1 | h2
  · exact k1 h1
  · exact k2 h2

/-! ### R17. `have hd := H (turns n) _ hs` · context: a lemma `H`, applied to your terms, → a new fact `hd`
`_` is an argument that Lean finds itself: here the bed, which it reads off `hs`. -/
example (turns : Nat → Who) (n : Nat) (Q : Who → Bed → Prop) (G : Prop)
    (H : ∀ x t, Small t → Q x t) (hs : Small (go turns n)) (k : Q (turns n) (go turns n) → G) : G := by
  have hd := H (turns n) _ hs
  exact k hd

/-! ## A concrete schedule -/

/-! ### R18. `refine ⟨3 * n + 1, by omega, ?_⟩` · goal `∃ m ≥ n, Q m` → `Q (3 * n + 1)` -/
example (Q : Nat → Prop) (n : Nat) (k : ∀ i, Q (3 * i + 1)) : ∃ m ≥ n, Q m := by
  refine ⟨3 * n + 1, by omega, ?_⟩
  exact k n

/-! ### R19. `rcases h with rfl | rfl` · one goal per value: `n` is replaced by the number -/
example (P : Nat → Prop) (n : Nat) (h : n = 0 ∨ n = 1) (k0 : P 0) (k1 : P 1) : P n := by
  rcases h with rfl | rfl
  · exact k0
  · exact k1

/-! ### R20. `decide` · closes a claim about concrete values by computing it, a run included -/
example : (go (fun n => if n = 0 then .ana else .ben) 2).stage ≠ 2 := by
  decide

/-! # Part W · Worked combinations (the flower bed and plain numbers) -/

/-! ### W1. An invariant along a run: R1, R9, then R2, R3, and one action with R4–R7 -/
theorem small_go (turns : Nat → Who) (n : Nat) : Small (go turns n) := by
  induction n with
  | zero => simp [Small, go, bare]
  | succ n ih =>
    simp only [go]
    generalize go turns n = t at *
    cases turns n <;> simp only [act] <;> try split
    all_goals grind [Small]

/-- First try at a rank: the stages still to come. -/
def todo₁ (t : Bed) : Nat := 2 - t.stage

/-! ### W2. A rank that is too weak: Ben's action changes the state, but not the number
(`k` only finishes the example; the `Nat` in it keeps `grind` from using it.) -/
example (x : Who) (t : Bed) (k : ∀ _ : Nat, ({ t with can := true } : Bed) = t ∨
    todo₁ { t with can := true } < todo₁ t) : act x t = t ∨ todo₁ (act x t) < todo₁ t := by
  cases x <;> simp only [act] <;> (try split) <;> try grind [todo₁]
  exact k 0

/-- The repaired rank: the can counts 1 while it is empty. A stage counts 2, because watering empties the can. -/
def todo (t : Bed) : Nat := 2 * (2 - t.stage) + if t.can = true then 0 else 1

/-! ### W3. With the repaired rank every action does nothing or lowers it: R4, R5, R6, R7 -/
theorem act_todo (x : Who) (t : Bed) : act x t = t ∨ todo (act x t) < todo t := by
  cases x <;> simp only [act] <;> (try split) <;> grind [todo, Bed]

/-! ### W4. Somebody can move: R10, then look at the field that decides who (R12), then R5, R7 -/
example (t : Bed) (h : Small t) (ht : t.stage ≠ 2) : ∃ x, act x t ≠ t := by
  obtain ⟨n, c⟩ := t
  by_cases hc : c = true
  · refine ⟨.ana, ?_⟩
    simp only [act]
    grind [Small]
  · refine ⟨.ben, ?_⟩
    simp only [act]
    grind

/-! ### W5. Descent on plain numbers: if every value `≠ 0` is followed by a smaller one, 0 is reached
The number `v` is a name for the value `f n`, so that R13 can do induction on it for every `n` at once. -/
example (f : Nat → Nat) (hf : ∀ n, f n ≠ 0 → ∃ m, f m < f n) : ∃ m, f m = 0 := by
  have h : ∀ v n, f n = v → ∃ m, f m = 0 := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
      intro n hn
      by_cases h0 : f n = 0
      · exact ⟨n, h0⟩
      · obtain ⟨m, hm⟩ := hf n h0
        exact ih (f m) (by omega) m rfl
  exact h (f 0) 0 rfl

/-! ### W6. A run that is stuck from time 1 on: R14 with R2, then the times before that by R19, R20
Only Ben ever acts. -/
example (n : Nat) : (go (fun _ => .ben) n).stage ≠ 2 := by
  have h : ∀ n, 1 ≤ n → go (fun _ => .ben) n = ⟨0, true⟩ := by
    intro n hn
    induction hn with
    | refl => rfl
    | @step n _ ih => simp only [go, ih, act]
  by_cases hn : 1 ≤ n
  · simp [h n hn]
  · have h0 : n = 0 := by omega
    subst h0
    decide

end H215Guide
