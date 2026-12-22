/- Guide for M194 (An NFA guesses the second-from-last symbol).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a lamp with an unreliable button).
Assumed: Lean basics.
-/
import Mathlib.Computability.NFA
import Mathlib.Tactic

namespace M194Guide

/-- The two letters: press the button, or wait. -/
inductive Key | press | wait

/-- The two states of the lamp. -/
inductive Lamp | dark | lit

/-- A lamp with an unreliable button: after a press it may be dark or lit, whatever it was before.
Waiting changes nothing. It starts dark, and a word is accepted if the lamp may be lit at the end. -/
def lamp : NFA Key Lamp where
  step
    | _, .press => {.dark, .lit}
    | s, .wait => {s}
  start := {.dark}
  accept := {.lit}

/-- The words that consist of the same word twice. -/
def doubled : Language Key := {w | ∃ u, w = u ++ u}

/-! # Part R · Reference entries -/

/-! ## Induction on the last letter -/

/-! ### R1. `induction w using List.reverseRecOn` · goal list: one goal → two goals
Case `nil`: the empty word. Case `append_singleton`: a word `w ++ [a]` with last letter `a`, and
`ih : A w` for the word without it. The entry writes `=> ?_` so that both cases show up as goals; in
the exercise you may put the tactics right after each `=>` instead. -/
example {α : Type} (A : List α → Prop) (h0 : A []) (h1 : ∀ w a, A w → A (w ++ [a])) (w : List α) :
    A w := by
  induction w using List.reverseRecOn with | nil => ?_ | append_singleton w a ih => ?_
  · exact h0
  · exact h1 w a ih

/-! ## One more letter: a set of states -/

/-! ### R2. `NFA.eval_append_singleton` · goal: states after `w ++ [a]` → one `stepSet` from the states after `w` -/
example {α σ : Type} (M : NFA α σ) (w : List α) (a : α) (P : Set σ → Prop)
    (h : P (M.stepSet (M.eval w) a)) : P (M.eval (w ++ [a])) := by
  rw [NFA.eval_append_singleton]
  exact h

/-! ### R3. `NFA.mem_stepSet` · goal: `s` in the set after one letter → some state `t` of `S` steps to `s` -/
example {α σ : Type} (M : NFA α σ) (S : Set σ) (a : α) (s : σ) (P : Prop → Prop)
    (h : P (∃ t ∈ S, s ∈ M.step t a)) : P (s ∈ M.stepSet S a) := by
  rw [NFA.mem_stepSet]
  exact h

/-! ### R4. `refine ⟨t, hS, ?_⟩` · goal: `∃ t ∈ S, …` → the last part, for the `t` you name -/
example {α σ : Type} (M : NFA α σ) (S : Set σ) (a : α) (s t : σ) (hS : t ∈ S) (h : s ∈ M.step t a) :
    ∃ t ∈ S, s ∈ M.step t a := by
  refine ⟨t, hS, ?_⟩
  exact h

/-! ### R5. `rintro ⟨t, hS, ht⟩` · goal `(∃ t ∈ S, …) → G` → `G`; context gains `t`, `hS`, `ht` -/
example {α σ : Type} (M : NFA α σ) (S : Set σ) (a : α) (s : σ) (G : Prop)
    (h : ∀ t, t ∈ S → s ∈ M.step t a → G) : (∃ t ∈ S, s ∈ M.step t a) → G := by
  rintro ⟨t, hS, ht⟩
  exact h t hS ht

/-! ## Evaluating a concrete automaton -/

/-! ### R6. `cases t` · goal list: one goal for each constructor of the type of `t` -/
example (P : Lamp → Prop) (h0 : P .dark) (h1 : P .lit) (t : Lamp) : P t := by
  cases t
  · exact h0
  · exact h1

/-! ### R7. `simp [M]` · closes a true step between concrete states on a concrete letter -/
example : Lamp.lit ∈ lamp.step Lamp.dark Key.press := by
  simp [lamp]

/-! ### R8. `simp [M] at ht` · an impossible step in the context closes the goal
A step that is possible says nothing new: `ht` becomes `True`, and the goal stays. -/
example (G : Prop) (ht : Lamp.lit ∈ lamp.step Lamp.dark Key.wait) : G := by
  simp [lamp] at ht

example (G : Prop) (g : G) : Lamp.lit ∈ lamp.step Lamp.lit Key.wait → G := by
  intro ht
  simp [lamp] at ht
  exact g

/-! ### R9. `rfl` · closes `s ∈ M.eval []` when `M.start` is `{s}`, and `s ∈ M.accept` when that is `{s}` -/
example : Lamp.dark ∈ lamp.eval [] := by
  rfl

example : Lamp.lit ∈ lamp.accept := by
  rfl

/-! ### R10. `cases h` · `h : s ∈ M.eval []` with `s` not the start state: impossible, closes the goal -/
example (G : Prop) (h : Lamp.lit ∈ lamp.eval []) : G := by
  cases h

/-! ## From languages to states -/

/-! ### R11. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R12. `constructor` · goal list: `A ↔ B` → the two implications -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R13. `NFA.mem_accepts` · goal: `w` is accepted → some accepting state is among the states after `w` -/
example {α σ : Type} (M : NFA α σ) (w : List α) (P : Prop → Prop)
    (h : P (∃ s ∈ M.accept, s ∈ M.evalFrom M.start w)) : P (w ∈ M.accepts) := by
  rw [NFA.mem_accepts]
  exact h

/-! ### R14. `rintro ⟨s, rfl, h⟩` · like R5, but `rfl` puts the only accepting state in place of `s`
`s ∈ lamp.accept` unfolds to `s = Lamp.lit`, and `rfl` uses up that equation. -/
example (w : List Key) (G : Prop) (g : Lamp.lit ∈ lamp.eval w → G) :
    (∃ s ∈ lamp.accept, s ∈ lamp.evalFrom lamp.start w) → G := by
  rintro ⟨s, rfl, h⟩
  exact g h

/-! ### R15. `exact h` · also closes a goal that equals `h` only after unfolding a definition
`M.eval w` is defined as `M.evalFrom M.start w`. -/
example {α σ : Type} (M : NFA α σ) (w : List α) (s : σ) (h : s ∈ M.evalFrom M.start w) :
    s ∈ M.eval w := by
  exact h

/-! ## Cutting and regrouping words -/

/-! ### R16. `List.eq_nil_or_concat'` · goal list: the word is empty, or it is `v ++ [a]`
Each `rfl` replaces `w` by that form everywhere. The entry has one hypothesis `h` to show it. -/
example {α : Type} (A : List α → Prop) (G : Prop) (h0 : A [] → G) (h1 : ∀ v a, A (v ++ [a]) → G)
    (w : List α) (h : A w) : G := by
  rcases List.eq_nil_or_concat' w with rfl | ⟨v, a, rfl⟩
  · exact h0 h
  · exact h1 v a h

/-! ### R17. `rw [e] at h` with `e : ∀ …, … ↔ …` · context: the left side of the `↔` → its right side -/
example {α : Type} (A B : List α → Prop) (G : Prop) (g : ∀ v, B v → G)
    (e : ∀ v a, A (v ++ [a]) ↔ B v) (w : List α) (a : α) (h : A (w ++ [a])) : G := by
  rw [e] at h
  exact g w h

/-! ### R18. `subst h` · goal and context: `h : a = c` is used up, and the variable `c` becomes `a` everywhere
The left name stays. With `h : c = true` only `c` is a variable, so there `c` becomes `true`. -/
example {α : Type} (P : α → Prop) (a c : α) (hc : P c) (h : a = c) : P a := by
  subst h
  exact hc

/-! ### R19. `List.append_cons` · goal: regroup `u ++ [a, b]` as `(u ++ [a]) ++ [b]` -/
example {α : Type} (u : List α) (a b : α) (P : List α → Prop) (h : P (u ++ [a] ++ [b])) :
    P (u ++ [a, b]) := by
  rw [List.append_cons]
  exact h

/-! ### R20. `exact ⟨x, by simp⟩` · closes `w ∈ L` when `L` is `{w | ∃ x, w = …}`: you name `x`
`simp` checks the equation between the two ways to write the word. -/
example (a : Key) (u : List Key) : u ++ [a] ++ u ++ [a] ∈ doubled := by
  exact ⟨u ++ [a], by simp⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One step forward: from a state possible after `w` to one possible after `w ++ [a]` (R2, R3, R4, R7) -/
example (w : List Key) (h : Lamp.lit ∈ lamp.eval w) : Lamp.dark ∈ lamp.eval (w ++ [Key.press]) := by
  rw [NFA.eval_append_singleton]
  rw [NFA.mem_stepSet]
  refine ⟨Lamp.lit, h, ?_⟩
  simp [lamp]

/-! ### W2. One step backward: try every state it may have come from (R3, R5, R6, R8)
From `dark` the step is impossible. From `lit` it is possible, but `lit` is not in the set we began with. -/
example : Lamp.lit ∈ lamp.stepSet {Lamp.dark} Key.wait → False := by
  rw [NFA.mem_stepSet]
  rintro ⟨t, hS, ht⟩
  cases t <;> simp [lamp] at ht
  cases hS

/-! ### W3. A fact for every word: the lamp is always in at least one state (R1, R9, R2 to R4)
The state to name depends on the letter: after `press`, `dark` will do; after `wait`, take the old one. -/
example (w : List Key) : ∃ s, s ∈ lamp.eval w := by
  induction w using List.reverseRecOn with | nil => ?_ | append_singleton w a ih => ?_
  · exact ⟨Lamp.dark, rfl⟩
  obtain ⟨t, hS⟩ := ih
  rw [NFA.eval_append_singleton]
  cases a
  -- the goal for `press`
  refine ⟨Lamp.dark, ?_⟩
  rw [NFA.mem_stepSet]
  exact ⟨t, hS, by simp [lamp]⟩
  -- the goal for `wait`
  refine ⟨t, ?_⟩
  rw [NFA.mem_stepSet]
  exact ⟨t, hS, by simp [lamp]⟩

/-! ### W4. A fact about "one more letter", used three times: R19, then `rw` -/
example {α : Type} (A : List α → Prop) (e : ∀ v a, A (v ++ [a]) ↔ A v) (u : List α) (a b c : α)
    (h : A u) : A (u ++ [a, b, c]) := by
  rw [List.append_cons]
  rw [List.append_cons]
  rw [e]
  rw [e, e]
  exact h

end M194Guide
