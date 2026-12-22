/- Guide for H118 (The Kleene-star gadget for ε-NFAs).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal" (or hypothesis): the step changes only the part shown inside
`P (…)`. A hypothesis `k` (or `h`) in an entry is only there to finish the example; it shows what the goal
became.
Part W: worked combinations on objects that are NOT the exercise's (an automaton that counts letters, one
that switches a lamp, one that can stop, a language of words of even length).
Assumed: Lean basics. M195 introduces ε-NFAs and paths; the entries you need are repeated here.
-/
import Mathlib.Computability.EpsilonNFA
import Mathlib.Tactic

open Computability

namespace H118Guide

/-- States are numbers. An ε-move stays in `n`; a letter leads from `n` to `n + 1`. -/
def climb : εNFA Bool ℕ where
  step
    | n, none => {n}
    | n, some _ => {n + 1}
  start := {0}
  accept := {1}

/-- A lamp that is off (`false`) or on (`true`). Every edge, whatever its label, switches it. -/
def lamp : εNFA Bool Bool where
  step s _ := {!s}
  start := {false}
  accept := {true}

/-- A letter leads from `some n` to `some (n + 1)`. An ε-move stays, or stops for good, but only in 3. -/
def stop : εNFA Bool (Option ℕ) where
  step
    | none, _ => ∅
    | some n, some _ => some '' {n + 1}
    | some n, none => some '' {n} ∪ {t | n = 3 ∧ t = none}
  start := {some 0}
  accept := {some 3, none}

/-- The words of even length. -/
def evenL : Language Bool := {w | w.length % 2 = 0}

/-! # Part R · Reference entries -/

/-! ## Paths -/

/-! ### R1. `induction h` for `h : M.IsPath s u x` · goal list: a path without edges, a path with one more
The entries write `=> ?_` so that both cases show up as goals; in the exercise you may put the tactics
right after each `=>` instead. -/
example {α σ : Type} (M : εNFA α σ) (Q : σ → σ → List (Option α) → Prop) (h0 : ∀ s, Q s s [])
    (h1 : ∀ s t u a x, t ∈ M.step s a → Q t u x → Q s u (a :: x)) (s u : σ) (x : List (Option α))
    (h : M.IsPath s u x) : Q s u x := by
  induction h with | nil s => ?_ | cons t s u a x hstep hp ih => ?_
  · exact h0 s
  · exact h1 s t u a x hstep ih

/-! ### R2. `εNFA.IsPath.nil` · closes the goal "a path with no edges from `s` to `s`" -/
example {α σ : Type} (M : εNFA α σ) (s : σ) : M.IsPath s s [] := by
  exact .nil s

/-! ### R3. `εNFA.IsPath.cons` · goal: a path with first label `a` → its first edge, and the remaining path
The first explicit argument is the state `t` after the first edge. The other four can be `_`. -/
example {α σ : Type} (M : εNFA α σ) (s t u : σ) (a : Option α) (x : List (Option α))
    (h1 : t ∈ M.step s a) (h2 : M.IsPath t u x) : M.IsPath s u (a :: x) := by
  refine .cons t _ _ _ _ ?_ ?_
  · exact h1
  · exact h2

/-! ## One edge: labels and sets of states -/

/-! ### R4. `cases a` for a label `a : Option α` · goal list: an ε-move, a letter `c` -/
example {α : Type} (P : Option α → Prop) (a : Option α) (k0 : P none) (k1 : ∀ c, P (some c)) : P a := by
  cases a with | none => ?_ | some c => ?_
  · exact k0
  · exact k1 c

/-! ### R5. `exact ⟨a, ha, rfl⟩` · closes `f a ∈ f '' A`
`f '' A` is the set of all `f a` with `a ∈ A`. The three parts: which `a`, why `a ∈ A`, and `f a = f a`. -/
example {τ σ : Type} (f : τ → σ) (A : Set τ) (a : τ) (ha : a ∈ A) : f a ∈ f '' A := by
  exact ⟨a, ha, rfl⟩

/-! ### R6. `exact .inl h`, `exact .inr ⟨hp, rfl⟩` · closes membership in a union of two sets
`{t | p ∧ t = c}` is `{c}` if `p` is true, and empty otherwise. -/
example {σ : Type} (A B : Set σ) (y : σ) (h : y ∈ A) : y ∈ A ∪ B := by
  exact .inl h

example {σ : Type} (A : Set σ) (c : σ) (p : Prop) (hp : p) : c ∈ A ∪ {t | p ∧ t = c} := by
  exact .inr ⟨hp, rfl⟩

/-! ## Accepted words, and gluing paths -/

/-! ### R7. `εNFA.mem_accepts_iff_exists_path` · goal or hypothesis: `w` is accepted → an accepting path -/
example {α σ : Type} (M : εNFA α σ) (w : List α) (G : Prop)
    (k : (∃ s₁ s₂ x', s₁ ∈ M.start ∧ s₂ ∈ M.accept ∧ x'.reduceOption = w ∧ M.IsPath s₁ s₂ x') → G)
    (h : w ∈ M.accepts) : G := by
  rw [εNFA.mem_accepts_iff_exists_path] at h
  exact k h

/-! ### R8. `obtain ⟨x, hx, rfl⟩ := h` · context: the parts of an `∃` get names; `rfl` uses an equation at once
Here `rfl` stands for `f x = w`, so `w` disappears and `f x` is written in its place. -/
example {β γ : Type} (f : β → γ) (B : β → Prop) (Q : γ → Prop) (w : γ) (k : ∀ x, B x → Q (f x))
    (h : ∃ x, B x ∧ f x = w) : Q w := by
  obtain ⟨x, hx, rfl⟩ := h
  exact k x hx

/-! ### R9. `List.reduceOption_cons_of_none` · goal: a leading ε label is dropped -/
example {α : Type} (x : List (Option α)) (P : List α → Prop) (k : P x.reduceOption) :
    P (none :: x).reduceOption := by
  rw [List.reduceOption_cons_of_none]
  exact k

/-! ### R10. `List.reduceOption_append` · goal: the word of two label lists in a row → two words in a row -/
example {α : Type} (x y : List (Option α)) (P : List α → Prop)
    (k : P (x.reduceOption ++ y.reduceOption)) : P (x ++ y).reduceOption := by
  rw [List.reduceOption_append]
  exact k

/-! ### R11. `List.reduceOption_nil`, `List.append_nil` · goal: empty lists disappear -/
example {α : Type} (v : List α) (P : List α → Prop) (k : P v) :
    P (v ++ ([] : List (Option α)).reduceOption) := by
  rw [List.reduceOption_nil]
  rw [List.append_nil]
  exact k

/-! ### R12. `εNFA.isPath_append` · goal: a path labelled `x ++ y` → a middle state `t` and two paths -/
example {α σ : Type} (M : εNFA α σ) (s u : σ) (x y : List (Option α))
    (k : ∃ t, M.IsPath s t x ∧ M.IsPath t u y) : M.IsPath s u (x ++ y) := by
  rw [εNFA.isPath_append]
  exact k

/-! ## The Kleene star -/

/-! ### R13. `Language.mem_kstar` · goal or hypothesis: `w ∈ L∗` → a list `K` of words of `L` with
`w = K.flatten`. `at h ⊢` rewrites in `h` and in the goal. -/
example {α : Type} (L : Language α) (v w : List α)
    (k : (∃ K : List (List α), v = K.flatten ∧ ∀ y ∈ K, y ∈ L) →
      ∃ K : List (List α), w = K.flatten ∧ ∀ y ∈ K, y ∈ L)
    (h : v ∈ L∗) : w ∈ L∗ := by
  rw [Language.mem_kstar] at h ⊢
  exact k h

/-! ### R14. `Language.nil_mem_kstar` · closes `[] ∈ L∗` -/
example {α : Type} (L : Language α) : [] ∈ L∗ := by
  exact Language.nil_mem_kstar L

/-! ### R15. `induction K` for a list of words, with `hK` in the context · goal list; `ih` asks for its own `hK` -/
example {α : Type} (A : List α → Prop) (Q : List (List α) → Prop) (K : List (List α))
    (h0 : Q []) (h1 : ∀ y K, (∀ v ∈ y :: K, A v) → ((∀ v ∈ K, A v) → Q K) → Q (y :: K))
    (hK : ∀ v ∈ K, A v) : Q K := by
  induction K with | nil => ?_ | cons y K ih => ?_
  · exact h0
  · exact h1 y K hK ih

/-! ### R16. `List.forall_mem_cons` · goal or hypothesis: a fact about all of `y :: K` → `y`, and all of `K` -/
example {β : Type} (A : β → Prop) (y : β) (K : List β) (G : Prop) (k : (A y ∧ ∀ v ∈ K, A v) → G)
    (h : ∀ v ∈ y :: K, A v) : G := by
  rw [List.forall_mem_cons] at h
  exact k h

/-! ### R17. `List.flatten_cons` · goal: joining `y :: K` → `y`, then the words of `K` -/
example {α : Type} (y : List α) (K : List (List α)) (P : List α → Prop) (k : P (y ++ K.flatten)) :
    P (y :: K).flatten := by
  rw [List.flatten_cons]
  exact k

/-! ## Paths that end in a given state -/

/-! ### R18. `induction h` with an equation `hv` about the END state · goal list; `ih` asks for the equation
The end state is a variable `v`, and `hv : v = c` says which one it is. In the second case `hv` is still
there, and `ih hv` is the statement for the shorter path. -/
example {α σ : Type} (M : εNFA α σ) (c : σ) (Q : σ → List (Option α) → Prop) (h0 : Q c [])
    (h1 : ∀ u r a x, r ∈ M.step u a → Q r x → Q u (a :: x)) (u v : σ) (x : List (Option α))
    (h : M.IsPath u v x) (hv : v = c) : Q u x := by
  induction h with | nil u => ?_ | cons r u v a x hstep hp ih => ?_
  · rw [hv]
    exact h0
  · exact h1 u r a x hstep (ih hv)

/-! ### R19. `rintro s rfl` · goal `∀ s, u = f s → Q u` → context gains `s`; `u` becomes `f s` everywhere
For `u = c → Q u`, with nothing to name, write `rintro rfl`. -/
example {τ σ : Type} (f : τ → σ) (Q R : σ → Prop) (u : σ) (hR : R u) (k : ∀ s, R (f s) → Q (f s)) :
    ∀ s, u = f s → Q u := by
  rintro s rfl
  exact k s hR

/-! ### R20. `cases h` · closes the goal when `h` is impossible: `some s = none`, or `y ∈ ∅` -/
example {σ : Type} (G : Prop) (s : σ) (h : some s = none) : G := by
  cases h

example {σ : Type} (G : Prop) (y : σ) (h : y ∈ (∅ : Set σ)) : G := by
  cases h

/-! ### R21. `obtain ⟨a, ha, rfl⟩ := h` for `h : y ∈ f '' A` · `y` becomes `f a`, context gains `ha` -/
example {τ σ : Type} (f : τ → σ) (A : Set τ) (Q : σ → Prop) (y : σ) (k : ∀ a, a ∈ A → Q (f a))
    (h : y ∈ f '' A) : Q y := by
  obtain ⟨a, ha, rfl⟩ := h
  exact k a ha

/-! ### R22. `rcases h with ⟨a, ha, rfl⟩ | ⟨hp, rfl⟩` · goal list: one goal for each side of the union -/
example {τ : Type} (A : Set τ) (p : Prop) (Q : Option τ → Prop) (y : Option τ)
    (k1 : ∀ a, a ∈ A → Q (some a)) (k2 : p → Q none) (h : y ∈ some '' A ∪ {t | p ∧ t = none}) : Q y := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨hp, rfl⟩
  · exact k1 a ha
  · exact k2 hp

/-! ### R23. `obtain ⟨b, hb⟩ := H c rfl` · use a fact `H` that asks for an equation
`H` holds for every `s` with `f c = f s`. Choosing `s := c` makes the equation `f c = f c`, and `rfl`
proves it. -/
example {τ σ : Type} (f : τ → σ) (B : τ → τ → Prop) (G : Prop) (c : τ) (k : ∀ b, B c b → G)
    (H : ∀ s, f c = f s → ∃ b, B s b) : G := by
  obtain ⟨b, hb⟩ := H c rfl
  exact k b hb

/-! ### R24. `rfl` · closes an equation between lists that only moves the first element across `++`
Lean computes `(a :: y) ++ z` to `a :: (y ++ z)`, and `[] ++ z` to `z`. -/
example {β : Type} (a b : β) (y z : List β) : a :: (y ++ b :: z) = (a :: y) ++ b :: z := by
  rfl

example {β : Type} (b : β) (z : List β) : b :: z = [] ++ b :: z := by
  rfl

/-! ## Languages -/

/-! ### R25. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R26. `change q = c at h` for `h : q ∈ {c}` · context: membership in a one-element set → an equation
Both say the same to Lean, so you can also pass `h` itself where `q = c` is asked for. -/
example {σ : Type} (c q : σ) (G : Prop) (k : q = c → G) (h : q ∈ ({c} : Set σ)) : G := by
  change q = c at h
  exact k h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Which edges are there? `stop` has a `step` with several cases (R5, R6)
Lean evaluates `stop.step (some 3) none` by itself when it checks the proof. -/
example : some 5 ∈ stop.step (some 4) (some true) := by
  exact ⟨5, rfl, rfl⟩

example : none ∈ stop.step (some 3) none := by
  exact .inr ⟨rfl, rfl⟩

/-! ### W2. Where can an edge lead? An ε-move of `stop` in state 7 stays in 7 (R22, R20)
In the second case `hn : 7 = 3`, which `cases` recognises as impossible. -/
example (y : Option ℕ) (h : y ∈ stop.step (some 7) none) : y = some 7 := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨hn, rfl⟩
  · change a = 7 at ha
    rw [ha]
  · cases hn

/-! ### W3. Two facts that need each other, proved in ONE induction (R18, R19)
A path of `lamp` that ends in "off" has an even number of edges if it starts in "off", and an odd number if
it starts in "on". After one edge the lamp is in the other state, so each half of the new statement needs
the OTHER half of `ih`. -/
example (u v : Bool) (x : List (Option Bool)) (h : lamp.IsPath u v x) (hv : v = false) :
    (u = false → x.length % 2 = 0) ∧ (u = true → x.length % 2 = 1) := by
  induction h with | nil u => ?_ | cons r u v a x hstep hp ih => ?_
  · rw [hv]
    exact ⟨fun _ => rfl, fun h => by cases h⟩
  obtain ⟨ih₁, ih₂⟩ := ih hv
  change r = !u at hstep
  rw [List.length_cons]
  constructor
  · rintro rfl
    have hx := ih₂ hstep
    omega
  · rintro rfl
    have hx := ih₁ hstep
    omega

/-! ### W4. Add an edge at the END of a path: glue (R12), then a path of one edge (R3, R2) -/
example (x : List (Option Bool)) (h : climb.IsPath 0 5 x) : climb.IsPath 0 6 (x ++ [some true]) := by
  rw [εNFA.isPath_append]
  refine ⟨5, h, ?_⟩
  refine .cons 6 _ _ _ _ ?_ ?_
  · rfl
  · exact .nil 6

/-! ### W5. The word that a list of labels spells (R9, R10, R11) -/
example (x : List (Option Bool)) : (none :: (x ++ [none, none])).reduceOption = x.reduceOption := by
  rw [List.reduceOption_cons_of_none]
  rw [List.reduceOption_append]
  rw [List.reduceOption_cons_of_none]
  rw [List.reduceOption_cons_of_none]
  rw [List.reduceOption_nil]
  rw [List.append_nil]

/-! ### W6. A fact about every word of `L∗`: first about every LIST of words of `L` (R15, R16, R17, R13) -/
theorem even_flatten (K : List (List Bool)) (hK : ∀ y ∈ K, y ∈ evenL) :
    K.flatten.length % 2 = 0 := by
  induction K with | nil => ?_ | cons y K ih => ?_
  · rfl
  rw [List.forall_mem_cons] at hK
  obtain ⟨hy, hK⟩ := hK
  have hrest := ih hK
  change y.length % 2 = 0 at hy
  rw [List.flatten_cons]
  rw [List.length_append]
  omega

example (w : List Bool) (h : w ∈ evenL∗) : w.length % 2 = 0 := by
  rw [Language.mem_kstar] at h
  obtain ⟨K, rfl, hK⟩ := h
  exact even_flatten K hK

/-! ### W7. Prove `… ∈ L∗` by giving the list of words: here all of `K` twice (R13) -/
example {α : Type} (L : Language α) (w : List α) (h : w ∈ L∗) : w ++ w ∈ L∗ := by
  rw [Language.mem_kstar] at h ⊢
  obtain ⟨K, hw, hK⟩ := h
  refine ⟨K ++ K, ?_, ?_⟩
  · rw [List.flatten_append]
    rw [← hw]
  · rw [List.forall_mem_append]
    exact ⟨hK, hK⟩

end H118Guide
