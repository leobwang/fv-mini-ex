/- Guide for M195 (Union of two ε-NFAs).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` (or `k`) in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an automaton that counts letters,
an automaton with a dead state).
Assumed: Lean basics.
-/
import Mathlib.Computability.EpsilonNFA
import Mathlib.Tactic

namespace M195Guide

/-- States are numbers. An ε-move stays in `n`; a letter leads from `n` to `n + 1`. -/
def climb : εNFA Bool ℕ where
  step
    | n, none => {n}
    | n, some _ => {n + 1}
  start := {0}
  accept := {1}

/-- `none` is a dead state: every edge out of it leads back to it. The only start state is dead. -/
def sink : εNFA Bool (Option ℕ) where
  step
    | none, _ => {none}
    | some n, _ => {some (n + 1), none}
  start := {none}
  accept := {some 0}

/-! # Part R · Reference entries -/

/-! ## From languages to paths -/

/-! ### R1. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R2. `Language.mem_add` · goal: `w` is in the union `L + K` → `w` is in `L` or in `K` -/
example {α : Type} (L K : Language α) (w : List α) (P : Prop → Prop) (h : P (w ∈ L ∨ w ∈ K)) :
    P (w ∈ L + K) := by
  rw [Language.mem_add]
  exact h

/-! ### R3. `εNFA.mem_accepts_iff_exists_path` · goal: `w` is accepted → there is an accepting path
`simp only [lemma]` rewrites every place that matches, here for two different automata at once. -/
example {α σ τ : Type} (M : εNFA α σ) (N : εNFA α τ) (w : List α)
    (h : (∃ s₁ s₂ x', s₁ ∈ M.start ∧ s₂ ∈ M.accept ∧ x'.reduceOption = w ∧ M.IsPath s₁ s₂ x') →
      ∃ s₁ s₂ x', s₁ ∈ N.start ∧ s₂ ∈ N.accept ∧ x'.reduceOption = w ∧ N.IsPath s₁ s₂ x') :
    w ∈ M.accepts → w ∈ N.accepts := by
  simp only [εNFA.mem_accepts_iff_exists_path]
  exact h

/-! ## Taking `∃`, `∧`, `∨` and `∪` apart -/

/-! ### R4. `rintro ⟨s, x, hs, hx⟩` · goal `(∃ …) → G` → context gains the parts, goal is `G`
For a disjunction, `rintro (h | h)` gives two goals; the parentheses are required. -/
example {σ β : Type} (A : σ → Prop) (B : σ → β → Prop) (G : Prop) (k : ∀ s x, A s → B s x → G) :
    (∃ s x, A s ∧ B s x) → G := by
  rintro ⟨s, x, hs, hx⟩
  exact k s x hs hx

example (A B G : Prop) (ka : A → G) (kb : B → G) : A ∨ B → G := by
  rintro (h | h)
  · exact ka h
  · exact kb h

/-! ### R5. `rcases h with h | h` · goal list: `h : p ∈ A ∪ B` → one goal for each set -/
example {σ : Type} (A B : Set σ) (p : σ) (G : Prop) (ka : p ∈ A → G) (kb : p ∈ B → G)
    (h : p ∈ A ∪ B) : G := by
  rcases h with h | h
  · exact ka h
  · exact kb h

/-! ## Paths -/

/-! ### R6. `εNFA.IsPath.nil` · closes the goal "a path with no edges from `s` to `s`" -/
example {α σ : Type} (M : εNFA α σ) (s : σ) : M.IsPath s s [] := by
  exact .nil s

/-! ### R7. `εNFA.IsPath.cons` · goal: a path with first label `a` → its first edge, and the remaining path
The first explicit argument is the state `t` after the first edge. The other four can be `_`. -/
example {α σ : Type} (M : εNFA α σ) (s t u : σ) (a : Option α) (x : List (Option α))
    (h1 : t ∈ M.step s a) (h2 : M.IsPath t u x) : M.IsPath s u (a :: x) := by
  refine .cons t _ _ _ _ ?_ ?_
  · exact h1
  · exact h2

/-! ### R8. `induction h` for `h : M.IsPath s u x` · goal list: a path without edges, a path with one more
The entry writes `=> ?_` so that both cases show up as goals; in the exercise you may put the tactics
right after each `=>` instead. -/
example {α σ : Type} (M : εNFA α σ) (Q : σ → σ → List (Option α) → Prop) (h0 : ∀ s, Q s s [])
    (h1 : ∀ s t u a x, t ∈ M.step s a → Q t u x → Q s u (a :: x)) (s u : σ) (x : List (Option α))
    (h : M.IsPath s u x) : Q s u x := by
  induction h with | nil s => ?_ | cons t s u a x hstep hp ih => ?_
  · exact h0 s
  · exact h1 s t u a x hstep ih

/-! ## States of a given form -/

/-! ### R9. `rintro a rfl` · goal `∀ a, p = f a → Q p` → context gains `a`; `p` becomes `f a` everywhere -/
example {τ σ : Type} (f : τ → σ) (Q R : σ → Prop) (p : σ) (hR : R p) (k : ∀ a, R (f a) → Q (f a)) :
    ∀ a, p = f a → Q p := by
  rintro a rfl
  exact k a hR

/-! ### R10. `obtain ⟨a, ha, rfl⟩ := h` for `h : y ∈ f '' A` · `y` becomes `f a`, context gains `ha`
`f '' A` is the set of all `f a` with `a ∈ A`, so `h` holds some `a`, `ha : a ∈ A` and `f a = y`.
The other way round, `⟨a, ha, rfl⟩` proves `f a ∈ f '' A`.
`rfl` in the pattern needs a variable `y`. If `y` is already of the form `f c`, name the equation: R12. -/
example {τ σ : Type} (f : τ → σ) (A : Set τ) (Q : σ → Prop) (y : σ) (k : ∀ a, a ∈ A → Q (f a))
    (h : y ∈ f '' A) : Q y := by
  obtain ⟨a, ha, rfl⟩ := h
  exact k a ha

example {τ σ : Type} (f : τ → σ) (A : Set τ) (a : τ) (ha : a ∈ A) : f a ∈ f '' A := by
  exact ⟨a, ha, rfl⟩

/-! ### R11. `obtain ⟨b, rfl, hb⟩ := H a rfl` · use a fact `H` that asks for an equation
`H` holds for every `a` with `f c = f a`. Choosing `a := c` makes the equation `f c = f c`, and `rfl`
proves it. The result says that `q` is some `f b`, and `rfl` in the pattern puts `f b` for `q`. -/
example {τ σ : Type} (f : τ → σ) (B : τ → τ → Prop) (Q : σ → Prop) (c : τ) (q : σ)
    (k : ∀ b, B c b → Q (f b)) (H : ∀ a, f c = f a → ∃ b, q = f b ∧ B a b) : Q q := by
  obtain ⟨b, rfl, hb⟩ := H c rfl
  exact k b hb

/-! ### R12. `cases e` for an equation `e` in `σ ⊕ τ` · equal tags: two names become one
Of the two names, the one introduced LATER disappears, whichever side of `e` it is on: here `b`, and `a` in
the second example. There `h` speaks about a state that is already tagged, so its pattern names the equation
`e` (R10 with `e` for `rfl`). Different tags, `.inl a = .inr b`: the equation cannot hold, and `cases e`
closes the goal. The same goes for `none = some b`. -/
example {σ τ : Type} (Q : σ → Prop) (a b : σ) (k : Q a) (e : (Sum.inl a : σ ⊕ τ) = .inl b) : Q b := by
  cases e
  exact k

example {σ τ : Type} (A : Set σ) (Q : σ → Prop) (c : σ) (k : ∀ a, a ∈ A → Q a)
    (h : (Sum.inl c : σ ⊕ τ) ∈ Sum.inl '' A) : Q c := by
  obtain ⟨a, ha, e⟩ := h
  cases e
  exact k c ha

example {σ τ : Type} (G : Prop) (a : σ) (b : τ) (e : (Sum.inl a : σ ⊕ τ) = .inr b) : G := by
  cases e

/-! ## Building the result -/

/-! ### R13. `exact .inl h` · closes `A ∨ B` from `h : A`; `.inr` from a proof of `B`
A proof of `p ∈ A ∪ B` is built the same way. An `∃` with `∧`s is built with `⟨…⟩`: the objects first,
then the proofs in order. -/
example (A B : Prop) (h : A) : A ∨ B := by
  exact .inl h

example {σ : Type} (A B : Set σ) (p : σ) (h : p ∈ B) : p ∈ A ∪ B := by
  exact .inr h

example {σ : Type} (A B : σ → Prop) (s : σ) (hs : A s) (ht : B s) : ∃ p, A p ∧ B p := by
  exact ⟨s, hs, ht⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about every path of `climb`, by induction on the path (R8): it never goes down
`cases a` splits the label into `none` and `some b`. In both cases `change` shows what `hstep` says. -/
example (s u : ℕ) (x : List (Option Bool)) (h : climb.IsPath s u x) : s ≤ u := by
  induction h with | nil s => ?_ | cons t s u a x hstep hp ih => ?_
  · exact le_refl s
  cases a with | none => ?_ | some b => ?_
  · change t = s at hstep
    omega
  · change t = s + 1 at hstep
    omega

/-! ### W2. A path whose FIRST STATE has a given form: `sink` never leaves the dead state `none`
`induction h` refuses `h : sink.IsPath none q x`, because `none` is not a variable. So the statement has
a variable `p` in the path, and the equation `p = none` after it. The equation is then part of what is
proved by induction, and `ih` asks for the same equation about the next state `r`. -/
theorem sink_stays (p q : Option ℕ) (x : List (Option Bool)) (h : sink.IsPath p q x) :
    p = none → q = none := by
  induction h with | nil p => ?_ | cons r p q a x hstep hp ih => ?_
  · intro hp
    exact hp
  rintro rfl
  change r = none at hstep
  exact ih hstep

/-! ### W3. From paths to the language, left to right: `sink` accepts nothing (R3, R4, W2, R12) -/
example (w : List Bool) : w ∈ sink.accepts → False := by
  simp only [εNFA.mem_accepts_iff_exists_path]
  rintro ⟨p, q, x, hp, hq, hx, h⟩
  have hn := sink_stays p q x h hp
  change q = some 0 at hq
  rw [hn] at hq
  cases hq

/-! ### W4. The other direction, a word is accepted: give the two states, the labels and the path
The path has two edges, an ε-move and a letter. `reduceOption` drops the `none`. -/
example : [true] ∈ climb.accepts := by
  simp only [εNFA.mem_accepts_iff_exists_path]
  refine ⟨0, 1, [none, some true], rfl, rfl, rfl, ?_⟩
  refine .cons 0 _ _ _ _ rfl ?_
  refine .cons 1 _ _ _ _ rfl ?_
  exact .nil 1

end M195Guide
