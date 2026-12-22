/- Guide for H117 (Thompson's construction: regex to ε-NFA).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` (or `k`) in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (three small automata, a type of
nested pairs, a function that swaps the two sides of every `plus`).
Assumed: Lean basics.
-/
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

open Computability

namespace H117Guide

/-- `none` is a dead state: every edge out of it leads back to it. The only start state is dead. -/
def sink : εNFA Bool (Option ℕ) where
  step
    | none, _ => {none}
    | some n, _ => {some (n + 1), none}
  start := {none}
  accept := {some 0}

/-- The letter `b` leads to the state `b`, from everywhere. There are no ε-moves. -/
def lamp : εNFA Bool Bool where
  step
    | _, some b => {b}
    | _, none => ∅
  start := {false}
  accept := {true}

/-- States are numbers. An ε-move stays in `n`; a letter leads from `n` to `n + 1`. -/
def climb : εNFA Bool ℕ where
  step
    | n, none => {n}
    | n, some _ => {n + 1}
  start := {0}
  accept := {1}

/-- A type for every number: `Tower 2` is `Fin 3 × (Fin 3 × Bool)`. -/
def Tower : ℕ → Type
  | 0 => Bool
  | n + 1 => Fin 3 × Tower n

/-- The two sides of every `plus` change places. -/
def swap {α : Type} : RegularExpression α → RegularExpression α
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => .char a
  | .plus P Q => .plus (swap Q) (swap P)
  | .comp P Q => .comp (swap P) (swap Q)
  | .star P => .star (swap P)

/-! # Part R · Reference entries -/

/-! ## From languages to paths -/

/-! ### R1. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R2. `εNFA.mem_accepts_iff_exists_path` · goal: `w` is accepted → there is an accepting path
`simp only [lemma]` rewrites every place that matches, here for two different automata at once. -/
example {α σ τ : Type} (M : εNFA α σ) (N : εNFA α τ) (w : List α)
    (h : (∃ s₁ s₂ x', s₁ ∈ M.start ∧ s₂ ∈ M.accept ∧ x'.reduceOption = w ∧ M.IsPath s₁ s₂ x') →
      ∃ s₁ s₂ x', s₁ ∈ N.start ∧ s₂ ∈ N.accept ∧ x'.reduceOption = w ∧ N.IsPath s₁ s₂ x') :
    w ∈ M.accepts → w ∈ N.accepts := by
  simp only [εNFA.mem_accepts_iff_exists_path]
  exact h

/-! ## Taking `∃`, `∧`, `∨` apart, and building them -/

/-! ### R3. `rintro ⟨s, x, hs, hx⟩` · goal `(∃ …) → G` → context gains the parts, goal is `G`
For a disjunction, `rintro (h | h)` gives two goals; the parentheses are required. With `rfl` in the
place of an equation `v = e`, every `v` becomes `e`. -/
example {σ β : Type} (A : σ → Prop) (B : σ → β → Prop) (G : Prop) (k : ∀ s x, A s → B s x → G) :
    (∃ s x, A s ∧ B s x) → G := by
  rintro ⟨s, x, hs, hx⟩
  exact k s x hs hx

example (A B G : Prop) (ka : A → G) (kb : B → G) : A ∨ B → G := by
  rintro (h | h)
  · exact ka h
  · exact kb h

example {σ β : Type} (f : β → σ) (B : β → Prop) (Q : σ → Prop) (k : ∀ x, B x → Q (f x)) (v : σ) :
    (∃ x, v = f x ∧ B x) → Q v := by
  rintro ⟨x, rfl, hx⟩
  exact k x hx

/-! ### R4. `exact ⟨s, hs, ht⟩` · closes an `∃` with `∧`s: the objects first, then the proofs, in order
`∃ m ∈ A, …` has a proof of `m ∈ A` right after `m`. With `refine`, write `?_` for a part to prove
later. `.inl h` proves `A ∨ B` from `h : A`, `.inr h` from `h : B`; the same for `p ∈ A ∪ B`.
Membership in a set that is given by a condition with `∧` is a pair of proofs. -/
example {σ : Type} (A : Set σ) (B : σ → Prop) (s : σ) (hs : s ∈ A) (ht : B s) : ∃ m ∈ A, B m := by
  exact ⟨s, hs, ht⟩

example {σ β : Type} (A : σ → Prop) (B : σ → β → Prop) (s : σ) (x : β) (hs : A s) (hx : B s x) :
    ∃ p y, A p ∧ B p y := by
  refine ⟨s, x, hs, ?_⟩
  exact hx

example {σ : Type} (A B : Set σ) (p : σ) (h : p ∈ B) : p ∈ A ∪ B := by
  exact .inr h

example {σ : Type} (B : Set σ) (C : Prop) (p : σ) (hC : C) (hB : p ∈ B) : p ∈ {t | C ∧ t ∈ B} := by
  exact ⟨hC, hB⟩

/-! ### R5. `exact h.elim` · closes any goal from `h : s ∈ ∅` (nothing is in the empty set) -/
example {σ : Type} (s : σ) (G : Prop) (h : s ∈ (∅ : Set σ)) : G := by
  exact h.elim

/-! ### R24. `trivial` · closes the goal `s ∈ Set.univ` (everything is in the set of all elements) -/
example {σ : Type} (s : σ) : s ∈ (Set.univ : Set σ) := by
  trivial

/-! ## Operations on languages -/

/-! ### R6. `Language.mem_one` · goal: `w` is in the language `1` → `w = []`
Membership in a one-word language `{v}` is the equation `w = v`; `change` shows it. `rfl` and patterns with
`rfl` see it without `change`. -/
example {α : Type} (w : List α) (P : Prop → Prop) (h : P (w = [])) : P (w ∈ (1 : Language α)) := by
  rw [Language.mem_one]
  exact h

example {α : Type} (w v : List α) (P : Prop → Prop) (h : P (w = v)) :
    P (w ∈ ({v} : Language α)) := by
  change P (w = v)
  exact h

/-! ### R7. `Language.mem_add` · goal: `w` is in the union `L + K` → `w` is in `L` or in `K` -/
example {α : Type} (L K : Language α) (w : List α) (P : Prop → Prop) (h : P (w ∈ L ∨ w ∈ K)) :
    P (w ∈ L + K) := by
  rw [Language.mem_add]
  exact h

/-! ### R8. `Language.mem_mul` · goal: `w` is in `L * K` → `w` is a word of `L` followed by one of `K` -/
example {α : Type} (L K : Language α) (w : List α) (P : Prop → Prop)
    (h : P (∃ u ∈ L, ∃ v ∈ K, u ++ v = w)) : P (w ∈ L * K) := by
  rw [Language.mem_mul]
  exact h

/-! ## Paths -/

/-! ### R9. `εNFA.IsPath.nil` · closes the goal "a path with no edges from `s` to `s`" -/
example {α σ : Type} (M : εNFA α σ) (s : σ) : M.IsPath s s [] := by
  exact .nil s

/-! ### R10. `εNFA.IsPath.cons` · goal: a path with first label `a` → its first edge, and the remaining path
The first explicit argument is the state `t` after the first edge. The other four can be `_`. -/
example {α σ : Type} (M : εNFA α σ) (s t u : σ) (a : Option α) (x : List (Option α))
    (h1 : t ∈ M.step s a) (h2 : M.IsPath t u x) : M.IsPath s u (a :: x) := by
  refine .cons t _ _ _ _ ?_ ?_
  · exact h1
  · exact h2

/-! ### R11. `cases h` for `h : M.IsPath s u x` · goal list: the path has no edge, or it has a first edge
Unlike `induction`, `cases` accepts any states and labels. A case that they exclude is not there: from
`none` to `some s` there is no path without edges, so only `cons` remains. -/
example {α σ : Type} (M : εNFA α σ) (Q : List (Option α) → Prop) (h0 : Q [])
    (h1 : ∀ s t u a x, t ∈ M.step s a → M.IsPath t u x → Q (a :: x)) (s u : σ)
    (x : List (Option α)) (h : M.IsPath s u x) : Q x := by
  cases h with | nil s => ?_ | cons t s u a x hstep hp => ?_
  · exact h0
  · exact h1 s t u a x hstep hp

example {α σ : Type} (M : εNFA α (Option σ)) (Q : List (Option α) → Prop) (s : σ)
    (k : ∀ t a x, t ∈ M.step none a → M.IsPath t (some s) x → Q (a :: x)) (x : List (Option α))
    (h : M.IsPath none (some s) x) : Q x := by
  cases h with | cons t s u a x hstep hp => ?_
  exact k t a x hstep hp

/-! ### R12. `induction h` for `h : M.IsPath s u x` · goal list: a path without edges, a path with one more
The entry writes `=> ?_` so that both cases show up as goals; in the exercise you may put the tactics
right after each `=>` instead. -/
example {α σ : Type} (M : εNFA α σ) (Q : σ → σ → List (Option α) → Prop) (h0 : ∀ s, Q s s [])
    (h1 : ∀ s t u a x, t ∈ M.step s a → Q t u x → Q s u (a :: x)) (s u : σ) (x : List (Option α))
    (h : M.IsPath s u x) : Q s u x := by
  induction h with | nil s => ?_ | cons t s u a x hstep hp ih => ?_
  · exact h0 s
  · exact h1 s t u a x hstep ih

/-! ### R13. `εNFA.isPath_append` · goal: a path labelled `x ++ y` → a state `t` to cut it at, and two paths -/
example {α σ : Type} (M : εNFA α σ) (s u : σ) (x y : List (Option α)) (P : Prop → Prop)
    (h : P (∃ t, M.IsPath s t x ∧ M.IsPath t u y)) : P (M.IsPath s u (x ++ y)) := by
  rw [εNFA.isPath_append]
  exact h

/-! ### R14. `List.reduceOption_append`, `_cons_of_none`, `_cons_of_some` · goal: the word that labels spell -/
example {α : Type} (x y : List (Option α)) (P : List α → Prop)
    (h : P (x.reduceOption ++ y.reduceOption)) : P (x ++ y).reduceOption := by
  rw [List.reduceOption_append]
  exact h

example {α : Type} (x : List (Option α)) (P : List α → Prop) (h : P x.reduceOption) :
    P (none :: x).reduceOption := by
  rw [List.reduceOption_cons_of_none]
  exact h

example {α : Type} (c : α) (x : List (Option α)) (P : List α → Prop) (h : P (c :: x.reduceOption)) :
    P (some c :: x).reduceOption := by
  rw [List.reduceOption_cons_of_some]
  exact h

/-! ## States and labels of a given form -/

/-! ### R15. `rintro a rfl` · goal `∀ a, p = f a → Q p` → context gains `a`; `p` becomes `f a` everywhere -/
example {τ σ : Type} (f : τ → σ) (Q R : σ → Prop) (p : σ) (hR : R p) (k : ∀ a, R (f a) → Q (f a)) :
    ∀ a, p = f a → Q p := by
  rintro a rfl
  exact k a hR

/-! ### R16. `obtain ⟨a, ha, rfl⟩ := h` for `h : y ∈ f '' A` · `y` becomes `f a`, context gains `ha`
`f '' A` is the set of all `f a` with `a ∈ A`, so `h` holds some `a`, `ha : a ∈ A` and `f a = y`.
The other way round, `⟨a, ha, rfl⟩` proves `f a ∈ f '' A`. -/
example {τ σ : Type} (f : τ → σ) (A : Set τ) (Q : σ → Prop) (y : σ) (k : ∀ a, a ∈ A → Q (f a))
    (h : y ∈ f '' A) : Q y := by
  obtain ⟨a, ha, rfl⟩ := h
  exact k a ha

example {τ σ : Type} (f : τ → σ) (A : Set τ) (a : τ) (ha : a ∈ A) : f a ∈ f '' A := by
  exact ⟨a, ha, rfl⟩

/-! ### R17. `obtain ⟨b, rfl, hb⟩ := H a rfl` · use a fact `H` that asks for an equation
`H` holds for every `a` with `f c = f a`. Choosing `a := c` makes the equation `f c = f c`, and `rfl`
proves it. The result says that `q` is some `f b`, and `rfl` in the pattern puts `f b` for `q`. -/
example {τ σ : Type} (f : τ → σ) (B : τ → τ → Prop) (Q : σ → Prop) (c : τ) (q : σ)
    (k : ∀ b, B c b → Q (f b)) (H : ∀ a, f c = f a → ∃ b, q = f b ∧ B a b) : Q q := by
  obtain ⟨b, rfl, hb⟩ := H c rfl
  exact k b hb

/-! ### R18. `rcases h with h | h` · goal list: `h : p ∈ A ∪ B` → one goal for each set
Each side can carry a pattern. A set `{t | C ∧ t ∈ B}` holds a pair of proofs, so `⟨hC, hB⟩` fits it. -/
example {σ : Type} (A B : Set σ) (p : σ) (G : Prop) (ka : p ∈ A → G) (kb : p ∈ B → G)
    (h : p ∈ A ∪ B) : G := by
  rcases h with h | h
  · exact ka h
  · exact kb h

example {σ : Type} (A B : Set σ) (C : Prop) (p : σ) (G : Prop) (ka : p ∈ A → G) (kb : C → p ∈ B → G)
    (h : p ∈ A ∪ {t | C ∧ t ∈ B}) : G := by
  rcases h with h | ⟨hC, hB⟩
  · exact ka h
  · exact kb hC hB

/-! ### R19. `cases a` for a label `a : Option α` · goal list: `a` is ε (`none`), or a letter (`some c`) -/
example {α : Type} (Q : Option α → Prop) (h0 : Q none) (h1 : ∀ c, Q (some c)) (a : Option α) :
    Q a := by
  cases a with | none => ?_ | some c => ?_
  · exact h0
  · exact h1 c

/-! ### R20. `cases e` for an equation `e` in `σ ⊕ τ` · `.inl a = .inl b`: `b` becomes `a`
`.inl a = .inr b` cannot hold, so `cases e` closes the goal. The same goes for `none = some b`. -/
example {σ τ : Type} (Q : σ → Prop) (a b : σ) (k : Q a) (e : (Sum.inl a : σ ⊕ τ) = .inl b) : Q b := by
  cases e
  exact k

example {σ τ : Type} (G : Prop) (a : σ) (b : τ) (e : (Sum.inl a : σ ⊕ τ) = .inr b) : G := by
  cases e

/-! ## Regular expressions, and types computed from them -/

/-! ### R21. `induction r` for `r : RegularExpression α` · goal list: one goal per constructor, six in all -/
example {α : Type} (Q : RegularExpression α → Prop) (h0 : Q .zero) (h1 : Q .epsilon)
    (hc : ∀ c, Q (.char c)) (hp : ∀ P R, Q P → Q R → Q (.plus P R))
    (hm : ∀ P R, Q P → Q R → Q (.comp P R)) (hs : ∀ P, Q P → Q (.star P)) (r : RegularExpression α) :
    Q r := by
  induction r with
    | zero => ?_ | epsilon => ?_ | char c => ?_ | plus P R ihP ihR => ?_
    | comp P R ihP ihR => ?_ | star P ih => ?_
  · exact h0
  · exact h1
  · exact hc c
  · exact hp P R ihP ihR
  · exact hm P R ihP ihR
  · exact hs P ih

/-! ### R22. `change T` · goal → `T`, if both are the same after unfolding definitions
Use it to compute one step of a function: you write the result, and Lean checks it. -/
example (n : ℕ) (h : Nonempty (Fin 3 × Tower n)) : Nonempty (Tower (n + 1)) := by
  change Nonempty (Fin 3 × Tower n)
  exact h

/-! ### R23. `infer_instance` · closes `Finite T` when Lean can build the proof from the shape of `T`
`Finite` is a type class. Lean knows the finite basic types, and that `σ ⊕ τ`, `σ × τ` and `Option σ` are
finite if `σ` and `τ` are. A hypothesis `h : Finite σ` counts too. -/
example {σ : Type} (h : Finite σ) : Finite (σ × Bool) := by
  infer_instance

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A path whose FIRST STATE has a given form: `sink` never leaves the dead state `none`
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

/-! ### W2. A list with `c` in it splits at `c`, by induction on the list
Either `c` is the head, and the front part is empty. Or `ih` splits the tail, and the head goes in front of
the front part. The `rfl` in the pattern puts `y ++ c :: z` for the tail. -/
example {α : Type} (c : α) (l : List α) (h : c ∈ l) : ∃ y z, l = y ++ c :: z := by
  induction l with | nil => ?_ | cons d l ih => ?_
  · cases h
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨[], l, rfl⟩
  obtain ⟨y, z, rfl⟩ := ih h
  exact ⟨d :: y, z, rfl⟩

/-! ### W3. A path with known labels, taken apart edge by edge (R11): where does `lamp` go?
`hstep.elim` works although the goal shows `lamp.step s none`: Lean unfolds it to `∅`. -/
example (s u : Bool) (x : List (Option Bool)) (h : lamp.IsPath s u (none :: x)) : False := by
  cases h with | cons t s u a x hstep hp => ?_
  exact hstep.elim

example (s u b : Bool) (h : lamp.IsPath s u [some b]) : u = b := by
  cases h with | cons t s u a x hstep hp => ?_
  change t = b at hstep
  cases hp with | nil s => ?_
  exact hstep

/-! ### W4. A path of `climb`, made longer by one letter at the END (R13, R10, R9), and the word it spells -/
example (s t : ℕ) (x : List (Option Bool)) (h : climb.IsPath s t x) :
    climb.IsPath s (t + 1) (x ++ [some true]) := by
  rw [εNFA.isPath_append]
  refine ⟨t, h, ?_⟩
  refine .cons (t + 1) _ _ _ _ rfl ?_
  exact .nil _

example (x : List (Option Bool)) : (x ++ [some true]).reduceOption = x.reduceOption ++ [true] := by
  rw [List.reduceOption_append]
  rw [List.reduceOption_cons_of_some]
  rfl

/-! ### W5. A type computed by recursion: Lean does not look inside `Tower (n + 1)`, so say what it is -/
example (n : ℕ) : Finite (Tower n) := by
  induction n with | zero => ?_ | succ n ih => ?_
  · change Finite Bool
    infer_instance
  change Finite (Fin 3 × Tower n)
  infer_instance

/-! ### W6. A theorem about a function on regular expressions: `change` computes both sides, then `rw` -/
example {α : Type} (r : RegularExpression α) : (swap r).matches' = r.matches' := by
  induction r with
    | zero => ?_ | epsilon => ?_ | char c => ?_ | plus P Q ihP ihQ => ?_
    | comp P Q ihP ihQ => ?_ | star P ih => ?_
  · rfl
  · rfl
  · rfl
  · change (swap Q).matches' + (swap P).matches' = P.matches' + Q.matches'
    rw [ihP, ihQ]
    exact add_comm _ _
  change (swap P).matches' * (swap Q).matches' = P.matches' * Q.matches'
  rw [ihP, ihQ]
  change (swap P).matches'∗ = P.matches'∗
  rw [ih]

end H117Guide
