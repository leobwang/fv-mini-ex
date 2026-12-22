/- Guide for H143 (A selection-pushdown pass is sound under bag semantics).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `h`, `k` or `g` that ends an entry is only there to finish the example.
The entries on datatypes use two toy languages, set expressions (`Src`) and signals (`Sig n`), NOT the
exercise's conditions and queries; every tactic behaves the same on both.
Part W: worked combinations on the toys and on plain bags.
Assumed: Lean basics.
-/
import Mathlib

namespace H143Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- A number below 5, if `k` is one. -/
def pick? (k : ℕ) : Option (Fin 5) :=
  if h : k < 5 then some ⟨k, h⟩ else none

/-- Expressions for sets of integers: a given set, "remove what `p` accepts", "common elements". -/
inductive Src
  | base (A : Set ℤ)
  | drop (p : ℤ → Bool) (e : Src)
  | both (e₁ e₂ : Src)

/-- The set of integers an expression stands for. -/
def den : Src → Set ℤ
  | .base A => A
  | .drop p e => {x | x ∈ den e ∧ p x = false}
  | .both e₁ e₂ => den e₁ ∩ den e₂

/-- The same expression, if it contains no `drop`; `none` otherwise. -/
def noDrop? : Src → Option Src
  | .base A => some (.base A)
  | .drop _ _ => none
  | .both e₁ e₂ => do
      let a ← noDrop? e₁
      let b ← noDrop? e₂
      return .both a b

/-- Signals with `n` channels: an input, an amplifier, two signals side by side. The index `n` is a
part of the type, and `join` changes it. -/
inductive Sig : ℕ → Type
  | inp (n : ℕ) : Sig n
  | gain {n : ℕ} (c : ℤ) (s : Sig n) : Sig n
  | join {n m : ℕ} (s : Sig n) (t : Sig m) : Sig (n + m)

/-- The channel values when every input channel carries `x`. -/
def val (x : ℤ) : {n : ℕ} → Sig n → List ℤ
  | _, .inp n => List.replicate n x
  | _, .gain c s => (val x s).map (fun y => c * y)
  | _, .join s t => val x s ++ val x t

/-- Amplify by `c`, as close to the inputs as possible. -/
def pushGain (c : ℤ) : {n : ℕ} → Sig n → Sig n
  | _, .gain d s => .gain d (pushGain c s)
  | _, .join s t => .join (pushGain c s) (pushGain c t)
  | _, s => .gain c s

/-! # Part R · Reference entries -/

/-! ## Functions that may fail: `Option` -/

/-! ### R1. `unfold f at h` · context: the name `f` in `h` → its body -/
example (k : ℕ) (a : Fin 5) (G : Prop)
    (g : (if h : k < 5 then some (⟨k, h⟩ : Fin 5) else none) = some a → G)
    (h : pick? k = some a) : G := by
  unfold pick? at h
  exact g h

/-! ### R2. `split at h`, `rename_i hc` · goal list: one goal per branch of the `if` in `h`; the context
gains the branch's condition, without a name. `rename_i hc` names it. -/
example {α : Type} (c : Prop) [Decidable c] (f : c → α) (a : α) (G : Prop)
    (g₁ : ∀ hc : c, some (f hc) = some a → G) (g₂ : ¬c → (none : Option α) = some a → G)
    (h : (if hc : c then some (f hc) else none) = some a) : G := by
  split at h
  · rename_i hc
    exact g₁ hc h
  · rename_i hc
    exact g₂ hc h

/-! ### R3. `cases h` · `h : some a = some b`: `b` is replaced by `a` everywhere, `h` disappears.
`h : none = some b`: the goal is closed, because no case is possible. -/
example {α : Type} (a b : α) (P : α → Prop) (k : P a) (h : some a = some b) : P b := by
  cases h
  exact k

example {α : Type} (b : α) (G : Prop) (h : none = some b) : G := by
  cases h

/-! ### R4. `Fin.append_left` · `Fin.append u v (Fin.castAdd m j) = u j` · closes this goal
`Fin.append u v` is `u` followed by `v`. `Fin.castAdd m j` is column `j`, seen as a column of the longer
row: the same number, a larger type. If you know `i.val < n`, column `i` of the longer row IS such a
column, by computation (second example). -/
example {α : Type} {n m : ℕ} (u : Fin n → α) (v : Fin m → α) (j : Fin n) :
    Fin.append u v (Fin.castAdd m j) = u j := by
  exact Fin.append_left u v j

example {n m : ℕ} (i : Fin (n + m)) (hlt : i.val < n) : Fin.castAdd m ⟨i.val, hlt⟩ = i := by
  rfl

/-! ### R5. `induction e generalizing e' with | …` · goal list: one goal per constructor; the IH holds for
EVERY `e'`, and it asks for the hypothesis about that `e'` -/
example (Q : Src → Src → Prop)
    (kb : ∀ A e', noDrop? (.base A) = some e' → Q (.base A) e')
    (kd : ∀ p e e', (∀ {e' : Src}, noDrop? e = some e' → Q e e') →
      noDrop? (.drop p e) = some e' → Q (.drop p e) e')
    (kj : ∀ e₁ e₂ e', (∀ {e' : Src}, noDrop? e₁ = some e' → Q e₁ e') →
      (∀ {e' : Src}, noDrop? e₂ = some e' → Q e₂ e') →
      noDrop? (.both e₁ e₂) = some e' → Q (.both e₁ e₂) e')
    {e e' : Src} (h : noDrop? e = some e') : Q e e' := by
  induction e generalizing e' with
    | base A => ?_
    | drop p e ih => ?_
    | both e₁ e₂ ih₁ ih₂ => ?_
  exact kb A e' h
  exact kd p e e' ih h
  exact kj e₁ e₂ e' ih₁ ih₂ h

/-! ### R6. `simp only [f]`, `simp only [f] at h` · goal or context: a recursive function on a constructor
→ the right side of its arm -/
example (e₁ e₂ : Src) (P : Option Src → Prop)
    (h : P (do let a ← noDrop? e₁; let b ← noDrop? e₂; pure (Src.both a b))) :
    P (noDrop? (.both e₁ e₂)) := by
  simp only [noDrop?]
  exact h

example (x c d : ℤ) {n : ℕ} (s : Sig n) (P : List ℤ → Prop)
    (h : P ((val x (pushGain c s)).map (fun y => d * y))) :
    P (val x (pushGain c (.gain d s))) := by
  simp only [pushGain]
  simp only [val]
  exact h

/-! ### R7. `Option.bind_eq_some_iff` and three helpers · goal, or context with `at h`: a `do` block that
returned `some c` → one `∃` per `←`: each step returned something -/
example {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → γ) (c : γ) (P : Prop → Prop)
    (h : P (∃ a, x = some a ∧ ∃ b, y = some b ∧ f a b = c)) :
    P ((do let a ← x; let b ← y; pure (f a b)) = some c) := by
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
  exact h

/-! ### R8. `obtain ⟨a, ha, b, hb, rfl⟩ := h` · context: `h` is taken apart into its witnesses and facts;
`rfl` in the place of `f a b = c` replaces `c` by `f a b` everywhere -/
example {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → γ) (c : γ) (P : γ → Prop)
    (k : ∀ a b, x = some a → y = some b → P (f a b))
    (h : ∃ a, x = some a ∧ ∃ b, y = some b ∧ f a b = c) : P c := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact k a b ha hb

/-! ### R9. `simp only [L ha]`, `simp only [ih]` · goal: rewrite with a fact that has a hypothesis (give it
the proof `ha`), or with a fact that holds for all `c` (Lean finds the `c`) -/
example (e a : Src) (L : ∀ {s s' : Src}, noDrop? s = some s' → den s = den s')
    (ha : noDrop? e = some a) (P : Set ℤ → Prop) (h : P (den a)) : P (den e) := by
  simp only [L ha]
  exact h

example {α : Type} (f g : ℤ → α) (ih : ∀ c, f c = g c) (d : ℤ) (P : α → Prop) (h : P (g d)) :
    P (f d) := by
  simp only [ih]
  exact h

/-! ## Bags -/

/-! ### R10. `induction S using Multiset.induction_on with | empty => … | cons a S ih => …` · goal list:
the empty bag `0`, and the bag `a ::ₘ S`, which is `S` with one more copy of `a` -/
example {α : Type} (P : Multiset α → Prop) (k0 : P 0) (k1 : ∀ a S, P S → P (a ::ₘ S))
    (S : Multiset α) : P S := by
  induction S using Multiset.induction_on with
    | empty => ?_
    | cons a S ih => ?_
  exact k0
  exact k1 a S ih

/-! ### R11. `Multiset.cons_bind` · `(a ::ₘ S).bind f = f a + S.bind f` · goal: the first round of a loop -/
example {α β : Type} (a : α) (S : Multiset α) (f : α → Multiset β) (P : Multiset β → Prop)
    (h : P (f a + S.bind f)) : P ((a ::ₘ S).bind f) := by
  rw [Multiset.cons_bind]
  exact h

/-! ### R12. `Multiset.filter_add` · goal: a filter on a sum of bags → a filter on each summand -/
example {α : Type} (q : α → Prop) [DecidablePred q] (S T : Multiset α) (P : Multiset α → Prop)
    (h : P (Multiset.filter q S + Multiset.filter q T)) : P (Multiset.filter q (S + T)) := by
  rw [Multiset.filter_add]
  exact h

/-! ### R13. `Multiset.filter_map` · goal: filter after `map f` → filter with `q ∘ f` first, then `map f` -/
example {α β : Type} (q : β → Prop) [DecidablePred q] (f : α → β) (S : Multiset α)
    (P : Multiset β → Prop) (h : P (Multiset.map f (Multiset.filter (q ∘ f) S))) :
    P (Multiset.filter q (Multiset.map f S)) := by
  rw [Multiset.filter_map]
  exact h

/-! ### R14. `simp only [Function.comp_def, hp]` · goal: carry out `∘`, then rewrite with `hp` under the
`fun`, where `rw` cannot go. Here `hp` says that `q` ignores the second part of a pair. -/
example {α β : Type} (q : α × β → Bool) (r : α → Bool) (hp : ∀ a b, q (a, b) = r a) (a : α)
    (T : Multiset β) (P : Multiset β → Prop) (h : P (Multiset.filter (fun _ => r a = true) T)) :
    P (Multiset.filter ((fun z => q z = true) ∘ fun b => (a, b)) T) := by
  simp only [Function.comp_def]
  simp only [hp]
  exact h

/-! ### R15. `by_cases h : A` · goal list: two goals; the context gains `h : A` or `h : ¬A` -/
example (A G : Prop) (g₁ : A → G) (g₂ : ¬A → G) : G := by
  by_cases h : A
  · exact g₁ h
  · exact g₂ h

/-! ### R16. `simp [h]` · goal: `h` decides the condition of a filter. A condition that is always true keeps
the whole bag, one that is always false leaves `0`; a new element `a` stays or goes. -/
example {α : Type} (b : Bool) (h : b = true) (S : Multiset α) (P : Multiset α → Prop) (k : P S) :
    P (Multiset.filter (fun _ => b = true) S) := by
  simp [h]
  exact k

example {α : Type} (b : Bool) (h : ¬b = true) (S : Multiset α) (P : Multiset α → Prop) (k : P 0) :
    P (Multiset.filter (fun _ => b = true) S) := by
  simp [h]
  exact k

example {α : Type} (r : α → Bool) (a : α) (h : r a = true) (S : Multiset α) (P : Multiset α → Prop)
    (k : P (a ::ₘ Multiset.filter (fun x => r x = true) S)) :
    P (Multiset.filter (fun x => r x = true) (a ::ₘ S)) := by
  simp [h]
  exact k

example {α : Type} (r : α → Bool) (a : α) (h : ¬r a = true) (S : Multiset α) (P : Multiset α → Prop)
    (k : P (Multiset.filter (fun x => r x = true) S)) :
    P (Multiset.filter (fun x => r x = true) (a ::ₘ S)) := by
  simp [h]
  exact k

/-! ## Trees with an index: the two inductions on a query -/

/-! ### R17. `induction s with | inp n => … | gain c s ih => … | join s t ihs iht => …` · goal list: one
goal per constructor, one IH per recursive argument.
Second example: a variable `w` whose type mentions the index `n`. The index changes from goal to goal, so
Lean generalizes `w` by itself, and each IH holds for EVERY `w`. -/
example (P : {n : ℕ} → Sig n → Prop) (ki : ∀ n, P (.inp n))
    (kg : ∀ {n : ℕ} (c : ℤ) (s : Sig n), P s → P (.gain c s))
    (kj : ∀ {n m : ℕ} (s : Sig n) (t : Sig m), P s → P t → P (.join s t)) {n : ℕ} (s : Sig n) :
    P s := by
  induction s with
    | inp n => ?_
    | gain c s ih => ?_
    | join s t ihs iht => ?_
  exact ki n
  exact kg c s ih
  exact kj s t ihs iht

example (P : {n : ℕ} → (Fin n → ℤ) → Sig n → Prop) (ki : ∀ n w, P w (.inp n))
    (kg : ∀ {n : ℕ} (w : Fin n → ℤ) (c : ℤ) (s : Sig n), (∀ w, P w s) → P w (.gain c s))
    (kj : ∀ {n m : ℕ} (w : Fin (n + m) → ℤ) (s : Sig n) (t : Sig m),
      (∀ w, P w s) → (∀ w, P w t) → P w (.join s t))
    {n : ℕ} (w : Fin n → ℤ) (s : Sig n) : P w s := by
  induction s with
    | inp n => ?_
    | gain c s ih => ?_
    | join s t ihs iht => ?_
  exact ki n w
  exact kg w c s ih
  exact kj w s t ihs iht

/-! ### R18. `split`, then `next a h => …` · goal list: one goal per arm of the `match` in the goal; the
context gains the equation that selects the arm. `next a h =>` names what the arm introduced. -/
example {β : Type} (k : ℕ) (f : Fin 5 → β) (b : β) (P : β → Prop)
    (g₁ : ∀ a, pick? k = some a → P (f a)) (g₂ : pick? k = none → P b) :
    P (match pick? k with
      | some a => f a
      | none => b) := by
  split
  · next a h =>
    exact g₁ a h
  · next h =>
    exact g₂ h

/-! ### R19. `Multiset.filter_comm` · closes: two filters in either order keep the same copies -/
example {α : Type} (q r : α → Prop) [DecidablePred q] [DecidablePred r] (S : Multiset α) :
    Multiset.filter q (Multiset.filter r S) = Multiset.filter r (Multiset.filter q S) := by
  rw [Multiset.filter_comm]

/-! ### R20. `Multiset.filter_sub` · goal: a filter on a difference of bags → the difference of the filters -/
example {α : Type} [DecidableEq α] (q : α → Prop) [DecidablePred q] (S T : Multiset α)
    (P : Multiset α → Prop) (h : P (Multiset.filter q S - Multiset.filter q T)) :
    P (Multiset.filter q (S - T)) := by
  rw [Multiset.filter_sub]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. What `pick?` returns (R1, R2, R3), and two calls in a `do` block (R7, R8, R9) -/
theorem pick_val {k : ℕ} {a : Fin 5} (h : pick? k = some a) : k = a.val := by
  unfold pick? at h
  split at h
  · cases h
    rfl
  · cases h

example (x y s : ℕ) (h : (do let a ← pick? x; let b ← pick? y; pure (a.val + b.val)) = some s) :
    x + y = s := by
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  simp only [pick_val ha, pick_val hb]

/-! ### W2. A nested loop makes `card S * card T` rounds: R10, R11 -/
example (S T : Multiset ℕ) :
    Multiset.card (S.bind (fun x => T.map (fun y => x + y))) = Multiset.card S * Multiset.card T := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.cons_bind, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons]
    ring

/-! ### W3. A test on the outer element, for one round of the loop: R13, R14, R15, R16 -/
example (a : ℕ) (T : Multiset ℕ) :
    Multiset.card ((T.map (fun y => (a, y))).filter (fun z => z.1 < 5)) =
      if a < 5 then Multiset.card T else 0 := by
  rw [Multiset.filter_map]
  simp only [Function.comp_def]
  by_cases h : a < 5
  · simp [h]
  · simp [h]

/-! ### W4. Pushing an amplifier down keeps the value, for EVERY `s`: R17, R6 with R9, `rfl` on the leaf -/
example (x c : ℤ) {n : ℕ} (s : Sig n) : val x (pushGain c s) = val x (.gain c s) := by
  induction s with
  | inp n => rfl
  | gain d s ih =>
    simp only [pushGain, val, ih, List.map_map]
    simp only [Function.comp_def, mul_left_comm]
  | join s t ihs iht => simp only [pushGain, val, ihs, iht, List.map_append]

end H143Guide
