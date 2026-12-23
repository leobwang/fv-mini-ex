/- Guide for H135 (A single-server register is linearizable).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g` in an entry is only there to finish the example; it shows what the goal became.
Some entries use the guide's own toys, NOT the exercise's register and server:
  `Stop`, `ride`: an elevator makes a list of stops, and `ride x ss` is the floor where it ends;
  `Till`: a shop with four clerks. `Ring` is its step relation, `CanReach` its reachable states.
Part W: worked combinations, on the toys and on lists of numbers.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace H135Guide

/-- Toy: what the elevator does at a stop. It goes up `k` floors, or jumps to floor `k`. -/
inductive Move
  | up (k : ℕ)
  | jump (k : ℕ)

/-- Toy: one stop, with a number, a move, and the fare if it was paid. -/
structure Stop where
  no : ℕ
  move : Move
  fare : Option ℕ

/-- Toy: the floor where the elevator ends when it starts on floor `x`. -/
def ride : ℕ → List Stop → ℕ
  | x, [] => x
  | x, s :: ss =>
    match s.move with
    | .up k => ride (x + k) ss
    | .jump k => ride k ss

/-- Toy state of a shop: the money in the till, the number of sales, and the sales of each clerk. -/
structure Till where
  cash : ℕ
  sales : ℕ
  clerk : Fin 4 → ℕ

/-- Toy start: nothing sold yet. -/
def Start (t : Till) : Prop := t.cash = 0 ∧ t.sales = 0 ∧ ∀ i, t.clerk i = 0

/-- Toy steps: clerk `i` sells something for `k ≥ 5` coins; or clerk `i` ends the shift. -/
inductive Ring (t : Till) : Till → Prop
  | sell (i : Fin 4) (k : ℕ) (h : 5 ≤ k) :
      Ring t { cash := t.cash + k, sales := t.sales + 1,
               clerk := Function.update t.clerk i (t.clerk i + 1) }
  | leave (i : Fin 4) (h : 0 < t.clerk i) : Ring t { t with clerk := Function.update t.clerk i 0 }

/-- A run of zero or more steps leads from a start state to `t`. -/
def CanReach (t : Till) : Prop := ∃ t₀, Start t₀ ∧ Relation.ReflTransGen Ring t₀ t

/-! # Part R · Reference entries -/

/-! ## Replaying a list -/

/-! ### R1. `induction σ generalizing x with | nil => ?_ | cons r rs ih => ?_` · goal list: two goals
`generalizing x` puts `∀ x` into `ih`. You need it when the function is called on the tail with another
value than `x`. -/
example {α : Type} (P : ℕ → List α → Prop) (x : ℕ) (σ : List α) (g₀ : ∀ x, P x [])
    (g : ∀ x r rs, (∀ x, P x rs) → P x (r :: rs)) : P x σ := by
  induction σ generalizing x with
  | nil => ?_
  | cons r rs ih => ?_
  · exact g₀ x
  · exact g x r rs ih

/-! ### R2. `rcases s with ⟨n, k | k, p⟩` · goal list: `s` → its fields, one goal per kind of move
`⟨…⟩` names the fields of a structure, and `|` separates the constructors of the second field. -/
example (P : Stop → Prop) (s : Stop) (g₁ : ∀ n k p, P ⟨n, .up k, p⟩)
    (g₂ : ∀ n k p, P ⟨n, .jump k, p⟩) : P s := by
  rcases s with ⟨n, k | k, p⟩
  · exact g₁ n k p
  · exact g₂ n k p

/-! ### R3. `simp [ride]` · goal: a recursive function on `s :: ss` → one step of it
`simp [ride, ih]` also rewrites with the induction hypothesis; `simp` can then close the goal. -/
example (P : ℕ → Prop) (x n k : ℕ) (p : Option ℕ) (ss : List Stop) (g : P (ride (x + k) ss)) :
    P (ride x (⟨n, .up k, p⟩ :: ss)) := by
  simp only [ride]
  exact g

/-! ### R4. `Bool.and_assoc` · goal: `a && b && c` → `a && (b && c)`
`&&` groups to the left, so `a && b && c` is `(a && b) && c`. -/
example (P : Bool → Prop) (a b c : Bool) (g : P (a && (b && c))) : P (a && b && c) := by
  rw [Bool.and_assoc]
  exact g

/-! ## Cutting a list -/

/-! ### R5. `obtain ⟨A, B, hAB⟩ := List.append_of_mem h` · context: `h : a ∈ l` → `l` is cut at `a` -/
example {α : Type} (G : Prop) (l : List α) (a : α) (h : a ∈ l) (g : ∀ A B, l = A ++ a :: B → G) :
    G := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem h
  exact g A B hAB

/-! With `rfl` in place of `hAB`, `l` disappears and `A ++ a :: B` takes its place everywhere. -/
example {α : Type} (P : List α → Prop) (l : List α) (a : α) (h : a ∈ l)
    (g : ∀ A B, P (A ++ a :: B)) : P l := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  exact g A B

/-! ### R6. `List.mem_finRange i`, `List.nodup_finRange n` · context: facts about `List.finRange n`
`List.finRange n` is the list of all elements of `Fin n`: each is in it, and none occurs twice. -/
example (n : ℕ) (i : Fin n) (G : Prop)
    (g : i ∈ List.finRange n → (List.finRange n).Nodup → G) : G := by
  have hi := List.mem_finRange i
  have hnd := List.nodup_finRange n
  exact g hi hnd

/-! ### R7. `apply List.filterMap_congr` · goal: two `filterMap`s of one list → equal at each element
`l.filterMap f` applies `f` to each element, drops every `none`, and keeps `x` for every `some x`. -/
example {α β : Type} (l : List α) (f g : α → Option β) (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  apply List.filterMap_congr
  exact h

/-! ### R8. `grind` · closes a goal about the elements of a cut list without repetitions
An element of `A` is not `a`, because `a` would occur twice. -/
example {α β : Type} (f g : α → β) (A B : List α) (a : α) (hnd : (A ++ a :: B).Nodup)
    (hfg : ∀ x, x ≠ a → f x = g x) : ∀ x ∈ A, f x = g x := by
  grind

/-! ### R9. `List.filterMap_append`, `List.filterMap_cons` · goal: `filterMap` of a cut list, in parts
`List.filterMap_cons` leaves a `match` on `f a`; the hypothesis `h` decides it. -/
example {α β : Type} (P : List β → Prop) (f : α → Option β) (A B : List α) (a : α) (r : β)
    (h : f a = some r) (g : P (A.filterMap f ++ r :: B.filterMap f)) :
    P ((A ++ a :: B).filterMap f) := by
  simp only [List.filterMap_append, List.filterMap_cons, h]
  exact g

/-! ### R10. `exact List.perm_middle` · closes: an element moves from the middle to the front
`l₁.Perm l₂`: the two lists have the same elements, equally often, in any order. -/
example {α : Type} (r : α) (X Y : List α) : (X ++ r :: Y).Perm (r :: (X ++ Y)) := by
  exact List.perm_middle

/-! ## One step of the protocol -/

/-! ### R11. `cases hstep with | sell i k h => ?_ | leave i h => ?_` · goal list: one goal per action
The next state `t'` is replaced by what the action builds, and the guard enters the context. -/
example (t t' : Till) (P : Till → Prop) (hstep : Ring t t')
    (g₁ : ∀ i k, 5 ≤ k → P { cash := t.cash + k, sales := t.sales + 1,
                              clerk := Function.update t.clerk i (t.clerk i + 1) })
    (g₂ : ∀ i, 0 < t.clerk i → P { t with clerk := Function.update t.clerk i 0 }) : P t' := by
  cases hstep with
  | sell i k h => ?_
  | leave i h => ?_
  · exact g₁ i k h
  · exact g₂ i h

/-! ### R12. `refine ⟨L ++ [k], ?_, ?_⟩` · goal list: give the witness now, prove its properties next -/
example (P Q : List ℕ → Prop) (L : List ℕ) (k : ℕ) (g₁ : P (L ++ [k])) (g₂ : Q (L ++ [k])) :
    ∃ M, P M ∧ Q M := by
  refine ⟨L ++ [k], ?_, ?_⟩
  · exact g₁
  · exact g₂

/-! ### R13. `grind [Function.update_apply]` · closes a goal about one updated entry
`Function.update f k v` is `f` with the value at `k` replaced by `v`. The lemma says
`Function.update f k v i = if i = k then v else f i`, and `grind` splits the `if`. -/
example (f : Fin 4 → ℕ) (k : Fin 4) (m : ℕ) (hf : ∀ i, f i ≤ m) :
    ∀ i, Function.update f k 0 i ≤ m := by
  grind [Function.update_apply]

/-! It also proves that an update changes nothing at the other indices. -/
example (f : Fin 4 → ℕ) (k : Fin 4) (v : ℕ) : ∀ i, i ≠ k → Function.update f k v i = f i := by
  grind [Function.update_apply]

/-! ## Counting: how to prove that two lists are reorderings of each other -/

/-! ### R14. `rw [List.perm_iff_count]` · goal: `Perm` → every element occurs equally often
`List.count a l` is the number of times `a` occurs in `l`. -/
example {α : Type} [DecidableEq α] (K L : List α) (g : ∀ a, List.count a K = List.count a L) :
    K.Perm L := by
  rw [List.perm_iff_count]
  exact g

/-! ### R15. `List.count_append`, `List.count_cons`, `List.count_nil` · goal: a count → a sum
`b == a` is the Boolean test of `b = a`. -/
example {α : Type} [DecidableEq α] (P : ℕ → Prop) (K L : List α) (a b : α)
    (g : P (List.count a K + (List.count a L + if (b == a) = true then 1 else 0))) :
    P (List.count a (K ++ b :: L)) := by
  simp only [List.count_append, List.count_cons]
  exact g

/-! ### R16. `omega` · closes a goal of linear arithmetic over ℕ, from the hypotheses
It treats a count as an unknown number, and an `if` over ℕ too. That is enough here: the `if` is at least 0. -/
example {α : Type} [DecidableEq α] (K L : List α) (a b : α)
    (h : List.count a K = List.count a L + if (b == a) = true then 1 else 0) :
    List.count a L ≤ List.count a K := by
  omega

/-! ### R17. `List.map_append`, `List.map_cons` · goal: `map` of a cut list, in parts -/
example {α β : Type} (P : List β → Prop) (f : α → β) (K L : List α) (a : α)
    (g : P (K.map f ++ f a :: L.map f)) : P ((K ++ a :: L).map f) := by
  simp only [List.map_append, List.map_cons]
  exact g

/-! ## Finding an entry in a list of pairs -/

/-! ### R18. `rw [h.mem_iff]`, `List.mem_append` · goal: membership moves along `h : K.Perm L` -/
example {α : Type} (K L M : List α) (a : α) (h : K.Perm (L ++ M)) (g : a ∈ L ∨ a ∈ M) : a ∈ K := by
  rw [h.mem_iff]
  rw [List.mem_append]
  exact g

/-! ### R19. `rw [List.mem_map] at h`, then `obtain ⟨⟨_, k⟩, hk, rfl⟩ := h` · context: find the pair
`h : a ∈ L.map Prod.fst` says that `a` is the first half of some pair in `L`. -/
example {α : Type} (G : Prop) (L : List (α × ℕ)) (a : α) (h : a ∈ L.map Prod.fst)
    (g : ∀ k, (a, k) ∈ L → G) : G := by
  rw [List.mem_map] at h
  obtain ⟨⟨_, k⟩, hk, rfl⟩ := h
  exact g k hk

/-! ### R20. `simp [List.pairwise_append]` · goal: `Pairwise` of a cut list → facts about the parts
`l.Pairwise R`: `R a b` holds whenever `a` stands before `b` in `l`. `simpa [List.pairwise_append] using h`
does this to `h` too: it closes the goal when only parts that `R` does not read have changed. -/
example (A B : List (ℕ × ℕ)) (x y k : ℕ)
    (h : (A ++ (x, k) :: B).Pairwise (fun a b => a.2 < b.2)) :
    (A ++ (y, k) :: B).Pairwise (fun a b => a.2 < b.2) := by
  simpa [List.pairwise_append] using h

/-! ### R21. `List.forall_mem_append`, `List.forall_mem_cons` · goal: "for all in a cut list", in parts -/
example {α : Type} (Q : α → Prop) (A B : List α) (a : α)
    (g : (∀ x ∈ A, Q x) ∧ Q a ∧ ∀ x ∈ B, Q x) : ∀ x ∈ A ++ a :: B, Q x := by
  rw [List.forall_mem_append]
  rw [List.forall_mem_cons]
  exact g

/-! ### R22. `cases m` · goal list: one goal per constructor, so that a `match` on `m` can be evaluated
`cases m <;> simp [ride]` does both and evaluates each goal. -/
example (P : ℕ → Prop) (m : Move) (x n : ℕ) (g₁ : ∀ k, P (ride x [⟨n, .up k, none⟩]))
    (g₂ : ∀ k, P (ride x [⟨n, .jump k, none⟩])) : P (ride x [⟨n, m, none⟩]) := by
  cases m
  · exact g₁ _
  · exact g₂ _

/-! ## Order in a list -/

/-! ### R23. `rw [List.pairwise_map]` · goal: `Pairwise` of a `map` → `Pairwise` of the list itself -/
example {α β : Type} (R : β → β → Prop) (f : α → β) (L : List α)
    (g : L.Pairwise (fun a b => R (f a) (f b))) : (L.map f).Pairwise R := by
  rw [List.pairwise_map]
  exact g

/-! ### R24. `apply h.imp_of_mem` · goal: `Pairwise S` → "`R` implies `S`" for two elements of the list -/
example {α : Type} (R S : α → α → Prop) (L : List α) (h : L.Pairwise R)
    (g : ∀ a b, a ∈ L → b ∈ L → R a b → S a b) : L.Pairwise S := by
  apply h.imp_of_mem
  intro a b
  exact g a b

/-! ### R25. `rintro ⟨t, ht, hlt⟩` · goal `¬ ∃ …` → `False`, with the parts of the `∃` in the context
`rintro` also looks through a definition that is a name for an `∃`. -/
example (A B : ℕ → Prop) (g : ∀ t, A t → B t → False) : ¬ ∃ t, A t ∧ B t := by
  rintro ⟨t, ht, hlt⟩
  exact g t ht hlt

/-! ## Runs -/

/-! ### R26. `obtain ⟨x, ha, hb⟩ := h` · context: `h : ∃ x, A x ∧ B x` → `x`, `ha : A x`, `hb : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, ha, hb⟩ := h
  exact g x ha hb

/-! `obtain` also looks through a definition: `Start t` is a name for an `∧`. -/
example (t : Till) (G : Prop) (h : Start t)
    (g : t.cash = 0 → t.sales = 0 → (∀ i, t.clerk i = 0) → G) : G := by
  obtain ⟨hc, hs, hz⟩ := h
  exact g hc hs hz

/-! ### R27. `induction hr with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! # Part W · Worked combinations -/

/-! ### W1. Two rides, one after the other: R1, R2, R3 -/
theorem ride_append (x : ℕ) (ss us : List Stop) : ride x (ss ++ us) = ride (ride x ss) us := by
  induction ss generalizing x with
  | nil => simp [ride]
  | cons s ss ih =>
    rcases s with ⟨n, k | k, p⟩
    · simp [ride, ih]
    · simp [ride, ih]

/-! ### W2. A filter that drops one element of a list without repetitions: R5, then R8 -/
example (l : List ℕ) (a : ℕ) (hnd : l.Nodup) (h : a ∈ l) :
    ∃ A B, l = A ++ a :: B ∧ ∀ x ∈ A ++ B, x ≠ a := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  refine ⟨A, B, rfl, ?_⟩
  grind

/-! ### W3. Counting: combine two reorderings: R14, then R15 and R16 -/
example (K L M : List ℕ) (r : ℕ) (hp : K.Perm (L ++ M)) (hq : M.Perm [r]) : K.Perm (r :: L) := by
  rw [List.perm_iff_count] at hp hq ⊢
  intro a
  have h₁ := hp a
  have h₂ := hq a
  simp only [List.count_append, List.count_cons, List.count_nil] at h₁ h₂ ⊢
  omega

/-! ### W4. An order on pairs gives an order on their first halves: R23, R24, then the facts about both -/
example (L : List (ℕ × ℕ)) (ho : L.Pairwise (fun a b => a.2 < b.2))
    (hb : ∀ p ∈ L, p.2 ≤ p.1 ∧ p.1 ≤ p.2 + 1) : (L.map Prod.fst).Pairwise (fun a b => a ≤ b) := by
  rw [List.pairwise_map]
  apply ho.imp_of_mem
  intro a b ha hb' hab
  have h₁ := hb a ha
  have h₂ := hb b hb'
  omega

/-! ### W5. An invariant with a log that the state does not hold: R26, R27, R11, R12
The state knows only a sum and a number. `Logged` says that some list of sales explains both. -/
def Logged (t : Till) : Prop := ∃ L : List ℕ, L.length = t.sales ∧ L.sum = t.cash ∧ ∀ k ∈ L, 5 ≤ k

theorem logged_step (t t' : Till) (hstep : Ring t t') (h : Logged t) : Logged t' := by
  obtain ⟨L, hlen, hsum, hbig⟩ := h
  cases hstep with
  | sell i k h => ?_
  | leave i h => ?_
  · refine ⟨L ++ [k], ?_, ?_, ?_⟩
    · simp [hlen]
    · simp [hsum]
    · grind
  · exact ⟨L, hlen, hsum, hbig⟩

example (t : Till) (ht : CanReach t) : Logged t := by
  obtain ⟨t₀, h₀, hr⟩ := ht
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · obtain ⟨hc, hs, hz⟩ := h₀
    refine ⟨[], ?_⟩
    simp [hc, hs]
  · exact logged_step _ _ hstep ih

end H135Guide
