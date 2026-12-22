/- Guide for M412 (B+-tree search agrees with the flattened leaves).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Some entries write `?_` for the arms of a `cases` or a `match`, so that every case shows up as a goal in
the infoview; in the exercise each arm may hold its proof directly.
Part W: worked combinations on objects that are NOT the exercise's (boxes with weights, lists).
Assumed: Lean basics.
-/

namespace M412Guide

/-! The toy objects. A `Box` is one item with a weight, or a crate that holds a list of boxes. -/
inductive Box where
  | item (w : Nat)
  | crate (parts : List Box)

/-! Total weight and number of items: one function on a box, one on a list of boxes. -/
mutual
def weight : Box → Nat
  | .item w => w
  | .crate parts => weightL parts
def weightL : List Box → Nat
  | [] => 0
  | b :: bs => weight b + weightL bs
end

mutual
def pieces : Box → Nat
  | .item _ => 1
  | .crate parts => piecesL parts
def piecesL : List Box → Nat
  | [] => 0
  | b :: bs => pieces b + piecesL bs
end

/-! `Solid b`: every item in `b` weighs at least 1. -/
mutual
def Solid : Box → Prop
  | .item w => 1 ≤ w
  | .crate parts => SolidL parts
def SolidL : List Box → Prop
  | [] => True
  | b :: bs => Solid b ∧ SolidL bs
end

/-! `Below l m`: the lists have the same length, and each number in `l` is below its partner in `m`. -/
def Below : List Nat → List Nat → Prop
  | [], [] => True
  | a :: l, b :: m => a < b ∧ Below l m
  | _, _ => False

/-! # Part R · Reference entries -/

/-! ## Two theorems that use each other -/

/-! ### R1. `mutual theorem … theorem … end` · each proof may use both theorems on smaller arguments
`Box` contains a `List Box`, so one theorem speaks about a box and one about a list of boxes. A call such
as `solidL_le parts h` plays the part of an induction hypothesis: `parts` is a piece of `.crate parts`. -/
mutual
theorem solid_le (b : Box) (h : Solid b) : pieces b ≤ weight b := by
  cases b with
  | item w => simpa only [pieces, weight, Solid] using h
  | crate parts =>
    simp only [Solid] at h
    simp only [pieces, weight]
    exact solidL_le parts h
theorem solidL_le (bs : List Box) (h : SolidL bs) : piecesL bs ≤ weightL bs := by
  cases bs with
  | nil => simp only [piecesL, weightL, Nat.le_refl]
  | cons b bs =>
    simp only [SolidL] at h
    simp only [piecesL, weightL]
    exact Nat.add_le_add (solid_le b h.1) (solidL_le bs h.2)
end

/-! ### R2. `cases b with | item w => … | crate parts => …` · goal list: one goal per constructor -/
example (P : Box → Prop) (hi : ∀ w, P (.item w)) (hc : ∀ parts, P (.crate parts)) (b : Box) : P b := by
  cases b with | item w => ?_ | crate parts => ?_
  · exact hi w
  · exact hc parts

/-! ### R3. `simp only [f]` · goal: `f` on a constructor → the right side of its equation -/
example (parts : List Box) (P : Nat → Nat → Prop) (h : P (piecesL parts) (weightL parts)) :
    P (pieces (.crate parts)) (weight (.crate parts)) := by
  simp only [pieces, weight]
  exact h

/-! ### R4. `simp only [f] at h` · context: the same step in the hypothesis `h` -/
example (b : Box) (bs : List Box) (G : Prop) (k : Solid b ∧ SolidL bs → G) (h : SolidL (b :: bs)) :
    G := by
  simp only [SolidL] at h
  exact k h

/-! ## Two lists at once -/

/-! ### R5. `match l, m with | … => …` · goal list: one goal per pair of shapes; `h` changes too -/
example (P : List Nat → List Nat → Prop) (h0 : P [] [])
    (h1 : ∀ a l b m, Below (a :: l) (b :: m) → P (a :: l) (b :: m))
    (l m : List Nat) (h : Below l m) : P l m := by
  match l, m with | [], [] => ?_ | [], b :: m => ?_ | a :: l, [] => ?_ | a :: l, b :: m => ?_
  · exact h0
  · simp [Below] at h
  · simp [Below] at h
  · exact h1 a l b m h

/-! ### R6. `simp [f] at h` · closes the goal when `h` computes to `False` -/
example (a : Nat) (l : List Nat) (G : Prop) (h : Below (a :: l) []) : G := by
  simp [Below] at h

/-! ### R7. `obtain ⟨h1, h2, h3⟩ := h` · context: a chain of `∧` → one hypothesis per part -/
example (A B C G : Prop) (k : A → B → C → G) (h : A ∧ B ∧ C) : G := by
  obtain ⟨h1, h2, h3⟩ := h
  exact k h1 h2 h3

/-! ## The equivalence at one step of the search -/

/-! ### R8. `simp only [List.mem_append]` · goal: membership in `l ++ m` → an `∨` -/
example {α : Type} (a : α) (l m : List α) (P : Prop → Prop) (h : P (a ∈ l ∨ a ∈ m)) :
    P (a ∈ l ++ m) := by
  simp only [List.mem_append]
  exact h

/-! ### R9. `split` · goal list: one goal per branch of an `if`; context gains the condition -/
example (m n : Nat) (x y : Option Nat) (P : Option Nat → Prop) (h1 : m < n → P x) (h2 : ¬m < n → P y) :
    P (if m < n then x else y) := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

/-! ### R10. `rw [e]` with `e : A ↔ B` · goal: `A` → `B` -/
example (A B : Prop) (P : Prop → Prop) (e : A ↔ B) (h : P B) : P A := by
  rw [e]
  exact h

/-! ### R11. `constructor` on `↔` · goal → two goals, one per direction -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R12. `refine h.resolve_right fun hb => ?_` · goal `A` → `False`; context gains `hb : B`
`Or.resolve_right : A ∨ B → ¬B → A`, and `Or.resolve_left : A ∨ B → ¬A → B`. -/
example (A B : Prop) (k : ¬B) (h : A ∨ B) : A := by
  refine h.resolve_right fun hb => ?_
  exact k hb

example (A B : Prop) (k : ¬A) (h : A ∨ B) : B := by
  refine h.resolve_left fun ha => ?_
  exact k ha

/-! ### R13. `have := H _ hx`, then `omega` · context gains the bounds of one member; `omega` closes
`∀ p ∈ l, Q p` takes the element (`_`: Lean reads it off `hx`), then the membership proof. -/
example (l : List (Nat × Char)) (lo hi n : Nat) (c : Char) (H : ∀ p ∈ l, lo ≤ p.1 ∧ p.1 < hi)
    (hx : (n, c) ∈ l) (hn : n < lo) : False := by
  have := H _ hx
  omega

/-! ## "None" and "there is" -/

/-! ### R14. `rw [Option.eq_none_iff_forall_ne_some]` · goal: `o = none` → `o` is no `some a` -/
example {α : Type} (o : Option α) (P : Prop → Prop) (h : P (∀ a, o ≠ some a)) : P (o = none) := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact h

/-! ### R15. `simp only [← e _]` · goal: `B a` → `A a`, also under a `∀`, where `rw` cannot go -/
example {α : Type} (A B : α → Prop) (e : ∀ a, A a ↔ B a) (P : Prop → Prop) (h : P (∀ a, ¬A a)) :
    P (∀ a, ¬B a) := by
  simp only [← e _]
  exact h

/-! ### R16. `refine ⟨x, y, ?_, ?_⟩`, then `decide` · goal: `∃` → the facts about your witnesses -/
example : ∃ (b : Box) (n : Nat), n ∈ [pieces b, 7] ∧ weight b = 0 := by
  refine ⟨.crate [.item 0, .item 0], 2, ?_, ?_⟩
  · decide
  · decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A member of `l ++ m` that is too small for `m` is in `l`: R8, R12, R13 -/
example (l m : List Nat) (n : Nat) (hm : ∀ a ∈ m, 10 ≤ a) (hn : n < 10) (h : n ∈ l ++ m) : n ∈ l := by
  rw [List.mem_append] at h
  refine h.resolve_right fun hr => ?_
  have := hm _ hr
  omega

/-! ### W2. Two lists at once, with an impossible shape: R5, R6, R4, R7 -/
theorem below_length (l m : List Nat) (h : Below l m) : l.length = m.length := by
  match l, m with
  | [], [] => rfl
  | [], _ :: _ => simp [Below] at h
  | _ :: _, [] => simp [Below] at h
  | a :: l, b :: m =>
    simp only [Below] at h
    obtain ⟨_, h2⟩ := h
    simp only [List.length_cons, below_length l m h2]

/-! ### W3. "No answer" from "which answer": R14, then R15 -/
example (f : Nat → Option Nat) (R : Nat → Nat → Prop) (e : ∀ n a, f n = some a ↔ R n a) (n : Nat) :
    f n = none ↔ ∀ a, ¬R n a := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [← e n _]

end M412Guide
