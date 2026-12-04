/- Guide for M349 (A market order consumes the book in price-time priority).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction l … with | nil => ?_ | cons x xs ih => ?_` (and the same for `cases`) so
that every case shows up as a goal in the infoview; in a proof you put the tactics right after `=>`.
The guide's own objects, which are NOT the exercise's:
  `spill`               litres spilled when `n` litres are poured into a row of cups, in order;
  `Slot`, `fits`, `leftover`   parking slots of a given size, filled in order from a budget (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), structures and `List`.
-/
import Mathlib

namespace M349Guide

/-- Pour `n` litres into cups of sizes `cs`, in order: a cup that fits the rest takes it all;
otherwise it is filled and the rest moves on. Returns the litres left over at the end. -/
def spill : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, [] => n + 1
  | n + 1, c :: cs => if n + 1 ≤ c then 0 else spill (n + 1 - c) cs

/-! # Part R · Reference entries -/

/-! ## Induction over a list, with a varying size, and splitting the size -/

/-! ### R1. `induction l generalizing n with | nil => ?_ | cons x xs ih => ?_` · goal list, context
Plain `induction l` keeps `n` fixed, so `ih` speaks about that one `n` only. `generalizing n` puts
`n` back into the goal, inducts, and re-introduces it in each case, so the induction hypothesis is
`ih : ∀ (n : ℕ), P n xs`: usable at the SMALLER size a recursive call passes to the tail. -/
example {α : Type} (P : ℕ → List α → Prop) (h0 : ∀ n, P n [])
    (h1 : ∀ x xs, (∀ n, P n xs) → ∀ n, P n (x :: xs)) (l : List α) (n : ℕ) : P n l := by
  induction l generalizing n with | nil => ?_ | cons x xs ih => ?_
  · exact h0 n
  · exact h1 x xs ih n

/-! ### R2. `cases n with | zero => ?_ | succ n => ?_` · goal list: `n` → `0`, and `n` → `n + 1`
A definition whose first pattern is on `0` and `n + 1` computes only once `n` has one of those
shapes. `cases n` gives both shapes; the new `n` in the second goal is the old one minus 1. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ m, P (m + 1)) (n : ℕ) : P n := by
  cases n with | zero => ?_ | succ n => ?_
  · exact h0
  · exact hs n

/-! ### R3. `simp [f]` · closes a goal once the arguments of the recursive `f` are constructors
`spill 0 cs` and `spill (n + 1) []` match an equation of `spill`, so `simp` computes them. On
`spill n []` with a variable `n` no equation matches and `simp [spill]` makes no progress: use R2. -/
example (n : ℕ) (cs : List ℕ) : spill 0 cs + spill (n + 1) [] = n + 1 := by
  simp [spill]

/-! ### R4. `simp only [f]` · goal: one equation of `f` unfolded, here the `n + 1`, `c :: cs` one
The recursive call `spill (n + 1 - c) cs` stays folded: its size is not of the form `0` or `_ + 1`.
`simp only [g]` also reads a field off a record literal, `{ a := x, b := y }.a` becomes `x`. -/
example (n c : ℕ) (cs : List ℕ) (P : ℕ → Prop)
    (h : P (if n + 1 ≤ c then 0 else spill (n + 1 - c) cs)) : P (spill (n + 1) (c :: cs)) := by
  simp only [spill]
  exact h

/-! ### R5. `split_ifs with h` · goal list: `P (if c then a else b)` → a goal for each branch
The first goal gets `h : c`, the second `h : ¬c`. -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (ha : c → P a)
    (hb : ¬c → P b) : P (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-! ## Arithmetic -/

/-! ### R6. `omega` · closes linear arithmetic over `ℕ` and `ℤ`, with `min`, `max` and ℕ subtraction
`a - k` on `ℕ` is `0` when `k > a` (truncated); `omega` knows this and uses `h : k < a`. Anything
else, such as `f x`, is one unknown (an *atom*), matched as written. -/
example (f : ℕ → ℕ) (a k x : ℕ) (h : k < a) (h2 : f x = min a 3) : a - k + k + f x ≤ 2 * a + 3 := by
  omega

/-! ### R7. `have h2 := ih m` · context gains the induction hypothesis at the size `m` you choose -/
example (P : ℕ → Prop) (ih : ∀ n, P n) (m k : ℕ) : P (m + 1 - k) := by
  have h2 := ih (m + 1 - k)
  exact h2

/-! ## Prefixes -/

/-! ### R8. `simp` · closes `[] <+: l` (`List.nil_prefix`) and `[a] <+: a :: l`
`l₁ <+: l₂` (`List.IsPrefix`) says `l₂` starts with `l₁`: `∃ t, l₁ ++ t = l₂`. -/
example {α : Type} (a : α) (l : List α) : [] <+: l ∧ [a] <+: a :: l := by
  simp

/-! ### R9. `List.map_cons`, then `List.cons_prefix_cons`, `true_and` · goal: peel a common head
`List.map_cons : (a :: l).map f = f a :: l.map f`;
`List.cons_prefix_cons : a :: l₁ <+: b :: l₂ ↔ a = b ∧ l₁ <+: l₂`; `true_and : (True ∧ p) = p`.
`simp only` turns `f a = f a` into `True` by itself. -/
example {α β : Type} (f : α → β) (a : α) (l₁ l₂ : List α) (h : l₁.map f <+: l₂.map f) :
    (a :: l₁).map f <+: (a :: l₂).map f := by
  simp only [List.map_cons]
  simp only [List.cons_prefix_cons, true_and]
  exact h

/-! ## "For every element" facts -/

/-! ### R10. `List.forall_mem_cons` · `(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x` · context or goal
`rw [List.forall_mem_cons] at h` splits a hypothesis; `simp only [List.forall_mem_cons]` the goal. -/
example {α : Type} (p : α → Prop) (a : α) (l : List α) (h : ∀ x ∈ a :: l, p x) :
    ∀ x ∈ a :: l, p x := by
  rw [List.forall_mem_cons] at h
  simp only [List.forall_mem_cons]
  exact h

/-! ### R11. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` is replaced by `ha : A` and `hb : B` -/
example (A B G : Prop) (h : A ∧ B) (hg : A → B → G) : G := by
  obtain ⟨ha, hb⟩ := h
  exact hg ha hb

/-! ### R12. `exact ⟨e₁, e₂⟩` · closes `A ∧ B`; each part may be a lemma applied to its arguments
A lemma `L : ∀ m, Q m → A` you proved earlier in the file, applied as `L m hq`, is a proof of `A`. -/
example (A B : Prop) (Q : ℕ → Prop) (L : ∀ m, Q m → A) (k : ℕ) (hq : Q (k + 1)) (hB : B) :
    A ∧ B := by
  exact ⟨L (k + 1) hq, hB⟩

/-! ### R13. `List.pairwise_cons` · `Pairwise R (a :: l) ↔ (∀ a' ∈ l, R a a') ∧ Pairwise R l` · context
`List.Pairwise R l`: `R x y` for every `x` that comes before `y` in `l`. With `R := (· ≤ ·)` on a
key, it says the keys ascend. The head is related to everything after it. -/
example {α : Type} (R : α → α → Prop) (a : α) (l : List α) (G : Prop)
    (h : List.Pairwise R (a :: l)) (hg : (∀ a' ∈ l, R a a') ∧ List.Pairwise R l → G) : G := by
  rw [List.pairwise_cons] at h
  exact hg h

/-! ### R14. `List.forall_mem_singleton` · `(∀ x ∈ [a], p x) ↔ p a` · goal
Use it before `List.forall_mem_cons`, which would otherwise read `[a]` as `a :: []`. -/
example {α : Type} (p : α → Prop) (a : α) (h : p a) : ∀ x ∈ [a], p x := by
  simp only [List.forall_mem_singleton]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A bound by induction with a varying size: R1, R2, R3; in `cons` R2, R3, then R4, R5,
and R6 in one branch, R7 then R6 in the other. -/
example (n : ℕ) (cs : List ℕ) : spill n cs ≤ n := by
  induction cs generalizing n with | nil => ?_ | cons c cs ih => ?_
  · cases n <;> simp [spill]
  cases n with | zero => ?_ | succ n => ?_
  · simp [spill]
  simp only [spill]
  split_ifs with h
  · omega
  have h2 := ih (n + 1 - c)
  omega

/-- A parking slot: its label and its size. -/
structure Slot where
  tag : ℕ
  cap : ℕ

/-- Park in the slots in order while the budget `b` covers each slot's size; the labels used. -/
def fits : ℕ → List Slot → List ℕ
  | _, [] => []
  | b, s :: ss => if s.cap ≤ b then s.tag :: fits (b - s.cap) ss else []

/-- The slots not used by `fits`. -/
def leftover : ℕ → List Slot → List Slot
  | _, [] => []
  | b, s :: ss => if s.cap ≤ b then leftover (b - s.cap) ss else s :: ss

/-! ### W2. A prefix by induction: R1, R3; R4, R5; R9 then R7 in one branch, R8 in the other -/
example (b : ℕ) (ss : List Slot) : fits b ss <+: ss.map Slot.tag := by
  induction ss generalizing b with | nil => ?_ | cons s ss ih => ?_
  · simp [fits]
  simp only [fits]
  split_ifs with h
  · simp only [List.map_cons, List.cons_prefix_cons, true_and]
    exact ih (b - s.cap)
  · simp

/-! ### W3. A bound on every element survives the function: R1, R3; R10, R11; R4, R5; R7 or R12 -/
theorem leftover_bound (b : ℕ) (ss : List Slot) (c : ℕ) (hc : ∀ s ∈ ss, c ≤ s.cap) :
    ∀ t ∈ leftover b ss, c ≤ t.cap := by
  induction ss generalizing b with | nil => ?_ | cons s ss ih => ?_
  · simp [leftover]
  rw [List.forall_mem_cons] at hc
  obtain ⟨hcs, hcss⟩ := hc
  simp only [leftover]
  split_ifs with h
  · exact ih (b - s.cap) hcss
  · simp only [List.forall_mem_cons]
    exact ⟨hcs, hcss⟩

/-! ### W4. Using an ascending list and your own lemma: R13, R11, then the lemma of W3 (R12) -/
example (s : Slot) (ss : List Slot) (b : ℕ) (hp : (s :: ss).Pairwise (fun x y => x.cap ≤ y.cap)) :
    ∀ t ∈ leftover b ss, s.cap ≤ t.cap := by
  rw [List.pairwise_cons] at hp
  obtain ⟨hs, hss⟩ := hp
  exact leftover_bound b ss s.cap hs

end M349Guide
