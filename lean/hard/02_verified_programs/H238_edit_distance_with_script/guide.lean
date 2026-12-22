/- Guide for H238 (Edit distance with an optimal script).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: the number of steps of a merge,
walks on a staircase, and sums of suffixes.
Assumed: Lean basics (E001–E033).
-/

namespace H238Guide

/-- The number of steps in which two lists are merged. A recursion on two lists, by total length. -/
def steps : List Nat → List Nat → Nat
  | [], m => m.length
  | _ :: l, [] => l.length + 1
  | x :: l, y :: m => (if x ≤ y then steps l (y :: m) else steps (x :: l) m) + 1
termination_by l m => l.length + m.length

/-- `Stair s n`: the moves `s`, the last one first, lead from the floor to stair `n`. -/
inductive Stair : List Bool → Nat → Prop
  | floor : Stair [] 0
  | up {s n} : Stair s n → Stair (true :: s) (n + 1)
  | down {s n} : Stair s (n + 1) → Stair (false :: s) n

/-- The number of `true`s. The last clause is a catch-all: it matches what the clauses above left. -/
def ups : List Bool → Nat
  | [] => 0
  | true :: s => ups s + 1
  | _ :: s => ups s

/-- The sums of all suffixes, longest first. -/
def sums : List Nat → List Nat
  | [] => [0]
  | x :: l => (x + l.sum) :: sums l

/-- The same list, computed from the right end: each sum uses the one after it. -/
def quick : List Nat → List Nat
  | [] => [0]
  | x :: l =>
    match quick l with
    | s :: t => (x + s) :: s :: t
    | [] => []

/-- For each element of the list: is it equal to the cell of `A` at its position? -/
def marks (A : Array Nat) : List Nat → Nat → List Bool
  | [], _ => []
  | x :: l, i => if A[i]! = x then true :: marks A l (i + 1) else false :: marks A l (i + 1)

/-! # Part R · Reference entries -/

/-! ## A recurrence with `min` -/

/-! ### R1. `rw [f]` · goal: a call of the recursive function `f` → the body of its clause
The arguments must show which clause applies: here `_ :: _` and `_ :: _`. -/
example (x y : Nat) (l m : List Nat) (P : Nat → Prop)
    (h : P ((if x ≤ y then steps l (y :: m) else steps (x :: l) m) + 1)) :
    P (steps (x :: l) (y :: m)) := by
  rw [steps]
  exact h

/-- Several calls fit: `rw` unfolds the first one it finds, here the left one. `simp only [steps]` (R6)
unfolds them all. -/
example (x y z : Nat) (l m : List Nat) (P : Nat → Nat → Prop)
    (h : P ((if x ≤ y then steps l (y :: m) else steps (x :: l) m) + 1) (steps (x :: l) (z :: y :: m))) :
    P (steps (x :: l) (y :: m)) (steps (x :: l) (z :: y :: m)) := by
  rw [steps]
  exact h

/-! ### R2. `omega` · closes linear goals over `Nat`, `min` included
It takes any term it does not know, such as `f x`, as one unknown number. -/
example (f : Nat → Nat) (x y a : Nat) : min (f x + a) (min (f y + 1) (f a + 1)) ≤ f y + 1 := by
  omega

/-! ## Induction on a derivation -/

/-! ### R3. `induction h with | rule h ih => …` · goal list: one goal per rule that can end `h : Stair s n`
`ih` is the claim for the premise of that rule. `@up s n h ih` names the rule's implicit arguments too. -/
example (Q : List Bool → Nat → Prop) (s : List Bool) (n : Nat) (h : Stair s n) (h0 : Q [] 0)
    (h1 : ∀ s n, Q s n → Q (true :: s) (n + 1)) (h2 : ∀ s n, Q s (n + 1) → Q (false :: s) n) :
    Q s n := by
  induction h with
  | floor => exact h0
  | @up s n _ ih => exact h1 s n ih
  | @down s n _ ih => exact h2 s n ih

/-- The goal of the rule `up`, on its own. -/
example (Q : List Bool → Nat → Prop) (s : List Bool) (n : Nat) (ih : Q s n)
    (h1 : ∀ s n, Q s n → Q (true :: s) (n + 1)) : Q (true :: s) (n + 1) := by
  exact h1 s n ih

/-! ### R4. `rw [if_pos h]` · goal: `if c then x else y` → `x`, given `h : c` -/
example (c : Prop) [Decidable c] (hc : c) (x y : Nat) (P : Nat → Prop) (h : P x) :
    P (if c then x else y) := by
  rw [if_pos hc]
  exact h

/-! ### R5. `split` · goal list: `P (if c then x else y)` → `c ⊢ P x` and `¬c ⊢ P y` -/
example (c : Prop) [Decidable c] (x y : Nat) (P : Nat → Prop) (hx : c → P x) (hy : ¬c → P y) :
    P (if c then x else y) := by
  split
  · next h => exact hx h
  · next h => exact hy h

/-! ### R6. `simp only [f]` · goal: every call of `f` that shows its clause → the body
`false :: s` falls into the catch-all clause of `ups`; `simp only` checks by itself that no clause
above it matches. -/
example (s : List Bool) (P : Nat → Nat → Prop) (h : P (ups s + 1) (ups s)) :
    P (ups (true :: s)) (ups (false :: s)) := by
  simp only [ups]
  exact h

/-! ## Rows -/

/-! ### R7. `simp only [f] at ih ⊢` · context and goal: unfolds `f` in `ih` and in the goal alike -/
example (y z : Nat) (l : List Nat) (P Q : List Nat → Prop)
    (ih : P (sums (z :: l))) (h : P ((z + l.sum) :: sums l) → Q ((y + (z :: l).sum) :: (z + l.sum) :: sums l)) :
    Q (sums (y :: z :: l)) := by
  simp only [sums] at ih ⊢
  exact h ih

/-! ## Cells of rows, rows of a table -/

/-! ### R8. `induction l generalizing i with` · goal list; `ih` holds for EVERY index `i` -/
example (Q : List Nat → Nat → Prop) (h0 : ∀ i, Q [] i)
    (h1 : ∀ x l, (∀ i, Q l i) → ∀ i, Q (x :: l) i) (l : List Nat) (i : Nat) : Q l i := by
  induction l generalizing i with
  | nil => exact h0 i
  | cons x l ih => exact h1 x l ih i

/-- The goal of the case `cons`, on its own. -/
example (Q : List Nat → Nat → Prop) (h1 : ∀ x l, (∀ i, Q l i) → ∀ i, Q (x :: l) i)
    (x : Nat) (l : List Nat) (ih : ∀ i, Q l i) (i : Nat) : Q (x :: l) i := by
  exact h1 x l ih i

/-! ### R9. `obtain rfl : i = 0 := by simpa using hi` · `i` leaves the context; goal: `i` → `0` -/
example {α : Type} (i : Nat) (hi : i ≤ ([] : List α).length) (P : Nat → Prop) (h : P 0) : P i := by
  obtain rfl : i = 0 := by simpa using hi
  exact h

/-! ### R10. `List.getElem?_cons_zero`, `List.getElem?_cons_succ` · goal: a position of `x :: l`
`l[i]?` is `some` of the element at position `i`, or `none` past the end. -/
example {α : Type} (x : α) (l : List α) (i : Nat) (P : Option α → Option α → Prop)
    (h : P (some x) l[i]?) : P (x :: l)[0]? (x :: l)[i + 1]? := by
  rw [List.getElem?_cons_zero]
  rw [List.getElem?_cons_succ]
  exact h

/-! ### R11. `List.drop_zero`, `List.drop_succ_cons` · goal: `l.drop i`, the list without its first `i` elements -/
example {α : Type} (x : α) (l : List α) (i : Nat) (P : List α → List α → Prop)
    (h : P l (l.drop i)) : P (l.drop 0) ((x :: l).drop (i + 1)) := by
  rw [List.drop_zero]
  rw [List.drop_succ_cons]
  exact h

/-! ### R12. `cases hT : e with` · goal list: one goal per shape of the VALUE `e`, with the equation `hT` -/
example (l : List Nat) (P : List Nat → Prop) (h0 : quick l = [] → P [])
    (h1 : ∀ s t, quick l = s :: t → P (s :: t)) : P (quick l) := by
  cases hT : quick l
  · exact h0 hT
  · exact h1 _ _ hT

/-- The goal of the case `cons`, on its own. `simp only [quick, hT]` then decides a `match quick l with …`. -/
example (x s : Nat) (l t : List Nat) (hT : quick l = s :: t) (P : List Nat → Prop)
    (h : P ((x + s) :: s :: t)) : P (quick (x :: l)) := by
  simp only [quick, hT]
  exact h

/-! ### R13. `obtain rfl : y = x := by simpa using h` · context and goal: `x` and `y` become one name
`simp` turns `(y :: l)[0]? = some x` into `y = x` (R10, then `some y = some x` into `y = x`). Here Lean keeps
the name `y`. If `x` is a longer term, such as `f z`, the variable `y` is replaced by it. -/
example {α : Type} (x y : α) (l : List α) (h : (y :: l)[0]? = some x) (P : α → Prop) (g : P x) :
    P y := by
  obtain rfl : y = x := by simpa using h
  exact g

/-! ### R14. `simp [h]` on a cell `[i]!` · goal: `l.toArray[i]!` → `l[i]?.getD default` → the element
`l[i]?.getD d` is the element at position `i`, or `d` past the end. `xs[i]!` needs no bound proof. -/
example (l : List Nat) (i v : Nat) (h : l[i]? = some v) (P : Nat → Prop) (g : P v) :
    P l.toArray[i]! := by
  simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD]
  rw [h]
  rw [Option.getD_some]
  exact g

/-! ### R15. `List.getElem?_map` · goal: a position of `l.map f` → `f` of the position of `l` -/
example {α β : Type} (f : α → β) (l : List α) (i : Nat) (v : α) (h : l[i]? = some v)
    (P : Option β → Prop) (g : P (some (f v))) : P (l.map f)[i]? := by
  rw [List.getElem?_map]
  rw [h]
  rw [Option.map_some]
  exact g

/-! ## The walk -/

/-! ### R16. `refine ⟨.rule h, ?_⟩` · goal: `Stair … ∧ G` → `G`; the rule builds the first half
`.up` is short for `Stair.up`; Lean finds the name from the goal. -/
example (s : List Bool) (n : Nat) (G : Prop) (h : Stair s n) (g : G) :
    Stair (true :: s) (n + 1) ∧ G := by
  refine ⟨.up h, ?_⟩
  exact g

/-! ### R17. `have h' := congrArg f h` · context gains `h' : f a = f b`, from `h : a = b` -/
example {α β : Type} (f : α → β) (a b : α) (G : Prop) (h : a = b) (g : f a = f b → G) : G := by
  have h' := congrArg f h
  exact g h'

/-! ### R18. `List.length_drop`, `List.tail_drop` · goal: length and tail of `l.drop i` -/
example {α : Type} (l : List α) (i : Nat) (P : Nat → List α → Prop)
    (h : P (l.length - i) (l.drop (i + 1))) : P (l.drop i).length (l.drop i).tail := by
  rw [List.length_drop]
  rw [List.tail_drop]
  exact h

/-! ### R19. `fun_induction f a i with | case1 … => …` · goal list: one goal per branch of `f`
The tests of the branch and the claim for its recursive call (`ih`) are in the context. Hypotheses
about `a` and `i`, such as `hi`, become premises of `ih`. -/
example (A : Array Nat) (l : List Nat) (i : Nat) (Q : List Nat → Nat → List Bool → Prop)
    (hi : l.length + i ≤ A.size) (h0 : ∀ i, Q [] i [])
    (h1 : ∀ x l i s, A[i]! = x → Q l (i + 1) s → Q (x :: l) i (true :: s))
    (h2 : ∀ x l i s, ¬A[i]! = x → Q l (i + 1) s → Q (x :: l) i (false :: s)) : Q l i (marks A l i) := by
  fun_induction marks A l i with
  | case1 i => exact h0 i
  | case2 l i ih => exact h1 _ l i _ rfl (ih (by grind))
  | case3 x l i h ih => exact h2 x l i _ h (ih (by grind))

/-- The goal of the branch `case3`, on its own. -/
example (A : Array Nat) (Q : List Nat → Nat → List Bool → Prop) (x : Nat) (l : List Nat) (i : Nat)
    (h : ¬A[i]! = x)
    (ih : l.length + (i + 1) ≤ A.size → Q l (i + 1) (marks A l (i + 1)))
    (hi : (x :: l).length + i ≤ A.size)
    (h2 : ∀ x l i s, ¬A[i]! = x → Q l (i + 1) s → Q (x :: l) i (false :: s)) :
    Q (x :: l) i (false :: marks A l (i + 1)) := by
  have hi' : l.length + (i + 1) ≤ A.size := by rw [List.length_cons] at hi; omega
  exact h2 x l i _ h (ih hi')

/-! ### R20. `rw [H i hi, ← e] at h` · context: a cell in `h` → its meaning, then back to a short name
`H` is a fact about every position. `H i hi` picks one; `← e` replaces the right side of `e` by its left. -/
example (A : Array Nat) (l₀ l : List Nat) (i n k : Nat) (G : Prop)
    (H : ∀ i, i ≤ n → A[i]! = (l₀.drop i).sum) (hi : i ≤ n) (e : l = l₀.drop i)
    (h : A[i]! = k) (g : l.sum = k → G) : G := by
  rw [H i hi] at h
  rw [← e] at h
  exact g h

/-! ### R21. `obtain ⟨rfl, h⟩ := h` · context: from `h : y = x ∧ A`, replaces `x` by `y` and keeps `h : A` -/
example (x y : Nat) (A : Prop) (P : Nat → Nat → Prop) (h : y = x ∧ A) (g : A → P y y) : P y x := by
  obtain ⟨rfl, h⟩ := h
  exact g h

/-! ### R22. `by_cases hc : c`, then `simp only [hc, …] at h ⊢` · goal list, then every test on `c` is decided -/
example (c A : Prop) [Decidable c] (a b : Nat) (P : Nat → Prop) (h : ¬(c ∧ A))
    (g : c → ¬A → P a) (g' : ¬c → P b) : P (if c then a else b) := by
  by_cases hc : c
  · simp only [hc, if_true, true_and] at h ⊢
    exact g hc h
  · simp only [hc, if_false]
    exact g' hc

/-- The first case of the split, on its own. -/
example (c A : Prop) [Decidable c] (a b : Nat) (P : Nat → Prop) (h : ¬(c ∧ A)) (hc : c)
    (g : ¬A → P a) : P (if c then a else b) := by
  simp only [hc, if_true, true_and] at h ⊢
  exact g h

/-- When `c` is an equation `x = y`, `simp only [hc]` also writes `y` for `x`. List every hypothesis that
speaks about `x`, here `e`; otherwise `e` keeps `f x` and no longer fits the goal. -/
example (f : Nat → Nat) (x y k : Nat) (e : k = f x) (hc : x = y) :
    (if x = y then f x + 1 else 0) = k + 1 := by
  simp only [hc, if_true] at e ⊢
  rw [e]

/-! ## The theorems -/

/-- A definition with a `let` and a pair, for R23. -/
def both (l : List Nat) : Nat × List Nat :=
  let s := sums l
  (s.length, s)

/-! ### R23. `simp only [d]` · goal: `(d l).1` → the first part of the pair, with the `let` filled in -/
example (l : List Nat) (P : Nat → List Nat → Prop) (h : P (sums l).length (sums l)) :
    P (both l).1 (both l).2 := by
  simp only [both]
  exact h

/-! ### R24. `have h := L _ l (F l)` · context gains lemma `L` for the object that `F l` talks about
`_` is found from the type of `F l`. `(Nat.zero_le _)` proves `0 ≤ n`. -/
example (Q : Array Nat → Prop) (G : Prop) (l : List Nat)
    (L : ∀ (A : Array Nat) (l : List Nat), (∀ i, i ≤ l.length → A[i]! = (l.drop i).sum) → 0 ≤ l.length → Q A)
    (F : ∀ l : List Nat, ∀ i, i ≤ l.length → (sums l).toArray[i]! = (l.drop i).sum)
    (g : Q (sums l).toArray → G) : G := by
  have h := L _ l (F l) (Nat.zero_le _)
  exact g h

/-! # Part W · Worked combinations -/

/-! ### W1. A bound by induction on a derivation (R3, R6, R2): no stair is higher than the number of ups -/
example (s : List Bool) (n : Nat) (h : Stair s n) : n ≤ ups s := by
  induction h with
  | floor => simp only [ups, Nat.le_refl]
  | up h ih => simp only [ups]; omega
  | down h ih => simp only [ups]; omega

/-! ### W2. A function that matches on its own recursive call (R7, R12): `quick` computes `sums` -/
theorem quick_eq (l : List Nat) : quick l = sums l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      simp only [sums] at ih ⊢
      simp only [quick] at ih ⊢
      simp only [ih, List.sum_cons]

/-- The step of `quick_eq` after its first `simp only`. -/
example (x y : Nat) (l : List Nat) (ih : quick (y :: l) = (y + l.sum) :: sums l) :
    quick (x :: y :: l) = (x + (y :: l).sum) :: (y + l.sum) :: sums l := by
  rw [quick]
  rw [ih]
  simp only [List.sum_cons]

/-! ### W3. Position `i` of a row belongs to the suffix from `i` on (R8, R9, R10, R11) -/
theorem sums_get (l : List Nat) (i : Nat) (hi : i ≤ l.length) :
    (sums l)[i]? = some (l.drop i).sum := by
  induction l generalizing i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [sums]
  | cons x l ih =>
    cases i with
    | zero => simp [sums]
    | succ i => simpa [sums] using ih i (by simpa using hi)

/-! ### W4. The last branch of a chain of tests (R2): `m` is the least of three numbers and the first two are out -/
example (m a b c : Nat) (hm : m = min a (min b c)) (h1 : ¬m = a) (h2 : ¬m = b) : c = m := by
  omega

end H238Guide
