/- Guide for H125 (Parallel-prefix (Sklansky) carry network).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (`nest`, `rounds`, bitwise not).
Assumed: Lean basics.
-/
import Batteries.Data.BitVec

namespace H125Guide

/-! # Part R · Reference entries -/

/-! ## Joining two finished lists -/

/-! ### R1. `induction l with` on a list · one goal → two goals; the second gains `a`, `as`, `ih`
In the exercise, write the tactics of each case directly after its `=>`, in place of `?_`. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ a as, P as → P (a :: as)) (l : List α) :
    P l := by
  induction l with | nil => ?_ | cons a as ih => ?_
  · exact h0
  · exact hs a as ih

/-! ### R2. `List.cons_append` · goal: `++` moves behind the first element -/
example {α : Type} (a : α) (as r : List α) (P : List α → Prop) (k : P (a :: (as ++ r))) :
    P (a :: as ++ r) := by
  rw [List.cons_append]
  exact k

/-! ### R3. Unfold a recursive definition one step: `rw [f]` · goal: the clause that matches
Element `i` of `nest f l` is `f` applied `i` times to element `i` of `l`. A second `rw [f]` unfolds
another call with other arguments. `rw [f] at h ⊢` works in `h` and in the goal. -/
def nest {α : Type} (f : α → α) : List α → List α
  | [] => []
  | b :: bs => b :: (nest f bs).map f
example {α : Type} (f : α → α) (a : α) (as : List α) (P : List α → Prop)
    (k : P (a :: (nest f as).map f)) : P (nest f (a :: as)) := by
  rw [nest]
  exact k

/-! ### R4. `cases h : o with` for `o : Option α` · one goal → two goals; each gains the equation `h`
Every copy of `o` in the goal becomes `none` in the first goal and `some t` in the second. -/
example {α : Type} (l : List α) (P : Option α → Prop) (hn : l.getLast? = none → P none)
    (hs : ∀ t, l.getLast? = some t → P (some t)) : P l.getLast? := by
  cases h : l.getLast? with | none => ?_ | some t => ?_
  · exact hn h
  · exact hs t h

/-! ### R5. `List.getLast?_eq_none_iff` · context: a list without a last element is `[]` -/
example {α : Type} (l : List α) (h : l.getLast? = none) (G : Prop) (k : l = [] → G) : G := by
  rw [List.getLast?_eq_none_iff] at h
  exact k h

/-! ### R6. `List.getLast?_cons`, `List.getLast?_map` · goal: the last element of `a :: l.map f`
`o.getD a` is the value in `o`, or `a` if `o` is `none`. Once `o` is a known `some t`, `rfl` computes. -/
example {α : Type} (a : α) (l : List α) (f : α → α) (t : α) (h : l.getLast? = some t) :
    (a :: l.map f).getLast? = some (f t) := by
  rw [List.getLast?_cons]
  rw [List.getLast?_map]
  rw [h]
  rfl

/-! ### R7. `rw [f, h]`, then `dsimp only` · goal: a `match` whose input is known takes its branch
`lastOr d l` is the last element of `l`, or `d` if there is none. -/
def lastOr {α : Type} (d : α) (l : List α) : α :=
  match l.getLast? with
  | none => d
  | some t => t
example {α : Type} (d t : α) (l : List α) (h : l.getLast? = some t) (P : α → Prop) (k : P t) :
    P (lastOr d l) := by
  rw [lastOr]
  rw [h]
  dsimp only
  exact k

/-! ### R8. `List.map_append`, `List.map_map` · goal: `map` goes into `++`; two `map`s become one
`f ∘ f'` is the function "first `f'`, then `f`". -/
example {α : Type} (f f' : α → α) (l r : List α) (P : List α → Prop)
    (k : P (l.map f ++ r.map (f ∘ f'))) : P ((l ++ r.map f').map f) := by
  rw [List.map_append]
  rw [List.map_map]
  exact k

/-! ### R9. `funext x` · goal: two functions are equal → their values at `x` are; context gains `x`
`(f ∘ f') x` is `f (f' x)` by definition: `exact` and `rfl` see through it. -/
example {α : Type} (u f f' : α → α) (k : ∀ x, u x = f (f' x)) : u = f ∘ f' := by
  funext x
  exact k x

/-! ## Following a recursion that is not on the tail -/

/-! ### R10. `induction n using f.induct with` · one goal → one goal per branch of `f`
`rounds n` counts how often `n` can be halved until it is at most 1. Its recursive call is at `n / 2`, and
that is where `ih` holds. There is one hypothesis per recursive call. -/
def rounds (n : Nat) : Nat :=
  if _h : n ≤ 1 then 0 else rounds (n / 2) + 1
example (P : Nat → Prop) (h1 : ∀ n, n ≤ 1 → P n) (h2 : ∀ n, ¬n ≤ 1 → P (n / 2) → P n) (n : Nat) :
    P n := by
  induction n using rounds.induct with | case1 n h => ?_ | case2 n h ih => ?_
  · exact h1 n h
  · exact h2 n h ih

/-! ### R11. `rw [dif_pos h]`, `rw [dif_neg h]` · goal: `if h : c then … else …` → one of its branches
`h : c` gives the `then` branch, `h : ¬c` the `else` branch. -/
example (n : Nat) (h : n ≤ 1) (P : Nat → Prop) (k : P 0) : P (rounds n) := by
  rw [rounds]
  rw [dif_pos h]
  exact k
example (n : Nat) (h : ¬n ≤ 1) (P : Nat → Prop) (k : P (rounds (n / 2) + 1)) : P (rounds n) := by
  rw [rounds]
  rw [dif_neg h]
  exact k
example {w : Nat} (f : Fin w → Bool) (i : Nat) (hi : i < w) (P : Bool → Prop) (k : P (f ⟨i, hi⟩)) :
    P (if h : i < w then f ⟨i, h⟩ else false) := by
  rw [dif_pos hi]
  exact k

/-! ### R12. `cases xs with`, and `List.length_cons` with `omega` for the impossible length
First: one goal → two goals, `xs` replaced by `[]` and by `a :: as`. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ a as, P (a :: as)) (xs : List α) :
    P xs := by
  cases xs with | nil => ?_ | cons a as => ?_
  · exact h0
  · exact hs a as
example {α : Type} (a b : α) (bs : List α) (h : (a :: b :: bs).length ≤ 1) (G : Prop) : G := by
  rw [List.length_cons] at h
  rw [List.length_cons] at h
  omega

/-! ### R13. `List.take_append_drop` · goal: the first `n` elements and the rest → the whole list -/
example {α : Type} (n : Nat) (xs : List α) (P : List α → Prop) (k : P xs) :
    P (xs.take n ++ xs.drop n) := by
  rw [List.take_append_drop]
  exact k

/-! ## A finite check -/

/-! ### R14. `obtain ⟨a1, a2⟩ := a` · context: a pair → its two components; the goal shows `(a1, a2)` -/
example (P : Bool × Bool → Prop) (k : ∀ a1 a2, P (a1, a2)) (a : Bool × Bool) : P a := by
  obtain ⟨a1, a2⟩ := a
  exact k a1 a2

/-! ### R15. `decide +revert` · closes a goal about finitely many Bools by trying all of them -/
example (a b : Bool) : (a && b, a || b) = (b && a, b || a) := by
  decide +revert

/-! ## Reading element `i` of a list -/

/-! ### R16. `induction xs generalizing i with` · like R1, but `ih` holds for every `i` -/
example {α : Type} (P : List α → Nat → Prop) (h0 : ∀ i, P [] i)
    (hs : ∀ c cs, (∀ i, P cs i) → ∀ i, P (c :: cs) i) (xs : List α) (i : Nat) : P xs i := by
  induction xs generalizing i with | nil => ?_ | cons c cs ih => ?_
  · exact h0 i
  · exact hs c cs ih i

/-! ### R17. `cases h` for an equation between `Option`s
`h : some c = some a` · `h` disappears, and one variable replaces the other: the one introduced LATER goes
away. Here that is `a`.
`h : [][i]? = some b` · closes any goal: the empty list has no element. -/
example {α : Type} (c a : α) (P : α → Prop) (h : some c = some a) (k : P c) : P a := by
  cases h
  exact k
example {α : Type} (i : Nat) (b : α) (h : ([] : List α)[i]? = some b) (G : Prop) : G := by
  cases h

/-! ### R18. `List.getElem?_cons_zero`, `List.getElem?_cons_succ` · goal: step into a `::`
Both also work `at h`. -/
example {α : Type} (c : α) (cs : List α) (P : Option α → Prop) (k : P (some c)) :
    P (c :: cs)[0]? := by
  rw [List.getElem?_cons_zero]
  exact k
example {α : Type} (c : α) (cs : List α) (i : Nat) (P : Option α → Prop) (k : P cs[i]?) :
    P (c :: cs)[i + 1]? := by
  rw [List.getElem?_cons_succ]
  exact k

/-! ### R19. `List.getElem?_map` · goal: element `i` of a `map` → `Option.map` of element `i` -/
example {α β : Type} (f : α → β) (l : List α) (i : Nat) (P : Option β → Prop)
    (k : P (l[i]?.map f)) : P (l.map f)[i]? := by
  rw [List.getElem?_map]
  exact k

/-! ### R20. `Option.map_eq_some_iff`, then `obtain` · context: where a mapped value came from -/
example {α β : Type} (f : α → β) (o : Option α) (b : β) (h : o.map f = some b) (G : Prop)
    (k : ∀ a, o = some a → f a = b → G) : G := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, h1, h2⟩ := h
  exact k a h1 h2

/-! ### R21. `Option.map_some` · goal: `Option.map f` of a known value -/
example {α β : Type} (f : α → β) (a : α) (P : Option β → Prop) (k : P (some (f a))) :
    P ((some a).map f) := by
  rw [Option.map_some]
  exact k

/-! ### R22. `List.getElem?_range h` · goal: element `i` of `[0, …, n - 1]` is `i`; `h : i < n` -/
example (n i : Nat) (h : i < n) (P : Option Nat → Prop) (k : P (some i)) :
    P (List.range n)[i]? := by
  rw [List.getElem?_range h]
  exact k

/-! ## The library's carry -/

/-! ### R23. `BitVec.carry_succ` · goal: the carry into bit `i + 1` → majority of two bits and a carry
`Bool.atLeastTwo a b c` is `a && b || a && c || b && c`. -/
example {w : Nat} (x y : BitVec w) (c : Bool) (i : Nat) (P : Bool → Prop)
    (k : P ((x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c))) :
    P (BitVec.carry (i + 1) x y c) := by
  rw [BitVec.carry_succ]
  exact k

/-! ### R24. `cases b` for a Bool term `b`, then `simp` · `b` replaced by `false` and by `true`
`simp` closes a Bool equation once enough of its inputs are known. For two terms:
`cases a <;> cases b <;> simp`. -/
example {w : Nat} (x : BitVec w) (i : Nat) (P : Bool → Prop) (hf : P false) (ht : P true) :
    P (x.getLsbD i) := by
  cases x.getLsbD i
  · exact hf
  · exact ht
example (c : Bool) : Bool.atLeastTwo true false c = (c && (false || true)) := by
  simp

/-! ### R25. `cases e <;> rfl` for a list term `e` · a fact that holds for `[]` and for every `a :: as`
`e` need not be a variable. Here `e` is `l ++ r`. -/
example {α : Type} (f : α → α) (l r : List α) : (nest f (l ++ r)).head? = (l ++ r).head? := by
  cases l ++ r <;> rfl

/-! ### R26. `BitVec.carry_zero`, `Bool.and_false`, `Bool.or_false` · goal: the carry into bit 0 -/
example {w : Nat} (x y : BitVec w) (a b : Bool) (P : Bool → Prop) (k : P a) :
    P (a || b && BitVec.carry 0 x y false) := by
  rw [BitVec.carry_zero]
  rw [Bool.and_false]
  rw [Bool.or_false]
  exact k

/-! ### R27. `exact ⟨v, rfl⟩` · closes `∃ q, …` when the value `v` makes both sides compute to the same
If the equation decides the value, write `_` and Lean finds it. -/
example (a b : Bool) : ∃ q, some (a, b) = some (a, q) := by
  exact ⟨b, rfl⟩
example (a b : Bool) : ∃ q, some (a, b) = some (a, q) := by
  exact ⟨_, rfl⟩

/-! ### R28. `obtain ⟨q, hq⟩ := h` · context: `∃ q, …` → a value `q` and what holds for it
`h` may be a call that still wants a proof: `obtain ⟨q, hq⟩ := ih (by omega)`. -/
example {α : Type} (o : Option α) (h : ∃ q, o = some q) (G : Prop) (k : ∀ q, o = some q → G) : G := by
  obtain ⟨q, hq⟩ := h
  exact k q hq

/-! ### R29. `List.getD_eq_getElem?_getD` · goal: `l.getD i d` → `l[i]?.getD d`
Now an equation `l[i]? = …` can be used with `rw`. -/
example {α : Type} (l : List α) (i : Nat) (d : α) (P : α → Prop) (k : P (l[i]?.getD d)) :
    P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  exact k

/-! ## Equal words, bit by bit -/

/-! ### R30. `apply BitVec.eq_of_getLsbD_eq; intro i hi` · goal: words → bits; context gains `i`, `hi` -/
example {w : Nat} (x y : BitVec w) (k : ∀ i, i < w → x.getLsbD i = y.getLsbD i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact k i hi

/-! ### R31. `BitVec.getLsbD_ofFnLE` · goal: bit `i` of `ofFnLE f` → an `if` on the bound -/
example {w : Nat} (f : Fin w → Bool) (i : Nat) (P : Bool → Prop)
    (k : P (if h : i < w then f ⟨i, h⟩ else false)) : P ((BitVec.ofFnLE f).getLsbD i) := by
  rw [BitVec.getLsbD_ofFnLE]
  exact k

/-! ### R32. `BitVec.getLsbD_add hi` · goal: bit `i` of `x + y` → a xor, grouped to the right -/
example {w : Nat} (x y : BitVec w) (i : Nat) (hi : i < w) (P : Bool → Prop)
    (k : P (x.getLsbD i ^^ (y.getLsbD i ^^ BitVec.carry i x y false))) : P ((x + y).getLsbD i) := by
  rw [BitVec.getLsbD_add hi]
  exact k

/-! ### R33. `Bool.xor_assoc` · goal: `a ^^ b ^^ c`, grouped to the left → grouped to the right -/
example (a b c : Bool) (P : Bool → Prop) (k : P (a ^^ (b ^^ c))) : P (a ^^ b ^^ c) := by
  rw [Bool.xor_assoc]
  exact k

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A list function with a `map` inside: R1, R3, R8, R9
If `f` and `f'` can be swapped, mapping `f'` before or after `nest f` is the same. -/
example {α : Type} (f f' : α → α) (hs : ∀ a, f (f' a) = f' (f a)) (l : List α) :
    nest f (l.map f') = (nest f l).map f' := by
  induction l with | nil => ?_ | cons a as ih => ?_
  · rfl
  rw [List.map_cons, nest, nest, List.map_cons]
  rw [ih]
  rw [List.map_map, List.map_map]
  have hf : f ∘ f' = f' ∘ f := by
    funext x
    exact hs x
  rw [hf]

/-! ### W2. Functional induction: R10, R11. `rounds n` halvings are enough: `n` is below `2 * 2 ^ rounds n` -/
example (n : Nat) : n < 2 * 2 ^ rounds n := by
  induction n using rounds.induct with | case1 n h => ?_ | case2 n h ih => ?_
  · rw [rounds, dif_pos h]
    omega
  rw [rounds, dif_neg h]
  rw [Nat.pow_succ]
  omega

/-! ### W3. Element `i` of a list function: R16, R17, R3, R18, R19, R28, R21
If `f` keeps the property `Q`, then an input element with `Q` gives an output element with `Q`. -/
example {α : Type} (f : α → α) (Q : α → Prop) (hQ : ∀ a, Q a → Q (f a)) (xs : List α) (i : Nat) (b : α)
    (hb : xs[i]? = some b) (h : Q b) : ∃ a, (nest f xs)[i]? = some a ∧ Q a := by
  induction xs generalizing i with | nil => ?_ | cons c cs ih => ?_
  · cases hb
  rw [nest]
  cases i with | zero => ?_ | succ i => ?_
  · rw [List.getElem?_cons_zero] at hb
    cases hb
    exact ⟨b, rfl, h⟩
  rw [List.getElem?_cons_succ] at hb ⊢
  rw [List.getElem?_map]
  obtain ⟨a, h1, h2⟩ := ih i hb
  rw [h1, Option.map_some]
  exact ⟨f a, rfl, hQ a h2⟩

/-! ### W4. A word given by `ofFnLE`, compared bit by bit: R30, R31, R11
Watch the index: `ofFnLE` hands its function a `Fin w`, so bit `i` is printed `x.getLsbD ↑⟨i, hi⟩`. -/
example {w : Nat} (x : BitVec w) : (BitVec.ofFnLE fun i => !x.getLsbD i) = ~~~x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofFnLE]
  rw [dif_pos hi]
  simp [hi]

end H125Guide
