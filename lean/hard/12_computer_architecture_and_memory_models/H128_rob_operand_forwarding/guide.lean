/- Guide for H128 (Out-of-order completion with in-order commit is correct).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `g` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a machine use the guide's own toy, NOT the exercise's processor: a service desk that
calls people by ticket number. `Move` is its step relation and `Good` an invariant of it.
Part W: worked combinations on the desk and on plain lists of numbers.
Assumed: Lean basics up to E033, in particular `structure`, `inductive` and `induction … with`.
-/
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

namespace H128Guide

/-- Toy state: how many people were called, the waiting tickets (first in line first), and how many
tickets were printed. Tickets are numbered from 0. -/
structure Desk where
  called : Nat
  line : List Nat
  printed : Nat

/-- Toy steps: a person takes the next ticket and joins the line, or the first person is called. -/
inductive Move (d : Desk) : Desk → Prop
  | join : Move d { d with line := d.line ++ [d.printed], printed := d.printed + 1 }
  | call (t : Nat) (more : List Nat) (h : d.line = t :: more) :
      Move d { d with called := d.called + 1, line := more }

/-- Toy invariant: nobody is lost, and the person at position `j` holds ticket `called + j`. -/
def Good (d : Desk) : Prop :=
  d.printed = d.called + d.line.length ∧ ∀ j t, d.line[j]? = some t → t = d.called + j

/-! # Part R · Reference entries -/

/-! ## A fold over a prefix -/

/-! ### R1. `unfold f` · goal: the name `f` → its body -/
def double (n : Nat) : Nat := n + n
example (n : Nat) (P : Nat → Prop) (g : P (n + n)) : P (double n) := by
  unfold double
  exact g

/-! ### R2. `List.take_add_one` · goal: a prefix of length `k + 1` → the prefix of length `k`, then
element `k`. `o.toList` is `[a]` if `o = some a`, and `[]` if `o = none`. -/
example {α : Type} (xs : List α) (k : Nat) (P : List α → Prop)
    (g : P (xs.take k ++ xs[k]?.toList)) : P (xs.take (k + 1)) := by
  rw [List.take_add_one]
  exact g

/-! ### R3. `rw [h, Option.toList_some]` · goal: put the known value into `toList`, get `[a]` -/
example {α : Type} (o : Option α) (a : α) (P : List α → Prop) (h : o = some a) (g : P [a]) :
    P o.toList := by
  rw [h]
  rw [Option.toList_some]
  exact g

/-! ### R4. `List.foldl_append` · goal: a fold over `xs ++ ys` → fold `xs` first, then `ys` from there -/
example {α β : Type} (f : β → α → β) (b : β) (xs ys : List α) (P : β → Prop)
    (g : P (List.foldl f (List.foldl f b xs) ys)) : P (List.foldl f b (xs ++ ys)) := by
  rw [List.foldl_append]
  exact g

/-! ### R5. `List.foldl_cons`, `List.foldl_nil` · goal: a fold over `[a]` → `f b a` -/
example {α β : Type} (f : β → α → β) (b : β) (a : α) (P : β → Prop) (g : P (f b a)) :
    P (List.foldl f b [a]) := by
  rw [List.foldl_cons]
  rw [List.foldl_nil]
  exact g

/-! ## Searching a list from its end -/

/-! ### R6. `List.reverse_append`, `List.reverse_singleton`, `List.singleton_append` · goal: the last
element of `xs ++ [a]` becomes the head of the reversed list -/
example {α : Type} (xs : List α) (a : α) (P : List α → Prop) (g : P (a :: xs.reverse)) :
    P (xs ++ [a]).reverse := by
  rw [List.reverse_append]
  rw [List.reverse_singleton]
  rw [List.singleton_append]
  exact g

/-! ### R7. `List.find?_cons` · goal: search `a :: xs` → a `match` on the test of `a` -/
example {α : Type} (p : α → Bool) (a : α) (xs : List α) (P : Option α → Prop)
    (g : P (match p a with | true => some a | false => xs.find? p)) : P ((a :: xs).find? p) := by
  rw [List.find?_cons]
  exact g

/-! ### R8. `by_cases h : c`, then `simp [h]` · goal list: one goal with `h : c`, one with `h : ¬c`.
`simp [h]` then decides every `if` and `match` that tests `c`. -/
example (a b n : Nat) (P : Nat → Prop) (g₁ : P a) (g₂ : P b) : P (if n = 5 then a else b) := by
  by_cases h : n = 5
  · simp [h]
    exact g₁
  · simp [h]
    exact g₂

/-! The two goals after `simp [h]`, without the `P`. -/
example (a b n : Nat) (h : n = 5) (g : a = 7) : (if n = 5 then a else b) = 7 := by
  simp [h]
  exact g

/-! ## Taking facts apart -/

/-! ### R9. `obtain ⟨h₁, h₂⟩ := h` · context: a definition whose body is an `∧` → its parts.
Lean looks through the name `Good`; no `unfold` is needed. -/
example (d : Desk) (G : Prop) (h : Good d) (g : d.printed = d.called + d.line.length → G) : G := by
  obtain ⟨h₁, h₂⟩ := h
  exact g h₁

/-! ### R10. `obtain ⟨h₁, h₂⟩ := h j a hj` · context: use a `∀ …, … → A ∧ B` at chosen values -/
example {α : Type} (xs : List α) (A B : Nat → α → Prop) (G : Prop) (j : Nat) (a : α)
    (h : ∀ i x, xs[i]? = some x → A i x ∧ B i x) (hj : xs[j]? = some a) (g : A j a → G) : G := by
  obtain ⟨h₁, h₂⟩ := h j a hj
  exact g h₁

/-! ### R11. `Option.some.inj h` · a proof of `a = b` from `h : some a = some b` -/
example {α : Type} (a b : α) (h : some a = some b) : b = a := by
  have h' := Option.some.inj h
  exact h'.symm

/-! ### R12. `cases h` · context: `h : some a = some b` → `b` is replaced by `a` everywhere -/
example {α : Type} (a b : α) (P : α → Prop) (h : some a = some b) (g : P a) : P b := by
  cases h
  exact g

/-! If the two sides can never be equal, `cases h` closes the goal. As a term it is `nomatch h`. -/
example {α : Type} (a : α) (G : Prop) (h : none = some a) : G := by
  cases h

example {α : Type} (P : α → Prop) : ∀ a, none = some a → P a := by
  exact fun a h => nomatch h

/-! ### R13. `split at h` · goal list: an `if` in `h` → one goal per branch; `h` keeps that branch -/
example (c : Prop) [Decidable c] (x y z : Nat) (G : Prop) (h : (if c then x else y) = z)
    (g₁ : c → x = z → G) (g₂ : ¬c → y = z → G) : G := by
  split at h
  · next hc => exact g₁ hc h
  · next hc => exact g₂ hc h

/-! ## Registers: reading after a write -/

/-! ### R14. `Function.update_self` · goal: read the place just written → the new value -/
example {α : Type} [DecidableEq α] (m : α → Nat) (a : α) (v : Nat) (P : Nat → Prop) (g : P v) :
    P (Function.update m a v a) := by
  rw [Function.update_self]
  exact g

/-! ### R15. `Function.update_of_ne h` · goal: read another place → the old value
The hypothesis is "read ≠ written". If you have it the other way round, use `Ne.symm`. -/
example {α : Type} [DecidableEq α] (m : α → Nat) (a b : α) (v : Nat) (P : Nat → Prop)
    (h : ¬a = b) (g : P (m b)) : P (Function.update m a v b) := by
  rw [Function.update_of_ne (Ne.symm h)]
  exact g

/-! ## Positions in a list: `xs[j]?` is `some` element, or `none` past the end -/

/-! ### R16. `List.getElem?_eq_getElem h` · context: a position in range holds some element -/
example {α : Type} (xs : List α) (j : Nat) (G : Prop) (h : j < xs.length)
    (g : xs[j]? = some xs[j] → G) : G := by
  have hget := List.getElem?_eq_getElem h
  exact g hget

/-! ### R17. `(List.getElem?_eq_some_iff.mp h).1` · context: `xs[j]? = some a` → `j` is in range -/
example {α : Type} (xs : List α) (j : Nat) (a : α) (G : Prop) (h : xs[j]? = some a)
    (g : j < xs.length → G) : G := by
  have hj := (List.getElem?_eq_some_iff.mp h).1
  exact g hj

/-! ### R18. `List.getElem?_append` · goal or hypothesis: a position in `xs ++ ys` is in `xs` or in `ys` -/
example {α : Type} (xs ys : List α) (j : Nat) (P : Option α → Prop)
    (g : P (if j < xs.length then xs[j]? else ys[j - xs.length]?)) : P (xs ++ ys)[j]? := by
  rw [List.getElem?_append]
  exact g

/-! ### R19. `List.getElem?_singleton` · a position in `[a]`: only position 0 holds something -/
example {α : Type} (a : α) (j : Nat) (P : Option α → Prop) (g : P (if j = 0 then some a else none)) :
    P [a][j]? := by
  rw [List.getElem?_singleton]
  exact g

/-! ### R20. `List.getElem?_set` · a position in `xs.set k a`: position `k` holds `a`, the others are old -/
example {α : Type} (xs : List α) (k j : Nat) (a : α) (P : Option α → Prop)
    (g : P (if k = j then if k < xs.length then some a else none else xs[j]?)) :
    P (xs.set k a)[j]? := by
  rw [List.getElem?_set]
  exact g

/-! With `k < xs.length` in the context, one `split at h` (R13) decides both `if`s. -/
example {α : Type} (xs : List α) (k j : Nat) (a b : α) (G : Prop) (hk : k < xs.length)
    (h : (if k = j then if k < xs.length then some a else none else xs[j]?) = some b)
    (g₁ : k = j → some a = some b → G) (g₂ : xs[j]? = some b → G) : G := by
  split at h
  · next e => exact g₁ e h
  · exact g₂ h

/-! ### R21. `subst h` · context: `h : a = b` between variables → `b` is replaced by `a`; `h` is gone -/
example (k j : Nat) (P : Nat → Prop) (h : k = j) (g : P k) : P j := by
  subst h
  exact g

/-! ## Lengths and index arithmetic -/

/-! ### R22. `List.length_append`, `List.length_singleton`, `List.length_cons`, `List.length_set` -/
example {α : Type} (xs : List α) (a : α) (P : Nat → Prop) (g : P (xs.length + 1)) :
    P (xs ++ [a]).length := by
  rw [List.length_append]
  rw [List.length_singleton]
  exact g

example {α : Type} (xs : List α) (a : α) (P : Nat → Prop) (g : P (xs.length + 1)) :
    P (a :: xs).length := by
  rw [List.length_cons]
  exact g

example {α : Type} (xs : List α) (k : Nat) (a : α) (P : Nat → Prop) (g : P xs.length) :
    P (xs.set k a).length := by
  rw [List.length_set]
  exact g

/-! ### R23. `omega` · closes linear facts about `Nat`, with `-` cut off at 0. It reads the context.
It treats `xs.length` as an unknown number, and does not evaluate `(a :: xs).length`: use R22 first. -/
example {α : Type} (xs : List α) (n : Nat) (h : xs.length + 1 ≤ n) :
    n - xs.length = n - (xs.length + 1) + 1 := by
  omega

/-! ### R24. `Nat.add_assoc`, `Nat.add_comm 1 j` · goal: regroup an index -/
example (c j : Nat) (P : Nat → Prop) (g : P (c + (j + 1))) : P (c + 1 + j) := by
  rw [Nat.add_assoc]
  rw [Nat.add_comm 1 j]
  exact g

/-! ## One step, and a whole run -/

/-! ### R25. `cases hs with | join => … | call t more h => …` · goal list: one goal per rule
The new state is replaced by the state that the rule builds, and the rule's guard enters the context. -/
example (P : Desk → Prop) (d d' : Desk) (hs : Move d d')
    (g₁ : P { d with line := d.line ++ [d.printed], printed := d.printed + 1 })
    (g₂ : ∀ more, P { d with called := d.called + 1, line := more }) : P d' := by
  cases hs with
  | join => ?_
  | call t more h => ?_
  · exact g₁
  · exact g₂ more

/-! ### R26. `dsimp only` · goal: each field of a written-out state is evaluated -/
example (a b : Nat) (l : List Nat) (P : List Nat → Prop) (g : P l) :
    P { called := a, line := l, printed := b : Desk }.line := by
  dsimp only
  exact g

/-! ### R27. `rw [h] at h₁ h₂` · context: use a guard in several hypotheses at once -/
example {α : Type} (xs ys : List α) (P Q : List α → Prop) (G : Prop) (h : xs = ys) (h₁ : P xs)
    (h₂ : Q xs) (g : P ys → Q ys → G) : G := by
  rw [h] at h₁ h₂
  exact g h₁ h₂

/-! ### R28. `clear h` · context: forget `h` -/
example (A G : Prop) (h : A) (g : A → G) : G := by
  have g' := g h
  clear h
  exact g'

/-! ### R29. `induction h with | refl => … | tail _ hs ih => …` · goal list: no step, or one more step
`Relation.ReflTransGen r a c`: zero or more `r`-steps lead from `a` to `c`. `tail` is a run from `a` to
some `b✝`, then one step `hs : r b✝ c✝`. `ih` is the goal, stated for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a c : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (h : Relation.ReflTransGen r a c) : P c := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact g₀
  · exact g _ _ hs ih

/-! # Part W · Worked combinations (the desk and plain numbers, not the exercise's processor) -/

/-! ### W1. The product of `k + 1` numbers from the product of `k`: R2 → R3 → R4 → R5 -/
example (xs : List Nat) (k a : Nat) (h : xs[k]? = some a) :
    (xs.take (k + 1)).foldl (· * ·) 1 = (xs.take k).foldl (· * ·) 1 * a := by
  rw [List.take_add_one]
  rw [h, Option.toList_some]
  rw [List.foldl_append]
  rw [List.foldl_cons, List.foldl_nil]

/-! ### W2. The last number below 5 in `xs ++ [a]`: R6 → R7 → R8 -/
example (xs : List Nat) (a : Nat) : (xs ++ [a]).reverse.find? (fun n => n < 5) =
    if a < 5 then some a else xs.reverse.find? (fun n => n < 5) := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [List.find?_cons]
  by_cases h : a < 5
  · simp [h]
  · simp [h]

/-! ### W3. `join` keeps `Good`: position `j` is an old one, or the new last one. R22, R18 → R13, and for
the new one R19 → R13 → R12, then R23 -/
example (c p : Nat) (l : List Nat) (hp : p = c + l.length)
    (hl : ∀ j t, l[j]? = some t → t = c + j) (j t : Nat) (hj : (l ++ [p])[j]? = some t) :
    t = c + j := by
  rw [List.getElem?_append] at hj
  split at hj
  · exact hl j t hj
  · next hge =>
    rw [List.getElem?_singleton] at hj
    split at hj
    · next h0 =>
      cases hj
      omega
    · cases hj

/-! ### W4. `call` keeps `Good`: everybody moves up, so position `j` was position `j + 1`. R24.
`(t :: more)[j + 1]?` is `more[j]?` by computation, so `hj` fits. -/
example (c t : Nat) (more : List Nat) (hl : ∀ j u, (t :: more)[j]? = some u → u = c + j)
    (j u : Nat) (hj : more[j]? = some u) : u = c + 1 + j := by
  rw [Nat.add_assoc, Nat.add_comm 1 j]
  exact hl (j + 1) u hj

/-! ### W5. The whole pattern: when the line is empty, everybody with a ticket was called. That fact alone
does not survive a step, so prove `Good` for every run, and use it at the end. R28, R29, R25, R9 -/
theorem good_step (d d' : Desk) (hd : Good d) (hs : Move d d') : Good d' := by
  obtain ⟨hp, hl⟩ := hd
  cases hs with
  | join =>
    unfold Good
    dsimp only
    refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
    intro j t hj
    rw [List.getElem?_append] at hj
    split at hj
    · exact hl j t hj
    · rw [List.getElem?_singleton] at hj
      split at hj
      · cases hj
        omega
      · cases hj
  | call t more h =>
    rw [h] at hp hl
    rw [List.length_cons] at hp
    unfold Good
    dsimp only
    refine ⟨by omega, ?_⟩
    intro j u hj
    rw [Nat.add_assoc, Nat.add_comm 1 j]
    exact hl (j + 1) u hj

example (d : Desk) (h : Relation.ReflTransGen Move ⟨0, [], 0⟩ d) (hempty : d.line = []) :
    d.called = d.printed := by
  have hd : Good d := by
    clear hempty
    induction h with
    | refl => exact ⟨rfl, fun j t hj => nomatch hj⟩
    | tail _ hs ih => exact good_step _ _ ih hs
  obtain ⟨hp, hl⟩ := hd
  rw [hempty] at hp
  exact hp.symm

end H128Guide
