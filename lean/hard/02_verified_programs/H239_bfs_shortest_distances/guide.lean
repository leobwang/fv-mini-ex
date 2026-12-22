/- Guide for H239 (BFS computes shortest distances).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: `turnOn`, which switches on lamps
of an array, `drain`, a queue loop with fuel that adds up numbers, and `Climb`, a ladder walk.
Assumed: Lean basics (E001–E033).
-/

namespace H239Guide

/-! # Part R · Reference entries -/

/-! ## Cells of an array after a write -/

/-! ### R1. `Array.getElem!_set!_self` · goal: the cell just written → the new value
`i < xs.size → (xs.set! i x)[i]! = x`. The bound is needed: `set!` outside the array does nothing. -/
example (xs : Array (Option Nat)) (i : Nat) (x : Option Nat) (hi : i < xs.size)
    (P : Option Nat → Prop) (h : P x) : P (xs.set! i x)[i]! := by
  rw [Array.getElem!_set!_self xs i x hi]
  exact h

/-! ### R2. `Array.getElem!_set!_ne` · goal: any other cell → the old value
`i ≠ j → (xs.set! i x)[j]! = xs[j]!`. No bound is needed. `i` is the written cell, `j` the one you read. -/
example (xs : Array (Option Nat)) (i j : Nat) (x : Option Nat) (hij : i ≠ j)
    (P : Option Nat → Prop) (h : P xs[j]!) : P (xs.set! i x)[j]! := by
  rw [Array.getElem!_set!_ne xs i j x hij]
  exact h

/-! ### R3. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example (p G : Prop) (g1 : p → G) (g2 : ¬p → G) : G := by
  by_cases h : p
  · exact g1 h
  · exact g2 h

/-! ### R4. `cases h` on an equation · `some x = some y`: `y` becomes `x`; `none = some d`: the goal is closed
Two different constructors are never equal, so `h : none = some d` is a contradiction. -/
example (x y : Nat) (P : Nat → Prop) (h : some x = some y) (hp : P x) : P y := by
  cases h
  exact hp

example (d : Nat) (G : Prop) (h : none = some d) : G := by
  cases h

/-! ### R5. `rw [h1] at h2` · context: rewrites a hypothesis instead of the goal
Two facts about the same cell become an equation between the two values. R4 finishes. -/
example (c : Option Nat) (d e : Nat) (G : Prop) (h1 : c = some d) (h2 : c = some e)
    (g : some d = some e → G) : G := by
  rw [h1] at h2
  exact g h2

/-! ### R36. `if_pos hc`, `if_neg hc` · goal: `if c then x else y` → `x` when `hc : c`, → `y` when `hc : ¬c`
For a condition such as `s = s`, the proof `hc` is `rfl`: `rw [if_pos rfl]`. -/
example (c : Prop) [Decidable c] (x y : Option Nat) (hc : c) (P : Option Nat → Prop) (h : P x) :
    P (if c then x else y) := by
  rw [if_pos hc]
  exact h

example (c : Prop) [Decidable c] (x y : Option Nat) (hc : ¬c) (P : Option Nat → Prop) (h : P y) :
    P (if c then x else y) := by
  rw [if_neg hc]
  exact h

/-! ### R6. `subst h` · `h : i = j`, both variables: `j` is replaced by `i` everywhere, `h` disappears -/
example (i j : Nat) (P : Nat → Prop) (h : i = j) (hp : P i) : P j := by
  subst h
  exact hp

/-! ### R7. `have keep := fun x => lemma … x …` · context: a lemma with its fixed arguments filled in
`old` stands for any lemma with a premise. The premise `hn` is given once, here, and not at every use. -/
example (f f' : Nat → Nat) (v w : Nat) (A : Nat → Prop) (hn : A v)
    (old : ∀ v w, A v → f' w = f w) (P : Nat → Prop) (h : P (f w)) : P (f' w) := by
  have keep := fun w => old v w hn
  rw [keep w]
  exact h

/-! ## Counting cells -/

/-! ### R8. `simpa [hi] using h` · simplifies `h` and the goal the same way, then closes the goal with `h`
With `hi : i < xs.size`, `simp` turns `xs[i]!` into `xs[i]`. -/
example (xs : Array (Option Nat)) (i : Nat) (hi : i < xs.size) (h : xs[i]! = none) :
    xs[i] = none := by
  simpa [hi] using h

/-! ### R9. From `set!` to `set` · goal: `xs.set! i x` → `xs.set i x hi`, when the bound `hi` is known
`set!` is `setIfInBounds`, which is an `if` on the bound. `dif_pos hi` picks the `then` branch.
Most library lemmas, such as R10, are about `set`. -/
example (xs : Array (Option Nat)) (i : Nat) (x : Option Nat) (hi : i < xs.size)
    (P : Array (Option Nat) → Prop) (h : P (xs.set i x hi)) : P (xs.set! i x) := by
  rw [Array.set!_eq_setIfInBounds]
  rw [Array.setIfInBounds]
  rw [dif_pos hi]
  exact h

/-! ### R10. `Array.countP_set` · goal: the count after a write → old count, minus the old cell, plus the new one
`xs.countP p` is the number of elements of `xs` for which `p` is true. -/
example (xs : Array Nat) (p : Nat → Bool) (i x : Nat) (hi : i < xs.size) (P : Nat → Prop)
    (h : P (xs.countP p - (if p xs[i] = true then 1 else 0) + if p x = true then 1 else 0)) :
    P ((xs.set i x hi).countP p) := by
  rw [Array.countP_set]
  exact h

/-! ### R11. `Array.countP_pos_iff` · goal: "the count is positive" → "some element satisfies `p`"
`Array.getElem_mem hi : xs[i] ∈ xs` gives the element. -/
example (xs : Array Nat) (p : Nat → Bool) (i : Nat) (hi : i < xs.size) (hp : p xs[i] = true) :
    0 < xs.countP p := by
  rw [Array.countP_pos_iff]
  exact ⟨xs[i], Array.getElem_mem hi, hp⟩

/-! ### R12. `Array.countP_replicate` · goal: the count in an array of `n` equal cells → `n` or `0`
`simp [Array.countP_replicate]` also evaluates the `if`. -/
example (n x : Nat) (p : Nat → Bool) (P : Nat → Prop) (h : P (if p x = true then n else 0)) :
    P ((Array.replicate n x).countP p) := by
  rw [Array.countP_replicate]
  exact h

/-! ### R34. `grind` · closes a goal about cells of a concrete array: it knows `replicate`, `set!`, `if`
`Array.replicate n x` is the array of `n` cells that all hold `x`. `simp` alone does not close this goal. -/
example (n i : Nat) (hi : i < n) (v : Nat) :
    ((Array.replicate n none).set! i (some true))[v]! = if v = i then some true else none := by
  grind

/-! ### R13. `omega` · closes linear arithmetic over `Nat` and `Int`, using the hypotheses
`-` on `Nat` is truncated (`0 - 1 = 0`), so `n - 1 + 1 = n` needs `0 < n`. An unknown such as `xs.size` or
`unset dist` is a variable for `omega`. -/
example (n : Nat) (hpos : 0 < n) : n - 1 + 1 = n := by
  omega

example (a b c f : Nat) (h1 : a + 1 + b ≤ f + 1) (h2 : c = a + b) : c ≤ f := by
  omega

/-! ## Taking facts apart -/

/-! ### R14. `obtain ⟨x, h1, h2⟩ := h` · context: `h : ∃ x, A x ∧ B x` → the witness and one hypothesis per part
It also opens a `def` whose body is an `∧` or `∃`. `_` drops a part. `h.1` and `h.2` are the parts of `h : A ∧ B`.
`∧` nests to the right, so the parts of `h : A ∧ B ∧ C ∧ D` are `h.1`, `h.2.1`, `h.2.2.1` and `h.2.2.2`. -/
example (A B : Nat → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, h1, h2⟩ := h
  exact g x h1 h2

example (A B C D : Prop) (h : A ∧ B ∧ C ∧ D) : C := by
  exact h.2.2.1

/-! ### R37. `refine ⟨?_, ?_, ?_⟩` · goal list: `A ∧ B ∧ C` → one goal per `?_`
Instead of `?_` you can write a proof of that part at once: `⟨ha, ?_, ?_⟩` leaves two goals. It also
opens a `def` whose body is an `∧`. -/
example (A B C : Prop) (ha : A) (hb : B) (hc : C) : A ∧ B ∧ C := by
  refine ⟨?_, ?_, ?_⟩
  · exact ha
  · exact hb
  · exact hc

/-! ### R15. `rcases h with h | h` · goal list: `h : A ∨ B` → one goal with `h : A`, one with `h : B`
`rcases … with rfl | h` also substitutes, if the first case is an equation. -/
example (A B G : Prop) (h : A ∨ B) (ga : A → G) (gb : B → G) : G := by
  rcases h with h | h
  · exact ga h
  · exact gb h

/-! ### R16. `left`, `right` · goal: `A ∨ B` → `A`, or → `B`; as terms: `.inl a`, `.inr b` -/
example (A B : Prop) (b : B) : A ∨ B := by
  right
  exact b

example (A B : Prop) (a : A) : A ∨ B := by
  exact .inl a

/-! ### R17. `Option.ne_none_iff_exists'` · context: `o ≠ none` → `∃ d, o = some d`
The second example is the other direction: `simp [hd]` proves `o ≠ none` from `hd : o = some d`. -/
example (o : Option Nat) (G : Prop) (h : o ≠ none) (g : ∀ d, o = some d → G) : G := by
  rw [Option.ne_none_iff_exists'] at h
  obtain ⟨d, hd⟩ := h
  exact g d hd

example (o : Option Nat) (d : Nat) (hd : o = some d) : o ≠ none := by
  simp [hd]

/-! ### R18. The impossible case · `absurd a na` proves anything from `a : A` and `na : ¬A`;
`h.resolve_left na` turns `h : A ∨ B` into `B` · `List.not_mem_nil : ¬x ∈ []` -/
example (A G : Prop) (a : A) (na : ¬A) : G := by
  exact absurd a na

example (x : Nat) (B : Prop) (h : x ∈ ([] : List Nat) ∨ B) : B := by
  exact h.resolve_left List.not_mem_nil

/-! ## The queue as a list -/

/-! ### R19. `List.mem_cons` · context: `x ∈ y :: l` → `x = y ∨ x ∈ l`
The other direction as terms: `List.mem_cons_self : y ∈ y :: l`, and `List.mem_cons_of_mem y h` from `h : x ∈ l`. -/
example (x y : Nat) (l : List Nat) (G : Prop) (h : x ∈ y :: l) (g : x = y ∨ x ∈ l → G) : G := by
  rw [List.mem_cons] at h
  exact g h

/-! ### R20. `List.mem_append`, `List.mem_singleton` · context: `x ∈ l ++ [y]` → `x ∈ l ∨ x = y`
The other direction as terms: `List.mem_append_left _ h` from `h : x ∈ l`, `List.mem_append_right _ h` from
membership in the second list. -/
example (x y : Nat) (l : List Nat) (G : Prop) (h : x ∈ l ++ [y]) (g : x ∈ l ∨ x = y → G) : G := by
  rw [List.mem_append] at h
  rw [List.mem_singleton] at h
  exact g h

/-! ### R21. `List.pairwise_cons` · context: order of `x :: l` → `x` against all others, and order of `l`
`l.Pairwise R` says `R a b` for every `a` that stands before `b` in `l`. -/
example (R : Nat → Nat → Prop) (x : Nat) (l : List Nat) (G : Prop) (h : (x :: l).Pairwise R)
    (g : (∀ y ∈ l, R x y) ∧ l.Pairwise R → G) : G := by
  rw [List.pairwise_cons] at h
  exact g h

/-! ### R22. `List.pairwise_append` · goal: order of `l ++ m` → order of `l`, order of `m`, and `l` against `m`
For `m = [y]` the middle part is `List.pairwise_singleton R y`. -/
example (R : Nat → Nat → Prop) (l m : List Nat) (h1 : l.Pairwise R) (h2 : m.Pairwise R)
    (h3 : ∀ a ∈ l, ∀ b ∈ m, R a b) : (l ++ m).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨h1, h2, h3⟩

/-! ### R23. `List.Pairwise.imp_of_mem` · goal: `l.Pairwise S` → `R a b → S a b` for members `a`, `b` of `l`
`hR : l.Pairwise R` is the order you have. You may use that `a` and `b` are in the list. -/
example (R S : Nat → Nat → Prop) (l : List Nat) (hR : l.Pairwise R)
    (h : ∀ {a b : Nat}, a ∈ l → b ∈ l → R a b → S a b) : l.Pairwise S := by
  apply List.Pairwise.imp_of_mem _ hR
  exact h

/-! ### R24. `List.length_eq_zero_iff` · context: `l.length = 0` → `l = []` -/
example (l : List Nat) (G : Prop) (h : l.length = 0) (g : l = [] → G) : G := by
  rw [List.length_eq_zero_iff] at h
  exact g h

/-! ### R35. `List.length_append`, `List.length_cons`, `List.length_singleton` · context: lengths → sums
Write every length as a sum before you call `omega`. -/
example (x : Nat) (l : List Nat) (n : Nat) (G : Prop) (h : (l ++ [x]).length = n)
    (g : l.length + 1 = n → G) : G := by
  rw [List.length_append] at h
  rw [List.length_singleton] at h
  exact g h

example (x : Nat) (l : List Nat) (n : Nat) (G : Prop) (h : (x :: l).length = n)
    (g : l.length + 1 = n → G) : G := by
  rw [List.length_cons] at h
  exact g h

/-! ## Recursion with a changing state -/

/-- Switch on the lamps with the given numbers. Lamps that are already on stay as they are, and `n`
counts the lamps that were switched. A recursion on a list with a pair as its state. -/
def turnOn : List Nat → Nat × Array Bool → Nat × Array Bool
  | [], st => st
  | i :: is, (n, a) => if a[i]! = false then turnOn is (n + 1, a.set! i true) else turnOn is (n, a)

/-! ### R25. `induction l generalizing a with` · goal list: `nil` and `cons`; `ih` holds for EVERY `a`
Needed when the recursive call gets another state. A hypothesis about `a` (here `h`) becomes a premise of
`ih`. For a number, such as the fuel, the goals are called `zero` and `succ`. -/
example (Q : Nat → Prop) (f : Nat → Nat → Nat) (step : ∀ a x, Q a → Q (f a x)) (l : List Nat) (a : Nat)
    (h : Q a) : Q (l.foldl f a) := by
  induction l generalizing a
  case nil => exact h
  case cons x l ih => exact ih (f a x) (step a x h)

/-! ### R26. `unfold f at h` · context (or goal, without `at h`): one step of the recursion of `f`
The list here is `i :: is`, so the result is the `if` of the second equation. If the list is a variable,
`unfold` leaves a `match` on it, and `split at h` (R27) then splits that `match`, not the `if`. -/
example (i n : Nat) (is : List Nat) (a : Array Bool) (r : Nat × Array Bool) (G : Prop)
    (h : turnOn (i :: is) (n, a) = r)
    (g : (if a[i]! = false then turnOn is (n + 1, a.set! i true) else turnOn is (n, a)) = r → G) : G := by
  unfold turnOn at h
  exact g h

/-! ### R27. `split at h` · goal list: `h : (if c then x else y) = r` → one goal per branch
`next hc => …` names the new hypothesis, `c` or `¬c`. Without `at h` it splits an `if` in the goal. -/
example (c : Prop) [Decidable c] (x y r : Nat) (G : Prop) (h : (if c then x else y) = r)
    (g1 : c → x = r → G) (g2 : ¬c → y = r → G) : G := by
  split at h
  · next hc => exact g1 hc h
  · next hc => exact g2 hc h

/-! ### R28. `cases h : e with` · goal list: one goal per constructor of `e`; `h` remembers which one
`e` is replaced in the goal. For a pair there is one goal and two new names; for `Option` there are the
goals `none` and `some d`. `cases l with`, without `h :`, splits a list variable into `[]` and `x :: l`. -/
example (f : Nat → Nat × Nat) (n : Nat) (P : Nat × Nat → Prop) (g : ∀ a b, f n = (a, b) → P (a, b)) :
    P (f n) := by
  cases h : f n
  case mk a b => exact g a b h

example (o : Option Nat) (P : Option Nat → Prop) (h0 : o = none → P none)
    (h1 : ∀ d, o = some d → P (some d)) : P o := by
  cases h : o
  case none => exact h0 h
  case some d => exact h1 d h

/-! ### R29. `apply ih` · goal list: `Q` → one goal per premise when `ih : A → B → Q`
`apply ih x a` fills in the first arguments; the remaining premises become goals. -/
example (A B Q : Prop) (ih : A → B → Q) (ha : A) (hb : B) : Q := by
  apply ih
  · exact ha
  · exact hb

/-! ### R30. `Option.getD_some` · goal: `(some d).getD 0` → `d`
`o.getD 0` is the value in `o`, or `0` for `none`. First rewrite `o` with `h : o = some d`. -/
example (o : Option Nat) (d : Nat) (P : Nat → Prop) (h : o = some d) (hp : P d) : P (o.getD 0) := by
  rw [h]
  rw [Option.getD_some]
  exact hp

/-! ## Inductive predicates and order -/

/-- `Climb h k`: `k` moves take you from the ground to height `h`. A move goes up 2 or 3 rungs. -/
inductive Climb : Nat → Nat → Prop
  | ground : Climb 0 0
  | two {h k : Nat} : Climb h k → Climb (h + 2) (k + 1)
  | three {h k : Nat} : Climb h k → Climb (h + 3) (k + 1)

/-! ### R31. A constructor as a proof · `.two p` proves `Climb (h + 2) (k + 1)` from `p : Climb h k`
The dot stands for the name of the predicate, which Lean knows from the goal. `apply` shows the premise. -/
example (h k : Nat) (p : Climb h k) : Climb (h + 2) (k + 1) := by
  apply Climb.two
  exact p

example (h k : Nat) (p : Climb h k) : Climb (h + 2) (k + 1) := by
  exact .two p

/-! ### R32. `induction p with` for `p : Climb h k` · goal list: one goal per constructor
In a goal for a step, `ih` is the claim for the shorter climb. `| @two h k p ih` names the implicit
arguments too. -/
example (Q : Nat → Nat → Prop) (q0 : Q 0 0) (q2 : ∀ h k, Q h k → Q (h + 2) (k + 1))
    (q3 : ∀ h k, Q h k → Q (h + 3) (k + 1)) (h k : Nat) (p : Climb h k) : Q h k := by
  induction p
  case ground => exact q0
  case two h k p ih => exact q2 h k ih
  case three h k p ih => exact q3 h k ih

/-! ### R33. `Nat.le_antisymm` · `m ≤ n → n ≤ m → m = n` · goal: an equation → two inequalities -/
example (m n : Nat) (h1 : m ≤ n) (h2 : n ≤ m) : m = n := by
  apply Nat.le_antisymm
  · exact h1
  · exact h2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A write that raises a count: R8, R9, R10, R13
`simp [ho]` evaluates both `if`s. Here nothing is subtracted; when the old cell was counted, use R11 first. -/
example (a : Array Bool) (i : Nat) (hi : i < a.size) (ho : a[i]! = false) :
    (a.set! i true).countP (· = true) = a.countP (· = true) + 1 := by
  have ho' : a[i] = false := by simpa [hi] using ho
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_pos hi, Array.countP_set]
  simp [ho']

/-! ### W2. A fact about a recursion with a state: R25, R4, R26, R27, R3, R1, R2
A lamp that is on stays on. The result has the name `(m, b)`, and `hr` says where it comes from. -/
example (is : List Nat) (n m j : Nat) (a b : Array Bool) (hj : a[j]! = true)
    (hr : turnOn is (n, a) = (m, b)) : b[j]! = true := by
  induction is generalizing n a with
  | nil =>
    cases hr
    exact hj
  | cons i is ih =>
    unfold turnOn at hr
    split at hr
    · next hi =>
      apply ih _ _ _ hr
      have hij : i ≠ j := by
        intro e
        rw [e, hj] at hi
        cases hi
      rw [Array.getElem!_set!_ne _ i j _ hij]
      exact hj
    · exact ih _ _ hj hr

/-! ### W3. A list stays in order when a largest element joins the back: R22, R37, R20, R6 -/
example (l : List Nat) (x : Nat) (hl : l.Pairwise (· ≤ ·)) (hx : ∀ a ∈ l, a ≤ x) :
    (l ++ [x]).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨hl, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  exact hx a ha

/-- Add up a queue of numbers, one per round, with a limited number of rounds. -/
def drain : Nat → List Nat × Nat → Nat
  | 0, (_, acc) => acc
  | _ + 1, ([], acc) => acc
  | f + 1, (x :: q, acc) => drain f (q, acc + x)

/-! ### W4. A loop with fuel: R25, R24, R13, R6, R28, R26, R35
With fuel ≥ the queue length, the loop never stops early. In `zero`, the bound makes the queue empty. -/
example (f acc : Nat) (q : List Nat) (hf : q.length ≤ f) : drain f (q, acc) = acc + q.sum := by
  induction f generalizing q acc with
  | zero =>
    have hq : q = [] := List.length_eq_zero_iff.1 (by omega)
    subst hq
    rfl
  | succ f ih =>
    cases q with
    | nil => rfl
    | cons x q =>
      unfold drain
      rw [List.length_cons] at hf
      rw [ih (acc + x) q (by omega), List.sum_cons]
      omega

/-! ### W5. Induction on an inductive predicate with an `∃` in the claim: R32, R14, R13
Every climb of `k` moves ends at height `2 * k + e`, where `e ≤ k` moves were long. -/
example (h k : Nat) (p : Climb h k) : ∃ e, h = 2 * k + e ∧ e ≤ k := by
  induction p with
  | ground => exact ⟨0, rfl, Nat.le_refl 0⟩
  | two p ih =>
    obtain ⟨e, he, hle⟩ := ih
    exact ⟨e, by omega, by omega⟩
  | three p ih =>
    obtain ⟨e, he, hle⟩ := ih
    exact ⟨e + 1, by omega, by omega⟩

end H239Guide
