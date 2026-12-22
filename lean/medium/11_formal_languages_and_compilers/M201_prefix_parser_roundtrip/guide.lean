/- Guide for M201 (A recursive-descent parser for prefix notation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `hP` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a toy function `dbl` that doubles
the numbers in a list, with fuel).
Assumed: Lean basics (E001–E033). Core Lean only: no Mathlib.
-/

namespace M201Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- A toy tree: a single dot, or two shapes joined. -/
inductive Shape
  | dot
  | join (l r : Shape)

/-- `dbl xs k`: double every number in `xs`, with fuel `k`. `none` = out of fuel. -/
def dbl : List Nat → Nat → Option (List Nat)
  | _, 0 => none
  | [], _ + 1 => some []
  | x :: xs, k + 1 => do
      let ys ← dbl xs k
      return 2 * x :: ys

/-- `dblAll xs`: run `dbl` with enough fuel. It answers `none` for an empty result. -/
def dblAll (xs : List Nat) : Option (List Nat) :=
  match dbl xs (xs.length + 1) with
  | some (y :: ys) => some (y :: ys)
  | _ => none

/-! # Part R · Reference entries -/

/-! ## Induction and case splits -/

/-! ### R1. `induction s with …` on a tree · goal → one goal per constructor; context gains one
induction hypothesis per subtree. What stays under `∀` in the goal stays under `∀` in them.
Here and in R2, R4, R5 the entry writes `=> ?_` so that all cases show up as goals; in the exercise you
may put the tactics right after each `=>` instead. -/
example (P : Shape → Nat → Prop) (h0 : ∀ k, P .dot k)
    (h1 : ∀ l r, (∀ k, P l k) → (∀ k, P r k) → ∀ k, P (.join l r) k) (s : Shape) : ∀ k, P s k := by
  induction s with
  | dot => ?_ | join l r ihl ihr => ?_
  · exact h0
  · exact h1 l r ihl ihr

/-! ### R2. `induction k with …` on a number · goal → `zero` and `succ`, the same rule for `∀` -/
example {α : Type} (P : Nat → α → Prop) (h0 : ∀ x, P 0 x)
    (h1 : ∀ k, (∀ x, P k x) → ∀ x, P (k + 1) x) (k : Nat) : ∀ x, P k x := by
  induction k with
  | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact h1 k ih

/-! ### R3. `intro x hx` · a `∀` variable and a premise move from the goal to the context -/
example {α : Type} (Q G : α → Prop) (hG : ∀ x, Q x → G x) : ∀ x, Q x → G x := by
  intro x hx
  exact hG x hx

/-! ### R4. `cases k with …` on a number · goal → `zero` and `succ`, without induction hypothesis.
`k` is replaced everywhere, in hypotheses too. -/
example (P Q : Nat → Prop) (h0 : Q 0 → P 0) (h1 : ∀ k, Q (k + 1) → P (k + 1)) (k : Nat) (hk : Q k) :
    P k := by
  cases k with
  | zero => ?_ | succ k => ?_
  · exact h0 hk
  · exact h1 k hk

/-! ### R5. `cases xs with …` on a list · goal → `nil` and `cons` -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ x xs, P (x :: xs)) (xs : List α) :
    P xs := by
  cases xs with
  | nil => ?_ | cons x xs => ?_
  · exact h0
  · exact h1 x xs

/-- Two cases with the same proof: write both patterns before one `=>`. The proof runs in each case. -/
example {α : Type} (P : List α → Prop) (hP : ∀ xs, P xs) (xs : List α) : P xs := by
  cases xs with
  | nil | cons x xs => exact hP _

/-! ### R6. `simp [d] at h` · closes the goal when `h` simplifies to `False` -/
example (G : Prop) (xs ys : List Nat) (h : dbl xs 0 = some ys) : G := by
  simp [dbl] at h

example {α : Type} (G : Prop) (x : α) (xs : List α) (h : (x :: xs).length ≤ 0) : G := by
  simp at h

/-! ## Unfolding, lengths and lists -/

/-! ### R7. `simp only [f]` · unfolds `f` where one of its equations applies. With `at h`: in `h` -/
example (P : Option (List Nat) → Prop) (x k : Nat) (xs : List Nat)
    (hP : P (do let ys ← dbl xs k; return 2 * x :: ys)) : P (dbl (x :: xs) (k + 1)) := by
  simp only [dbl]
  exact hP

/-! ### R8. `List.length_cons`, `List.length_append` · lengths become sums -/
example {α : Type} (G : Prop) (x : α) (xs ys : List α) (k : Nat)
    (hG : xs.length + ys.length + 1 ≤ k → G) (h : (x :: (xs ++ ys)).length ≤ k) : G := by
  simp only [List.length_cons, List.length_append] at h
  exact hG h

/-! ### R9. `List.cons_append`, `List.append_assoc` · `::` moves out, `++` groups to the right -/
example {α : Type} (P : List α → Prop) (x : α) (xs ys zs : List α) (hP : P (x :: (xs ++ (ys ++ zs)))) :
    P (x :: (xs ++ ys) ++ zs) := by
  simp only [List.cons_append, List.append_assoc]
  exact hP

/-! ## Computing with a `do` block in the goal -/

/-! ### R10. `rw [h k (by tac)]` · replaces a call by its result; `(by tac)` proves the premise -/
example {α β : Type} (P : Option β → Prop) (c : Nat → Option α) (g : α → Option β) (v : α) (k : Nat)
    (h : ∀ k, 3 ≤ k → c k = some v) (hk : 5 ≤ k) (hP : P (do let a ← some v; g a)) :
    P (do let a ← c k; g a) := by
  rw [h k (by omega)]
  exact hP

/-! ### R11. `Option.bind_eq_bind`, `Option.bind_some` · a `do` step on `some v` hands `v` on -/
example {α β : Type} (P : Option β → Prop) (g : α → Option β) (v : α) (hP : P (g v)) :
    P (do let a ← some v; g a) := by
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact hP

/-! ### R12. `omega` · closes linear facts about `Nat`; a length such as `xs.length` is an unknown -/
example {α : Type} (xs ys : List α) (k : Nat) (h : xs.length + ys.length + 1 ≤ k + 1) :
    ys.length ≤ k := by
  omega

/-! ### R13. `have h' := h a ha` · context gains the general fact `h` for the chosen value `a` -/
example {α : Type} (Q R : α → Prop) (G : Prop) (h : ∀ x, Q x → R x) (a : α) (ha : Q a)
    (hG : R a → G) : G := by
  have h' := h a ha
  exact hG h'

/-! ### R14. `List.append_nil` · `xs ++ [] = xs` -/
example {α : Type} (P : List α → Prop) (xs : List α) (hP : P xs) : P (xs ++ []) := by
  rw [List.append_nil]
  exact hP

/-! ### R15. `unfold f` · replaces a non-recursive function by its body. With `at h`: in `h` -/
example (P : Option (List Nat) → Prop) (xs : List Nat)
    (hP : P (match dbl xs (xs.length + 1) with
      | some (y :: ys) => some (y :: ys)
      | _ => none)) : P (dblAll xs) := by
  unfold dblAll
  exact hP

/-! ## Reading information out of a hypothesis -/

/-! ### R16. `cases h` on an equation between `Option`s · equal parts are identified everywhere;
`none = some b` closes the goal -/
example {α β : Type} (P : α → β → Prop) (a c : α) (b d : β) (hP : P a b)
    (h : some (a, b) = some (c, d)) : P c d := by
  cases h
  exact hP

example {β : Type} (G : Prop) (b : β) (h : none = some b) : G := by
  cases h

/-! ### R17. `simp [Option.bind_eq_some_iff] at h` · a `do` block that returned `some` → every step
returned `some`. A step whose result is a pair gives two variables, unless one part is already known. -/
example {α β γ : Type} (G : Prop) (x : Option (α × β)) (g : β → Option γ) (c : γ)
    (hG : (∃ a b, x = some (a, b) ∧ g b = some c) → G)
    (h : (do let p ← x; g p.snd) = some c) : G := by
  simp [Option.bind_eq_some_iff] at h
  exact hG h

/-- A step on `x : Option (α × β)` whose second part is returned unchanged. That part must equal `d`, so
`simp` writes `d` for it at once: one variable, not two. -/
example {α β γ : Type} (G : Prop) (x : Option (α × β)) (g : α → γ) (c : γ) (d : β)
    (hG : (∃ a, x = some (a, d) ∧ g a = c) → G)
    (h : (do let p ← x; return (g p.fst, p.snd)) = some (c, d)) : G := by
  simp [Option.bind_eq_some_iff] at h
  exact hG h

/-! ### R18. `obtain ⟨a, ha, rfl⟩ := h` · context: the `∃` and `∧` come apart; `rfl` in the place of
an equation substitutes it -/
example {α β : Type} (P : β → Prop) (Q : α → Prop) (g : α → β) (c : β) (hP : ∀ a, Q a → P (g a))
    (h : ∃ a, Q a ∧ g a = c) : P c := by
  obtain ⟨a, ha, rfl⟩ := h
  exact hP a ha

/-! ### R19. `rw [h _ hy]` · uses an implication `h` that ends in an equation; Lean fills the `_` -/
example {α β : Type} (P : α → Prop) (Q : β → Prop) (g : β → α) (x : α) (y : β)
    (h : ∀ z, Q z → x = g z) (hy : Q y) (hP : P (g y)) : P x := by
  rw [h _ hy]
  exact hP

/-! ### R20. `split at h` · goal → one goal per branch of the `match` in `h`; `rename_i` names what
Lean marked with `✝` -/
example {α : Type} (G : Prop) (f : Nat → Option α) (k : Nat) (g : α → Option α) (c : α)
    (h1 : ∀ a, g a = some c → G) (h2 : none = some c → G)
    (h : (match f k with | some a => g a | none => none) = some c) : G := by
  split at h
  · rename_i a ha
    exact h1 a h
  · exact h2 h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A call with enough fuel succeeds: induction on the data, fuel under `∀`
R1's pattern on a list, then R3, R4, R6, R8, R7, R10, R11. -/
example (xs : List Nat) : ∀ k, xs.length < k → dbl xs k = some (xs.map (2 * ·)) := by
  induction xs with
  | nil =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => rfl
  | cons x xs ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [dbl]
      rw [ih k (by omega)]
      rfl

/-- The `cons` step of W1 on its own, one state per tactic. -/
example (x k : Nat) (xs : List Nat)
    (ih : ∀ k, xs.length < k → dbl xs k = some (xs.map (2 * ·))) (hk : (x :: xs).length < k + 1) :
    dbl (x :: xs) (k + 1) = some ((x :: xs).map (2 * ·)) := by
  simp only [List.length_cons] at hk
  simp only [dbl]
  rw [ih k (by omega)]
  rfl

/-! ### W2. What a successful call tells you: induction on the fuel, data and result under `∀`
R2, R3, R6, R5, R7, R16, R17, R18, R19. -/
example (k : Nat) : ∀ xs ys, dbl xs k = some ys → ys.length = xs.length := by
  induction k with
  | zero =>
    intro xs ys h
    simp [dbl] at h
  | succ k ih =>
    intro xs ys h
    cases xs with
    | nil =>
      simp only [dbl] at h
      cases h
      rfl
    | cons x xs =>
      simp [dbl, Option.bind_eq_some_iff] at h
      obtain ⟨zs, hz, rfl⟩ := h
      rw [List.length_cons, List.length_cons]
      rw [ih _ _ hz]

/-- The `cons` step of W2 on its own, one state per tactic. -/
example (x k : Nat) (xs ys : List Nat) (ih : ∀ xs ys, dbl xs k = some ys → ys.length = xs.length)
    (h : dbl (x :: xs) (k + 1) = some ys) : ys.length = (x :: xs).length := by
  simp [dbl, Option.bind_eq_some_iff] at h
  obtain ⟨zs, hz, rfl⟩ := h
  rw [List.length_cons, List.length_cons]
  rw [ih _ _ hz]

/-! ### W3. A `match` around a call, in a hypothesis: R15, R20, R16 -/
example (xs ys : List Nat) (h : dblAll xs = some ys) : ys ≠ [] := by
  unfold dblAll at h
  split at h
  · cases h
    simp
  · cases h

end M201Guide
