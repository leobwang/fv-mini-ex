/- Guide for H196 (Credit loop: the buffer must cover the round trip for full throughput).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a jar of marbles poured one
per step, one shift of a list window, a sum of 0/1 indicators).
Assumed: Lean basics (E001–E033) and M333 (structures, `omega`).
-/
import Mathlib

namespace H196Guide

/-- A recursive stand-in: 3, then 2 more each step. -/
def tally : ℕ → ℕ
  | 0 => 3
  | n + 1 => tally n + 2

/-- A two-field stand-in state. -/
structure Jar where
  left : ℕ
  right : ℕ

/-- A Bool test stand-in. -/
def busy (c : ℕ) : Bool := decide (0 < c)

/-! # Part R · Reference entries -/

/-! ## Induction on a step counter -/

/-! ### R1. `induction n with | zero => … | succ n ih => …` · goal list: `P 0`, then `P (n + 1)` with `ih : P n` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R2. `rw [f]` / `simp [f]` on a recursive definition · goal: `f (n + 1)` → its second equation
`rw [tally]` picks the equation that matches the argument: `tally (n + 1)` → `tally n + 2`, and
`tally 0` → `3`. `simp [tally]` does the same, and keeps simplifying afterwards. -/
example (n : ℕ) (P : ℕ → Prop) (h : P (tally n + 2)) : P (tally (n + 1)) := by
  rw [tally]
  exact h

example (P : ℕ → Prop) (h : P 3) : P (tally 0) := by
  simp [tally]
  exact h

/-! ### R3. `simp [hl]` on a length · goal: `(l.tail ++ [x]).length` → `n - 1 + 1`
`simp` knows the length of `tail`, `++`, `[x]` and `List.replicate`; `hl` supplies `l.length`. -/
example {α : Type} (l : List α) (x : α) (n : ℕ) (hl : l.length = n) (P : ℕ → Prop)
    (h : P (n - 1 + 1)) : P (l.tail ++ [x]).length := by
  simp [hl]
  exact h

/-! ### R4. `omega` · goal: closed by linear arithmetic over ℕ, with truncated `-`
Any other term (`if … then 1 else 0`, a sum `∑ …`, a field `s.credits`) is an atom: one unknown,
matched by its exact text. -/
example (n : ℕ) (hn : 0 < n) : n - 1 + 1 = n := by
  omega

example (c : ℕ) (b : Bool) (S : ℕ) (h : c + (if b = true then 1 else 0) + S = 7) :
    S ≤ 7 := by
  omega

/-! ## Case splits on lists and bits -/

/-! ### R5. `cases l with | nil => … | cons b l => …` · goal list: `P []`, then `P (b :: l)` -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ b l, P (b :: l)) (l : List α) :
    P l := by
  cases l with
  | nil => ?_
  | cons b l => ?_
  · exact h0
  · exact h1 b l

/-! ### R6. `cases b` on `b : Bool` · goal list: `P false`, then `P true` -/
example (P : Bool → Prop) (hf : P false) (ht : P true) (b : Bool) : P b := by
  cases b
  · exact hf
  · exact ht

/-! ### R7. `simp` on `count`, `headD`, `tail` of `b :: l` · goal: each evaluates -/
example (l : List Bool) (Q : ℕ → Bool → List Bool → Prop) (h : Q (List.count true l + 1) true l) :
    Q (List.count true (true :: l)) ((true :: l).headD false) (true :: l).tail := by
  simp
  exact h

/-! ### R8. `List.count_replicate` · goal: `List.count true (List.replicate n false)` → `0` -/
example (n : ℕ) (P : ℕ → Prop) (h : P 0) : P (List.count true (List.replicate n false)) := by
  simp [List.count_replicate]
  exact h

/-! ## Reading off a new state -/

/-! ### R9. `dsimp only` · goal: field of a structure literal `{ left := a, right := b }.left` → `a` -/
example (a b : ℕ) (P : ℕ → Prop) (h : P a) : P ({ left := a, right := b } : Jar).left := by
  dsimp only
  exact h

/-! ### R10. `List.count_append` · goal: `count a (l₁ ++ l₂)` → `count a l₁ + count a l₂` -/
example (l₁ l₂ : List Bool) (P : ℕ → Prop) (h : P (List.count true l₁ + List.count true l₂)) :
    P (List.count true (l₁ ++ l₂)) := by
  rw [List.count_append]
  exact h

/-! ### R11. `by_cases hc : p` · goal list: the same goal with `hc : p`, then with `hc : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases hc : p
  · exact h1 hc
  · exact h2 hc

/-! ### R12. `simp [hc] at h ⊢` · context and goal: `hc` rewrites in `h` AND in the goal
With `hc : p`, `if p then a else b` becomes `a`. With a `∀` hypothesis `hf : ∀ u, f u = true`,
every `f _` becomes `true`. -/
example (p : Prop) [Decidable p] (hc : p) (a b n : ℕ) (h : (if p then a else b) = n)
    (P : ℕ → Prop) (hp : a = n → P a) : P (if p then a else b) := by
  simp [hc] at h ⊢
  exact hp h

/-! The trap: `simp` also rewrites `l.headD false` to `l.head?.getD false`. A hypothesis that still
says `headD` then no longer matches the goal's text, so simplify it too (`at h ⊢`). -/
example (l : List Bool) (P : ℕ → Prop) (h : P (if l.head?.getD false = true then 1 else 0)) :
    P (if l.headD false = true then 1 else 0) := by
  simp
  exact h

/-! ## Induction with a bound -/

/-! ### R13. `induction k with …` when `hk : k ≤ L` mentions `k` · context: `ih` gets `k ≤ L →` -/
example (P : ℕ → Prop) (L : ℕ) (h0 : P 0) (hs : ∀ k, k + 1 ≤ L → P k → P (k + 1)) (k : ℕ)
    (hk : k ≤ L) : P k := by
  induction k with
  | zero => ?_
  | succ k ih => ?_
  · exact h0
  · exact hs k hk (ih (by omega))

/-! ### R14. `rw [← Nat.add_assoc]` · goal: `t + (k + 1)` → `t + k + 1`, which `rw [f]` can unfold -/
example (t k : ℕ) (P : ℕ → Prop) (h : P (tally (t + k + 1))) : P (tally (t + (k + 1))) := by
  rw [← Nat.add_assoc]
  exact h

/-! ### R15. `rw [ih (by omega)]` · goal: an equation with a premise, the premise proved on the spot -/
example (a b : ℕ) (f : ℕ → ℕ) (ih : a ≤ b → f a = 0) (hab : a + 1 ≤ b) (P : ℕ → Prop)
    (h : P 0) : P (f a) := by
  rw [ih (by omega)]
  exact h

/-! ## Shifting a list -/

/-! ### R16. `List.tail_append_of_ne_nil` · goal list: `(xs ++ ys).tail` → `xs.tail ++ ys`, plus `xs ≠ []` -/
example {α : Type} (xs ys : List α) (P : List α → Prop) (h : P (xs.tail ++ ys)) (hne : xs ≠ []) :
    P (xs ++ ys).tail := by
  rw [List.tail_append_of_ne_nil]
  · exact h
  · exact hne

/-! ### R17. `List.tail_drop` · goal: `(List.drop i l).tail` → `List.drop (i + 1) l` -/
example {α : Type} (l : List α) (i : ℕ) (P : List α → Prop) (h : P (List.drop (i + 1) l)) :
    P (List.drop i l).tail := by
  rw [List.tail_drop]
  exact h

/-! ### R18. `List.range_succ` · goal: `List.range (n + 1)` → `List.range n ++ [n]` -/
example (n : ℕ) (P : List ℕ → Prop) (h : P (List.range n ++ [n])) : P (List.range (n + 1)) := by
  rw [List.range_succ]
  exact h

/-! ### R19. `List.map_append` · goal: `List.map f (l₁ ++ l₂)` → `List.map f l₁ ++ List.map f l₂` -/
example {α β : Type} (f : α → β) (l₁ l₂ : List α) (P : List β → Prop)
    (h : P (List.map f l₁ ++ List.map f l₂)) : P (List.map f (l₁ ++ l₂)) := by
  rw [List.map_append]
  exact h

/-! ### R20. `List.append_assoc` · goal: `as ++ bs ++ cs` → `as ++ (bs ++ cs)` -/
example {α : Type} (as bs cs : List α) (P : List α → Prop) (h : P (as ++ (bs ++ cs))) :
    P (as ++ bs ++ cs) := by
  rw [List.append_assoc]
  exact h

/-! ### R21. `simp [hl]` on `List.drop k l ≠ []` · goal: → `k < n` when `hl : l.length = n` -/
example {α : Type} (l : List α) (k n : ℕ) (hl : l.length = n) (h : k < n) :
    List.drop k l ≠ [] := by
  simp [hl]
  exact h

/-! ### R22. `List.drop_of_length_le`, then `List.nil_append` · goal: `List.drop i l ++ m` → `m`
`List.drop_of_length_le : l.length ≤ i → List.drop i l = []`. -/
example {α : Type} (l m : List α) (i : ℕ) (hi : l.length ≤ i) (P : List α → Prop) (h : P m) :
    P (List.drop i l ++ m) := by
  rw [List.drop_of_length_le hi]
  rw [List.nil_append]
  exact h

/-! ### R23. `h.le` and `le_rfl` · terms: `h : a = b` gives `a ≤ b`; `le_rfl : a ≤ a` -/
example (a b : ℕ) (h : a = b) : a ≤ b := h.le

example (a : ℕ) : a ≤ a := le_rfl

/-! ## Counting and summing 0/1 indicators -/

/-! ### R24. `Finset.sum_range_succ` · goal: `∑ x ∈ range (n + 1), f x` → `∑ x ∈ range n, f x + f n` -/
example (f : ℕ → ℕ) (n : ℕ) (P : ℕ → Prop) (h : P (∑ x ∈ Finset.range n, f x + f n)) :
    P (∑ x ∈ Finset.range (n + 1), f x) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R25. `simp [List.count_singleton]` · goal: `List.count true (List.map f [k])` → a 0/1 `if` -/
example (f : ℕ → Bool) (k n : ℕ) (h : (if f k = true then 1 else 0) = n) :
    List.count true (List.map f [k]) = n := by
  simp [List.count_singleton]
  exact h

/-! ### R26. `rw [l₁, l₂] at h` · context: rewrites `h`, the goal is unchanged -/
example (l₁ l₂ : List Bool) (c B : ℕ) (h : c + List.count true (l₁ ++ l₂) = B) (G : Prop)
    (hg : c + (List.count true l₁ + List.count true l₂) = B → G) : G := by
  rw [List.count_append] at h
  exact hg h

/-! ### R27. `simp only [d, decide_eq_true_eq]` · goal: `d c = true` with `d c := decide p` → `p` -/
example (c a b : ℕ) (P : ℕ → Prop) (h : P (if 0 < c then a else b)) :
    P (if busy c = true then a else b) := by
  simp only [busy, decide_eq_true_eq]
  exact h

/-! ### R28. `split_ifs with hp` · goal list: one goal per branch of each `if`, with its condition -/
example (p : Prop) [Decidable p] (a b c : ℕ) (ha : p → a ≤ c) (hb : ¬p → b ≤ c) :
    (if p then a else b) ≤ c := by
  split_ifs with hp
  · exact ha hp
  · exact hb hp

/-! ### R29. `constructor` on `↔` · goal list: `A → B`, then `B → A` -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R30. `List.count_le_length` · context (with `have`): adds `List.count a l ≤ l.length`
Name the implicit arguments to choose the list: `(a := true) (l := …)`. -/
example (l : List Bool) (G : Prop) (hg : List.count true l ≤ l.length → G) : G := by
  have hl := List.count_le_length (a := true) (l := l)
  exact hg hl

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- Pour one marble from left to right per step while any is left. -/
def pour (s : Jar) : Jar where
  left := s.left - (if 0 < s.left then 1 else 0)
  right := s.right + (if 0 < s.left then 1 else 0)

def jar (n : ℕ) : ℕ → Jar
  | 0 => ⟨n, 0⟩
  | t + 1 => pour (jar n t)

/-! ### W1. A conservation law by induction on the step count: R1, R2, R9, R11, R12, R4 -/
example (n t : ℕ) : (jar n t).left + (jar n t).right = n := by
  induction t with
  | zero => simp [jar]
  | succ t ih => ?_
  rw [jar, pour]
  dsimp only
  by_cases hc : 0 < (jar n t).left
  · simp [hc]
    omega
  · simp [hc]
    omega

/-! ### W2. One shift of a window: R16, then R17 and R20; the side goal by R21 and R4 -/
example (l m : List ℕ) (x k : ℕ) (hk : k + 1 ≤ l.length) :
    (List.drop k l ++ m).tail ++ [x] = List.drop (k + 1) l ++ (m ++ [x]) := by
  rw [List.tail_append_of_ne_nil]
  · rw [List.tail_drop, List.append_assoc]
  · simp
    omega

/-! ### W3. A `∀` hypothesis turns an indicator sum into a count (R12); `<` is `+ 1 ≤` on ℕ -/
example (f : ℕ → Bool) (hf : ∀ u, f u = true) (n B : ℕ)
    (hs : ∑ u ∈ Finset.range (n + 1), (if f u then 1 else 0) ≤ B) : n + 1 ≤ B := by
  simp [hf] at hs
  exact hs

end H196Guide
