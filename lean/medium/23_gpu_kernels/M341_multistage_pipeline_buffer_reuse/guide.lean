/- Guide for M341 (Multistage cp.async pipeline: when is buffer reuse safe?).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a running sum, a table `put` that
writes tile j to slot 2·j, two indices 3 apart, a function read at a shifted point).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M341Guide

/-! # Part R · Reference entries -/

/-! ## Part 1: a fold over a list of writes -/

/-! ### R1. `rw [d]` · goal: a defined name `d x y` → its body, extra arguments kept
`comp2 f g x` has one argument more than `comp2` declares; `rw` unfolds it all the same. -/
def comp2 (f g : ℕ → ℕ) : ℕ → ℕ := f ∘ g
example (f g : ℕ → ℕ) (x : ℕ) (P : ℕ → Prop) (h : P ((f ∘ g) x)) : P (comp2 f g x) := by
  rw [comp2]
  exact h

/-! ### R2. `induction l generalizing a` · goal list: `nil` and `cons`; the IH holds for EVERY `a`
`rename_i x l ih` names the cons case's variables (`with | nil => … | cons x l ih => …` does the same). -/
example (Q : ℕ → List ℕ → Prop) (g : ℕ → ℕ → ℕ) (h0 : ∀ a, Q a [])
    (hs : ∀ a x l, Q (g a x) l → Q a (x :: l)) (l : List ℕ) (a : ℕ) : Q a l := by
  induction l generalizing a
  exact h0 a
  rename_i x l ih
  exact hs a x l (ih (g a x))

/-! ### R3. `rw [List.forall_mem_cons] at h` · context: a `∀` over `x :: l` → the head and the tail -/
example (p : ℕ → Prop) (x : ℕ) (l : List ℕ) (h : ∀ y ∈ x :: l, p y) (G : Prop)
    (hg : p x → (∀ y ∈ l, p y) → G) : G := by
  rw [List.forall_mem_cons] at h
  exact hg h.1 h.2

/-! ### R4. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A`, `h2 : B` -/
example (A B G : Prop) (h : A ∧ B) (hg : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact hg h1 h2

/-! ### R5. `List.foldl_cons`, `List.foldl_nil` · goal: do the first step of a fold; a fold over `[]` -/
example {α β : Type} (f : β → α → β) (b : β) (a : α) (P : β → Prop) (h : P (f b a)) :
    P (List.foldl f b [a]) := by
  rw [List.foldl_cons]
  rw [List.foldl_nil]
  exact h

/-! ### R6. `Function.update_of_ne` · goal: reading `update f a' v` at `a ≠ a'` → `f a`
The lemma takes `a ≠ a'`; from `hne : a' ≠ a` write `hne.symm`. -/
example {α β : Type} [DecidableEq α] (f : α → β) (a a' : α) (v : β) (hne : a' ≠ a)
    (P : β → Prop) (h : P (f a)) : P (Function.update f a' v a) := by
  rw [Function.update_of_ne hne.symm]
  exact h

/-! ## Part 2: splitting the list of loads -/

/-! ### R7. `Function.update_self` · goal: reading `update f a v` at `a` → `v` -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : β → Prop) (h : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact h

/-! ### R8. `intro` through a definition · goal: `AllPos f`, a defined `∀`, → its body
`intro` unfolds the definition by itself to find the `∀`. -/
def AllPos (f : ℕ → ℕ) : Prop := ∀ n, 0 < f n
example (f : ℕ → ℕ) (hf : ∀ n, 0 < f n) : AllPos f := by
  intro n
  exact hf n

/-! ### R9. `Nat.add_right_comm` · `a + b + c = a + c + b` · goal: swap the last two summands -/
example (a b c : ℕ) (P : ℕ → Prop) (h : P (a + c + b)) : P (a + b + c) := by
  rw [Nat.add_right_comm]
  exact h

/-! ### R10. `List.range_add` · goal: `range (n + m)` → `range n` then the m numbers n, …, n + m − 1 -/
example (n m : ℕ) (P : List ℕ → Prop)
    (h : P (List.range n ++ List.map (fun x => n + x) (List.range m))) : P (List.range (n + m)) := by
  rw [List.range_add]
  exact h

/-! ### R11. `List.foldl_append` · goal: a fold over `l ++ l'` → fold `l`, then fold `l'` from there -/
example {α β : Type} (f : β → α → β) (b : β) (l l' : List α) (P : β → Prop)
    (h : P (List.foldl f (List.foldl f b l) l')) : P (List.foldl f b (l ++ l')) := by
  rw [List.foldl_append]
  exact h

/-! ### R12. `rw [lemma]` when the lemma has a hypothesis · goal list: the rewritten goal, then the
hypothesis as a new goal. `Nat.sub_add_cancel : m ≤ n → n - m + m = n`. -/
example (n m : ℕ) (P : ℕ → Prop) (h : P n) (hmn : m ≤ n) : P (n - m + m) := by
  rw [Nat.sub_add_cancel]
  exact h
  exact hmn

/-! ### R13. `List.range_succ` · goal: `range (n + 1)` → `range n ++ [n]` (split off the last number) -/
example (n : ℕ) (P : List ℕ → Prop) (h : P (List.range n ++ [n])) : P (List.range (n + 1)) := by
  rw [List.range_succ]
  exact h

/-! ### R14. `intro j hj heq` · goal: `∀ j ∈ l, f j ≠ c` → `False`, with `j`, `j ∈ l`, `f j = c` named
`x ≠ y` is `x = y → False`, so a third `intro` takes the equation. -/
example (l : List ℕ) (f : ℕ → ℕ) (c : ℕ) (hf : ∀ j ∈ l, f j = c → False) : ∀ j ∈ l, f j ≠ c := by
  intro j hj heq
  exact hf j hj heq

/-! ### R15. `List.mem_map`, then `obtain ⟨k, hk, rfl⟩` · context: `y ∈ map g l` → `y = g k`, `k ∈ l`
The pattern `rfl` replaces `y` by `g k` everywhere. -/
example (g : ℕ → ℕ) (l : List ℕ) (y : ℕ) (hy : y ∈ List.map g l) (P : ℕ → Prop)
    (hP : ∀ k ∈ l, P (g k)) : P y := by
  rw [List.mem_map] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  exact hP k hk

/-! ### R16. `List.mem_range` · context: `k ∈ range n` → `k < n` -/
example (k n : ℕ) (hk : k ∈ List.range n) (G : Prop) (hg : k < n → G) : G := by
  rw [List.mem_range] at hk
  exact hg hk

/-! ### R17. `Nat.sub_mod_eq_zero_of_mod_eq` · `m % s = n % s → (m - n) % s = 0` · context gains it -/
example (m n s : ℕ) (heq : m % s = n % s) (G : Prop) (hg : (m - n) % s = 0 → G) : G := by
  have h1 := Nat.sub_mod_eq_zero_of_mod_eq heq
  exact hg h1

/-! ### R18. `Nat.dvd_of_mod_eq_zero`, `Nat.le_of_dvd` · `n % s = 0` → `s ∣ n` → `s ≤ n` (when 0 < n) -/
example (n s : ℕ) (hn : 0 < n) (h1 : n % s = 0) (G : Prop) (hg : s ≤ n → G) : G := by
  have hd := Nat.dvd_of_mod_eq_zero h1
  have h2 := Nat.le_of_dvd hn hd
  exact hg h2

/-! ### R19. `omega` · closes linear facts over ℕ and ℤ from the hypotheses, truncated `-` included
It knows nothing about `x % s`, `x / s` or `s * x` when `s` is a variable: they are opaque numbers. -/
example (a m n : ℕ) (h : n ≤ m - a) (hm : m < a + n) (hn : 0 < n) : False := by
  omega

/-! ## Part 3: using a `∀` fact at a chosen instance -/

/-! ### R20. `intro h` on `¬ AllPos f`, then `have h0 := h 0` · `h : AllPos f` applies like a `∀` -/
example (f : ℕ → ℕ) (hf : f 0 = 0) : ¬ AllPos f := by
  intro h
  have h0 := h 0
  omega

/-! ### R21. `Nat.mod_lt` · `0 < y → x % y < y` · context gains `x % y < y` -/
example (x y : ℕ) (hy : 0 < y) (G : Prop) (hg : x % y < y → G) : G := by
  have h := Nat.mod_lt x hy
  exact hg h

/-! ### R22. `Nat.mul_mod_right` · `m * n % m = 0` · goal or hypothesis: a multiple of m, mod m → 0 -/
example (m n : ℕ) (P : ℕ → Prop) (h : P 0) : P (m * n % m) := by
  rw [Nat.mul_mod_right]
  exact h

/-! ### R23. `Nat.div_add_mod` · `n * (m / n) + m % n = m` · quotient and remainder put back together -/
example (m n : ℕ) (P : ℕ → Prop) (h : P m) : P (n * (m / n) + m % n) := by
  rw [Nat.div_add_mod]
  exact h

/-! ### R24. `Nat.zero_mod`, `Nat.zero_add` · `0 % n = 0`, `0 + n = n` -/
example (n : ℕ) (P : ℕ → ℕ → Prop) (h : P 0 n) : P (0 % n) (0 + n) := by
  rw [Nat.zero_mod]
  rw [Nat.zero_add]
  exact h

/-! ### R25. `Nat.div_pos`, `Nat.mul_pos` · `b ≤ a → 0 < b → 0 < a / b`; `0 < m → 0 < n → 0 < m * n` -/
example (a b : ℕ) (hb : 0 < b) (hba : b ≤ a) (G : Prop) (hg : 0 < b * (a / b) → G) : G := by
  have hq := Nat.div_pos hba hb
  have hp := Nat.mul_pos hb hq
  exact hg hp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Why `generalizing`: a running sum started at `a` (R2, R5)
In the cons case the fold restarts from `a + x`, so the IH must hold for every start. -/
example (l : List ℕ) (a : ℕ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

/-! ### W2. The last write wins: `put` stores tile j in slot 2 · j (R13, R11, R5, R1, R7) -/
def put (buf : ℕ → ℕ) (j : ℕ) : ℕ → ℕ := Function.update buf (2 * j) j
example (n : ℕ) (buf : ℕ → ℕ) : (List.range (n + 1)).foldl put buf (2 * n) = n := by
  rw [List.range_succ]
  rw [List.foldl_append]
  rw [List.foldl_cons, List.foldl_nil]
  rw [put]
  rw [Function.update_self]

/-! ### W3. Two indices 3 apart land in different stages of a ring of size s > 3 (R14, R17–R19) -/
example (s t : ℕ) (hs : 3 < s) : (t + 3) % s ≠ t % s := by
  intro heq
  have h1 := Nat.sub_mod_eq_zero_of_mod_eq heq
  have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
  omega

/-! ### W4. A `∀` fact read at a shifted point (R21, R23): split n into s * (n / s) + n % s -/
example (s n : ℕ) (hs : 0 < s) (g : ℕ → ℕ) (hg : ∀ a b, b < s → g (a + b) = a) :
    g n = s * (n / s) := by
  have h := hg (s * (n / s)) (n % s) (Nat.mod_lt n hs)
  rw [Nat.div_add_mod] at h
  exact h

end M341Guide
