/- Guide for H162 (KV-cache and sliding-window decoding equal causal attention).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a product instead of a sum, a
running-sum state machine that never evicts instead of the cache, a fixed window of 2 instead of `W`).
Assumed: Lean basics (E001–E033), in particular `omega` (E011), induction on ℕ (E014), `funext` (E022)
and pairs `.1`, `.2` (E052); `Finset.sum` and `Finset.range` (E042).
-/
import Mathlib

open Finset Matrix Real

namespace H162Guide

/-! # Part R · Reference entries -/

/-! ## Lists of values versus `Finset` sums -/

/-! ### R1. `induction n with | zero => ?_ | succ n ih => ?_` · goal list: a base goal and a step goal;
the step's context gains `ih`. Each `?_` is then proved by one `·` block. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R2. `rfl` · closes the base case: `List.range 0`, `List.map`, `List.sum` and the `Finset`
sum over `range 0` all compute to `0`. It also closes the bridge for a variable `n` (W1 shows it for
a product): the `Finset` sum over `range n` is by definition the sum of the list `List.range n`
mapped by `f`. -/
example {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range 0).map f).sum = ∑ j ∈ range 0, f j := by
  rfl

/-! ### R3. `rw [List.sum_range_succ]` · goal: the list sum over `range (n + 1)` → sum over `range n`
plus the last value -/
example {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (P : M → Prop)
    (h : P (((List.range n).map f).sum + f n)) : P (((List.range (n + 1)).map f).sum) := by
  rw [List.sum_range_succ]
  exact h

/-! ### R4. `rw [Finset.sum_range_succ]` · goal: the same split for a `Finset` sum -/
example {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (P : M → Prop)
    (h : P (∑ j ∈ range n, f j + f n)) : P (∑ j ∈ range (n + 1), f j) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ## A window of a list: `drop` -/

/-! ### R5. `rw [List.map_drop]` · goal: `(l.drop i).map f` → `(l.map f).drop i`
`List.map_drop : List.map f (List.drop i l) = List.drop i (List.map f l)`. Written `rw [← List.map_drop]`
it goes the other way and moves the `drop` inside. -/
example {α β : Type} (f : α → β) (l : List α) (i : ℕ) (P : List β → Prop)
    (h : P ((l.map f).drop i)) : P ((l.drop i).map f) := by
  rw [List.map_drop]
  exact h

example {α β : Type} (f : α → β) (l : List α) (i : ℕ) (P : List β → Prop)
    (h : P ((l.drop i).map f)) : P ((l.map f).drop i) := by
  rw [← List.map_drop]
  exact h

/-! ### R6. `rw [List.range_eq_range']` · goal: `List.range n` → `List.range' 0 n`
`List.range' s n` is the list `[s, s + 1, …, s + n - 1]` (its third argument, the step, is 1). -/
example (n : ℕ) (P : List ℕ → Prop) (h : P (List.range' 0 n)) : P (List.range n) := by
  rw [List.range_eq_range']
  exact h

/-! ### R7. `rw [List.drop_range']` · goal: dropping `k` from `range' s n` → `range' (s + k * 1) (n - k)` -/
example (s n k : ℕ) (P : List ℕ → Prop) (h : P (List.range' (s + k * 1) (n - k)))
    : P ((List.range' s n).drop k) := by
  rw [List.drop_range']
  exact h

/-! ### R8. `rw [List.range'_eq_map_range]` · goal: `range' s n` → `(range n).map (fun x => s + x)` -/
example (s n : ℕ) (P : List ℕ → Prop) (h : P ((List.range n).map (fun x => s + x))) :
    P (List.range' s n) := by
  rw [List.range'_eq_map_range]
  exact h

/-! ### R9. `rw [List.map_map]` · goal: two `map`s → one `map` of the composition `g ∘ f` -/
example {α β γ : Type} (f : α → β) (g : β → γ) (l : List α) (P : List γ → Prop)
    (h : P (l.map (g ∘ f))) : P ((l.map f).map g) := by
  rw [List.map_map]
  exact h

/-! ### R10. `rw [Finset.sum_Ico_eq_sum_range]` · goal: a sum over `Ico m n` → a sum over
`range (n - m)`, shifted by `m` -/
example {M : Type} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) (P : M → Prop)
    (h : P (∑ k ∈ range (n - m), f (m + k))) : P (∑ j ∈ Ico m n, f j) := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact h

/-! ### R11. `simp only [Function.comp_apply, zero_add, mul_one]` · goal: tidies `(f ∘ g) j` and
`0 + k * 1 + j` under `∑`; closes the goal when both sides then agree -/
example {M : Type} [AddCommMonoid M] (f : ℕ → M) (k n : ℕ) :
    ∑ j ∈ range n, (f ∘ fun x => 0 + k * 1 + x) j = ∑ j ∈ range n, f (k + j) := by
  simp only [Function.comp_apply, zero_add, mul_one]

/-! ## A state machine defined with a pattern `let` -/

/-- `runSum g n` reads the values `g 0, …, g (n - 1)` one per step, keeping all of them and their sum. -/
def runSum (g : ℕ → ℤ) : ℕ → List ℤ × ℤ
  | 0 => ([], 0)
  | n + 1 =>
    let (l, s) := runSum g n
    (l ++ [g n], s + g n)

/-! ### R12. `have h : (runSum g (n + 1)).1 = (runSum g n).1 ++ [g n] := rfl` · context gains the
one-step equation. `rfl` sees through the pattern `let (l, s) := …`: a pair is its two projections. -/
example (g : ℕ → ℤ) (n : ℕ) (G : Prop) (k : (runSum g (n + 1)).1 = (runSum g n).1 ++ [g n] → G) :
    G := by
  have h : (runSum g (n + 1)).1 = (runSum g n).1 ++ [g n] := rfl
  exact k h

/-! ### R13. `rw [D]` · goal: a definition whose arguments all sit before `:=` → its body -/
/-- `lastTwo l` keeps the last two entries of `l`. -/
def lastTwo {α : Type} (l : List α) : List α := l.drop (l.length - 2)

example {α : Type} (l : List α) (P : List α → Prop) (h : P (l.drop (l.length - 2))) :
    P (lastTwo l) := by
  rw [lastTwo]
  exact h

/-! ### R14. `rw [List.range_zero, List.map_nil, List.drop_nil]` · goal: the empty list, dropped by any
amount, is `[]`. Plain `rfl` fails on `List.drop (0 - m) …`: `0 - m` with a variable `m` does not
compute, and `drop` must know whether its count is `0` before it can step. -/
example {α : Type} (f : ℕ → α) (m : ℕ) (P : List α → Prop) (h : P []) :
    P (((List.range 0).map f).drop (0 - m)) := by
  rw [List.range_zero, List.map_nil, List.drop_nil]
  exact h

/-! ## Appending one entry, then dropping -/

/-! ### R15. `rw [List.range_succ]` · goal: `List.range (n + 1)` → `List.range n ++ [n]` -/
example (n : ℕ) (P : List ℕ → Prop) (h : P (List.range n ++ [n])) : P (List.range (n + 1)) := by
  rw [List.range_succ]
  exact h

/-! ### R16. `rw [List.map_append]` · goal: `map` over `++` → `map` of each piece -/
example {α β : Type} (f : α → β) (l l' : List α) (P : List β → Prop)
    (h : P (l.map f ++ l'.map f)) : P ((l ++ l').map f) := by
  rw [List.map_append]
  exact h

/-! ### R17. `rw [List.drop_append]` · goal: dropping from `l₁ ++ l₂` → drop from `l₁`, and the rest of
the count from `l₂`: `(l₁ ++ l₂).drop i = l₁.drop i ++ l₂.drop (i - l₁.length)` -/
example {α : Type} (l₁ l₂ : List α) (i : ℕ) (P : List α → Prop)
    (h : P (l₁.drop i ++ l₂.drop (i - l₁.length))) : P ((l₁ ++ l₂).drop i) := by
  rw [List.drop_append]
  exact h

/-! ### R18. `rw [List.drop_drop]` · goal: two drops → one: `(l.drop j).drop i = l.drop (j + i)` -/
example {α : Type} (l : List α) (i j : ℕ) (P : List α → Prop) (h : P (l.drop (j + i))) :
    P ((l.drop j).drop i) := by
  rw [List.drop_drop]
  exact h

/-! ### R19. `simp only [List.length_append, List.length_drop, List.length_map, List.length_range,
List.length_singleton]` · goal: every `length` → arithmetic in the list sizes -/
example {α : Type} (f : ℕ → α) (n i : ℕ) (a : α) (P : ℕ → Prop) (h : P (n - i + 1)) :
    P ((((List.range n).map f).drop i ++ [a]).length) := by
  simp only [List.length_append, List.length_drop, List.length_map, List.length_range,
    List.length_singleton]
  exact h

/-! ### R20. `congr 2` · goal list: `l.drop a ++ [f y].drop b = l.drop a' ++ ([y].map f).drop b'` →
the two counts `a = a'` and `b = b'`. The lists `[f y]` and `[y].map f` are equal by computation, so
`congr` closes that piece itself. `congr 1` stops one level up, at `l.drop a = l.drop a'`. -/
example {α β : Type} (l : List β) (f : α → β) (y : α) (a a' b b' : ℕ) (ha : a' = a) (hb : b' = b) :
    l.drop a ++ [f y].drop b = l.drop a' ++ ([y].map f).drop b' := by
  congr 2
  exact ha.symm
  exact hb.symm

/-! ### R21. `omega` · closes ℕ goals with `-` (truncated at 0) and `min`: here `n - (n - m) = min n m` -/
example (n m : ℕ) : n - (n - m) = min n m := by
  omega

/-! ## Opening definitions; `rfl` through `∘` -/

/-- `avgPair f a b` is the mean of `f a` and `f b`: two names to open at once. -/
noncomputable def avgPair (f : ℕ → ℝ) (a b : ℕ) : ℝ := (f a + f b) / 2
noncomputable def avgTwice (f : ℕ → ℝ) (a : ℕ) : ℝ := avgPair f a a

/-! ### R22. `unfold D₁ D₂` · goal: every listed name → its body, in one step -/
example (f : ℕ → ℝ) (a : ℕ) (P : ℝ → Prop) (h : P ((f a + f a) / 2)) : P (avgTwice f a) := by
  unfold avgTwice avgPair
  exact h

/-! ### R23. `rfl` · closes an equation whose sides differ only by `∘` and `fun` application:
`((fun e => h e) ∘ g) j` is `h (g j)` by definition, under `∑` too -/
example {β : Type} (s : Finset ℕ) (g : ℕ → β) (h : β → ℝ) :
    ∑ j ∈ s, ((fun e => h e) ∘ g) j = ∑ j ∈ s, h (g j) := by
  rfl

/-! ## Lists of outputs: `List.ofFn` -/

/-! ### R24. `exact ⟨rfl, rfl⟩` · closes the base case of a pair of facts: `List.ofFn` over `Fin 0` is
`[]`, and `min 0 m` computes to `0` -/
example {α : Type} (g : ℕ → α) (m : ℕ) :
    ([] : List α) = List.ofFn (fun i : Fin 0 => g i) ∧ ([] : List α).length = min 0 m := by
  exact ⟨rfl, rfl⟩

/-! ### R25. `rw [List.ofFn_succ_last]` · goal: `List.ofFn` over `Fin (n + 1)` → `ofFn` over `Fin n`
then the last value -/
example {α : Type} (g : ℕ → α) (n : ℕ) (P : List α → Prop)
    (h : P ((List.ofFn fun i : Fin n => g i.castSucc) ++ [g (Fin.last n)])) :
    P (List.ofFn fun i : Fin (n + 1) => g i) := by
  rw [List.ofFn_succ_last]
  exact h

/-! ### R26. `simp only [Fin.val_castSucc, Fin.val_last]` · goal: `↑i.castSucc` → `↑i` and
`↑(Fin.last n)` → `n` -/
example {α : Type} (g : ℕ → α) (n : ℕ) (P : List α → Prop)
    (h : P ((List.ofFn fun i : Fin n => g i) ++ [g n])) :
    P ((List.ofFn fun i : Fin n => g i.castSucc) ++ [g (Fin.last n)]) := by
  simp only [Fin.val_castSucc, Fin.val_last]
  exact h

/-! ## Using an earlier theorem; from a window to everything -/

/-! ### R27. `rw [(hab x).1]` · goal: rewrite with the first half of an `∧` theorem at `x` -/
example (f g k : ℕ → ℕ) (hab : ∀ x, f x = g x ∧ g x = k x) (x : ℕ) (P : ℕ → Prop) (h : P (g x)) :
    P (f x) := by
  rw [(hab x).1]
  exact h

/-! ### R28. `congr 1` · goal: `List.ofFn f = List.ofFn g` → `f = g`; then `funext i` -/
example {α : Type} (n : ℕ) (f g : Fin n → α) (h : ∀ i, f i = g i) :
    List.ofFn f = List.ofFn g := by
  congr 1
  funext i
  exact h i

/-! ### R29. `rw [show a = b by omega]` · goal: rewrite with an arithmetic fact proved on the spot.
For an index `i : Fin n`, `omega` knows `↑i < n` by itself: no hypothesis needed. -/
example (n m : ℕ) (i : Fin n) (hn : n ≤ m) (P : ℕ → Prop) (h : P 0) : P (↑i + 1 - m) := by
  rw [show (i : ℕ) + 1 - m = 0 by omega]
  exact h

/-! ### R30. `rw [← Finset.range_eq_Ico]` · goal: `Ico 0 n` → `range n`
`Finset.range_eq_Ico : range n = Ico 0 n`. -/
example (n : ℕ) (P : Finset ℕ → Prop) (h : P (range n)) : P (Ico 0 n) := by
  rw [← Finset.range_eq_Ico]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The list/`Finset` bridge for a product instead of a sum: R1, R2, R3, R4 with `prod`.
The second example is the same statement by `rfl` alone: `∏ j ∈ range n, f j` unfolds by definition
to the product of the list `(List.range n).map f`, for every `n`. -/
example {M : Type} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.prod_range_succ, ih, Finset.prod_range_succ]

example {M : Type} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  rfl

/-! ### W2. Dropping `k` from `List.range n` gives the shifted range: R6, R7, R8, R11 -/
example (n k : ℕ) : (List.range n).drop k = (List.range (n - k)).map (fun x => k + x) := by
  rw [List.range_eq_range']
  rw [List.drop_range']
  rw [List.range'_eq_map_range]
  simp only [zero_add, mul_one]

/-! ### W3. A state machine that never evicts: its list is `(List.range n).map g` and also an `ofFn`.
R1, R12, R15, R16 for the first; R1, R24's `rfl`, R12, R25, R26 for the second. -/
example (g : ℕ → ℤ) (n : ℕ) : (runSum g n).1 = (List.range n).map g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (runSum g (n + 1)).1 = (runSum g n).1 ++ [g n] := rfl
    rw [h, ih, List.range_succ, List.map_append]
    rfl

example (g : ℕ → ℤ) (n : ℕ) : (runSum g n).1 = List.ofFn (fun i : Fin n => g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (runSum g (n + 1)).1 = (runSum g n).1 ++ [g n] := rfl
    rw [h, ih, List.ofFn_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]

/-! ### W4. A fixed window of 2: keep the last two of `l`, append `y`, drop one more.
R17, R18, R17, R19, then R20 and R21 on the two counts. -/
example {α : Type} (l : List α) (y : α) (n : ℕ) (hl : l.length = n) (h2 : 2 ≤ n) :
    (l.drop (n - 2) ++ [y]).drop 1 = (l ++ [y]).drop (n - 1) := by
  rw [List.drop_append]
  rw [List.drop_drop]
  rw [List.drop_append]
  simp only [List.length_drop, hl]
  congr 2 <;> omega

/-! ### W5. A window that reaches back to 0 is the whole prefix: R29, R30 (here `t + 2 ≤ m`) -/
example (f : ℕ → ℝ) (t m : ℕ) (h : t + 2 ≤ m) :
    ∑ j ∈ Ico (t + 2 - m) (t + 2), f j = ∑ j ∈ range (t + 2), f j := by
  rw [show t + 2 - m = 0 by omega]
  rw [← Finset.range_eq_Ico]

end H162Guide
