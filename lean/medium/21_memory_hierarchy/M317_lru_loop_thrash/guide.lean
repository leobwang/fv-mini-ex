/- Guide for M317 (LRU thrashes on a loop one page too big).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The simulator entries use a cache of their own, NOT LRU: `slotMisses` below keeps only the page
requested last (a one-page cache). The constructor entries use E167's relation `Route`, NOT `Run`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics, E167 (building a `Run` from its constructors) and E168 (`decide` on a simulator).
-/
import Mathlib

namespace M317Guide

/-- Misses of a one-page cache: `s` is what it holds (`[]` or the last page), `σ` the requests. -/
def slotMisses : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | s, x :: σ => (if x ∈ s then 0 else 1) + slotMisses [x] σ

/-- `n` passes over the two pages 5 and 7: `[5, 7, 5, 7, …]`. -/
def zigzag (n : ℕ) : List ℕ := (List.replicate n [5, 7]).flatten

/-- E167's routes: along the roads `E`, town `a` leads to town `b` over `n` roads. -/
inductive Route (E : Finset (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop where
  | arrive (a : ℕ) : Route E a a 0
  | road {a b : ℕ} (hab : (a, b) ∈ E) : Route E a b 1
  | via {a m b n : ℕ} (ham : (a, m) ∈ E) (rest : Route E m b n) : Route E a b (n + 1)

/-! # Part R · Reference entries -/

/-! ## Unrolling a loop -/

/-! ### R1. `List.replicate_succ` · goal: `List.replicate (n + 1) a` → `a :: List.replicate n a` -/
example {α : Type} (a : α) (n : ℕ) (P : List α → Prop) (h : P (a :: List.replicate n a)) :
    P (List.replicate (n + 1) a) := by
  rw [List.replicate_succ]
  exact h

/-! ### R2. `List.flatten_cons` · goal: `(l :: L).flatten` → `l ++ L.flatten` -/
example {α : Type} (l : List α) (L : List (List α)) (P : List α → Prop) (h : P (l ++ L.flatten)) :
    P (l :: L).flatten := by
  rw [List.flatten_cons]
  exact h

/-! ## Running a simulator on a symbolic tail -/

/-! ### R3. `simp [slotMisses]` · goal: the known requests at the front are served, one term each;
the simulator stops at the unknown tail `τ`. Name every function the simulator calls. -/
example (τ : List ℕ) (P : ℕ → Prop) (h : P (1 + (1 + slotMisses [7] τ))) :
    P (slotMisses [7] (5 :: 7 :: τ)) := by
  simp [slotMisses]
  exact h

/-! ## Induction and case splits on `n : ℕ` -/

/-! ### R4. `induction n with | zero => ?_ | succ n ih => ?_` · goal list: `P n` → `P 0`, and
`P (n + 1)` with the induction hypothesis `ih : P n` in the context -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R5. `rcases n with _ | n` · goal list: one goal for `n = 0`, one for `n + 1`; no `ih` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P (n + 1)) (n : ℕ) : P n := by
  rcases n with _ | n
  exacts [h0, hs n]

/-! ### R6. `omega` · closes linear arithmetic over `ℕ`: the per-request `1 + …` against `2 * (n + 1)` -/
example (n : ℕ) : 1 + (1 + 2 * n) = 2 * (n + 1) := by
  omega

/-! ## Building a run block by block -/

/-! ### R7. `simp [zigzag]` · goal: a loop with a numeral count, followed by a tail, → explicit `::` -/
example (τ : List ℕ) (P : List ℕ → Prop) (h : P (5 :: 7 :: 5 :: 7 :: τ)) : P (zigzag 2 ++ τ) := by
  simp [zigzag]
  exact h

/-! ### R8. `apply Route.via (m := 1) (by decide)` · goal → only the `rest` goal is left
`(m := 1)` names the argument the goal does not fix (E167's victim `v`); `(by decide)` proves a premise
inline. The count `n + 1` in the goal is matched against the constructor's `n + 1`. -/
example (n : ℕ) (h : Route {(0, 1), (1, 2)} 1 2 n) : Route {(0, 1), (1, 2)} 0 2 (n + 1) := by
  apply Route.via (m := 1) (by decide)
  exact h

/-! ### R9. `decide` on `∈`, `∉` and `card` · closes them for a `Finset` built by `insert`/`erase` -/
example : 3 ∉ insert 2 ((insert 1 (insert 4 (∅ : Finset ℕ))).erase 4) ∧
    (insert 2 ((insert 1 (insert 4 (∅ : Finset ℕ))).erase 4)).card = 2 := by
  decide

/-! ### R10. `convert h using 1` · goal `Q X` with `h : Q Y` → the goal `X = Y`
For a goal that is `h` up to one argument written differently. -/
example (Q : Finset ℕ → List ℕ → ℕ → Prop) (σ : List ℕ) (c : ℕ) (h : Q {1, 2} σ c) :
    Q (insert 2 (({1, 3} : Finset ℕ).erase 3)) σ c := by
  convert h using 1
  decide

/-! ### R11. `decide` on `=` between two `Finset`s · closes it when both are concrete -/
example : insert 2 (({1, 3} : Finset ℕ).erase 3) = {1, 2} := by
  decide

/-! ### R12. `List.replicate_add` · goal: `List.replicate (a + b) x` → `replicate a x ++ replicate b x` -/
example {α : Type} (x : α) (a b : ℕ) (P : List α → Prop)
    (h : P (List.replicate a x ++ List.replicate b x)) : P (List.replicate (a + b) x) := by
  rw [List.replicate_add]
  exact h

/-! ### R13. `List.flatten_append` · goal: `(L₁ ++ L₂).flatten` → `L₁.flatten ++ L₂.flatten` -/
example {α : Type} (L₁ L₂ : List (List α)) (P : List α → Prop)
    (h : P (L₁.flatten ++ L₂.flatten)) : P (L₁ ++ L₂).flatten := by
  rw [List.flatten_append]
  exact h

/-! ### R14. `rw [show a = b by omega]` · goal: rewrite with an arithmetic fact proved on the spot -/
example (m : ℕ) (P : ℕ → Prop) (h : P (2 + 2 * m)) : P (2 * (m + 1)) := by
  rw [show 2 * (m + 1) = 2 + 2 * m by omega]
  exact h

/-! ### R15. `exact Route.arrive _` · closes the base case (no roads, count `0`) -/
example (E : Finset (ℕ × ℕ)) (a : ℕ) : Route E a a 0 := by
  exact Route.arrive _

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- W1's helper: peel one pass off the loop (R1, R2). -/
theorem zigzag_succ (n : ℕ) : zigzag (n + 1) = [5, 7] ++ zigzag n := by
  simp only [zigzag, List.replicate_succ, List.flatten_cons]

/-! ### W1. The one-page cache misses every request of `zigzag`, starting from `[7]`
On paper: from `[7]`, request 5 misses (cache `[5]`), request 7 misses (cache `[7]`): back to `[7]`.
Induction from the state the loop returns to (R4), one pass per step (R3), then R6. -/
theorem slot_from_seven (n : ℕ) : slotMisses [7] (zigzag n) = 2 * n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · rfl
  rw [zigzag_succ]
  simp [slotMisses]
  rw [ih]
  omega

/-! ### W2. From the empty cache: the first pass leads into W1's state (R5, R3, then W1, R6) -/
example (n : ℕ) : slotMisses [] (zigzag n) = 2 * n := by
  rcases n with _ | n
  · rfl
  rw [zigzag_succ]
  simp [slotMisses]
  rw [slot_from_seven]
  omega

/-! ### W3. A block lemma: from town 0, two roads lead back to town 0, before any route `h` (R8 twice)
Like `Run`, a `Route` names no state after its last step, so the block goes in FRONT of `h`. -/
theorem round_trip (b n : ℕ) (h : Route {(0, 1), (1, 0)} 0 b n) :
    Route {(0, 1), (1, 0)} 0 b (n + 2) := by
  apply Route.via (m := 1) (by decide)
  apply Route.via (m := 0) (by decide)
  exact h

/-! ### W4. Blocks by induction: R4, R15 in the `zero` case, R14 and W3 in the `succ` case -/
example (m : ℕ) : Route {(0, 1), (1, 0)} 0 0 (2 * m) := by
  induction m with | zero => ?_ | succ m ih => ?_
  · exact Route.arrive _
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  exact round_trip _ _ ih

end M317Guide
