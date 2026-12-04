/- Guide for E167 (A paging run by hand).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The constructor entries use the relation `Route` below (routes along a set of roads), NOT the
exercise's `Run`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, in particular `inductive` (E018) and `exact`/`apply` (E001–E010).
-/
import Mathlib

namespace E167Guide

/-- `Route E a b n`: travelling along the roads `E` (a road is a pair `(from, to)`) leads from town
`a` to town `b` over `n` roads. `via` goes through an intermediate town `m` that the conclusion
`Route E a b (n + 1)` does not mention. -/
inductive Route (E : Finset (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop where
  | arrive (a : ℕ) : Route E a a 0
  | road {a b : ℕ} (hab : (a, b) ∈ E) : Route E a b 1
  | via {a m b n : ℕ} (ham : (a, m) ∈ E) (rest : Route E m b n) : Route E a b (n + 1)

/-! # Part R · Reference entries -/

/-! ## Building a proof of an inductive relation -/

/-! ### R1. `apply Route.road` · goal → one goal per premise of the constructor
The implicit `{a b}` are read off the goal; the explicit premise `hab` becomes the new goal
(`case hab`). -/
example (E : Finset (ℕ × ℕ)) (a b : ℕ) (h : (a, b) ∈ E) : Route E a b 1 := by
  apply Route.road
  exact h

/-! ### R2. `apply Route.via (m := c)` · goal → its premises, with an implicit argument named
`m` occurs only in the premises, so the goal cannot fix it: `(m := c)` supplies it. The count `3` is
matched against `n + 1`, so the `rest` goal has `n = 2`. -/
example (E : Finset (ℕ × ℕ)) (a c b : ℕ) (h₁ : (a, c) ∈ E) (h₂ : Route E c b 2) :
    Route E a b 3 := by
  apply Route.via (m := c)
  exact h₁
  exact h₂

/-! ### R3. `apply Route.via` without naming `m` · goal list gains `?m` and a goal `case m : ℕ`
`?m` is a hole Lean fills later: here `exact h₁` fills it with `c`. `decide` cannot fill it. -/
example (E : Finset (ℕ × ℕ)) (a c b : ℕ) (h₁ : (a, c) ∈ E) (h₂ : Route E c b 2) :
    Route E a b 3 := by
  apply Route.via
  exact h₁
  exact h₂

/-! ### R4. `apply Route.via (m := 1) (by decide)` · side conditions closed inline; only `rest` is left
An explicit argument written after the constructor is that premise's proof, in order. -/
example : Route {(0, 1), (1, 2), (0, 2)} 0 2 2 := by
  apply Route.via (m := 1) (by decide)
  exact Route.road (by decide)

/-! ## Side conditions on a concrete `Finset`: `decide` -/

/-! ### R5. `decide` on `∈` / `∉` · closes membership in a set built by `insert`, `erase` and `∅` -/
example : 3 ∉ insert 5 (insert 4 (∅ : Finset ℕ)) := by
  decide

example : 4 ∈ insert 6 ((insert 5 (insert 4 (∅ : Finset ℕ))).erase 5) := by
  decide

/-! ### R6. `decide` on `Finset.card` · closes `s.card = n` and `s.card < n` for a concrete `s` -/
example : (insert 5 (insert 4 (∅ : Finset ℕ))).card = 2 := by
  decide

example : (insert 4 (∅ : Finset ℕ)).card < 3 := by
  decide

/-! ## Finishing -/

/-! ### R7. `exact Route.arrive _` · closes the base case; `_` is read off the goal -/
example (E : Finset (ℕ × ℕ)) (a : ℕ) : Route E a a 0 := by
  exact Route.arrive _

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A three-road route, one constructor per road: R2/R4 twice, then R1 with R5
From town 0 the roads go to 1 and to 3; only the one through 1 reaches 4 in three roads. -/
example : Route {(0, 1), (0, 3), (1, 2), (2, 4)} 0 4 3 := by
  apply Route.via (m := 1) (by decide)
  apply Route.via (m := 2) (by decide)
  exact Route.road (by decide)

/-! ### W2. The same route ending in `arrive` instead of `road`: R4 three times, then R7 -/
example : Route {(0, 1), (0, 3), (1, 2), (2, 4)} 0 4 3 := by
  apply Route.via (m := 1) (by decide)
  apply Route.via (m := 2) (by decide)
  apply Route.via (m := 4) (by decide)
  exact Route.arrive _

end E167Guide
