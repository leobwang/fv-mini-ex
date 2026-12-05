/- Guide for M351 (Inventory-capped quoting keeps inventory bounded).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction l … with | nil => ?_ | cons x xs ih => ?_` (and the same for `cases`) so
that every case shows up as a goal in the infoview; in a proof you put the tactics right after each `=>`.
The guide's own objects, which are NOT the exercise's:
  `Coin`, `worth`       an event type with two constructors that carry a number, and a function
                        defined by matching on it;
  `bump`                a plain definition with `Int.toNat` in its body;
  `hop`, `hopAll`       a frog that jumps two steps at a time, jump after jump (Part W);
  `Cup`, `level`        a cup you pour into and sip from, sips limited to what is in it (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), inductive types and `List`.
-/
import Mathlib

namespace M351Guide

/-- An event type: each constructor carries a natural number. -/
inductive Coin where
  | gold (n : ℕ)
  | debt (n : ℕ)

/-- A function defined by matching on the constructor. -/
def worth (a : ℤ) : Coin → ℤ
  | .gold n => a + n
  | .debt n => a - n

/-- A plain definition with `Int.toNat` in its body. -/
def bump (a : ℤ) : ℕ := (a + 1).toNat

/-! # Part R · Reference entries -/

/-! ## Hypotheses written as `→` in the goal -/

/-! ### R1. `intro h1 h2` · goal `A → B → C` becomes `C`; context gains `h1 : A`, `h2 : B` -/
example (A B C : Prop) (hc : A → B → C) : A → B → C := by
  intro h1 h2
  exact hc h1 h2

/-! ## Unfolding, and arithmetic with `Int.toNat` and `min` -/

/-! ### R2. `simp only [g]` · goal: a plain definition `g` replaced by its body
`bump a` is defined as `(a + 1).toNat`. Tactics such as `omega` see `bump a` as an unknown number
until it is unfolded. -/
example (a : ℤ) (P : ℕ → Prop) (h : P (a + 1).toNat) : P (bump a) := by
  simp only [bump]
  exact h

/-! ### R3. `omega` with `Int.toNat` · closes linear (in)equalities over `ℕ` and `ℤ`
`a.toNat : ℕ` is `a` when `0 ≤ a` and `0` when `a < 0`. `omega` knows this, case-splits by itself,
and uses the hypotheses in the context. -/
example (a : ℤ) (h : 0 ≤ a) (h' : a ≤ 5) : (5 - a).toNat + a.toNat = 5 := by
  omega

/-! ## Induction with a varying start state and hypotheses in the goal -/

/-! ### R4. `induction l generalizing s with | nil => ?_ | cons x xs ih => ?_` · goal list, context
With the hypothesis still written as `P s → …` in the goal, `generalizing s` makes the induction
hypothesis `ih : ∀ (s : σ), P s → G s xs`: usable at ANY start state, once you show `P` holds there. -/
example {α σ : Type} (P : σ → Prop) (G : σ → List α → Prop) (h0 : ∀ s, P s → G s [])
    (h1 : ∀ x xs, (∀ s, P s → G s xs) → ∀ s, P s → G s (x :: xs)) (l : List α) (s : σ) :
    P s → G s l := by
  induction l generalizing s with | nil => ?_ | cons x xs ih => ?_
  · exact h0 s
  · exact h1 x xs ih s

/-! ### R5. `⟨ha, hb⟩` and `h.1`, `h.2` · build and take apart `A ∧ B`
`exact ⟨ha, hb⟩` proves `A ∧ B` from its halves. From `h : A ∧ B`, `h.1 : A` and `h.2 : B`. -/
example (A B C : Prop) (ha : A) (hb : B) (hc : A ∧ B → C) : C := by
  have h : A ∧ B := ⟨ha, hb⟩
  exact hc ⟨h.1, h.2⟩

/-! ## One step: split on the event, then compute -/

/-! ### R6. `cases c with | gold n => ?_ | debt n => ?_` · goal list, context: one goal per constructor
`c` leaves the context. In each goal `c` is replaced by that constructor applied to a fresh `n`. -/
example (P : Coin → Prop) (hg : ∀ n, P (.gold n)) (hd : ∀ n, P (.debt n)) (c : Coin) : P c := by
  cases c with | gold n => ?_ | debt n => ?_
  · exact hg n
  · exact hd n

/-! ### R7. `simp only [f]` on a function defined by matching · goal: the matching branch
After `cases`, the argument is a constructor and `simp only [worth]` picks its branch. Before `cases`
(argument a variable `c`) the same call leaves a `match c with …` in the goal, which `omega` cannot read. -/
example (a : ℤ) (n : ℕ) (P : ℤ → Prop) (h : P (a + ↑n)) : P (worth a (.gold n)) := by
  simp only [worth]
  exact h

example (a : ℤ) (c : Coin) (P : ℤ → Prop)
    (h : P (match c with | .gold n => a + ↑n | .debt n => a - ↑n)) : P (worth a c) := by
  simp only [worth]
  exact h

/-! ### R8. `omega` with `min` and casts `↑` from `ℕ` to `ℤ` · closes the goal
`min n m` is the smaller of the two; `↑n` is the natural number `n` as an integer. `omega` handles
both, also nested: `↑(min n a.toNat)`. -/
example (n : ℕ) (a : ℤ) (h : 0 ≤ a) : (↑(min n a.toNat) : ℤ) ≤ a ∧ 0 ≤ (↑(min n a.toNat) : ℤ) := by
  omega

/-! ### R9. `exact ih (f s x) ha hb` · closes a `cons` goal by using `ih` at the NEXT state
`List.foldl f s (x :: xs)` is by definition `List.foldl f (f s x) xs` (the lemma `List.foldl_cons`),
so `exact` accepts `ih` at the start state `f s x` without a rewrite. -/
example {α σ : Type} (f : σ → α → σ) (P : σ → Prop) (G : σ → Prop) (x : α) (xs : List α) (s : σ)
    (ih : ∀ (s : σ), P s → G (List.foldl f s xs)) (hs : P (f s x)) : G (List.foldl f s (x :: xs)) := by
  exact ih (f s x) hs

/-! ## A concrete trace -/

/-! ### R10. `refine ⟨?_, ?_, w, ?_, ?_⟩` · goal list: `A ∧ B ∧ ∃ x, C x ∧ D x` becomes `A`, `B`,
`C w`, `D w`
The anonymous constructor nests to the right, through `∧` and `∃` alike: `w` is the witness, and the
`∧` inside the `∃` is split too. -/
example {α : Type} (A B : Prop) (C D : α → Prop) (w : α) (ha : A) (hb : B) (hc : C w) (hd : D w) :
    A ∧ B ∧ ∃ x, C x ∧ D x := by
  refine ⟨?_, ?_, w, ?_, ?_⟩
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-! ### R11. `simp only [List.foldl_cons, List.foldl_nil]` · goal: a fold over a literal list computed
`List.foldl_cons : (x :: xs).foldl f s = xs.foldl f (f s x)`, `List.foldl_nil : [].foldl f s = s`. -/
example {α σ : Type} (f : σ → α → σ) (s : σ) (x y : α) (P : σ → Prop) (h : P (f (f s x) y)) :
    P (List.foldl f s [x, y]) := by
  simp only [List.foldl_cons, List.foldl_nil]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A frog at integer position `x` jumps `2 * d` steps (backwards when `d < 0`). -/
def hop (x d : ℤ) : ℤ := x + 2 * d

/-- Jump after jump, in list order. -/
def hopAll (x : ℤ) (ds : List ℤ) : ℤ := ds.foldl hop x

/-! ### W1. A property kept by every step, by induction with a varying start: R4, R1, R5 (nil);
in `cons` a one-step `have` (R2, then R3/R8's `omega`), then R9. -/
example (x : ℤ) (ds : List ℤ) : x % 2 = 0 → hopAll x ds % 2 = 0 := by
  induction ds generalizing x with | nil => ?_ | cons d ds ih => ?_
  · intro h
    exact h
  intro h
  have h1 : hop x d % 2 = 0 := by
    simp only [hop]
    omega
  exact ih (hop x d) h1

/-- A cup holding `v` units: pour `n` in, or sip `n` out, but never more than is in it. -/
inductive Cup where
  | pour (n : ℕ)
  | sip (n : ℕ)

/-- The level after one event. -/
def level (v : ℤ) : Cup → ℤ
  | .pour n => v + n
  | .sip n => v - min n v.toNat

/-! ### W2. One event keeps the level non-negative: R6, R7 in each case, then R3/R8's `omega`. -/
example (v : ℤ) (c : Cup) (h : 0 ≤ v) : 0 ≤ level v c := by
  cases c with | pour n => ?_ | sip n => ?_
  · simp only [level]
    omega
  simp only [level]
  omega

/-! ### W3. A concrete jump that overshoots: R10's witness (here only `∃`), R11, `omega`. -/
example : ∃ ds : List ℤ, 10 < hopAll 0 ds := by
  refine ⟨[6], ?_⟩
  simp only [hopAll, List.foldl_cons, List.foldl_nil, hop]
  omega

end M351Guide
