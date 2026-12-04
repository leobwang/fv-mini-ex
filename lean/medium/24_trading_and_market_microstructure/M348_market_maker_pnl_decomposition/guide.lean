/- Guide for M348 (Market-maker PnL = spread capture + inventory mark-to-market).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction l … with | nil => ?_ | cons x xs ih => ?_` so that both cases show up as
goals in the infoview; in a proof you put the tactics right after each `=>`.
The guide's own objects, which are NOT the exercise's:
  `Pair`, `bump`        a two-field record and a function that builds a new one from an old one;
  `Tank`, `fill`, `fillAll`, `tariff`   a fuel tank filled litre batch by litre batch (Part W);
  `slack`               a sum over a list of pairs (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), structures and `List`.
-/
import Mathlib

namespace M348Guide

/-- A record with two integer fields. -/
structure Pair where
  a : ℤ
  b : ℤ

/-- Build a new record from an old one with the anonymous constructor `⟨_, _⟩`. -/
def bump (p : Pair) (d : ℤ) : Pair := ⟨p.a + d, p.b * d⟩

/-! # Part R · Reference entries -/

/-! ## Induction over a list, with a varying start state -/

/-! ### R1. `induction l generalizing s with | nil => ?_ | cons x xs ih => ?_` · goal list, context
Plain `induction l` keeps `s` fixed, so `ih` speaks about that one `s` only. `generalizing s` puts
`s` back into the goal, inducts, and re-introduces it in each case, so the induction hypothesis is
`ih : ∀ (s : σ), P s xs`: usable at the NEW state a fold step produces. -/
example {α σ : Type} (P : σ → List α → Prop) (h0 : ∀ s, P s [])
    (h1 : ∀ x xs, (∀ s, P s xs) → ∀ s, P s (x :: xs)) (l : List α) (s : σ) : P s l := by
  induction l generalizing s with | nil => ?_ | cons x xs ih => ?_
  · exact h0 s
  · exact h1 x xs ih s

/-! ### R2. `simp` · closes the `nil` case: `List.foldl_nil` (`[].foldl f s = s`), then `x - x = 0`
In the exercise, also name your definitions: `simp [run, …]`. -/
example {α σ : Type} (f : σ → α → σ) (w : σ → ℤ) (s : σ) : w (List.foldl f s []) - w s = 0 := by
  simp

/-! ## The one-step identity -/

/-! ### R3. `simp only [g]` · goal: `g` unfolded; a field read of `⟨…⟩` reduces to that component
`bump p d` becomes `{ a := p.a + d, b := p.b * d }`, and `simp` reads the fields off it at once. -/
example (p : Pair) (d : ℤ) (P : ℤ → ℤ → Prop) (h : P (p.a + d) (p.b * d)) :
    P (bump p d).a (bump p d).b := by
  simp only [bump]
  exact h

/-! ## Using the induction hypothesis at the new state -/

/-! ### R4. `have h : T := e` · context gains `h` with the type YOU wrote, if `e` proves it up to unfolding
Without a type, `have h' := e` keeps `e`'s own type, field reads `(bump p d).a` included. With a
type, Lean checks that `T` and `e`'s type are equal after unfolding definitions, and stores `T`. -/
example (p : Pair) (d : ℤ) (Q : ℤ → Prop) (hq : ∀ q : Pair, Q q.a) : Q (p.a + d) := by
  have h' := hq (bump p d)
  have h : Q (p.a + d) := hq (bump p d)
  exact h

/-! ### R5. `List.foldl_cons` · `(x :: xs).foldl f s = xs.foldl f (f s x)` · goal: one fold step -/
example {α σ : Type} (f : σ → α → σ) (s : σ) (x : α) (xs : List α) (P : σ → Prop)
    (h : P (List.foldl f (f s x) xs)) : P (List.foldl f s (x :: xs)) := by
  rw [List.foldl_cons]
  exact h

/-! ### R6. `simp only [names] at h ⊢` · rewrites the hypothesis `h` and the goal with the same names
Do the same unfolding everywhere, so that a hypothesis and the goal keep speaking the same terms. -/
example (p : Pair) (d : ℤ) (P Q : ℤ → Prop) (h : P (bump p d).a) (hg : P (p.a + d) → Q (p.b * d)) :
    Q (bump p d).b := by
  simp only [bump] at h ⊢
  exact hg h

/-! ### R7. `linarith` · closes a goal that is a sum of hypotheses times constants (over `ℤ`, `ℚ`, `ℝ`)
Anything that is not `+`, `-` or a constant factor, such as `f y` or `x * y`, is one unknown, an
*atom*. Two atoms are the same only if they are written the same (up to instances). -/
example (f : ℤ → ℤ) (x y a b : ℤ) (h1 : y - x = a) (h2 : f y - y = b) : f y - x = a + b := by
  linarith

/-! ## A hypothesis about the list -/

/-! ### R8. `induction l with …` when a hypothesis `h` mentions `l` · goal list, context
Lean reverts `h` before the induction and re-introduces it in each case, so `h` is about `x :: xs`
and `ih` NEEDS the hypothesis for `xs`: `ih : (∀ y ∈ xs, p y) → G xs`. Use it as `ih hxs`. -/
example {α : Type} (p : α → Prop) (G : List α → Prop) (h0 : G [])
    (h1 : ∀ x xs, ((∀ y ∈ xs, p y) → G xs) → (∀ y ∈ x :: xs, p y) → G (x :: xs))
    (l : List α) (h : ∀ y ∈ l, p y) : G l := by
  induction l with | nil => ?_ | cons x xs ih => ?_
  · exact h0
  · exact h1 x xs ih h

/-! ### R9. `List.forall_mem_cons` · `(∀ y ∈ x :: xs, p y) ↔ p x ∧ ∀ y ∈ xs, p y` · context, with `at h` -/
example {α : Type} (p : α → Prop) (x : α) (xs : List α) (G : Prop)
    (h : ∀ y ∈ x :: xs, p y) (hg : p x ∧ (∀ y ∈ xs, p y) → G) : G := by
  rw [List.forall_mem_cons] at h
  exact hg h

/-! ### R10. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` is replaced by `ha : A` and `hb : B` -/
example (A B G : Prop) (h : A ∧ B) (hg : A → B → G) : G := by
  obtain ⟨ha, hb⟩ := h
  exact hg ha hb

/-! ### R11. `sub_self`, `mul_zero`, `add_zero`, `zero_add` · goal: clean up the zeros
`sub_self : a - a = 0`, `mul_zero : a * 0 = 0`, `add_zero : a + 0 = a`, `zero_add : 0 + a = a`. -/
example (a b c : ℤ) (P : ℤ → Prop) (h : P b) : P (0 + c * (a - a) + b + 0) := by
  simp only [sub_self, mul_zero, zero_add, add_zero]
  exact h

/-! ### R12. `rw [L]` with your own theorem `L : ∀ s l, F s l = A s l + B s l` · goal: `F s l` replaced
`rw` instantiates both `∀`s from the goal. A theorem proved earlier in the file is used the same way. -/
example {α σ : Type} (F A B : σ → List α → ℤ) (L : ∀ s l, F s l = A s l + B s l) (s : σ)
    (l : List α) (P : ℤ → Prop) (h : P (A s l + B s l)) : P (F s l) := by
  rw [L]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A fuel tank: litres in it, and money spent so far. -/
structure Tank where
  vol : ℤ
  cost : ℤ

/-- Add `a` litres under a made-up tariff: each litre costs the volume already in the tank. -/
def fill (t : Tank) (a : ℤ) : Tank := ⟨t.vol + a, t.cost + a * t.vol⟩

/-- Fill batch after batch, in list order. -/
def fillAll (t : Tank) (as : List ℤ) : Tank := as.foldl fill t

/-- The total charge, starting from volume `v`. -/
def tariff (v : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a * v + tariff (v + a) as

/-! ### W1. A fold over a record, by induction with a varying start state: R1, R2; then in `cons`
R3 (inside the one-step `have`), R4, R5 with R6, R7. -/
example (t : Tank) (as : List ℤ) : (fillAll t as).cost - t.cost = tariff t.vol as := by
  induction as generalizing t with | nil => ?_ | cons a as ih => ?_
  · simp [fillAll, tariff]
  have h1 : (fill t a).cost - t.cost = a * t.vol := by
    simp only [fill]
    ring
  have h2 : (fillAll (fill t a) as).cost - (fill t a).cost = tariff (t.vol + a) as := ih (fill t a)
  simp only [fillAll, List.foldl_cons, tariff] at h2 ⊢
  linarith

/-- Three times the gaps `p.1 - p.2`, added up. -/
def slack : List (ℤ × ℤ) → ℤ
  | [] => 0
  | p :: ps => 3 * (p.1 - p.2) + slack ps

/-! ### W2. A sum that vanishes term by term: R8, R9, R10, then `simp only` with R11 and `ih hps` -/
example (ps : List (ℤ × ℤ)) (h : ∀ p ∈ ps, p.1 = p.2) : slack ps = 0 := by
  induction ps with | nil => ?_ | cons p ps ih => ?_
  · rfl
  rw [List.forall_mem_cons] at h
  obtain ⟨hp, hps⟩ := h
  simp only [slack, hp, sub_self, mul_zero, ih hps, add_zero]

end M348Guide
