/- Guide for M369 (Write-ahead journaling makes a two-block update atomic).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on an object that is NOT the exercise's (a scoreboard).
Assumed: Lean basics.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.IntervalCases

namespace M369Guide

/-! ## The guide's own example: a scoreboard
Two scores, and `over`, which says whether the game has ended. An event changes the board; `play b es`
is the board after all events of the list `es`, starting from the board `b`. -/
structure Board where
  home : ℕ
  away : ℕ
  over : Bool

inductive Ev
  | home (n : ℕ)
  | away (n : ℕ)
  | whistle

def score (b : Board) (e : Ev) : Board :=
  match e with
  | .home n => { b with home := b.home + n }
  | .away n => { b with away := b.away + n }
  | .whistle => { b with over := true }

def play (b : Board) (es : List Ev) : Board := es.foldl score b

/-- A short game: three events. -/
def game : List Ev := [.home 2, .away 3, .whistle]

/-- One more point for the home team, but only while the game runs. -/
def bonus (b : Board) : List Ev := if b.over then [] else [.home 1]

/-! # Part R · Reference entries -/

/-! ## Computing with a known list -/

/-! ### R1. `simp [es]` · goal: `take` with a numeral, on a defined list → the shorter list -/
example (P : List Ev → Prop) (k : P [.home 2, .away 3]) : P (game.take 2) := by
  simp [game]
  exact k

/-! ### R2. `simp [f]` for `f b es := es.foldl g b` · goal: a run over a known list → nested single steps -/
example (b : Board) (P : Board → Prop) (k : P (score (score b (.home 2)) .whistle)) :
    P (play b [.home 2, .whistle]) := by
  simp [play]
  exact k

/-! ### R3. `simp [g]` · goal: one step on a known constructor → the new structure, all fields listed -/
example (b : Board) (n : ℕ) (P : Board → Prop)
    (k : P { home := b.home, away := b.away + n, over := b.over }) : P (score b (.away n)) := by
  simp [score]
  exact k

/-! ### R4. `simp` · goal: an equation between pairs → one equation per component
For `≠` the result is an implication: if the first components agree, the second ones differ. If one
component is the same on both sides, only the statement about the other one is left. -/
example (x y u v : ℤ) (P : Prop → Prop) (k : P (x = u ∧ y = v)) : P ((x, y) = (u, v)) := by
  simp
  exact k
example (x y u v : ℤ) (P : Prop → Prop) (k : P (x = u → ¬y = v)) : P ((x, y) ≠ (u, v)) := by
  simp
  exact k
example (x y v : ℤ) (P : Prop → Prop) (k : P (¬y = v)) : P ((x, y) ≠ (x, v)) := by
  simp
  exact k
example (x y u : ℤ) (P : Prop → Prop) (k : P (¬x = u)) : P ((x, y) ≠ (u, y)) := by
  simp
  exact k

/-! ### R5. `cases h : b` for a `Bool` · goal → two goals, with `h : b = false`, then `h : b = true`
Then `simp [h]` decides every `if b then … else …`. -/
example (c : Board) (G : Prop) (k1 : c.over = false → G) (k2 : c.over = true → G) : G := by
  cases h : c.over
  · exact k1 h
  · exact k2 h
example (c : Board) (x y : ℕ) (P : ℕ → Prop) (h : c.over = false) (k : P y) :
    P (if c.over then x else y) := by
  simp [h]
  exact k

/-! ### R6. `h.symm` · turns `h : x ≠ y` around; `¬y = x` and `y ≠ x` are the same statement -/
example (x y : ℤ) (h : x ≠ y) : ¬y = x := by
  exact h.symm

/-! ## From every number to finitely many -/

/-! ### R7. `by_cases h : p` · goal → the same goal twice, with `h : p`, then with `h : ¬p` -/
example (n : ℕ) (P : ℕ → Prop) (k1 : n ≤ 2 → P n) (k2 : ¬n ≤ 2 → P n) : P n := by
  by_cases h : n ≤ 2
  · exact k1 h
  · exact k2 h

/-! ### R8. `interval_cases n` · goal → one goal per value of `n`; needs an upper bound in the context
The lower bound 0 of a natural number is known. -/
example (n : ℕ) (P : ℕ → Prop) (h : n ≤ 2) (k0 : P 0) (k1 : P 1) (k2 : P 2) : P n := by
  interval_cases n
  · exact k0
  · exact k1
  · exact k2

/-! ### R9. `t <;> u` · runs `u` on every goal that `t` leaves -/
example (n : ℕ) (h : n ≤ 2) : n * n ≤ 4 := by
  interval_cases n <;> simp

/-! ### R10. `rw [List.take_of_length_le]` · goal: `es.take n` → `es`, plus the side goal `es.length ≤ n`
Write `rw [List.take_of_length_le (by …)]` to prove the side goal on the spot. -/
example {α : Type} (es : List α) (n : ℕ) (P : List α → Prop) (k : P es) (h : es.length ≤ n) :
    P (es.take n) := by
  rw [List.take_of_length_le]
  · exact k
  · exact h

/-! ### R11. `simp [es]` · goal: the length of a defined list → a numeral -/
example (n : ℕ) (k : 3 ≤ n) : game.length ≤ n := by
  simp [game]
  exact k

/-! ### R12. `omega` · closes linear facts about `ℕ` and `ℤ`, and uses the hypotheses, `¬` included -/
example (n : ℕ) (h : ¬n ≤ 2) : 3 ≤ n := by
  omega

/-! ### R13. `simp [h]` for `h : ¬p` · goal: `if p then x else y` → `y`; with `h : p` → `x`
For a `p` about numbers, `have h : ¬p := by omega` gives you such an `h`. -/
example (n x y : ℕ) (P : ℕ → Prop) (h : ¬n < 2) (k : P y) : P (if n < 2 then x else y) := by
  simp [h]
  exact k

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A game broken off after two events: a witness, then R1–R4 in one `simp` -/
example (b : Board) (h : b.over = false) :
    ∃ n, (play b (game.take n)).away ≠ b.away ∧ (play b (game.take n)).over = false := by
  refine ⟨2, ?_⟩
  simp [game, play, score]
  exact h

/-! ### W2. A game broken off early: R8, then one `simp` for all goals (R9) -/
example (b : Board) (n : ℕ) (hn : n ≤ 3) :
    (play b (game.take n)).away = if n < 2 then b.away else b.away + 3 := by
  interval_cases n
  all_goals simp [game, play, score]

/-! ### W3. A game played to the end: R10, with R11 and R12 for the side goal, then R13 -/
example (b : Board) (n : ℕ) (hn : ¬n ≤ 3) :
    (play b (game.take n)).away = if n < 2 then b.away else b.away + 3 := by
  rw [List.take_of_length_le (by simp [game]; omega)]
  have h2 : ¬n < 2 := by omega
  simp [game, play, score, h2]

/-! ### W4. A list that depends on a flag: R5 first, and `h` in every later `simp` -/
example (b : Board) : (bonus b).length ≤ 1 := by
  cases h : b.over
  all_goals simp [bonus, h]

end M369Guide
