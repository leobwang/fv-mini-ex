/- Guide for M206 (Carry-lookahead closed form).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's ("some bit below `i` is set", ranges).
Assumed: Lean basics.
-/

namespace M206Guide

/-! # Part R · Reference entries -/

/-! ## Induction and the library carry -/

/-! ### R1. `induction i with` · one goal → two goals; the second gains `ih`
In the exercise, write the tactics of each case directly after its `=>`, in place of `?_`. -/
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ i, P i → P (i + 1)) (i : Nat) : P i := by
  induction i with | zero => ?_ | succ i ih => ?_
  · exact h0
  · exact hs i ih

/-! ### R2. `BitVec.carry_zero` · goal: the carry into bit 0 is the carry in -/
example {w : Nat} (x y : BitVec w) (c : Bool) (P : Bool → Prop) (h : P c) :
    P (BitVec.carry 0 x y c) := by
  rw [BitVec.carry_zero]
  exact h

/-! ### R3. `BitVec.carry_succ` · goal: the carry into bit `i + 1` → majority of two bits and a carry
`Bool.atLeastTwo a b c` is `a && b || a && c || b && c`. -/
example {w : Nat} (x y : BitVec w) (c : Bool) (i : Nat) (P : Bool → Prop)
    (h : P ((x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c))) :
    P (BitVec.carry (i + 1) x y c) := by
  rw [BitVec.carry_succ]
  exact h

/-! ### R4. Unfold a definition: `rw [f]` · goal: the name `f`, with its arguments → its body
`pair x i` says that bits `i` and `i + 1` of `x` are both set. -/
def pair {w : Nat} (x : BitVec w) (i : Nat) : Bool := x.getLsbD i && x.getLsbD (i + 1)
example {w : Nat} (x : BitVec w) (i : Nat) (P : Bool → Prop)
    (h : P (x.getLsbD i && x.getLsbD (i + 1))) : P (pair x i) := by
  rw [pair]
  exact h

/-! ## Facts about Bools -/

/-! ### R5. `cases b` for a Bool term `b` · one goal → two goals, `b` replaced by `false` and `true` -/
example {w : Nat} (x : BitVec w) (i : Nat) (P : Bool → Prop) (hf : P false) (ht : P true) :
    P (x.getLsbD i) := by
  cases x.getLsbD i
  · exact hf
  · exact ht

/-! ### R6. `simp` · closes a Bool equation once enough of its inputs are `true`/`false` -/
example (k : Bool) : Bool.atLeastTwo true false k = (k && (false || true)) := by
  simp

/-! ### R7. `Bool.or_eq_true` · goal: `(a || b) = true` → an `∨` of two propositions -/
example (a b : Bool) (P : Prop → Prop) (h : P (a = true ∨ b = true)) : P ((a || b) = true) := by
  rw [Bool.or_eq_true]
  exact h

/-! ### R8. `Bool.and_eq_true` · goal: `(a && b) = true` → an `∧` of two propositions -/
example (a b : Bool) (P : Prop → Prop) (h : P (a = true ∧ b = true)) : P ((a && b) = true) := by
  rw [Bool.and_eq_true]
  exact h

/-! ## Statements with `↔` -/

/-! ### R9. `rw [← ih]` with `ih : A ↔ B` · goal: `B` → `A` -/
example (A B : Prop) (ih : A ↔ B) (P : Prop → Prop) (h : P A) : P B := by
  rw [← ih]
  exact h

/-! ### R10. `constructor` on `A ↔ B` · one goal → two goals, one per direction -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ## Using what you have: `∃`, `∨` and `∀` -/

/-! ### R11. `rintro ⟨j, hj, hQ⟩` · goal loses its `∃ … →`; context gains the witness and its facts
One name per part. It also works when the `∃` is hidden behind a definition (W1). -/
example (Q : Nat → Prop) (i : Nat) (G : Prop) (h : ∀ j, j < i → Q j → G) :
    (∃ j, j < i ∧ Q j) → G := by
  rintro ⟨j, hj, hQ⟩
  exact h j hj hQ

/-! ### R12. `rintro (ha | hb)` · goal `A ∨ B → G` → two goals `G`, one with `ha : A`, one with `hb : B`
Patterns nest: `rintro (ha | ⟨hb, hc⟩)` for `A ∨ (B ∧ C) → G`. -/
example (A B G : Prop) (h1 : A → G) (h2 : B → G) : A ∨ B → G := by
  rintro (ha | hb)
  · exact h1 ha
  · exact h2 hb

/-! ### R13. `Nat.lt_succ_iff_lt_or_eq` · one goal → two goals: `j` is below `i`, or `j` is `i` itself
The lemma is `j < i + 1 ↔ j < i ∨ j = i`; `.mp hj` uses it from left to right on `hj`. -/
example (j i : Nat) (hj : j < i + 1) (G : Prop) (h1 : j < i → G) (h2 : j = i → G) : G := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
  · exact h1 h
  · exact h2 h

/-! ### R14. Use a `∀` over a range at one index · context gains the fact at `m`; goal unchanged
`hp m` still wants the two bounds of `m`: `hp m h1 h2`, or `(by omega)` in the place of a bound. -/
example (Q : Nat → Prop) (j n m : Nat) (hp : ∀ k, j < k → k < n → Q k) (h1 : j < m) (h2 : m < n)
    (G : Prop) (g : Q m → G) : G := by
  have hm := hp m h1 h2
  exact g hm

/-! ### R15. `rw [h] at hg` · context: `h : j = i` turns `j` into `i` inside `hg`; goal unchanged -/
example (Q : Nat → Prop) (j i : Nat) (h : j = i) (hg : Q j) (G : Prop) (g : Q i → G) : G := by
  rw [h] at hg
  exact g hg

/-! ## Proving `∨`, `∃` and `∀` -/

/-! ### R16. `left`, `right` · goal `A ∨ B` → `A`, or `B` -/
example (A B : Prop) (ha : A) : A ∨ B := by
  left
  exact ha
example (A B : Prop) (hb : B) : A ∨ B := by
  right
  exact hb

/-! ### R17. `refine ⟨m, ?_, ?_⟩` · goal: `∃` → one goal per fact about your witness `m`
If you have the proofs at hand, `exact ⟨m, h1, h2⟩` does it in one line. -/
example (Q : Nat → Prop) (i m : Nat) (h1 : m < i) (h2 : Q m) : ∃ j, j < i ∧ Q j := by
  refine ⟨m, ?_, ?_⟩
  · exact h1
  · exact h2
/-! When the goal is `A ∧ ∃ …`, split the `∧` first. `exact ⟨ha, m, h1, h2⟩` does it all in one line. -/
example (A : Prop) (Q : Nat → Prop) (i m : Nat) (ha : A) (h1 : m < i) (h2 : Q m) :
    A ∧ ∃ j, j < i ∧ Q j := by
  constructor
  · exact ha
  · exact ⟨m, h1, h2⟩

/-! ### R18. `intro k h1 h2` · goal: a `∀` over a range → its body; context gains `k` and its bounds -/
example (Q : Nat → Prop) (j n : Nat) (h : ∀ k, j < k → k < n → Q k) : ∀ k, j < k → k < n → Q k := by
  intro k h1 h2
  exact h k h1 h2

/-! ## Impossible cases -/

/-! ### R19. `omega` · closes ANY goal when the bounds in the context contradict each other
It reads only the facts about numbers: no `k` lies strictly between `i` and `i + 1`. -/
example (i k : Nat) (h1 : i < k) (h2 : k < i + 1) (G : Prop) : G := by
  omega

/-! ### R20. `cases h` with `h : false = true` · closes any goal -/
example (h : false = true) (G : Prop) : G := by
  cases h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An `∃ j < i` against a recursive Bool: R1, R4, R7, R9, R10, then witnesses R11–R17
`anySet x i`: some bit of `x` below `i` is set. `orBelow x i` computes it with one "or" per bit. -/
def anySet {w : Nat} (x : BitVec w) (i : Nat) : Prop := ∃ j, j < i ∧ x.getLsbD j = true
def orBelow {w : Nat} (x : BitVec w) : Nat → Bool
  | 0 => false
  | i + 1 => x.getLsbD i || orBelow x i
example {w : Nat} (x : BitVec w) (i : Nat) : anySet x i ↔ orBelow x i = true := by
  induction i with | zero => ?_ | succ i ih => ?_
  · rw [orBelow]
    constructor
    · rintro ⟨j, hj, hb⟩
      omega
    · intro h
      cases h
  rw [orBelow]
  rw [Bool.or_eq_true]
  rw [← ih]
  constructor
  · rintro ⟨j, hj, hb⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · right
      exact ⟨j, h, hb⟩
    · left
      rw [h] at hb
      exact hb
  · rintro (hb | ⟨j, hj, hb⟩)
    · exact ⟨i, by omega, hb⟩
    · exact ⟨j, by omega, hb⟩

/-! ### W2. A range that grows by one index: R18, R13, R14 -/
example (Q : Nat → Prop) (j i : Nat) (hp : ∀ k, j < k → k < i → Q k) (hi : Q i) :
    ∀ k, j < k → k < i + 1 → Q k := by
  intro k h1 h2
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
  · exact hp k h1 h
  · rw [h]
    exact hi

/-! ### W3. A range that shrinks by one index: R18, R14, with `omega` for the weaker bound -/
example (Q : Nat → Prop) (j i : Nat) (hp : ∀ k, j < k → k < i + 1 → Q k) :
    ∀ k, j < k → k < i → Q k := by
  intro k h1 h2
  exact hp k h1 (by omega)

end M206Guide
