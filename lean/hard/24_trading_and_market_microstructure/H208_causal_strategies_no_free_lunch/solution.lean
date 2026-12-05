/- H208 | Causal strategies earn nothing on a fair coin (and the discrete Ito isometry) | 1.5-2 h | dependent prefix types, Function.update, Finset.sum_involution, Finset.sum_comm, Finset.sum_mul_sum, Finset.sum_eq_single, martingale transform, mathlib
GOAL
  A path `ω : Path n` (`= Fin n → Bool`) is `n` fair coin flips. Step `t` moves the price by
  `X ω t = +1` tick if flip `t` is `true`, `-1` if `false`. A causal strategy `pos t p : ℤ` is the
  position held over step `t`, chosen from the prefix `p = pre ω t` (flips `0, …, t-1`) only; its PnL
  is `pnl pos ω = ∑ t, pos t (pre ω t) * X ω t`. Summing over all `2^n` paths, prove: (1) the total
  PnL is `0`; (2) the discrete Itô isometry `∑ ω, pnl² = ∑ ω, ∑ t, pos²`; (3) the look-ahead position
  `X ω t` earns exactly `n` on every path, yet no causal strategy is an arbitrage.

GUIDE
  Entries R1–R30: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H208

/- MODEL: a fair-coin price path and strategies that cannot see the future.
  · Prices are integer ticks. Step `t : Fin n` moves the mid by `X ω t = ±1` tick: `+1` when flip
    `t` is `true`, `-1` when it is `false`. Time is the index `t = 0, …, n-1`; no wall clock.
  · Positions are signed integer lots: `pos t p > 0` is long (bought), `< 0` short. The position
    held over step `t` earns `pos t p * X ω t`. Trades happen at the mid: no spread, fees or impact
    (M348's inventory term with every fill at the mid).
  · Non-anticipation is in the TYPE: `pos t` receives only `pre ω t : Fin t → Bool`, the flips
    strictly before `t`. It cannot read flip `t` itself, nor anything later.
  · Probability: all `2^n` paths are equally likely, and every statement uses the plain sum `∑ ω`
    over them (the expectation is that sum divided by `2^n`).
  · `peekPnl` is the PnL of the look-ahead position `X ω t` (hold the move you are about to see).
    It is not of the causal type. No theorem here says a causal strategy is profitable.
-/

-- BEGIN SPEC
/-- A path of `n` coin flips; `ω t = true` means the price ticks up at step `t`. -/
abbrev Path (n : ℕ) := Fin n → Bool

/-- The price move at step `t`, in ticks. -/
def X {n : ℕ} (ω : Path n) (t : Fin n) : ℤ := if ω t then 1 else -1

/-- The flips strictly before step `t`: what a strategy may see when it sets its step-`t` position. -/
def pre {n : ℕ} (ω : Path n) (t : Fin n) : Fin t → Bool := fun i => ω ⟨i, by omega⟩

/-- PnL of a causal strategy: the position held over step `t` times the move at step `t`. -/
def pnl {n : ℕ} (pos : (t : Fin n) → (Fin t → Bool) → ℤ) (ω : Path n) : ℤ :=
  ∑ t, pos t (pre ω t) * X ω t

/-- PnL of the look-ahead position `X ω t`. -/
def peekPnl {n : ℕ} (ω : Path n) : ℤ := ∑ t, X ω t * X ω t
-- END SPEC

-- helper for the milestones (optional: change or delete): flip coin `t`, keep the others.
def flipAt {n : ℕ} (t : Fin n) (ω : Path n) : Path n := Function.update ω t (!ω t)

/- SKELETON · pre_flipAt   (replace `sorry` with `by`, then these steps)
  (milestone 1; used by milestones 4 and 5 and by pnl_sum_zero)
  1. Two functions on `Fin s` are equal if they agree at every `i`:                    R1
  2. Unfold the two names:                                                          simp only [pre, flipAt]
  3. The update at `t` is not at `⟨↑i, _⟩`:                                           R2
     Checkpoint: the main goal closes; the side goal is `⟨↑i, ⋯⟩ ≠ t`.
  4. Turn it into a fact about numbers, then finish (`↑i < ↑s ≤ ↑t`):                  R3, R4
-/
-- MILESTONE (optional: change or delete)
theorem pre_flipAt {n : ℕ} {s t : Fin n} (h : s ≤ t) (ω : Path n) :
    pre (flipAt t ω) s = pre ω s := by
  funext i
  simp only [pre, flipAt]
  rw [Function.update_of_ne]
  -- WHY: omega does not look inside `↑⟨↑i, ⋯⟩`; strip the `Fin.mk` first, then it knows `↑i < ↑s`.
  rw [ne_eq, Fin.ext_iff, Fin.val_mk]
  omega

/- SKELETON · X_flipAt   (replace `sorry` with `by`, then these steps)
  (milestone 2; used by milestones 4 and 5)
  1. Split on whether `s = t`:                                                         R5
  2. Case `s = t`: eliminate `t`, then split on the value of the coin `ω s`:           R6, R7
     Checkpoint: two goals `X (flipAt s ω) s = if s = s then -X ω s else X ω s`,
     one with `hω : ω s = false` and one with `hω : ω s = true`.
     Close each with `simp`, telling it which definitions to open and what the coin
     is; it then reads the update at its own point (R8) and evaluates `!b`.
  3. Case `s ≠ t`: the same kind of `simp` call. Here the update is read away from its
     point (R2): `simp` needs `h` for that side condition and for the `if`.
-/
-- MILESTONE (optional: change or delete)
theorem X_flipAt {n : ℕ} (s t : Fin n) (ω : Path n) :
    X (flipAt t ω) s = if s = t then -X ω s else X ω s := by
  by_cases h : s = t
  · subst h
    cases hω : ω s <;> simp [X, flipAt, hω]
  · simp [X, flipAt, h]

/- SKELETON · X_mul_X   (replace `sorry` with `by`, then these steps)
  (milestone 3; used by ito_isometry and lookahead_vs_causal)
  1. Unfold `X`, then split on the `if`:                                               R9, R10
     Checkpoint: the goals are then `1 * 1 = 1` and `-1 * -1 = 1`.
  2. Both are arithmetic on numerals (lean/TACTIC_STATES.md, section "Closing").
-/
-- MILESTONE (optional: change or delete)
theorem X_mul_X {n : ℕ} (ω : Path n) (t : Fin n) : X ω t * X ω t = 1 := by
  unfold X
  split <;> norm_num

/- SKELETON · sum_mul_X_eq_zero   (replace `sorry` with `by`, then these steps)
  (milestone 4, the heart of (1) and (2): if `G` does not see coin `t`, then `G * X t` sums to 0)
  1. Pair each path with `flipAt t ω`; four goals:                                     R11
  2. The pair cancels: intro ω _; rewrite with hG and milestone 2, pick the branch:  R12
     Checkpoint: the goal is then `G ω * X ω t + G ω * -X ω t = 0`.      then ring
  3. The flip never fixes a path: intro ω _ _ he, look at coordinate `t`:              R13
       this : flipAt t ω t = ω t
     unfold `flipAt` in `this`; it becomes `False` and closes the goal:               R14 (R8)
  4. The flip stays in `Finset.univ`:                                                 R15
  5. Flipping twice is the identity, given what `flipAt` is (and `!!b = b`):           R16
-/
-- MILESTONE (optional: change or delete)
theorem sum_mul_X_eq_zero {n : ℕ} (t : Fin n) (G : Path n → ℤ)
    (hG : ∀ ω, G (flipAt t ω) = G ω) : ∑ ω, G ω * X ω t = 0 := by
  refine Finset.sum_involution (fun ω _ => flipAt t ω) ?_ ?_ ?_ ?_
  · intro ω _
    rw [hG, X_flipAt, if_pos rfl]
    ring
  · intro ω _ _ he
    have := congrFun he t
    simp [flipAt] at this
  · intro ω _
    exact Finset.mem_univ _
  · intro ω _
    simp [flipAt]

/- SKELETON · cross_zero   (replace `sorry` with `by`, then these steps)
  (milestone 5; kills the off-diagonal terms of ito_isometry)
  1. Milestone 4 at the LATER coin `t`, with the earlier factors as `G`:
       h := sum_mul_X_eq_zero t (fun ω => pos s (pre ω s) * X ω s * pos t (pre ω t)) (by …)
     the `by` goal (Lean has already put `flipAt t ω` into the `fun`):
       pos s (pre (flipAt t ω) s) * X (flipAt t ω) s * pos t (pre (flipAt t ω) t) = …
     rewrite with milestone 1 twice and milestone 2, then pick the branch:           R17, R12
  2. `h` brackets the product differently from the goal: rw [← h], then compare
     the sums term by term:                                                           R18
     Checkpoint: the goal is then
       `pos s (pre ω s) * X ω s * (pos t (pre ω t) * X ω t) = pos s (pre ω s) * X ω s * pos t (pre ω t) * X ω t`.
     then ring
-/
-- MILESTONE (optional: change or delete)
theorem cross_zero {n : ℕ} (pos : (t : Fin n) → (Fin t → Bool) → ℤ) {s t : Fin n} (hst : s < t) :
    ∑ ω, pos s (pre ω s) * X ω s * (pos t (pre ω t) * X ω t) = 0 := by
  -- WHY: flip the LATER coin `t`: coin `s` and both prefixes are untouched, only `X ω t` changes sign.
  have h := sum_mul_X_eq_zero t (fun ω => pos s (pre ω s) * X ω s * pos t (pre ω t)) (by
    intro ω
    rw [pre_flipAt hst.le, pre_flipAt le_rfl, X_flipAt, if_neg hst.ne])
  rw [← h]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/- SKELETON · pnl_sum_zero   (replace `sorry` with `by`, then these steps)
  Prove milestones 1, 2 and 4 first.
  1. unfold pnl; sum over steps outside, paths inside:                                R9, R19
     Checkpoint: the goal is then `∑ y, ∑ x, pos y (pre x y) * X x y = 0`.
  2. Every inner sum is 0: apply, then intro t _:                                     R20
  3. That is milestone 4 with `G := fun ω => pos t (pre ω t)`; its hypothesis
     is milestone 1 at `t ≤ t`:                                                        R17
-/
-- BEGIN SPEC
theorem pnl_sum_zero {n : ℕ} (pos : (t : Fin n) → (Fin t → Bool) → ℤ) :
    ∑ ω, pnl pos ω = 0 :=
-- END SPEC
  by
    unfold pnl
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    exact sum_mul_X_eq_zero t (fun ω => pos t (pre ω t)) (fun ω => by rw [pre_flipAt le_rfl])

/- SKELETON · ito_isometry   (replace `sorry` with `by`, then these steps)
  Prove milestones 3 and 5 first.
  1. Swap the RIGHT side first, while it is the only double sum:                      R19
       `∑ ω, ∑ t, pos t (pre ω t) ^ 2` → `∑ y, ∑ x, pos y (pre x y) ^ 2`
  2. Unfold `pnl`, write each square as a product, expand it as a double sum:         R21, R22
  3. Swap the LEFT side's two outer sums (paths inside):                              R19
     Checkpoint: the goal is then
       `∑ y, ∑ x, ∑ j, pos y (pre x y) * X x y * (pos j (pre x j) * X x j) = ∑ x, ∑ x_1, pos x (pre x_1 x) * pos x (pre x_1 x)`.
  4. Compare term by term over `s`: apply, then intro s _:                            R18
  5. Swap again (steps outside), then keep only the term `t = s`; three goals:        R19, R23
  6. Diagonal: term by term, then regroup and use milestone 3:                        R18, R24
  7. Off-diagonal (intro t _ hts): `t < s` or `s < t`:                                 R25
       `s < t`: milestone 5;  `t < s`: milestone 5 at `t < s`, after R18 and ring
  8. `s ∉ Finset.univ` is impossible:                                                 R15, R26
-/
-- BEGIN SPEC
theorem ito_isometry {n : ℕ} (pos : (t : Fin n) → (Fin t → Bool) → ℤ) :
    ∑ ω, pnl pos ω ^ 2 = ∑ ω, ∑ t, pos t (pre ω t) ^ 2 :=
-- END SPEC
  by
    -- WHY: swap the right side first. Once both sides are double sums, `rw [Finset.sum_comm]`
    -- rewrites only the first one it finds, and a second call would swap that one back.
    rw [Finset.sum_comm]
    simp only [pnl, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm, Finset.sum_eq_single s]
    · apply Finset.sum_congr rfl
      intro ω _
      rw [mul_mul_mul_comm, X_mul_X, mul_one]
    · intro t _ hts
      rcases lt_or_gt_of_ne hts with h | h
      · rw [← cross_zero pos h]
        apply Finset.sum_congr rfl
        intro ω _
        ring
      · exact cross_zero pos h
    · intro h
      exact absurd (Finset.mem_univ s) h

/- SKELETON · lookahead_vs_causal   (replace `sorry` with `by`, then these steps)
  Uses milestone 3 and pnl_sum_zero.
  1. Split the `∧`; the first part gets its own path `ω`:                              R27
  2. First part: after milestone 3, `peekPnl ω` is a sum of `1`s over `Fin n`:          R28
  3. Second part: suppose an arbitrage exists, and take it apart:                     R29
  4. Two facts about its total PnL that cannot both hold:
       h1 : ∑ ω, pnl pos ω = 0                                    (the first spec theorem)
       h2 : 0 < ∑ ω, pnl pos ω                                                        R30
     Linear arithmetic finishes.
-/
-- BEGIN SPEC
theorem lookahead_vs_causal {n : ℕ} :
    (∀ ω : Path n, peekPnl ω = n) ∧
      ¬ ∃ pos : (t : Fin n) → (Fin t → Bool) → ℤ, (∀ ω, 0 ≤ pnl pos ω) ∧ ∃ ω, 0 < pnl pos ω :=
-- END SPEC
  by
    refine ⟨fun ω => ?_, ?_⟩
    · simp only [peekPnl, X_mul_X]
      simp
    · rintro ⟨pos, hnn, ω, hω⟩
      have h1 := pnl_sum_zero pos
      have h2 : 0 < ∑ ω, pnl pos ω :=
        Finset.sum_pos' (fun ω _ => hnn ω) ⟨ω, Finset.mem_univ _, hω⟩
      omega

end H208

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Flip coin `t`: `flipAt t` pairs up the paths, changes the sign of `X ω t`, and changes nothing a
    causal strategy sees at step `t` (or any earlier step). So the terms of `∑ ω, G ω * X ω t` cancel
    in pairs whenever `G` ignores coin `t`. For (2), the square of a sum is a double sum: the diagonal
    has `X * X = 1`; an off-diagonal term `s < t` cancels when you flip the later coin `t`.
    (3) follows from (1): a sum of non-negative numbers, one positive, is not 0.
H2. Milestone 4 is `Finset.sum_involution` (R11). (1): `Finset.sum_comm` then `Finset.sum_eq_zero`
    (R19, R20). (2): `sq` and `Finset.sum_mul_sum` (R21, R22), `Finset.sum_comm` three times, then
    `Finset.sum_eq_single s` (R23) with milestone 5 for `t ≠ s`. (3): `Finset.sum_pos'` (R30).
H3. Milestone 4: `refine Finset.sum_involution (fun ω _ => flipAt t ω) ?_ ?_ ?_ ?_`.
    (1): `unfold pnl; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro t _;
    exact sum_mul_X_eq_zero t (fun ω => pos t (pre ω t)) (fun ω => by rw [pre_flipAt le_rfl])`.
    (2): `rw [Finset.sum_comm]; simp only [pnl, sq, Finset.sum_mul_sum]; rw [Finset.sum_comm];
    apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm, Finset.sum_eq_single s]`.
-/
