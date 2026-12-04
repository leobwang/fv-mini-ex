/- H196 | Credit loop: the buffer must cover the round trip for full throughput | 1-1.5 h | credit flow control, bandwidth-delay product, shift register, structure state, recursion on cycles, induction, cases, by_cases, split_ifs, List.count, List.drop, List.range, Finset.sum_range_succ, omega, mathlib
GOAL
  A link has `B` credits and a reliable, synchronous credit-return delay of `L ≥ 1` cycles;
  `run B L t` is the state after `t` cycles and `sent B L t` a send at cycle `t` (MODEL below).
  Prove: credits + credits in the pipe = `B`; any `L + 1` consecutive cycles hold ≤ `B` sends;
  it sends every cycle iff `L + 1 ≤ B`.
BANNED: try?, grind

GUIDE
  Entries R1–R30: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H196

/- MODEL: InfiniBand/PCIe link-level credit flow control, reduced to this subset.
  · One sender, one receiver, one virtual channel, one credit per receiver buffer slot, `B`
    credits in all. The state is the sender's `credits : ℕ` and the credit wire `pipe`.
  · Links: the data wire, the receiver's drain and the credit wire back are folded into one
    delay line of `L` slots, reliable and synchronous: every cycle takes one time unit and moves
    every slot one place towards the sender. No crashes, no losses.
  · Each cycle, in this order: the sender is SATURATED (it always has a flit to send) and SPENDS a
    credit iff it has one; the credit at the head of the pipe RETURNS to `credits`; the pipe
    SHIFTS, and the new tail slot carries the credit just spent (`true`) or nothing (`false`).
  · Any number `t` of cycles, from `B` credits and an empty pipe (`L` slots `false`).
  · The only freedom is `B` and `L`: the run is deterministic.
-/

-- BEGIN SPEC
structure CL where
  credits : ℕ
  pipe : List Bool

def step (s : CL) : CL where
  credits := s.credits - (if 0 < s.credits then 1 else 0) + (if s.pipe.headD false then 1 else 0)
  pipe := s.pipe.tail ++ [decide (0 < s.credits)]

def run (B L : ℕ) : ℕ → CL
  | 0 => ⟨B, List.replicate L false⟩
  | t + 1 => step (run B L t)

-- The sender sends a flit at cycle `t` iff it holds a credit then.
def sent (B L t : ℕ) : Bool := decide (0 < (run B L t).credits)
-- END SPEC

/- SKELETON · pipe_length   (milestone 1: used by pipe_shift, pipe_window and full_throughput_iff)
  The pipe always has `L` slots: each cycle drops one slot and appends one.
  1. Induction on the number of cycles t:                                                  R1
  2. t = 0: unfold `run` at 0; `simp` knows the length of `List.replicate`:                 R2
  3. t + 1: unfold `run` at t + 1 and `step`, give `simp` the induction hypothesis:     R2, R3
     checkpoint   ih : (run B L t).pipe.length = L ⊢ L - 1 + 1 = L
  4. ℕ subtraction is truncated, so this needs `hL : 0 < L`:                                R4
-/
-- MILESTONE (optional: change or delete)
theorem pipe_length (B L t : ℕ) (hL : 0 < L) : (run B L t).pipe.length = L := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    simp [run, step, ih]
    -- WHY: `L - 1 + 1 = L` is false for L = 0 (ℕ subtraction stops at 0); omega needs `hL`.
    omega

/- SKELETON · count_head_tail   (milestone 2: used by credits_conserved)
  The count of credits in a list is its head bit plus the count in its tail. It holds for the
  empty list too, since `headD false` and `tail` both treat it as "no credit".
  1. Split the list into `[]` and `b :: l`:                                                 R5
  2. `[]`: both sides compute to 0:                                                        rfl
  3. `b :: l`: split the head bit into `false` and `true`:                                  R6
     each goal: `simp` evaluates `count`, `headD` and `tail` on `b :: l` (R7); if
     `simp` leaves an equation, close it:                                                   R4
-/
-- MILESTONE (optional: change or delete)
theorem count_head_tail (l : List Bool) :
    l.count true = (if l.headD false then 1 else 0) + l.tail.count true := by
  cases l with
  | nil => rfl
  | cons b l =>
    cases b
    · simp
    · simp
      omega

/- SKELETON · credits_conserved
  In this theorem and the two spec theorems below, `:=` ends the spec and the hole is the
  `sorry` on the line after `-- END SPEC`: replace it with `by` and indented tactics (the
  milestones already start with `:= by`). Without `by`, Lean reads the first tactic as a term:
  `induction t with` gives "Unknown identifier `induction`".
  Each of the `B` credits is at the sender or in exactly one pipe slot.
  1. Induction on t:                                                                       R1
  2. t = 0: unfold `run`; an all-`false` pipe holds no credit:                          R2, R8
  3. t + 1: rewrite the induction hypothesis with milestone 2, so it talks about the
     head bit and the tail of the old pipe:                                    rw [count_head_tail] at ih
  4. Unfold `run` at t + 1 and `step`, read off the two fields of the new state, and
     split the count of `tail ++ [bit]`:                                              R2, R9, R10
     checkpoint   ⊢ (((run B L t).credits - if 0 < (run B L t).credits then 1 else 0) +
                        if (run B L t).pipe.headD false = true then 1 else 0) +
                      (List.count true (run B L t).pipe.tail +
                        List.count true [decide (0 < (run B L t).credits)]) = B
  5. Did the sender hold a credit? One goal for each answer:                              R11
  6. In each goal, simplify with that answer in the hypothesis AND the goal, then close
     the arithmetic:                                                                  R12, R4
-/
-- BEGIN SPEC
theorem credits_conserved (B L t : ℕ) :
    (run B L t).credits + (run B L t).pipe.count true = B :=
-- END SPEC
  by
    induction t with
    | zero => simp [run, List.count_replicate]
    | succ t ih =>
      rw [count_head_tail] at ih
      rw [run, step]
      dsimp only
      rw [List.count_append]
      by_cases hc : 0 < (run B L t).credits
      -- WHY: `simp` rewrites `headD false` to `head?.getD false`; simplifying `ih` as well keeps
      -- the head bit the same atom on both sides, or omega cannot match them.
      · simp [hc] at ih ⊢
        omega
      · simp [hc] at ih ⊢
        omega

/- SKELETON · pipe_shift   (milestone 3: used by pipe_window)
  After k ≤ L more cycles, the pipe has dropped k old slots and appended the k new send
  bits, oldest first. This is the general form you need: induction on t for `pipe_window`
  (k = L) alone gets stuck at its base case t = 0, which is itself an L-cycle shift from the
  empty pipe.
  1. Induction on k. `hk` mentions k, so the induction hypothesis comes with it as a
     premise:                                                                             R13
     checkpoint   ih : k ≤ L → (run B L (t + k)).pipe = List.drop k (run B L t).pipe ++
                         List.map (fun u => sent B L (t + u)) (List.range k), hk : k + 1 ≤ L
  2. k = 0: both sides reduce to the old pipe:                                            simp
  3. k + 1: regroup `t + (k + 1)` so that `run` unfolds at a successor, unfold `run`
     and `step`, read off the `pipe` field:                                         R14, R2, R9
  4. Use the induction hypothesis, giving it `k ≤ L`:                                     R15
  5. The `tail` of `old ++ new` is `old.tail ++ new` when `old` is nonempty; the
     rewrite leaves "nonempty" as a second goal:                                          R16
  6. Main goal: `tail` of a `drop`, `range (k + 1)`, `map` over `++`, then regroup
     `++`; the two sides agree after unfolding `sent`:                         R17 → R20, rfl
  7. Side goal `List.drop k (run B L t).pipe ≠ []`: milestone 1 for the length, then
     close the arithmetic:                                                            R21, R4
-/
-- MILESTONE (optional: change or delete)
theorem pipe_shift (B L t k : ℕ) (hL : 0 < L) (hk : k ≤ L) :
    (run B L (t + k)).pipe =
      (run B L t).pipe.drop k ++ (List.range k).map (fun u => sent B L (t + u)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, run, step]
    dsimp only
    rw [ih (by omega), List.tail_append_of_ne_nil]
    · rw [List.tail_drop, List.range_succ, List.map_append, List.append_assoc]
      rfl
    -- WHY: for k = L the old part is empty and `tail` would eat a send bit instead; the
    -- side goal is where `hk` and milestone 1 are needed.
    · simp [pipe_length B L t hL]
      omega

/- SKELETON · pipe_window   (milestone 4: used by sends_le_in_round_trip)
  After L cycles every old slot has left: the pipe is exactly the last L send bits.
  1. Milestone 3 with k = L (`le_rfl : L ≤ L`):                      rw [pipe_shift …], R23
  2. Dropping at least the whole list leaves `[]`; the length bound comes from
     milestone 1, turned from `=` into `≤`:                                         R22, R23
  3. `[] ++ l = l`; the rewrite closes the goal:                                rw [List.nil_append]
-/
-- MILESTONE (optional: change or delete)
theorem pipe_window (B L t : ℕ) (hL : 0 < L) :
    (run B L (t + L)).pipe = (List.range L).map (fun u => sent B L (t + u)) := by
  rw [pipe_shift B L t L hL le_rfl, List.drop_of_length_le (pipe_length B L t hL).le,
    List.nil_append]

/- SKELETON · count_map_range   (milestone 5: used by sends_le_in_round_trip)
  Counting `true` in the list of the first k bits is the same as summing their 0/1
  indicators.
  1. Induction on k; k = 0 computes to 0 = 0:                                         R1, rfl
  2. k + 1: split off the last index on both sides: `range (k + 1)`, `map` over `++`,
     `count` over `++`, the induction hypothesis, the last term of the sum:   R18, R19, R10, R24
     checkpoint   ⊢ (∑ u ∈ Finset.range k, if f u = true then 1 else 0) +
                      List.count true (List.map f [k]) =
                    (∑ x ∈ Finset.range k, if f x = true then 1 else 0) + if f k = true then 1 else 0
  3. The count of a one-element list:                                                     R25
-/
-- MILESTONE (optional: change or delete)
theorem count_map_range (f : ℕ → Bool) (k : ℕ) :
    ((List.range k).map f).count true = ∑ u ∈ Finset.range k, if f u then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.sum_range_succ]
    simp [List.count_singleton]

/- SKELETON · sends_le_in_round_trip
  Prove milestones 4 and 5 first. (Start the proof with `by` after `-- END SPEC`.)
  The sends at cycles t, …, t + L − 1 are still in the pipe at cycle t + L, so conservation
  there bounds them by B − credits; the send at cycle t + L costs one of those credits.
  1. Conservation at cycle t + L:                                    have hc := credits_conserved …
  2. In `hc`, replace the pipe by the window (milestone 4) and the count by the sum
     (milestone 5):                                                                        R26
     checkpoint   hc : ((run B L (t + L)).credits +
                           ∑ u ∈ Finset.range L, if sent B L (t + u) = true then 1 else 0) = B
  3. Split the last cycle off the goal's sum:                                             R24
  4. A send costs a credit: prove
       h1 : (if sent B L (t + L) then 1 else 0) ≤ (run B L (t + L)).credits
     by unfolding `sent` (R27) and splitting the `if` (R28), then R4 in each goal.
  5. Close the arithmetic: the sums and the `if` are atoms that match between
     `hc`, `h1` and the goal:                                                               R4
-/
-- BEGIN SPEC
theorem sends_le_in_round_trip (B L t : ℕ) (hL : 0 < L) :
    ∑ u ∈ Finset.range (L + 1), (if sent B L (t + u) then 1 else 0) ≤ B :=
-- END SPEC
  by
    have hc := credits_conserved B L (t + L)
    rw [pipe_window B L t hL, count_map_range] at hc
    rw [Finset.sum_range_succ]
    have h1 : (if sent B L (t + L) then 1 else 0) ≤ (run B L (t + L)).credits := by
      simp only [sent, decide_eq_true_eq]
      split_ifs <;> omega
    omega

/- SKELETON · full_throughput_iff
  Prove milestone 1 and sends_le_in_round_trip first. (Start the proof with `by` after
  `-- END SPEC`.)
  1. Split the `↔` into its two directions:                                               R29
  2. (→) Assume the sender sends at every cycle, take the window bound at t = 0, and
     simplify it with that assumption: every indicator is 1, and `simp` counts them:  have, R12
     checkpoint   this : L < B ⊢ L + 1 ≤ B
     On ℕ, `L < B` is `L + 1 ≤ B` by definition, so `exact this` closes it.
  3. (←) Introduce `L + 1 ≤ B` and the cycle t. Conservation at t, the count of credits
     in the pipe is at most its length, and that length is L (milestone 1):
                                                                        have, R30, R26
     then unfold `sent` and close the arithmetic:                                    R27, R4
-/
-- BEGIN SPEC
theorem full_throughput_iff (B L : ℕ) (hL : 0 < L) : (∀ t, sent B L t = true) ↔ L + 1 ≤ B :=
-- END SPEC
  by
    constructor
    · intro h
      have := sends_le_in_round_trip B L 0 hL
      simp [h] at this
      exact this
    · intro hB t
      have hc := credits_conserved B L t
      have hl := List.count_le_length (a := true) (l := (run B L t).pipe)
      rw [pipe_length B L t hL] at hl
      simp only [sent, decide_eq_true_eq]
      omega

end H196

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three facts about the pipe carry everything: it always has L slots; credits + its count of
    `true` is B; and after L cycles it is exactly the last L send bits. The window bound is
    conservation at cycle t + L plus one more send, which needs a credit. The ↔ is the window
    bound at t = 0 one way, and conservation with count ≤ length = L the other.
H2. Every induction is on the cycle count (`t` or `k`), never on the list. Conservation:
    `rw [count_head_tail] at ih`, unfold, `by_cases hc : 0 < (run B L t).credits`, then
    `simp [hc] at ih ⊢` (R12: `simp` must rewrite `headD` in `ih` too) and `omega`.
    pipe_shift: the induction hypothesis needs `k ≤ L`, and the step needs
    `List.tail_append_of_ne_nil` (R16) with the side goal from milestone 1.
H3. pipe_shift, case k + 1:
      rw [← Nat.add_assoc, run, step]; dsimp only
      rw [ih (by omega), List.tail_append_of_ne_nil]
      · rw [List.tail_drop, List.range_succ, List.map_append, List.append_assoc]; rfl
      · simp [pipe_length B L t hL]; omega
    sends_le_in_round_trip:
      have hc := credits_conserved B L (t + L)
      rw [pipe_window B L t hL, count_map_range] at hc
      rw [Finset.sum_range_succ]
      have h1 : (if sent B L (t + L) then 1 else 0) ≤ (run B L (t + L)).credits := by
        simp only [sent, decide_eq_true_eq]; split_ifs <;> omega
      omega
-/
