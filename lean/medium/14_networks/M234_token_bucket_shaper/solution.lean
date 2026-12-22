/- M234 | A token-bucket shaper's output conforms to (b, r) | 15 min | networks, network calculus, traffic shaping, Finset.Ico sums, Nat.le_induction, strengthened invariant, ℕ subtraction, omega, mathlib [R46]
GOAL
  A token-bucket shaper limits how fast a device may send. A bucket holds at most `b` tokens (the burst size)
  and starts full. In each clock cycle the device may send one packet per token in the bucket; those tokens are
  used up, then `r` new tokens arrive (the rate), and tokens that do not fit are lost.
  `conforms`: whatever the device sends within this rule, in every window of cycles `s, s+1, …, t-1` it sends at
  most `b + r * (t - s)` packets in total. This is what "the output conforms to `(b, r)`" means.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M234

/- MODEL: time is a cycle counter `t : ℕ`, and packets and tokens are whole numbers.
  · `sent t` is the number of packets sent in cycle `t`. It is an arbitrary function: the only rule is that
    `sent t` is at most the number of tokens in the bucket. The queue in front of the shaper is not modeled.
  · `tok b r sent t` is the number of tokens in the bucket at the start of cycle `t`.
  · `Finset.Ico s t` is the set of cycles `i` with `s ≤ i` and `i < t`, so it has `t - s` elements.
  · `-` on ℕ stops at 0: `3 - 5 = 0`.
-/

-- BEGIN SPEC
-- The bucket starts full. Each cycle: pay for what was sent, add `r` tokens, and keep at most `b`.
def tok (b r : ℕ) (sent : ℕ → ℕ) : ℕ → ℕ
  | 0 => b
  | t + 1 => min b (tok b r sent t - sent t + r)
-- END SPEC

/- SKELETON · conforms
  Replace the `sorry` by `by` and indented tactics.
  Induction on `t` fails for the statement as it is: it forgets how many tokens are left. So prove a stronger
  fact `key` that counts them, and get the statement from it.
  1. The bucket never holds more than `b` tokens:                                       R1
       hb : ∀ t, tok b r sent t ≤ b
     Take `t`, then look at cycle 0 and at cycle `t + 1` separately:                    R2
       cycle 0                                                                          R3
       cycle `t + 1`                                                                    R4 → R5
  2. Take `s`, `t` and `hst : s ≤ t`. State the stronger fact: packets sent in the window, plus tokens left
     at its end, are at most the tokens at its start plus the tokens that arrived:      R1
       key : ∑ i ∈ Finset.Ico s t, sent i + tok b r sent t ≤ tok b r sent s + r * (t - s)
  3. Prove `key` by induction on `t` that starts at `s`:                                R6
       the empty window, `t = s`                                                        R7
       one more cycle:
         split the last cycle off the sum                                               R8
         unfold the new bucket level                                                    R4
         write `r * (t + 1 - s)` as `r * (t - s) + r`                                   R9 → R10
         checkpoint: ⊢ ∑ k ∈ Finset.Ico s t, sent k + sent t + min b (tok b r sent t - sent t + r) ≤
                         tok b r sent s + (r * (t - s) + r)
         add the sending rule for cycle `t`:  hsent t : sent t ≤ tok b r sent t         R11
         the rest is linear arithmetic                                                  R12
  4. Back to the statement: `key` together with `hb` for cycle `s`                      R11 → R12
-/
-- BEGIN SPEC
theorem conforms (b r : ℕ) (sent : ℕ → ℕ) (hsent : ∀ t, sent t ≤ tok b r sent t) :
    ∀ s t, s ≤ t → ∑ i ∈ Finset.Ico s t, sent i ≤ b + r * (t - s) :=
-- END SPEC
  by
    have hb : ∀ t, tok b r sent t ≤ b := by
      intro t
      cases t with
      | zero => exact le_rfl
      | succ t =>
        rw [tok]
        exact Nat.min_le_left _ _
    intro s t hst
    -- WHY: the bound alone is not inductive; the tokens left at the end must be counted too.
    have key : ∑ i ∈ Finset.Ico s t, sent i + tok b r sent t ≤ tok b r sent s + r * (t - s) := by
      induction t, hst using Nat.le_induction with
      | base => simp
      | succ t hst ih =>
        rw [Finset.sum_Ico_succ_top hst, tok, Nat.sub_add_comm hst, Nat.mul_add_one]
        -- WHY: without `hu`, the subtraction `tok b r sent t - sent t` could stop at 0.
        have hu := hsent t
        omega
    have hbs := hb s
    omega

end M234

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow the tokens. Every packet in the window used one token. That token was in the bucket at cycle `s`
    (at most `b` of them) or arrived during the window (`r` per cycle). An induction must also keep track of the
    tokens that are still in the bucket at the end.
H2. First `hb`: the level is at most `b`, by cases on the cycle (R2). Then `key` from the SKELETON, by
    `Nat.le_induction` (R6). In its step, rewrite until `omega` sees the same unknowns everywhere (R8, R4, R9, R10),
    and give it `hsent t` (R11), because without it the ℕ subtraction `tok b r sent t - sent t` may stop at 0.
H3. The step: `rw [Finset.sum_Ico_succ_top hst, tok, Nat.sub_add_comm hst, Nat.mul_add_one]`, then
    `have hu := hsent t`, then `omega`. The base case is `simp`.
    The end: `have hbs := hb s`, then `omega`.
-/
