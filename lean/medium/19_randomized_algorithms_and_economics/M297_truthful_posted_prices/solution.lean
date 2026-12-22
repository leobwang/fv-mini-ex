/- M297 | Truthful payments are threshold prices | 15-20 min | mechanism design, Myerson payment, DecidablePred argument, split_ifs at, choosing instances of a ∀ hypothesis, by_contra, linarith, mathlib
GOAL
  One bidder, one item. The bidder's value for the item is `v : ℝ`, and he reports a bid `b : ℝ`. A
  mechanism is an allocation rule `x : ℝ → Prop` (`x b`: does the bid `b` win?) and a payment rule
  `pay : ℝ → ℝ` (`pay b`: what a winning bid `b` pays). His utility `util x pay v b` is `v - pay b`
  if `b` wins and `0` if it loses. The mechanism is `Truthful` if no bid `b` ever earns more than
  bidding `v`. Fix a threshold `θ : ℝ` and let a bid win exactly when `θ ≤ b`. Prove that charging
  winners `θ` is truthful, and that every truthful payment rule charges every winning bid exactly `θ`.
BANNED: grind, try?

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M297

-- BEGIN SPEC
-- Utility of a bidder with value `v` who bids `b`. `[DecidablePred x]` lets `if` test `x b`.
def util (x : ℝ → Prop) [DecidablePred x] (pay : ℝ → ℝ) (v b : ℝ) : ℝ :=
  if x b then v - pay b else 0

-- Whatever the value `v`, no bid `b` earns more than bidding `v` itself.
def Truthful (x : ℝ → Prop) [DecidablePred x] (pay : ℝ → ℝ) : Prop :=
  ∀ v b, util x pay v b ≤ util x pay v v
-- END SPEC

/- SKELETON · threshold_truthful
  1. Fix the value and the bid:                                              R1
  2. Replace `util` by its body, one `if` on each side of `≤`:               R2
       ⊢ (if θ ≤ b then v - θ else 0) ≤ if θ ≤ v then v - θ else 0
  3. Split both `if`s (four goals):                                          R3
  4. Every goal is linear arithmetic:                                        R4 on all goals (`<;>`)
-/
-- BEGIN SPEC
theorem threshold_truthful (θ : ℝ) : Truthful (fun b => θ ≤ b) (fun _ => θ) :=
-- END SPEC
  by
    intro v b
    simp only [util]
    split_ifs <;> linarith

/- SKELETON · only_threshold
  `h` is a `∀` over values and bids: each step below picks one pair (value, bid) and reads off an
  inequality about `pay`. Prove three facts with `have`, then combine them.
  1. same : ∀ a b, θ ≤ a → θ ≤ b → pay a ≤ pay b
     For which bidder is `a` the truthful bid, so that `h` says he does not
     gain by bidding `b`? Use `h` for him:                                   R1, R5
     Unfold; both conditions are known to be true, so remove both `if`s:     R6 → R8 → R4
       after R6   h1 : (if θ ≤ b then a - pay b else 0) ≤ if θ ≤ a then a - pay a else 0
  2. low : pay θ ≤ θ
     A bidder with value `θ` must not prefer to lose. Pick a losing bid:     R5 → R6 → R7 → R4
  3. high : θ ≤ pay θ
     Optional: suppose not, to see which value to look for. `linarith`
     negates the goal by itself, so the proof also works without this:       R9
       hc : ¬θ ≤ pay θ ⊢ False
     If `pay θ < θ`, some bidder who should lose gains by bidding `θ`.
     Pick his value:                                                         R5 → R6 → R7 → R4
  4. Fix the bid `b` of the goal, use `same` in both directions between `b`
     and `θ`, and combine with `low` and `high`:                             R1, R5, R10 → R4
-/
-- BEGIN SPEC
theorem only_threshold (θ : ℝ) (pay : ℝ → ℝ) (h : Truthful (fun b => θ ≤ b) pay) :
    ∀ b, θ ≤ b → pay b = θ :=
-- END SPEC
  by
    -- Two winning bids cost the same: a bidder with value `a` must not prefer to bid `b`.
    have same : ∀ a b, θ ≤ a → θ ≤ b → pay a ≤ pay b := by
      intro a b ha hb
      have h1 := h a b
      simp only [util] at h1
      rw [if_pos hb, if_pos ha] at h1
      linarith
    have low : pay θ ≤ θ := by
      have h1 := h θ (θ - 1)
      simp only [util] at h1
      split_ifs at h1 <;> linarith
    have high : θ ≤ pay θ := by
      by_contra hc -- optional: `linarith` negates the goal by itself
      -- WHY: the value must be below `θ` (truth loses) and above `pay θ` (the lie gains).
      have h1 := h ((pay θ + θ) / 2) θ
      simp only [util] at h1
      split_ifs at h1 <;> linarith
    intro b hb
    have h1 := same b θ hb le_rfl
    have h2 := same θ b le_rfl hb
    linarith

end M297

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The first theorem is a case split: does `b` win, does `v` win? For the second, think of who would
    lie. If two winning bids had different prices, a winner would report the cheaper one. If the price
    were above `θ`, the bidder with value `θ` would rather lose. If it were below `θ`, a bidder worth
    slightly less than `θ` would rather win.
H2. Each fact is one use of `h` (R5), `simp only [util] at h1` (R6), then R7 or R8, then R4. `same` uses
    `h a b`: value `a`, bid `b`. `low` uses value `θ` and any bid below `θ`. `high` uses a
    value strictly between `pay θ` and `θ`, with the bid `θ`. Starting it with `by_contra hc` (R9) is
    optional: it puts `pay θ < θ` in view, and `linarith` would assume that by itself.
H3. `low`: `have h1 := h θ (θ - 1)`, then `simp only [util] at h1`, then `split_ifs at h1 <;> linarith`.
    `high`: the same three lines with `h ((pay θ + θ) / 2) θ`, after `by_contra hc` if you like.
    End: `intro b hb`, `have h1 := same b θ hb le_rfl`, `have h2 := same θ b le_rfl hb`, `linarith`.
-/
