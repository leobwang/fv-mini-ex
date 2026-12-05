/- M351 | Inventory-capped quoting keeps inventory bounded | 10-15 min | inductive event type, List.foldl, induction generalizing, cases, Int.toNat, min, omega, existential witness, mathlib
GOAL
  A market maker (MM) with signed inventory `q` (lots; `q > 0` is long) and limit `Q` posts a bid
  for `Q - q` lots and an ask for `Q + q` lots (`0` if negative), and every fill is clipped to the
  posted size. Prove that inside the band `-Q ≤ q ≤ Q` the two sizes add up to `2 * Q`, that ANY
  sequence of fills keeps the inventory in the band, that the band is tight, and that clipping is
  needed: one oversized fill takes the clipped book exactly to the edge `Q`, while the same fill
  takes the unclipped book (`runRaw`) past it.

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M351

/- MODEL: one market maker's inventory, fill by fill.
  · Quantities are integer lots. The limit `Q : ℕ`; the inventory `q : ℤ` is signed (`q > 0` long,
    `q < 0` short). Prices play no part here: this is inventory control only.
  · Sign convention: `buy n` means a counterparty hits the MM's bid for `n` lots, so the MM BUYS
    and its inventory goes UP; `sell n` means a counterparty lifts the MM's ask, so the MM SELLS
    and its inventory goes DOWN.
  · Posted sizes are skewed by inventory: bid `Q - q`, ask `Q + q`, each cut off at `0`
    (`Int.toNat`). A fill larger than the posted size is clipped to it (`min`).
  · Time is the position in the fill list. Fills are applied strictly in list order (`List.foldl`).
  · Fills are adversarial: ANY list of fills, of any sizes, is allowed.
  · `stepRaw` is the same book WITHOUT clipping, kept for comparison only.
-/

-- BEGIN SPEC
/-- One fill against the MM's quotes, with its size in lots. -/
inductive Fill where
  | buy (n : ℕ)
  | sell (n : ℕ)

/-- Posted bid size: how many more lots the MM is willing to buy. -/
def bidSize (Q : ℕ) (q : ℤ) : ℕ := ((Q : ℤ) - q).toNat

/-- Posted ask size: how many more lots the MM is willing to sell. -/
def askSize (Q : ℕ) (q : ℤ) : ℕ := ((Q : ℤ) + q).toNat

/-- Apply one fill, clipped to the posted size. -/
def step (Q : ℕ) (q : ℤ) : Fill → ℤ
  | .buy n => q + min n (bidSize Q q)
  | .sell n => q - min n (askSize Q q)

/-- Apply the fills in list order. -/
def run (Q : ℕ) (q : ℤ) (evs : List Fill) : ℤ := evs.foldl (step Q) q

/-- The same book without clipping. -/
def stepRaw (q : ℤ) : Fill → ℤ
  | .buy n => q + n
  | .sell n => q - n

/-- The unclipped book, fills in list order. -/
def runRaw (q : ℤ) (evs : List Fill) : ℤ := evs.foldl stepRaw q
-- END SPEC

/- SKELETON · total_size_constant   (replace `sorry` with `by`, then these steps)
  1. Move the two band hypotheses into the context:                                       R1
  2. Unfold the two sizes:                                                                R2
     Checkpoint: the goal is then `(↑Q - q).toNat + (↑Q + q).toNat = 2 * Q`,
     with no `bidSize` and no `askSize` left.
  3. Close it: `omega` reads `Int.toNat` and uses `h1`, `h2`:                             R3
-/
-- BEGIN SPEC
theorem total_size_constant (Q : ℕ) (q : ℤ) :
    -(Q : ℤ) ≤ q → q ≤ Q → bidSize Q q + askSize Q q = 2 * Q :=
-- END SPEC
  by
    intro h1 h2
    simp only [bidSize, askSize]
    -- WHY: `omega` treats `bidSize Q q` as an unknown until it is unfolded; after that it splits
    -- each `Int.toNat` into its two cases by itself.
    omega

/- SKELETON · inventory_bounded   (replace `sorry` with `by`, then these steps)
  1. Induction on the fill list, letting the start inventory `q` vary (the two band
     hypotheses stay in the goal, so `ih` asks for them at its own start):              R4
  2. In each case, move the two band hypotheses into the context:                        R1
  3. nil: the run of `[]` is `q` itself; the goal is the two hypotheses together:        R5
  4. cons e es ih:
     a. one fill keeps the band, as a `have`:
          hs : -(Q : ℤ) ≤ step Q q e ∧ step Q q e ≤ Q
        proof: split on the fill                                                         R6
               in each case unfold `step` and the size it uses                           R7, R2
               Checkpoint: the goal is then about `q`, the fill size, `Q`, `min` and
               `Int.toNat`, with no `step` and no `match` left. (After a plain `cases e` the
               size shows as `n✝`; `cases e with | buy n => … | sell n => …` names it `n`.)
               then `omega`                                                              R8
     b. use `ih` at the new start `step Q q e`, with the two halves of `hs`:             R9, R5
-/
-- BEGIN SPEC
theorem inventory_bounded (Q : ℕ) (q : ℤ) (evs : List Fill) :
    -(Q : ℤ) ≤ q → q ≤ Q → -(Q : ℤ) ≤ run Q q evs ∧ run Q q evs ≤ Q :=
-- END SPEC
  by
    induction evs generalizing q with
    | nil =>
      intro h1 h2
      exact ⟨h1, h2⟩
    | cons e es ih =>
      intro h1 h2
      have hs : -(Q : ℤ) ≤ step Q q e ∧ step Q q e ≤ Q := by
        -- WHY: `simp only [step]` on an unknown fill `e` leaves a `match e with …` that `omega`
        -- cannot read. After `cases e` the fill is a constructor and `step` picks its branch.
        cases e <;> simp only [step, bidSize, askSize] <;> omega
      -- WHY: `run Q q (e :: es)` unfolds to `run Q (step Q q e) es`, so `ih` at the new start fits.
      exact ih (step Q q e) hs.1 hs.2

/- SKELETON · cap_tight_and_needed   (replace `sorry` with `by`, then these steps)
  1. Split into the four claims and give the oversized fill for the `∃`:
     one buy of `Q + 1` lots:                                                           R10
  2. In each goal, unfold `run`/`runRaw`, compute the one-element fold, and unfold
     `step`/`stepRaw` and the size:                                                     R11, R7, R2
     Checkpoint: the first goal is then `0 + ↑(min Q (↑Q - 0).toNat) = ↑Q`,
     with no `run`, no `List.foldl` and no `bidSize` left; the third is
     `0 + ↑(min (Q + 1) (↑Q - 0).toNat) = ↑Q` (the clipped fill), the fourth
     `↑Q < 0 + ↑(Q + 1)` (the same fill, unclipped: `runRaw`, `stepRaw`, no size).
  3. Close each goal:                                                                   R8
-/
-- BEGIN SPEC
theorem cap_tight_and_needed (Q : ℕ) :
    run Q 0 [.buy Q] = Q ∧ run Q 0 [.sell Q] = -(Q : ℤ) ∧
      ∃ e : Fill, run Q 0 [e] = Q ∧ (Q : ℤ) < runRaw 0 [e] :=
-- END SPEC
  by
    refine ⟨?_, ?_, .buy (Q + 1), ?_, ?_⟩
    · simp only [run, List.foldl_cons, List.foldl_nil, step, bidSize]
      omega
    · simp only [run, List.foldl_cons, List.foldl_nil, step, askSize]
      omega
    -- WHY: the clipped buy of `Q + 1` gets only `min (Q + 1) Q = Q` lots: it stops at the edge.
    · simp only [run, List.foldl_cons, List.foldl_nil, step, bidSize]
      omega
    · simp only [runRaw, List.foldl_cons, List.foldl_nil, stepRaw]
      omega

end M351

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything here is linear arithmetic with `Int.toNat` and `min`, which `omega` handles (R3, R8),
    but only once the definitions are unfolded: `omega` sees `bidSize Q q` or `step Q q e` as an
    unknown number. A `step` on an unknown fill `e` unfolds to a `match`: split on `e` first (R6).
H2. Bound: `induction evs generalizing q` (R4), `intro h1 h2` (R1). In `cons`, prove that one fill
    keeps the band (R6, R7, R2, R8), then `ih` at the new start `step Q q e` closes the goal (R9):
    `run Q q (e :: es)` IS `run Q (step Q q e) es` by unfolding. Tightness: `refine` with the
    fill (R10), then `simp only` with the fold lemmas (R11) and the definitions, then `omega`.
H3. Bound, cons case: `have hs : -(Q : ℤ) ≤ step Q q e ∧ step Q q e ≤ Q := by
    cases e <;> simp only [step, bidSize, askSize] <;> omega`, then `exact ih (step Q q e) hs.1 hs.2`;
    nil case: `exact ⟨h1, h2⟩`. Tightness: `refine ⟨?_, ?_, .buy (Q + 1), ?_, ?_⟩ <;>
    simp only [run, runRaw, List.foldl_cons, List.foldl_nil, step, stepRaw, bidSize, askSize] <;>
    omega` (with `<;>` the one `simp only` serves all four goals).
-/
