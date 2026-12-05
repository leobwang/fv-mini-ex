/- M350 | Call-auction volume peaks at the crossing tick or the next one | 15-20 min | List.filter, List.map, List.sum, induction, by_cases, omega, Antitone, Monotone, min, max, mathlib
GOAL
  A call auction collects limit orders, then makes every trade at ONE price `p` (an integer tick).
  A bid (buy order) with limit `L` and size `qty` lots buys at any `p ≤ L`; an ask (sell order) with
  limit `L` sells at any `p ≥ L`. `demand bids p` is the total size of the bids willing to buy at
  `p`, `supply asks p` that of the asks willing to sell, and `volume bids asks p`, the smaller of
  the two, is the most that can trade at `p`. Prove that demand falls and supply rises as `p` goes
  up, and that at a crossing tick `p` (supply ≤ demand at `p`, demand ≤ supply at `p + 1`) no price
  trades more than the better of `p` and `p + 1`. (Either of the two can be the better one: `p`
  alone is not always the peak.)

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M350

/- MODEL: one call auction, one clearing price.
  · Prices are integer ticks (`ℤ`) and sizes integer lots (`ℕ`). No floats.
  · A bid with limit `L` is willing to buy at every price `p ≤ L`; an ask with limit `L` is willing to
    sell at every price `p ≥ L`. Both ends are inclusive.
  · Every trade of the auction happens at the same price `p`. At `p` at most `demand bids p` lots are
    wanted and at most `supply asks p` lots are offered, so `volume bids asks p` (their `min`) is the
    largest quantity that can change hands at `p`.
  · The order of the lists does not matter here (only sums appear). Who gets filled at `p` is the
    allocation problem of H207 (the uncross), not this one.
  · No profitability claim: the theorems compare volumes only.
-/

-- BEGIN SPEC
/-- A limit order: its limit price in ticks and its size in lots. -/
structure Order where
  limit : ℤ
  qty : ℕ

/-- Total size of the bids willing to buy at `p` (limit at least `p`). -/
def demand (bids : List Order) (p : ℤ) : ℕ :=
  ((bids.filter (fun o => decide (p ≤ o.limit))).map Order.qty).sum

/-- Total size of the asks willing to sell at `p` (limit at most `p`). -/
def supply (asks : List Order) (p : ℤ) : ℕ :=
  ((asks.filter (fun o => decide (o.limit ≤ p))).map Order.qty).sum

/-- The volume that can trade at the single price `p`. -/
def volume (bids asks : List Order) (p : ℤ) : ℕ :=
  min (demand bids p) (supply asks p)
-- END SPEC

/- SKELETON · demand_antitone   (replace `sorry` with `by`, then these steps)
  1. Open `Antitone`: name the two ticks and their order:                                R1
     Checkpoint: the goal is `demand bids q ≤ demand bids p` with `hpq : p ≤ q`.
  2. Induction on `bids` (the ticks stay fixed):                                         R3
  3. nil: unfold `demand`, the empty list sums to `0`:                                   R4
  4. cons o os ih:
     a. unfold `demand` and one filter step, in `ih` AND in the goal:                    R5
        Checkpoint: the goal has two `if decide (… ≤ o.limit) = true then … else …`
        and `ih` is about the same two sums over `os`.
     b. split on whether `o` is willing at `p`, and (in both goals) at `q`:              R6
     c. in each of the four goals, let `simp` decide both `if`s using the two new
        hypotheses and evaluate `map`/`sum` on `o :: …`:                                 R7, R8
        Checkpoint: the goal is then a linear inequality between sums over `os`
        (plus `o.qty`) with no `if` left.
     d. finish each from `ih`, `hpq` and the two case hypotheses:                         R9
-/
-- BEGIN SPEC
theorem demand_antitone (bids : List Order) : Antitone (demand bids) :=
-- END SPEC
  by
    intro p q hpq
    induction bids with
    | nil => simp [demand]
    | cons o os ih =>
      -- WHY: unfold `demand` in `ih` too. Otherwise `ih` speaks about `demand os q` while the goal
      -- speaks about the unfolded sums, and `omega` treats them as different atoms.
      simp only [demand, List.filter_cons] at ih ⊢
      -- WHY: the case "willing at `q` but not at `p`" is impossible (`p ≤ q ≤ o.limit`);
      -- `omega` closes it from the contradictory hypotheses.
      by_cases hp : p ≤ o.limit <;> by_cases hq : q ≤ o.limit <;> simp [hp, hq] <;> omega

/- SKELETON · supply_monotone   (replace `sorry` with `by`, then these steps)
  1. Open `Monotone`:                                                                    R2
     Checkpoint: the goal is `supply asks p ≤ supply asks q` with `hpq : p ≤ q`.
  2. The same induction as `demand_antitone`, with `supply` and the test `o.limit ≤ _`:  R3 → R9
-/
-- BEGIN SPEC
theorem supply_monotone (asks : List Order) : Monotone (supply asks) :=
-- END SPEC
  by
    intro p q hpq
    induction asks with
    | nil => simp [supply]
    | cons o os ih =>
      simp only [supply, List.filter_cons] at ih ⊢
      by_cases hp : o.limit ≤ p <;> by_cases hq : o.limit ≤ q <;> simp [hp, hq] <;> omega

/- SKELETON · crossing_tick_max   (replace `sorry` with `by`, then these steps)
  1. `intro p'`, then split on `p' ≤ p` or `p < p'`:                                     R10
  2. p' ≤ p: supply rises, so
          h3 : supply asks p' ≤ supply asks p          from `supply_monotone`            R11
     unfold `volume` (both `min`s appear), then finish with `h1`, `h3`:                   R12, R13
  3. p < p': over `ℤ` that is `p + 1 ≤ p'`, and demand falls, so
          h3 : demand bids p' ≤ demand bids (p + 1)    from `demand_antitone`            R11
     unfold `volume`, then finish with `h2`, `h3`:                                        R12, R13
     Checkpoint (either case): before the last step the goal reads
     `min (demand bids p') (supply asks p') ≤ max (min …) (min …)` with no `volume` left.
-/
-- BEGIN SPEC
theorem crossing_tick_max (bids asks : List Order) (p : ℤ)
    (h1 : supply asks p ≤ demand bids p) (h2 : demand bids (p + 1) ≤ supply asks (p + 1)) :
    ∀ p', volume bids asks p' ≤ max (volume bids asks p) (volume bids asks (p + 1)) :=
-- END SPEC
  by
    intro p'
    rcases le_or_gt p' p with h | h
    · have h3 : supply asks p' ≤ supply asks p := supply_monotone asks h
      simp only [volume]
      omega
    · -- WHY: `demand_antitone bids` needs `p + 1 ≤ p'`, proved in place from `h : p < p'`. The
      -- stated type of `h3` is what tells `omega` which ticks that inequality is about.
      have h3 : demand bids p' ≤ demand bids (p + 1) := demand_antitone bids (by omega)
      simp only [volume]
      omega

end M350

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Demand at a tick is a sum over the bids that pass a test; going from `p` up to `q` can only make
    the test harder. Prove it order by order (induction on the list), and for each order ask
    whether it passes at `p` and whether it passes at `q`: four cases, one impossible.
H2. Unfold `demand` and `List.filter_cons` in `ih` and the goal together (R5), so `omega` (R9) sees
    the same sums in both. For the crossing tick: left of `p`, the volume is at most the supply,
    which is at most `supply asks p = volume bids asks p` (by `h1`); right of `p`, the volume is at
    most the demand, at most `demand bids (p + 1) = volume bids asks (p + 1)` (by `h2`).
H3. cons case: `simp only [demand, List.filter_cons] at ih ⊢`, then
    `by_cases hp : p ≤ o.limit <;> by_cases hq : q ≤ o.limit <;> simp [hp, hq] <;> omega`.
    Crossing: `intro p'; rcases le_or_gt p' p with h | h`; in the first case
    `have h3 : supply asks p' ≤ supply asks p := supply_monotone asks h`, in the second
    `have h3 : demand bids p' ≤ demand bids (p + 1) := demand_antitone bids (by omega)`;
    each closes with `simp only [volume]` and `omega`.
-/
