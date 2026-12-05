/- H205 | FIFO vs average-cost lots: same total PnL, different realized PnL | 1-2 h | lot accounting, FIFO queue with partial lots, average cost over ℚ, inductive Trade, cases, List.foldl, induction generalizing, by_cases, if_pos/if_neg, omega, ℕ subtraction casts, push_cast, mul_div_cancel₀, linarith, decide, norm_num, mathlib [R60]
GOAL
  A long-only trader books trades `buy n px` / `sell n px` (n lots at px ticks; a sell is clipped to
  the position) two ways. FIFO keeps the open lots as a queue of lots (q, p) (q units bought at
  price p), oldest first, and a sell at px realizes `q * (px - p)` on each piece it takes from the
  front. Average cost keeps the position `pos` and its mean price `avg : ℚ`, and a sell of k at px
  realizes `k * (px - avg)`. Each also keeps its cash. Prove, for every trade list and mark `m`:
  (1) both books hold the same position and the same cash; (2) FIFO's realized + unrealized PnL is
  `cash + pos * m`; (3) so is average cost's; hence (4) total PnL agrees, while on
  `[buy 1 10, buy 1 20, sell 1 30]` FIFO realizes 20 and average cost 15.

GUIDE
  Entries R1–R31: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H205

/- MODEL: one trader, two bookkeeping methods, trade by trade.
  · Prices are integer ticks (`ℤ`); quantities are integer lots (`ℕ`, unsigned: the constructor says
    buy or sell). The average price is in `ℚ`, since it divides. No floats.
  · Sign convention: a buy of `n` at `px` changes cash by `-n * px` and the position by `+n`; a sell
    of `k` changes cash by `+k * px` and the position by `-k`.
  · Long only: a sell of `n` lots sells `k = min n pos`, the position it can cover. No short lots.
  · FIFO lots: a `List (ℕ × ℤ)` of (qty, px), OLDEST FIRST. A buy appends at the tail; a sell takes
    lots from the head, splitting the last one if it needs only part of it.
  · Time is the position in the trade list. Trades are applied strictly in list order
    (`List.foldl`), from an empty book with zero cash. Any trade list is allowed.
  · The mark `m` (ticks) values the open position. FIFO's unrealized PnL is `∑ q * (m - p)` over
    the open lots; average cost's is `pos * (m - avg)`.
  · Lean's `x / 0 = 0`: a buy of 0 lots into a flat book sets `avg` to 0. At `pos = 0` the value
    of `avg` plays no role.
-/

-- BEGIN SPEC
/-- A trade: `n` lots at price `px` ticks. -/
inductive Trade where
  | buy (n : ℕ) (px : ℤ)
  | sell (n : ℕ) (px : ℤ)

/-- Total quantity of a list of lots (qty, px). -/
def qtyOf : List (ℕ × ℤ) → ℕ
  | [] => 0
  | l :: ls => l.1 + qtyOf ls

/-- Cost basis of a list of lots: `∑ q * p`. -/
def costOf : List (ℕ × ℤ) → ℤ
  | [] => 0
  | l :: ls => l.1 * l.2 + costOf ls

/-- Unrealized PnL of a list of lots at mark `m`: `∑ q * (m - p)`. -/
def unrealized (m : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | l :: ls => l.1 * (m - l.2) + unrealized m ls

/-- Sell `k` lots at `px` from the head of the queue. Returns the remaining lots and the realized
  PnL `∑ q * (px - p)` over the pieces taken. A lot bigger than what is left to sell is split. -/
def consume (px : ℤ) : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ) × ℤ
  | _, [] => ([], 0)
  | k, l :: ls =>
      if k < l.1 then ((l.1 - k, l.2) :: ls, k * (px - l.2))
      else ((consume px (k - l.1) ls).1, l.1 * (px - l.2) + (consume px (k - l.1) ls).2)

/-- The FIFO book: open lots (oldest first), realized PnL, cash. -/
structure Fifo where
  lots : List (ℕ × ℤ)
  realized : ℤ
  cash : ℤ

/-- One FIFO step. A sell is clipped to the position `qtyOf s.lots`. -/
def fifoStep (s : Fifo) : Trade → Fifo
  | .buy n px => ⟨s.lots ++ [(n, px)], s.realized, s.cash - n * px⟩
  | .sell n px =>
      ⟨(consume px (min n (qtyOf s.lots)) s.lots).1,
        s.realized + (consume px (min n (qtyOf s.lots)) s.lots).2,
        s.cash + (min n (qtyOf s.lots) : ℕ) * px⟩

/-- The FIFO book after a trade list, from an empty book. -/
def runFifo (ts : List Trade) : Fifo := ts.foldl fifoStep ⟨[], 0, 0⟩

/-- The average-cost book: position, average price, realized PnL, cash. -/
structure Avg where
  pos : ℕ
  avg : ℚ
  realized : ℚ
  cash : ℤ

/-- One average-cost step. A buy re-averages; a sell is clipped to `pos` and keeps `avg`. -/
def avgStep (s : Avg) : Trade → Avg
  | .buy n px => ⟨s.pos + n, (s.pos * s.avg + n * px) / (s.pos + n), s.realized, s.cash - n * px⟩
  | .sell n px =>
      ⟨s.pos - min n s.pos, s.avg, s.realized + (min n s.pos : ℕ) * (px - s.avg),
        s.cash + (min n s.pos : ℕ) * px⟩

/-- The average-cost book after a trade list, from an empty book. -/
def runAvg (ts : List Trade) : Avg := ts.foldl avgStep ⟨0, 0, 0, 0⟩

/-- Total PnL at mark `m`: realized plus unrealized. -/
def fifoPnl (m : ℤ) (s : Fifo) : ℤ := s.realized + unrealized m s.lots

/-- Total PnL at mark `m`: realized plus unrealized. -/
def avgPnl (m : ℤ) (s : Avg) : ℚ := s.realized + s.pos * (m - s.avg)

/-- Buy 1 at 10, buy 1 at 20, sell 1 at 30. -/
def demo : List Trade := [.buy 1 10, .buy 1 20, .sell 1 30]
-- END SPEC

/- SKELETON · sums_append   (milestone 1; replace `sorry` with `by`, then these steps)
  1. Induction on ls (ls' stays fixed)                                              R4 without generalizing
  2. nil: `[] ++ ls'` and the sums at `[]` are automatic                            simp [qtyOf, costOf]
  3. cons l ls ih: split ih into its two equations                                  R3
  4. Bring the head out of the append, unfold both sums one step and rewrite
     with the two ih equations, in one `simp only`                                  R1, R2
     Checkpoint: the goal is then
       l.1 + (qtyOf ls + qtyOf ls') = l.1 + qtyOf ls + qtyOf ls' ∧ … (the same for costOf)
  5. `constructor`, then `ring` in each goal
-/
-- MILESTONE (optional: change or delete)
-- Both lot sums split over an append (a buy appends a lot at the tail).
theorem sums_append (ls ls' : List (ℕ × ℤ)) :
    qtyOf (ls ++ ls') = qtyOf ls + qtyOf ls' ∧ costOf (ls ++ ls') = costOf ls + costOf ls' :=
  by
    induction ls with
    | nil => simp [qtyOf, costOf]
    | cons l ls ih =>
      obtain ⟨hq, hc⟩ := ih
      simp only [List.cons_append, qtyOf, costOf, hq, hc]
      constructor
      · ring
      · ring

/- SKELETON · consume_spec   (milestone 2; replace `sorry` with `by`, then these steps)
  1. Induction on lots, generalizing k: the recursive call sells `k - l.1`          R4
  2. nil: unfold `qtyOf []` in h (so h : k ≤ 0); `simp` with consume, qtyOf, costOf
     leaves `k = 0 ∧ (k = 0 ∨ px = 0)`; finish                                     R5, R6
  3. cons l ls ih: unfold `qtyOf (l :: ls)` in h                                    R5
  4. Split on whether the head lot is bigger than k                                 R7
  5. k < l.1 (split the lot): `simp only` with consume, the `if` lemma, qtyOf,
     costOf                                                                         R8
     qty: ℕ arithmetic                                                              R6
     cost: move the cast of `l.1 - k` apart (it does not truncate: `hk.le`
     turns `hk : k < l.1` into `k ≤ l.1`), then `ring`                              R10
  6. ¬ k < l.1 (take the whole lot, recurse): the same `simp only`, other branch    R9
     Checkpoint: the goal is then a conjunction about `consume px (k - l.1) ls`
     with no `if` left.
     ih at `k - l.1` (its hypothesis `k - l.1 ≤ qtyOf ls` by R6), split           R11
     qty: R6.  cost: move the cast of `k - l.1` apart in ih's half (`at hc`),
     then the goal is a sum of hc and constants                                    R10, R12
-/
-- MILESTONE (optional: change or delete)
-- Selling k ≤ position from the queue: k lots leave, and realized + old cost = k * px + new cost.
theorem consume_spec (px : ℤ) (k : ℕ) (lots : List (ℕ × ℤ)) (h : k ≤ qtyOf lots) :
    qtyOf (consume px k lots).1 + k = qtyOf lots ∧
      (consume px k lots).2 + costOf lots = k * px + costOf (consume px k lots).1 :=
  by
    -- WHY: the recursive call sells `k - l.1`, so ih must hold for every k.
    induction lots generalizing k with
    | nil =>
      simp only [qtyOf] at h
      simp [consume, qtyOf, costOf]
      omega
    | cons l ls ih =>
      simp only [qtyOf] at h
      by_cases hk : k < l.1
      · simp only [consume, if_pos hk, qtyOf, costOf]
        constructor
        · omega
        · -- WHY: `↑(l.1 - k)` only splits into `↑l.1 - ↑k` because k ≤ l.1 (no truncation).
          push_cast [Nat.cast_sub hk.le]
          ring
      · simp only [consume, if_neg hk, qtyOf, costOf]
        obtain ⟨hq, hc⟩ := ih (k - l.1) (by omega)
        constructor
        · omega
        · push_cast [Nat.cast_sub (by omega : l.1 ≤ k)] at hc
          linarith

/- SKELETON · fifo_inv   (milestone 3, uses milestones 1 and 2; replace `sorry` with `by`, then these steps)
  1. Induction on ts, generalizing s                                                R4
  2. nil: no step runs; `h` is the goal                                             R13
  3. cons t ts ih: one fold step, then reduce the goal to ih's hypothesis
     at the new state                                                               R14, R15
     Checkpoint: the goal is then
       (fifoStep s t).cash + costOf (fifoStep s t).lots = (fifoStep s t).realized
  4. Split on the trade                                                             R16
  5. buy: unfold the step, and rewrite the cost of `s.lots ++ [(n, px)]` with the
     cost half of milestone 1 and one `costOf` clause; finish from h               R17, R18, R12
  6. sell: milestone 2 at `min n (qtyOf s.lots)`, keeping only its cost half
     (its hypothesis is R20), unfold the step, finish from h and that half          R19, R20, R17, R12
-/
-- MILESTONE (optional: change or delete)
-- The FIFO invariant: cash + cost basis = realized, kept by every trade.
theorem fifo_inv (ts : List Trade) (s : Fifo) (h : s.cash + costOf s.lots = s.realized) :
    (ts.foldl fifoStep s).cash + costOf (ts.foldl fifoStep s).lots =
      (ts.foldl fifoStep s).realized :=
  by
    induction ts generalizing s with
    | nil => simpa using h
    | cons t ts ih =>
      rw [List.foldl_cons]
      apply ih
      cases t with
      | buy n px =>
        simp only [fifoStep, (sums_append _ _).2, costOf]
        linarith
      | sell n px =>
        -- WHY: the clip `min n (qtyOf s.lots)` is exactly the hypothesis milestone 2 needs.
        obtain ⟨-, hc⟩ := consume_spec px (min n (qtyOf s.lots)) s.lots (min_le_right _ _)
        simp only [fifoStep]
        linarith

/- SKELETON · avg_inv   (milestone 4; replace `sorry` with `by`, then these steps)
  1. Induction, nil case, one fold step and `apply ih`, as in milestone 3        R4, R13, R14, R15
  2. Split on the trade                                                             R16
  3. buy: unfold the step                                                           R17
     Split on `s.pos + n = 0` (the division by `s.pos + n`)                         R7
     = 0: hp : s.pos = 0 and hn : n = 0 (R21, by R6); `simpa` with them using h     R21, R13
     ≠ 0: hne : (s.pos : ℚ) + n ≠ 0 from the ℕ fact                                R22
          move the casts inward                                                     R23
          Checkpoint: the goal is then
            ↑s.cash - ↑n * ↑px + (↑s.pos + ↑n) * ((↑s.pos * s.avg + ↑n * ↑px) / (↑s.pos + ↑n))
              = s.realized
          cancel the division, then finish from h                                   R24, R12
  4. sell: unfold the step; move the casts inward, splitting `↑(s.pos - min n s.pos)`
     (it does not truncate, by R20); finish from h                         R17, R10, R20, R12
-/
-- MILESTONE (optional: change or delete)
-- The average-cost invariant: cash + pos * avg = realized (in ℚ), kept by every trade.
theorem avg_inv (ts : List Trade) (s : Avg) (h : (s.cash : ℚ) + s.pos * s.avg = s.realized) :
    ((ts.foldl avgStep s).cash : ℚ) + (ts.foldl avgStep s).pos * (ts.foldl avgStep s).avg =
      (ts.foldl avgStep s).realized :=
  by
    induction ts generalizing s with
    | nil => simpa using h
    | cons t ts ih =>
      rw [List.foldl_cons]
      apply ih
      cases t with
      | buy n px =>
        simp only [avgStep]
        -- WHY: `mul_div_cancel₀` needs a nonzero denominator; at 0 both counts are 0.
        by_cases h0 : s.pos + n = 0
        · obtain ⟨hp, hn⟩ : s.pos = 0 ∧ n = 0 := by omega
          simpa [hp, hn] using h
        · have hne : (s.pos : ℚ) + n ≠ 0 := by exact_mod_cast h0
          push_cast
          rw [mul_div_cancel₀ _ hne]
          linarith
      | sell n px =>
        simp only [avgStep]
        push_cast [Nat.cast_sub (min_le_right n s.pos)]
        linarith

/- SKELETON · agree_inv   (milestone 5, uses milestones 1 and 2; replace `sorry` with `by`, then these steps)
  1. Induction on ts, generalizing f and a (both states step)                       R4
  2. nil: R13.  cons: split h into hq, hc (R3); one fold step on EACH side: two
     different folds step, so `rw [List.foldl_cons, List.foldl_cons]`; `apply ih`   R3, R14, R15
  3. Split on the trade                                                             R16
  4. buy: `simp` with both steps, the qty half of milestone 1, qtyOf, hq, hc        R17, R18
  5. sell: milestone 2 at `min n (qtyOf f.lots)`, keeping its qty half (R19, R20);
     unfold both steps (R17); rewrite `qtyOf f.lots` to `a.pos` in that half and in
     the goal (R25), so both books clip the sell the same way
     Checkpoint: the goal is then
       qtyOf (consume px (min n a.pos) f.lots).1 = a.pos - min n a.pos ∧
         f.cash + ↑(min n a.pos) * px = a.cash + ↑(min n a.pos) * px
     qty: R6.  cash: rw [hc]
-/
-- MILESTONE (optional: change or delete)
-- The two books stay in step: same position, same cash.
theorem agree_inv (ts : List Trade) (f : Fifo) (a : Avg)
    (h : qtyOf f.lots = a.pos ∧ f.cash = a.cash) :
    qtyOf (ts.foldl fifoStep f).lots = (ts.foldl avgStep a).pos ∧
      (ts.foldl fifoStep f).cash = (ts.foldl avgStep a).cash :=
  by
    induction ts generalizing f a with
    | nil => simpa using h
    | cons t ts ih =>
      obtain ⟨hq, hc⟩ := h
      rw [List.foldl_cons, List.foldl_cons]
      apply ih
      cases t with
      | buy n px =>
        simp [fifoStep, avgStep, (sums_append _ _).1, qtyOf, hq, hc]
      | sell n px =>
        obtain ⟨hq', -⟩ := consume_spec px (min n (qtyOf f.lots)) f.lots (min_le_right _ _)
        simp only [fifoStep, avgStep]
        -- WHY: after this rewrite both books clip the sell to the same `min n a.pos`.
        rw [hq] at hq' ⊢
        constructor
        · omega
        · rw [hc]

/- SKELETON · fifo_avg_agree   (replace `sorry` with `by`, then these steps)
  Prove milestone 5 first.
  1. `runFifo ts` and `runAvg ts` ARE the folds of milestone 5 from the two empty
     books, and both halves of its hypothesis hold by definition: one `exact`       R26
-/
-- BEGIN SPEC
theorem fifo_avg_agree (ts : List Trade) :
    qtyOf (runFifo ts).lots = (runAvg ts).pos ∧ (runFifo ts).cash = (runAvg ts).cash :=
-- END SPEC
  by
    exact agree_inv ts _ _ ⟨rfl, rfl⟩

/- SKELETON · fifo_mtm   (replace `sorry` with `by`, then these steps)
  Prove milestone 3 first.
  1. A local lemma, by induction on l (R4 without generalizing;
     nil by `simp [unrealized, qtyOf, costOf]`):
       hu : ∀ l, unrealized m l = qtyOf l * m - costOf l
     cons: unfold the three sums one step and use ih (R2), move the casts (R23), `ring`
  2. hi : milestone 3 from the empty book ⟨[], 0, 0⟩; its hypothesis by `simp [costOf]`
  3. Unfold `fifoPnl` and rewrite with hu                                           R27
  4. Unfold `runFifo` so the goal speaks of the same fold as hi                     R28
     Checkpoint: the goal is then
       r + (↑(qtyOf L) * m - costOf L) = c + ↑(qtyOf L) * m
     where L, r, c are the lots, realized and cash of `List.foldl fifoStep ⟨[], 0, 0⟩ ts`
  5. The goal is hi plus constants                                                  R12
-/
-- BEGIN SPEC
theorem fifo_mtm (ts : List Trade) (m : ℤ) :
    fifoPnl m (runFifo ts) = (runFifo ts).cash + qtyOf (runFifo ts).lots * m :=
-- END SPEC
  by
    have hu : ∀ l, unrealized m l = qtyOf l * m - costOf l := by
      intro l
      induction l with
      | nil => simp [unrealized, qtyOf, costOf]
      | cons x xs ih =>
        simp only [unrealized, qtyOf, costOf, ih]
        push_cast
        ring
    have hi := fifo_inv ts ⟨[], 0, 0⟩ (by simp [costOf])
    simp only [fifoPnl, hu]
    -- WHY: `hi` speaks of the fold, the goal of `runFifo ts`; `linarith` needs the same atoms.
    rw [runFifo]
    linarith

/- SKELETON · avg_mtm   (replace `sorry` with `by`, then these steps)
  Prove milestone 4 first.
  1. hi : milestone 4 from the empty book ⟨0, 0, 0, 0⟩; its hypothesis by `simp`
  2. Unfold `avgPnl` and `runAvg`                                                   R28
  3. The goal is hi plus constants (`↑pos * (↑m - avg)` is multiplied out)          R12
-/
-- BEGIN SPEC
theorem avg_mtm (ts : List Trade) (m : ℤ) :
    avgPnl m (runAvg ts) = (runAvg ts).cash + (runAvg ts).pos * m :=
-- END SPEC
  by
    have hi := avg_inv ts ⟨0, 0, 0, 0⟩ (by simp)
    rw [avgPnl, runAvg]
    linarith

/- SKELETON · same_total_different_realized   (replace `sorry` with `by`, then these steps)
  1. Split into the `∀` part and the two numbers; FIFO's number by computing,
     average cost's by `norm_num` with runAvg, avgStep, demo                       R29, R30, R31
  2. ∀ part: split `fifo_avg_agree ts` into hq, hc                                  R3
  3. Rewrite with `fifo_mtm` and `avg_mtm`                                          rw [fifo_mtm, avg_mtm]
  4. Move the casts inward: `↑(c + ↑q * m)` becomes `↑c + ↑q * ↑m` with `q : ℕ`     R23
  5. Rewrite with hq and hc; the two sides are then the same
-/
-- BEGIN SPEC
theorem same_total_different_realized :
    (∀ (ts : List Trade) (m : ℤ), (fifoPnl m (runFifo ts) : ℚ) = avgPnl m (runAvg ts)) ∧
      (runFifo demo).realized = 20 ∧ (runAvg demo).realized = 15 :=
-- END SPEC
  by
    refine ⟨fun ts m => ?_, by decide, by norm_num [runAvg, avgStep, demo]⟩
    obtain ⟨hq, hc⟩ := fifo_avg_agree ts
    rw [fifo_mtm, avg_mtm]
    push_cast
    rw [hq, hc]

end H205

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not compare the two books lot by lot. Each book has an invariant in terms of its cost basis:
    FIFO `cash + costOf lots = realized`, average cost `cash + pos * avg = realized`. With
    unrealized = position * m - cost basis, (2) and (3) are those invariants plus a constant.
    (1) holds because both books clip a sell to the same position. Every invariant goes through
    the fold by `induction … generalizing` the state; inside, split on the trade.
H2. sums_append: induction, R3, `simp only [List.cons_append, qtyOf, costOf, hq, hc]`, ring.
    consume_spec: `induction lots generalizing k` (R4), `by_cases hk : k < l.1` (R7), `if_pos`/`if_neg`
    (R8, R9), `omega` (R6), `push_cast [Nat.cast_sub …]` (R10), `ih (k - l.1) (by omega)` (R11).
    fifo_inv, avg_inv, agree_inv: `rw [List.foldl_cons]; apply ih; cases t` (R14–R16), then
    `simp only [fifoStep]` / `[avgStep]` (R17) and `linarith` (R12). avg buy: `by_cases h0 : s.pos + n = 0`,
    `exact_mod_cast` (R22), `push_cast` (R23), `mul_div_cancel₀` (R24). The theorems: R26–R31.
H3. consume_spec, ¬ k < l.1: `simp only [consume, if_neg hk, qtyOf, costOf]`,
    `obtain ⟨hq, hc⟩ := ih (k - l.1) (by omega)`, `constructor`, `· omega`,
    `· push_cast [Nat.cast_sub (by omega : l.1 ≤ k)] at hc; linarith`.
    fifo_inv sell: `obtain ⟨-, hc⟩ := consume_spec px (min n (qtyOf s.lots)) s.lots (min_le_right _ _)`,
    `simp only [fifoStep]`, `linarith`. buy: `simp only [fifoStep, (sums_append _ _).2, costOf]; linarith`.
    avg_inv buy, ≠ 0: `have hne : (s.pos : ℚ) + n ≠ 0 := by exact_mod_cast h0`, `push_cast`,
    `rw [mul_div_cancel₀ _ hne]`, `linarith`. sell: `push_cast [Nat.cast_sub (min_le_right n s.pos)]; linarith`.
    agree_inv sell: `rw [hq] at hq' ⊢`, `constructor`, `· omega`, `· rw [hc]`.
    fifo_avg_agree: `exact agree_inv ts _ _ ⟨rfl, rfl⟩`.
    fifo_mtm: `have hi := fifo_inv ts ⟨[], 0, 0⟩ (by simp [costOf])`, `simp only [fifoPnl, hu]`,
    `rw [runFifo]`, `linarith`. avg_mtm: `have hi := avg_inv ts ⟨0, 0, 0, 0⟩ (by simp)`,
    `rw [avgPnl, runAvg]`, `linarith`.
    last: `refine ⟨fun ts m => ?_, by decide, by norm_num [runAvg, avgStep, demo]⟩`,
    `obtain ⟨hq, hc⟩ := fifo_avg_agree ts`, `rw [fifo_mtm, avg_mtm]`, `push_cast`, `rw [hq, hc]`.
-/
