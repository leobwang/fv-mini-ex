/- H207 | Call-auction uncross: maximal volume and a feasible allocation | 1-1.5 h | structure records, List.filter, recursion on ℕ, argmax scan invariant, induction, split_ifs, rcases, omega with casts and Int.toNat, filter_eq_nil_iff, mem_filter, greedy allocation with min, induction generalizing, milestones, mathlib
GOAL
  A call auction collects limit orders `Order` (limit price `limit` in ticks, size `qty` in lots)
  and trades them all at ONE price. At a tick `p`: `demand bids p` = lots of bids with
  `limit ≥ p`, `supply asks p` = lots of asks with `limit ≤ p`, and the executable volume
  `exec bids asks p = min (demand bids p) (supply asks p)`. `uncross bids asks lo hi` scans the
  ticks `lo, lo+1, …, hi` and keeps the LOWEST tick of maximal `exec`; call it `p*`. Prove
  (1) if `lo ≤ hi`, then `lo ≤ p* ≤ hi`; (2) `exec p ≤ exec p*` for EVERY tick `p` (bid limits
  `≤ hi`, ask limits `≥ lo`); (3) every tick in `[lo, p*)` has strictly smaller `exec`; (4) the
  greedy allocations of `V = exec p*` to the eligible bids and to the eligible asks each fill
  exactly `V` lots, no fill exceeds its order's size, and every filled order is willing to trade
  at `p*`.
BANNED: grind, try?

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H207

/- MODEL: a single-price call auction (an opening or closing cross).
  · Prices are integer ticks (`ℤ`) and sizes whole lots (`ℕ`). No floats.
  · Every order is a limit order. A bid with limit `L` buys at any price `≤ L`; an ask with limit
    `L` sells at any price `≥ L`. At a candidate price `p`, the bids willing to trade are those
    with `p ≤ limit` (`demand`) and the asks willing to trade are those with `limit ≤ p`
    (`supply`). All trades happen at the one price `p`, so at most `min demand supply` lots trade.
  · `total` sums sizes by structural recursion on the list (not `List.sum ∘ map`).
  · `uncross` is frozen. `scan … lo k` examines the ticks `lo, lo + 1, …, lo + k` in increasing
    order and replaces its current best tick only when the new tick has STRICTLY larger `exec`,
    so on a tie it keeps the lower tick. `uncross … lo hi` runs it for `k = (hi - lo).toNat`
    (`Int.toNat` sends negatives to `0`). Imbalance-minimising tie-breaks are not modelled.
  · `allocate V os` is the frozen greedy allocation: it walks `os` in list order (time priority)
    and gives each order `min qty (what is left of V)`. Its output pairs each order with its fill.
    `bidFills` / `askFills` apply it to the eligible bids / asks at `p*`, with `V = exec p*`.
  · Any order lists are allowed, including orders with 0 lots and empty lists. Only (2) assumes
    something about the limits: bids at most `hi` and asks at least `lo` (true when every limit
    lies in `[lo, hi]`). Only (1) assumes `lo ≤ hi`.
-/

-- BEGIN SPEC
/-- A limit order: limit price in ticks, size in lots. -/
structure Order where
  limit : ℤ
  qty : ℕ

/-- Lots in a list of orders. -/
def total : List Order → ℕ
  | [] => 0
  | o :: os => o.qty + total os

/-- Lots of bids willing to buy at `p`. -/
def demand (bids : List Order) (p : ℤ) : ℕ :=
  total (bids.filter (fun o => decide (p ≤ o.limit)))

/-- Lots of asks willing to sell at `p`. -/
def supply (asks : List Order) (p : ℤ) : ℕ :=
  total (asks.filter (fun o => decide (o.limit ≤ p)))

/-- Executable volume at the single price `p`. -/
def exec (bids asks : List Order) (p : ℤ) : ℕ :=
  min (demand bids p) (supply asks p)

/-- Best tick among `lo, …, lo + k`: replaced only on a strictly larger `exec`. -/
def scan (bids asks : List Order) (lo : ℤ) : ℕ → ℤ
  | 0 => lo
  | k + 1 =>
      if exec bids asks (scan bids asks lo k) < exec bids asks (lo + (k + 1 : ℕ)) then
        lo + (k + 1 : ℕ)
      else
        scan bids asks lo k

/-- The uncrossing price `p*`: the scan over the ticks `lo, …, hi`. -/
def uncross (bids asks : List Order) (lo hi : ℤ) : ℤ :=
  scan bids asks lo (hi - lo).toNat

/-- Greedy allocation of `V` lots to `os` in list order: `(order, lots filled)`. -/
def allocate : ℕ → List Order → List (Order × ℕ)
  | _, [] => []
  | V, o :: os => (o, min o.qty V) :: allocate (V - min o.qty V) os

/-- Lots filled by an allocation. -/
def filled : List (Order × ℕ) → ℕ
  | [] => 0
  | f :: fs => f.2 + filled fs

/-- Fills of the eligible bids (limit `≥ p*`) at the uncrossing price. -/
def bidFills (bids asks : List Order) (lo hi : ℤ) : List (Order × ℕ) :=
  allocate (exec bids asks (uncross bids asks lo hi))
    (bids.filter (fun o => decide (uncross bids asks lo hi ≤ o.limit)))

/-- Fills of the eligible asks (limit `≤ p*`) at the uncrossing price. -/
def askFills (bids asks : List Order) (lo hi : ℤ) : List (Order × ℕ) :=
  allocate (exec bids asks (uncross bids asks lo hi))
    (asks.filter (fun o => decide (o.limit ≤ uncross bids asks lo hi)))
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · scan_inv   (milestone 1: prove it first; used in all three uncross_ theorems)
  (replace `sorry` with `by`, then these steps)
  The four conjuncts: the tick is in range (two), it is a maximum over the ticks seen so far,
  and every earlier tick in range is strictly worse.
  1. Induction on `k` (no `generalizing`: `scan … (k + 1)` calls `scan … k`):            R1
  2. zero: unfold `scan` (the tick is `lo`), split the four conjuncts, closing the
     range ones on the spot:                                                         R3, R5, R7
       maximum: `intro p hp1 hp2`, then `have hp : p = lo := by omega`, and `rw [hp]`   R7, R9
       earlier ticks: `intro p hp1 hp2`; `p < lo` contradicts `hp1`                     R7
  3. succ k ih: split `ih` into `h1 h2 h3 h4`, unfold one step of `scan`, and split on
     the `if`, naming the condition `h`:                                            R2, R3, R4
     h : the new tick `lo + ↑(k + 1)` is strictly better. The new best IS the new tick:
       range: both by `omega` inside the `refine`                                      R5, R7
       maximum: `intro`, then split `p ≤ lo + ↑k ∨ p = lo + ↑(k + 1)`:                  R6
         old ticks: `h3` at `p`, then `omega` (chain through `h`)                      R8, R7
         the new tick: `rw [hp]`                                                       R9
       earlier ticks: `h3` at `p` (every `p < lo + ↑(k + 1)` is an old tick), `omega`  R8, R7
     h : ¬… (the new tick is not better). The best is unchanged:
       range: `h1`, `omega`; earlier ticks: `h4` as it is                              R5
       maximum: the same split; old ticks: `h3`; the new tick: `rw [hp]`, then `omega`
       uses `h`                                                                    R6, R9, R7
  Checkpoint: in the first branch, after the split and `intro p hp1 hp2`, the maximum goal is
    exec bids asks p ≤ exec bids asks (lo + ↑(k + 1))
  with no `scan … (k + 1)` and no `if` left.
-/
theorem scan_inv (bids asks : List Order) (lo : ℤ) (k : ℕ) :
    lo ≤ scan bids asks lo k ∧ scan bids asks lo k ≤ lo + k ∧
    (∀ p, lo ≤ p → p ≤ lo + k → exec bids asks p ≤ exec bids asks (scan bids asks lo k)) ∧
    (∀ p, lo ≤ p → p < scan bids asks lo k →
      exec bids asks p < exec bids asks (scan bids asks lo k)) :=
  by
    induction k with
    | zero =>
      simp only [scan]
      refine ⟨le_refl lo, by omega, ?_, ?_⟩
      · intro p hp1 hp2
        have hp : p = lo := by omega
        rw [hp]
      · intro p hp1 hp2
        omega
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [scan]
      split_ifs with h
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · intro p hp1 hp2
          -- WHY: a tick in `[lo, lo + ↑(k + 1)]` is either an old tick (where `h3` applies) or
          -- the new one; `omega` cannot split this for you, because `exec` is opaque to it.
          rcases (show p ≤ lo + k ∨ p = lo + (k + 1 : ℕ) by omega) with hp | hp
          · have h5 := h3 p hp1 hp
            omega
          · rw [hp]
        · intro p hp1 hp2
          have h5 := h3 p hp1 (by omega)
          omega
      · refine ⟨h1, by omega, ?_, h4⟩
        intro p hp1 hp2
        rcases (show p ≤ lo + k ∨ p = lo + (k + 1 : ℕ) by omega) with hp | hp
        · exact h3 p hp1 hp
        · rw [hp]
          omega

-- MILESTONE (optional: change or delete)
/- SKELETON · exec_outside   (milestone 2: used in uncross_max)
  (replace `sorry` with `by`, then these steps)
  1. Split the two cases of `hp`:                                                       R6
  2. p < lo: no ask is willing to sell at `p`. First the filter is empty:
       h0 : List.filter (fun o => decide (o.limit ≤ p)) asks = []
     proof: R14, then `intro o ho`, `ha o ho` as `h1`, R15, `omega`                R14, R8, R15, R7
     Then unfold `exec`, `supply`, rewrite with `h0`, compute `total []`:              R16
     the goal is `min (demand bids p) 0 = 0`; `omega` closes it                        R7
  3. hi < p: the same with the bids, `hb` and `demand`; the goal is
     `min 0 (supply asks p) = 0`                                                  R14, R15, R16, R7
  Checkpoint: in case 2, after `rw [List.filter_eq_nil_iff]` and `intro o ho`, the goal is
    ¬decide (o.limit ≤ p) = true
-/
theorem exec_outside (bids asks : List Order) (lo hi p : ℤ)
    (hb : ∀ o ∈ bids, o.limit ≤ hi) (ha : ∀ o ∈ asks, lo ≤ o.limit)
    (hp : p < lo ∨ hi < p) : exec bids asks p = 0 :=
  by
    rcases hp with hp | hp
    · have h0 : asks.filter (fun o => decide (o.limit ≤ p)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro o ho
        have h1 := ha o ho
        simp only [decide_eq_true_eq]
        omega
      simp only [exec, supply, h0, total]
      omega
    · have h0 : bids.filter (fun o => decide (p ≤ o.limit)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro o ho
        have h1 := hb o ho
        simp only [decide_eq_true_eq]
        omega
      simp only [exec, demand, h0, total]
      omega

/- SKELETON · uncross_mem   (replace `sorry` with `by`, then these steps)
  1. Milestone 1 at `k = (hi - lo).toNat`, keeping only the two range conjuncts:          R10
  2. Unfold `uncross`, so the goal mentions the same `scan … (hi - lo).toNat`:             R11
  3. `omega` (it knows `Int.toNat`, and `hlh` makes `lo + ↑(hi - lo).toNat = hi`):        R7
  Checkpoint: after step 2 the goal is
    lo ≤ scan bids asks lo (hi - lo).toNat ∧ scan bids asks lo (hi - lo).toNat ≤ hi
-/
-- BEGIN SPEC
theorem uncross_mem (bids asks : List Order) (lo hi : ℤ) (hlh : lo ≤ hi) :
    lo ≤ uncross bids asks lo hi ∧ uncross bids asks lo hi ≤ hi :=
-- END SPEC
  by
    obtain ⟨h1, h2, -, -⟩ := scan_inv bids asks lo (hi - lo).toNat
    unfold uncross
    omega

/- SKELETON · uncross_max   (replace `sorry` with `by`, then these steps)
  1. `intro p`; milestone 1 at `k = (hi - lo).toNat`, keeping only the maximum conjunct
     `h3`; unfold `uncross`:                                                          R10, R11
  2. Split on whether `p` is in range:  `by_cases hin : lo ≤ p ∧ p ≤ hi`                  R12
     in range: `h3` at `p`; its bound `p ≤ lo + ↑(hi - lo).toNat` by `omega`            R8, R7
     outside: rewrite with milestone 2 (its disjunction by `omega`), then `0 ≤ _`:  R13, R7, R17
  Checkpoint: in the outside case, after the rewrite, the goal is
    0 ≤ exec bids asks (scan bids asks lo (hi - lo).toNat)
-/
-- BEGIN SPEC
theorem uncross_max (bids asks : List Order) (lo hi : ℤ)
    (hb : ∀ o ∈ bids, o.limit ≤ hi) (ha : ∀ o ∈ asks, lo ≤ o.limit) :
    ∀ p : ℤ, exec bids asks p ≤ exec bids asks (uncross bids asks lo hi) :=
-- END SPEC
  by
    intro p
    obtain ⟨-, -, h3, -⟩ := scan_inv bids asks lo (hi - lo).toNat
    unfold uncross
    by_cases hin : lo ≤ p ∧ p ≤ hi
    · exact h3 p hin.1 (by omega)
    · -- WHY: outside `[lo, hi]` one side of the book is empty at `p`, so `exec p = 0`.
      rw [exec_outside bids asks lo hi p hb ha (by omega)]
      exact Nat.zero_le _

/- SKELETON · uncross_lowest   (replace `sorry` with `by`, then these steps)
  1. Milestone 1 at `k = (hi - lo).toNat`, keeping only the last conjunct `h4`:            R10
  2. Unfold `uncross`; the goal is then `h4` itself:                                       R11
-/
-- BEGIN SPEC
theorem uncross_lowest (bids asks : List Order) (lo hi : ℤ) :
    ∀ p : ℤ, lo ≤ p → p < uncross bids asks lo hi →
      exec bids asks p < exec bids asks (uncross bids asks lo hi) :=
-- END SPEC
  by
    obtain ⟨-, -, -, h4⟩ := scan_inv bids asks lo (hi - lo).toNat
    unfold uncross
    exact h4

-- MILESTONE (optional: change or delete)
/- SKELETON · allocate_filled   (milestone 3: used in allocation_feasible)
  (replace `sorry` with `by`, then these steps)
  1. Induction on `os`, letting `V` vary (`allocate V (o :: os)` continues with
     `V - min o.qty V`):                                                                R18
  2. nil: unfold `total` in `h` (so `h : V ≤ 0`), unfold `allocate`, `filled`, `omega`:  R19, R3, R7
  3. cons o os ih: unfold `total` in `h`; then `ih` at `V - min o.qty V`, its hypothesis
     by `omega`:
       h2 : filled (allocate (V - min o.qty V) os) = V - min o.qty V                  R19, R8
     unfold `allocate`, `filled`, and `omega` (it handles `min` and ℕ subtraction):     R3, R7
  Checkpoint: in the cons case, before the last `omega`, the goal is
    min o.qty V + filled (allocate (V - min o.qty V) os) = V
-/
theorem allocate_filled (V : ℕ) (os : List Order) (h : V ≤ total os) :
    filled (allocate V os) = V :=
  by
    induction os generalizing V with
    | nil =>
      simp only [total] at h
      simp only [allocate, filled]
      omega
    | cons o os ih =>
      simp only [total] at h
      -- WHY: the tail is allocated what is LEFT, `V - min o.qty V`; `ih` holds for every `V`.
      have h2 := ih (V - min o.qty V) (by omega)
      simp only [allocate, filled]
      omega

-- MILESTONE (optional: change or delete)
/- SKELETON · allocate_mem   (milestone 4: used in allocation_feasible)
  (replace `sorry` with `by`, then these steps)
  1. Induction on `os`, letting `V` vary:                                                R18
  2. nil: there are no fills; `simp [allocate]` closes it                                R3
  3. cons o os ih: unfold `allocate` and split "every fill of `f :: fs`":               R20
     head fill `(o, min o.qty V)`: `o ∈ o :: os` and `min o.qty V ≤ o.qty`          R21, R22
     the rest: `intro f hf`, then `ih` at `V - min o.qty V` and `f`, split into `f.1 ∈ os`
     and the bound; widen `f.1 ∈ os` to `f.1 ∈ o :: os`                             R10, R21, R23
  Checkpoint: after step 3's unfolding the goal is
    (o ∈ o :: os ∧ min o.qty V ≤ o.qty) ∧
      ∀ x ∈ allocate (V - min o.qty V) os, x.1 ∈ o :: os ∧ x.2 ≤ x.1.qty
-/
theorem allocate_mem (V : ℕ) (os : List Order) :
    ∀ f ∈ allocate V os, f.1 ∈ os ∧ f.2 ≤ f.1.qty :=
  by
    induction os generalizing V with
    | nil => simp [allocate]
    | cons o os ih =>
      simp only [allocate, List.forall_mem_cons]
      refine ⟨⟨List.mem_cons_self, min_le_left _ _⟩, ?_⟩
      intro f hf
      obtain ⟨hf1, hf2⟩ := ih (V - min o.qty V) f hf
      exact ⟨List.mem_cons_of_mem o hf1, hf2⟩

/- SKELETON · allocation_feasible   (replace `sorry` with `by`, then these steps)
  1. Split the four conjuncts:                                                           R5
  2. bid volume: milestone 3 with `apply`; what is left is `V ≤ total (eligible bids)`,
     which is `exec … ≤ demand …` by definition: `min_le_left`                      R24, R22
  3. ask volume: the same with `min_le_right`                                       R24, R22
  4. bid fills: `intro f hf`; milestone 4 at `f`, split into `hf1 : f.1 ∈ List.filter …`
     and `hf2`; turn `hf1` into `f.1 ∈ bids ∧ p* ≤ f.1.limit`; assemble             R10, R25, R23
  5. ask fills: the same
  Checkpoint: in step 2, after `apply allocate_filled`, the goal is
    exec bids asks (uncross bids asks lo hi) ≤
      total (List.filter (fun o => decide (uncross bids asks lo hi ≤ o.limit)) bids)
-/
-- BEGIN SPEC
theorem allocation_feasible (bids asks : List Order) (lo hi : ℤ) :
    filled (bidFills bids asks lo hi) = exec bids asks (uncross bids asks lo hi) ∧
    filled (askFills bids asks lo hi) = exec bids asks (uncross bids asks lo hi) ∧
    (∀ f ∈ bidFills bids asks lo hi,
      f.1 ∈ bids ∧ f.2 ≤ f.1.qty ∧ uncross bids asks lo hi ≤ f.1.limit) ∧
    (∀ f ∈ askFills bids asks lo hi,
      f.1 ∈ asks ∧ f.2 ≤ f.1.qty ∧ f.1.limit ≤ uncross bids asks lo hi) :=
-- END SPEC
  by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply allocate_filled
      -- WHY: `total` of the eligible bids IS `demand … p*` by definition, and `exec` is a `min`.
      exact min_le_left _ _
    · apply allocate_filled
      exact min_le_right _ _
    · intro f hf
      obtain ⟨hf1, hf2⟩ := allocate_mem _ _ f hf
      rw [List.mem_filter, decide_eq_true_eq] at hf1
      exact ⟨hf1.1, hf2, hf1.2⟩
    · intro f hf
      obtain ⟨hf1, hf2⟩ := allocate_mem _ _ f hf
      rw [List.mem_filter, decide_eq_true_eq] at hf1
      exact ⟨hf1.1, hf2, hf1.2⟩

end H207

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything about `p*` comes from ONE invariant of `scan`, proved by induction on `k`
    (milestone 1): in range, a maximum over `lo, …, lo + k`, and strictly better than every earlier
    tick. Ticks outside `[lo, hi]` have `exec = 0` because one side's filter is empty
    (milestone 2). The allocation needs only `V ≤ demand p*` and `V ≤ supply p*`, which hold
    because `V` is their `min`.
H2. Milestone 1: `induction k` (R1), `simp only [scan]` (R3), `split_ifs with h` (R4), and in the
    maximum conjunct split a tick in `[lo, lo + ↑(k + 1)]` into old and new with
    `rcases (show … ∨ … by omega)` (R6). `omega` (R7) treats `exec bids asks p` as an unknown and
    knows `↑(k + 1)` and `Int.toNat`. Milestone 2: `List.filter_eq_nil_iff` (R14) and
    `decide_eq_true_eq` (R15). Milestones 3–4: `induction os generalizing V` (R18), then `ih` at
    `V - min o.qty V`. Eligibility: `List.mem_filter` (R25).
H3. Milestone 1, new-tick branch, maximum conjunct:
      intro p hp1 hp2
      rcases (show p ≤ lo + k ∨ p = lo + (k + 1 : ℕ) by omega) with hp | hp
      · have h5 := h3 p hp1 hp
        omega
      · rw [hp]
    Main theorems: `obtain ⟨h1, h2, -, -⟩ := scan_inv bids asks lo (hi - lo).toNat`,
    `unfold uncross`, then `omega` (or `h3 p …`, or `exact h4`). Bid fills:
    `obtain ⟨hf1, hf2⟩ := allocate_mem _ _ f hf`, `rw [List.mem_filter, decide_eq_true_eq] at hf1`,
    `exact ⟨hf1.1, hf2, hf1.2⟩`.
-/
