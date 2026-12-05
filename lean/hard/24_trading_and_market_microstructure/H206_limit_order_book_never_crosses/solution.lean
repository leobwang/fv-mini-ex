/- H206 | A limit order book never crosses | 1.5-2 h | structure records, List.Pairwise invariants, recursion with partial fills, sorted insertion with merge, induction generalizing, split_ifs, mirror symmetry, List.pairwise_map, invariant over foldl, omega, mathlib
GOAL
  A `Book` holds `bids` and `asks`, lists of `Level`s (price `px` in ticks, `qty` lots). `Inv b`:
  bid prices strictly descend, ask prices strictly ascend, every level has `qty > 0`, and every bid
  is below every ask (the book is neither crossed nor locked). The operations are frozen: `limitBuy px n b` buys
  up to `n` lots at limit `px` against the asks and rests what is left as a bid at `px`;
  `limitSell` is `limitBuy` in the `mirror` (sides swapped, prices negated); `cancelBid px n` and
  `cancelAsk px n` take `n` lots off the level at `px`. Prove (1) each operation keeps `Inv`;
  (2) every book `run emptyBook os` reached by any operation list `os` satisfies `Inv`; (3) no
  trade-through: buy fills are at prices `≤ px`, sell fills at `≥ px`; (4) conservation: lots
  filled + lots added to the bids = `n`.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H206

/- MODEL: an aggregated limit order book with limit orders and cancels.
  · Prices are integer ticks (`ℤ`) and quantities whole lots (`ℕ`). No floats.
  · A `Level` is all the lots resting at one price. `bids` are the buy levels, best (highest)
    price first; `asks` are the sell levels, best (lowest) price first. List order is priority
    order, so matching consumes from the head. Levels are aggregated: there is no time priority
    inside a level (that is the market-order medium).
  · Sign convention: the incoming order is the modelled agent. In `limitBuy` it BUYS, and a fill
    `(price, lots)` costs it `lots * price` cash and adds `lots` to its position. A fill is at the
    resting level's price, never worse than the incoming limit.
  · `limitBuy px n b` matches the asks priced `≤ px` from the head, taking part of the last level
    it reaches when that level is bigger than what is left. Lots still unfilled rest as a bid at
    `px`, merged into the bid level at `px` if there is one. `mirror` swaps the two sides and
    negates every price, so a sell at `px` is a buy at `-px` in the mirror: `limitSell` runs
    `limitBuy (-px)` there, negates the fill prices back, and mirrors the book back.
  · `cancelBid px n` takes `n` lots off the bid level at `px` and drops the level once nothing is
    left; at a price with no level it does nothing. `cancelAsk` is `cancelBid` in the mirror.
  · Any operation list is allowed (`run` folds `exec` over it; time is list position): any prices,
    any sizes, `n = 0`, cancels bigger than the level. `Inv` is what the book keeps through all of
    them.
-/

-- BEGIN SPEC
/-- All resting lots at one price: price in ticks, lots (`qty > 0` in a well-formed book). -/
structure Level where
  px : ℤ
  qty : ℕ

/-- Bid levels (best = highest price first) and ask levels (best = lowest price first). -/
structure Book where
  bids : List Level
  asks : List Level

/-- Well-formed: bids strictly descend, asks strictly ascend, no empty level, every bid below every ask. -/
def Inv (b : Book) : Prop :=
  b.bids.Pairwise (fun x y => x.px > y.px) ∧ b.asks.Pairwise (fun x y => x.px < y.px) ∧
    (∀ x ∈ b.bids, 0 < x.qty) ∧ (∀ y ∈ b.asks, 0 < y.qty) ∧
    ∀ x ∈ b.bids, ∀ y ∈ b.asks, x.px < y.px

/-- What matching a buy against the asks returns: the fills `(price, lots)`, the lots left
unfilled, and the asks that remain. -/
structure Match where
  fills : List (ℤ × ℕ)
  left : ℕ
  rest : List Level

/-- Match a buy of `n` lots at limit `px` against the asks, from the head. -/
def matchAsks (px : ℤ) : ℕ → List Level → Match
  | 0, asks => ⟨[], 0, asks⟩
  | n + 1, [] => ⟨[], n + 1, []⟩
  | n + 1, a :: asks =>
      if px < a.px then ⟨[], n + 1, a :: asks⟩
      else if n + 1 < a.qty then ⟨[(a.px, n + 1)], 0, ⟨a.px, a.qty - (n + 1)⟩ :: asks⟩
      else
        let m := matchAsks px (n + 1 - a.qty) asks
        ⟨(a.px, a.qty) :: m.fills, m.left, m.rest⟩

/-- Rest `k` lots as a bid at `px`: a new level in price order, or merged into the level at `px`. -/
def insertBid (px : ℤ) (k : ℕ) : List Level → List Level
  | [] => [⟨px, k⟩]
  | b :: bids =>
      if b.px < px then ⟨px, k⟩ :: b :: bids
      else if b.px = px then ⟨px, b.qty + k⟩ :: bids
      else b :: insertBid px k bids

/-- A limit buy: match the asks, rest any leftover as a bid at `px`. Returns `(fills, book)`. -/
def limitBuy (px : ℤ) (n : ℕ) (b : Book) : List (ℤ × ℕ) × Book :=
  let m := matchAsks px n b.asks
  (m.fills, ⟨if m.left = 0 then b.bids else insertBid px m.left b.bids, m.rest⟩)

/-- A level seen in the mirror: same lots, negated price. -/
def Level.neg (l : Level) : Level := ⟨-l.px, l.qty⟩

/-- The mirror book: the asks become the bids and the bids the asks, all prices negated. -/
def mirror (b : Book) : Book := ⟨b.asks.map Level.neg, b.bids.map Level.neg⟩

/-- A limit sell at `px` is a limit buy at `-px` in the mirror. -/
def limitSell (px : ℤ) (n : ℕ) (b : Book) : List (ℤ × ℕ) × Book :=
  let r := limitBuy (-px) n (mirror b)
  (r.1.map (fun f => (-f.1, f.2)), mirror r.2)

/-- Take `n` lots off the level at `px`; drop the level when nothing is left. -/
def cancelLevel (px : ℤ) (n : ℕ) : List Level → List Level
  | [] => []
  | l :: ls =>
      if l.px = px then (if n < l.qty then ⟨px, l.qty - n⟩ :: ls else ls)
      else l :: cancelLevel px n ls

def cancelBid (px : ℤ) (n : ℕ) (b : Book) : Book := ⟨cancelLevel px n b.bids, b.asks⟩

def cancelAsk (px : ℤ) (n : ℕ) (b : Book) : Book := mirror (cancelBid (-px) n (mirror b))

/-- The four operations on the book. -/
inductive Op where
  | buy (px : ℤ) (n : ℕ)
  | sell (px : ℤ) (n : ℕ)
  | cancelBid (px : ℤ) (n : ℕ)
  | cancelAsk (px : ℤ) (n : ℕ)

def exec (b : Book) : Op → Book
  | .buy px n => (limitBuy px n b).2
  | .sell px n => (limitSell px n b).2
  | .cancelBid px n => cancelBid px n b
  | .cancelAsk px n => cancelAsk px n b

/-- Run a list of operations, in list order. -/
def run (b : Book) (os : List Op) : Book := os.foldl exec b

def emptyBook : Book := ⟨[], []⟩

/-- Lots in a list of fills. -/
def filled : List (ℤ × ℕ) → ℕ
  | [] => 0
  | f :: fs => f.2 + filled fs

/-- Lots resting in a list of levels. -/
def depth : List Level → ℕ
  | [] => 0
  | l :: ls => l.qty + depth ls
-- END SPEC

/- SKELETON · match_rest   (milestone 1; replace `sorry` with `by`, then these steps)
  1. Induction on the asks, letting `n` vary (the tail is matched with
     `n + 1 - a.qty` lots):                                                            R1
  2. nil: split `n`, unfold and close:                                              R2, R3
  3. cons a asks ih: split `n`:                                                         R2
     zero: unfold; nothing is matched, so the goal is `hs`, `hq` and a left `True`
     (`simp only` turned `0 = 0` into `True`):                                      R4, R9
     succ n: split `hs` into `ha : ∀ a' ∈ asks, a.px < a'.px` and `hs`, and `hq` into
       `hqa : 0 < a.qty` and `hq`:                                              R6, R7, R8
       unfold one step of `matchAsks`, then split its two `if`s:                    R4, R5
       h1 : px < a.px (stop, nothing matched): unfold the goal's `Pairwise` and `∀ ∈`
         on the head; the price part is `h1` for the head and `lt_trans` for the rest R6, R7, R9, R10
       h2 : n + 1 < a.qty (partial fill): the same; the head's lots are
         `a.qty - (n + 1) > 0` by omega, and the `left` part is `True`:          R6, R7, R9, R11
       whole fill: the goal is `ih` at `n + 1 - a.qty`, applied to the tail facts   R12
  Checkpoint: in the stop case, after unfolding the goal, it is
    ((∀ a' ∈ asks, a.px < a'.px) ∧ List.Pairwise (fun x y => x.px < y.px) asks) ∧
      (0 < a.qty ∧ ∀ x ∈ asks, 0 < x.qty) ∧ (False ∨ px < a.px ∧ ∀ x ∈ asks, px < x.px)
  (`simp only` evaluated the field reads `{ … }.rest`, `{ … }.left` and turned `n + 1 = 0` into
  `False`.)
-/
-- MILESTONE (optional: change or delete)
-- The asks left after matching stay sorted and non-empty, and if lots are left over, every
-- remaining ask is above the limit (otherwise matching would have continued).
theorem match_rest (px : ℤ) (n : ℕ) (asks : List Level)
    (hs : asks.Pairwise (fun x y => x.px < y.px)) (hq : ∀ y ∈ asks, 0 < y.qty) :
    (matchAsks px n asks).rest.Pairwise (fun x y => x.px < y.px) ∧
      (∀ y ∈ (matchAsks px n asks).rest, 0 < y.qty) ∧
      ((matchAsks px n asks).left = 0 ∨ ∀ y ∈ (matchAsks px n asks).rest, px < y.px) :=
  by
    induction asks generalizing n with
    | nil => cases n <;> simp [matchAsks]
    | cons a asks ih =>
      cases n with
      | zero =>
        simp only [matchAsks]
        -- WHY: `simp only` already turned `0 = 0` into `True`, so `Or.inl rfl` no longer fits.
        exact ⟨hs, hq, Or.inl trivial⟩
      | succ n =>
        rw [List.pairwise_cons] at hs
        obtain ⟨ha, hs⟩ := hs
        rw [List.forall_mem_cons] at hq
        obtain ⟨hqa, hq⟩ := hq
        simp only [matchAsks]
        split_ifs with h1 h2
        · simp only [List.pairwise_cons, List.forall_mem_cons]
          exact ⟨⟨ha, hs⟩, ⟨hqa, hq⟩, Or.inr ⟨h1, fun y hy => lt_trans h1 (ha y hy)⟩⟩
        · simp only [List.pairwise_cons, List.forall_mem_cons]
          -- WHY: `a.qty - (n + 1)` is ℕ subtraction; omega undoes it with `h2 : n + 1 < a.qty`.
          exact ⟨⟨ha, hs⟩, ⟨by omega, hq⟩, Or.inl trivial⟩
        · exact ih (n + 1 - a.qty) hs hq

/- SKELETON · match_bound   (milestone 2; replace `sorry` with `by`, then these steps)
  The induction of milestone 1, with one part instead of three.
  1. Induction on the asks, letting `n` vary:                                          R1
  2. nil: split `n`, unfold and close:                                              R2, R3
  3. cons a asks ih: split `n`:                                                         R2
     zero: unfold; the goal is `hc`:                                                    R4
     succ n: split `hc` into `hca : c < a.px` and `hcs`:                            R7, R8
       unfold one step, split the `if`s:                                            R4, R5
       stop, and partial fill: the head keeps its price; unfold the goal's `∀ ∈`
         and give `⟨hca, hcs⟩`:                                                     R7, R9
       whole fill: `ih` at `n + 1 - a.qty`, applied to `hcs`:                          R12
  Checkpoint: in the whole-fill case, after the split, the goal is
    ∀ y ∈ { fills := (a.px, a.qty) :: (matchAsks px (n + 1 - a.qty) asks).fills,
             left := (matchAsks px (n + 1 - a.qty) asks).left,
             rest := (matchAsks px (n + 1 - a.qty) asks).rest }.rest, c < y.px
  The field read `{ … }.rest` is `(matchAsks px (n + 1 - a.qty) asks).rest`, so this is `ih`'s
  conclusion; `exact` does the read by itself.
-/
-- MILESTONE (optional: change or delete)
-- A lower bound on every ask price is still one after matching.
theorem match_bound (px : ℤ) (n : ℕ) (asks : List Level) (c : ℤ)
    (hc : ∀ y ∈ asks, c < y.px) : ∀ y ∈ (matchAsks px n asks).rest, c < y.px :=
  by
    induction asks generalizing n with
    | nil => cases n <;> simp [matchAsks]
    | cons a asks ih =>
      cases n with
      | zero =>
        simp only [matchAsks]
        exact hc
      | succ n =>
        rw [List.forall_mem_cons] at hc
        obtain ⟨hca, hcs⟩ := hc
        simp only [matchAsks]
        split_ifs with h1 h2
        · simp only [List.forall_mem_cons]
          exact ⟨hca, hcs⟩
        · simp only [List.forall_mem_cons]
          exact ⟨hca, hcs⟩
        · exact ih (n + 1 - a.qty) hcs

/- SKELETON · insert_wf   (milestone 3; replace `sorry` with `by`, then these steps)
  The third part is a price bound carried through `insertBid`; the induction needs it for the
  first part, where the kept head `b` must be above everything inserted after it.
  1. Induction on the bids (`n` does not appear, so no `generalizing`):                R1
  2. nil: unfold and close; `simp` uses `hk`:                                           R3
  3. cons b bids ih: split `hs` into `hb` and `hs`, `hq` into `hqb` and `hq`:   R6, R7, R8
     put the three parts of `ih hs hq` in the context as `ih1 ih2 ih3`:               R12, R8
     unfold one step of `insertBid`, split the `if`s:                               R4, R5
     h1 : b.px < px (new level in front): split the goal in three; unfold
       `Pairwise` and `∀ ∈`; the new head is above `b` by `h1`, above the rest
       by `lt_trans`; the bound part starts with `intro c hc hbs`:          R6, R7, R9, R10
     h2 : b.px = px (merge): replace `px` by `b.px` everywhere first:                  R13
       then split in three as before; the merged lots `b.qty + k > 0` by omega        R11
     otherwise (keep `b`, insert further down):
       h3 : px < b.px                                                            omega
       the head part is `ih3 b.px h3 hb`; the bound part uses `ih3 c hc`         R6, R7, R9
  Checkpoint: in the last case, after splitting the goal in three and unfolding the first
  part, it is
    (∀ a' ∈ insertBid px k bids, b.px > a'.px) ∧ List.Pairwise (fun x y => x.px > y.px) (insertBid px k bids)
-/
-- MILESTONE (optional: change or delete)
-- Resting `k > 0` lots keeps the bids sorted and non-empty, and every bid price after the insert
-- is `px` or an old bid price, so a common upper bound `c` of both survives.
theorem insert_wf (px : ℤ) (k : ℕ) (bids : List Level)
    (hs : bids.Pairwise (fun x y => x.px > y.px)) (hq : ∀ x ∈ bids, 0 < x.qty) (hk : 0 < k) :
    (insertBid px k bids).Pairwise (fun x y => x.px > y.px) ∧
      (∀ x ∈ insertBid px k bids, 0 < x.qty) ∧
      ∀ c, px < c → (∀ x ∈ bids, x.px < c) → ∀ x ∈ insertBid px k bids, x.px < c :=
  by
    induction bids with
    | nil => simp [insertBid, hk]
    | cons b bids ih =>
      rw [List.pairwise_cons] at hs
      obtain ⟨hb, hs⟩ := hs
      rw [List.forall_mem_cons] at hq
      obtain ⟨hqb, hq⟩ := hq
      obtain ⟨ih1, ih2, ih3⟩ := ih hs hq
      simp only [insertBid]
      split_ifs with h1 h2
      · refine ⟨?_, ?_, ?_⟩
        · simp only [List.pairwise_cons, List.forall_mem_cons]
          exact ⟨⟨h1, fun y hy => lt_trans (hb y hy) h1⟩, hb, hs⟩
        · simp only [List.forall_mem_cons]
          exact ⟨hk, hqb, hq⟩
        · intro c hc hbs
          rw [List.forall_mem_cons] at hbs
          simp only [List.forall_mem_cons]
          exact ⟨hc, hbs⟩
      · subst h2
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.pairwise_cons]
          exact ⟨hb, hs⟩
        · simp only [List.forall_mem_cons]
          exact ⟨by omega, hq⟩
        · intro c hc hbs
          rw [List.forall_mem_cons] at hbs
          simp only [List.forall_mem_cons]
          exact ⟨hc, hbs.2⟩
      · have h3 : px < b.px := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.pairwise_cons]
          -- WHY: the kept head `b` must be above everything inserted after it: that is the
          -- bound part of `ih` at `c := b.px`, which is why the milestone carries it.
          exact ⟨ih3 b.px h3 hb, ih1⟩
        · simp only [List.forall_mem_cons]
          exact ⟨hqb, ih2⟩
        · intro c hc hbs
          rw [List.forall_mem_cons] at hbs
          simp only [List.forall_mem_cons]
          exact ⟨hbs.1, ih3 c hc hbs.2⟩

/- SKELETON · cancel_wf   (milestone 4; replace `sorry` with `by`, then these steps)
  The same shape as `insert_wf`, one case less to think about.
  1. Induction on the bids:                                                            R1
  2. nil: unfold and close:                                                             R3
  3. cons l ls ih: split `hs`, `hq`; `ih hs hq` as `ih1 ih2 ih3`:              R6, R7, R8, R12
     unfold one step of `cancelLevel`, split the `if`s:                             R4, R5
     h1 : l.px = px, h2 : n < l.qty (level reduced): replace `px` by `l.px`:           R13
       split in three; `l.qty - n > 0` by omega                                 R6, R7, R9, R11
     h1, ¬h2 (level dropped): the tail's facts are `hs`, `hq`, and the bound
       part comes from `hbs` on the tail                                            R7, R9
     otherwise (keep `l`): the head part is `ih3 l.px hl`                        R6, R7, R9
  Checkpoint: in the level-dropped case the goal is
    List.Pairwise (fun x y => x.px > y.px) ls ∧ (∀ x ∈ ls, 0 < x.qty) ∧ ∀ (c : ℤ), (∀ x ∈ l :: ls, x.px < c) → ∀ x ∈ ls, x.px < c
-/
-- MILESTONE (optional: change or delete)
-- Cancelling keeps the bids sorted and non-empty, and every price after it is an old price.
theorem cancel_wf (px : ℤ) (n : ℕ) (bids : List Level)
    (hs : bids.Pairwise (fun x y => x.px > y.px)) (hq : ∀ x ∈ bids, 0 < x.qty) :
    (cancelLevel px n bids).Pairwise (fun x y => x.px > y.px) ∧
      (∀ x ∈ cancelLevel px n bids, 0 < x.qty) ∧
      ∀ c, (∀ x ∈ bids, x.px < c) → ∀ x ∈ cancelLevel px n bids, x.px < c :=
  by
    induction bids with
    | nil => simp [cancelLevel]
    | cons l ls ih =>
      rw [List.pairwise_cons] at hs
      obtain ⟨hl, hs⟩ := hs
      rw [List.forall_mem_cons] at hq
      obtain ⟨hql, hq⟩ := hq
      obtain ⟨ih1, ih2, ih3⟩ := ih hs hq
      simp only [cancelLevel]
      split_ifs with h1 h2
      · subst h1
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.pairwise_cons]
          exact ⟨hl, hs⟩
        · simp only [List.forall_mem_cons]
          exact ⟨by omega, hq⟩
        · intro c hbs
          rw [List.forall_mem_cons] at hbs
          simp only [List.forall_mem_cons]
          exact hbs
      · refine ⟨hs, hq, ?_⟩
        intro c hbs
        rw [List.forall_mem_cons] at hbs
        exact hbs.2
      · refine ⟨?_, ?_, ?_⟩
        · simp only [List.pairwise_cons]
          exact ⟨ih3 l.px hl, ih1⟩
        · simp only [List.forall_mem_cons]
          exact ⟨hql, ih2⟩
        · intro c hbs
          rw [List.forall_mem_cons] at hbs
          simp only [List.forall_mem_cons]
          exact ⟨hbs.1, ih3 c hbs.2⟩

/- SKELETON · inv_mirror   (milestone 5; replace `sorry` with `by`, then these steps)
  1. Split `h : Inv b` into its five parts (`obtain` sees through `Inv`):               R8
  2. Unfold `Inv`, `mirror` and `Level.neg` in the goal, and move `map` out of
     `Pairwise` and `∀ ∈`:                                                  R4, R14, R15
  3. Split the goal in five; the two `qty` parts are `haq`, `hbq` as they are:   refine ⟨…⟩
  4. Each `Pairwise` part: the old one, with the relation changed by omega:        R16, R11
  5. Not crossed: `intro`, take the old fact for the swapped pair, then omega          R11
  Checkpoint: after step 2 the goal is
    List.Pairwise (fun a b => -a.px > -b.px) b.asks ∧
      List.Pairwise (fun a b => -a.px < -b.px) b.bids ∧
        (∀ j ∈ b.asks, 0 < j.qty) ∧ (∀ j ∈ b.bids, 0 < j.qty) ∧ ∀ j ∈ b.asks, ∀ j_1 ∈ b.bids, -j.px < -j_1.px
-/
-- MILESTONE (optional: change or delete)
-- The mirror of a well-formed book is well-formed.
theorem inv_mirror (b : Book) (h : Inv b) : Inv (mirror b) :=
  by
    obtain ⟨hb, ha, hbq, haq, hx⟩ := h
    simp only [Inv, mirror, List.pairwise_map, List.forall_mem_map, Level.neg]
    refine ⟨?_, ?_, haq, hbq, ?_⟩
    · exact ha.imp (fun h => by omega)
    · exact hb.imp (fun h => by omega)
    · intro y hy x hx'
      have := hx x hx' y hy
      omega

/- SKELETON · inv_limitBuy   (replace `sorry` with `by`, then these steps)
  Prove milestones 1–3 first.
  1. Split `h` into `hb ha hbq haq hx`:                                                 R8
  2. Milestone 1 for the asks, its three parts as `hs hq hl`:                       R12, R8
  3. Unfold `limitBuy`, split on `left = 0`, naming the condition `h0`:             R4, R5
  4. h0 (nothing rests): give the five parts; bids are unchanged; not crossed is
     milestone 2 with `c := x.px` for each bid `x`:                         refine ⟨…⟩, R9
  5. ¬h0 (the leftover rests at `px`): milestone 3 with `k := left` (positive by R17)
     as `hs' hq' hc`; give the five parts:                                  R17, R8, R9
     not crossed: for a bid `x` and an ask `y` left,
       hpy : px < y.px                    (milestone 1's third part, `h0` rules out
                                           `left = 0`)                                 R18
       then `hc y.px hpy` with milestone 2 for every old bid
  Checkpoint: after step 3 the second goal is
    Inv { bids := insertBid px (matchAsks px n b.asks).left b.bids, asks := (matchAsks px n b.asks).rest }
-/
-- BEGIN SPEC
theorem inv_limitBuy (px : ℤ) (n : ℕ) (b : Book) (h : Inv b) : Inv (limitBuy px n b).2 :=
-- END SPEC
  by
    obtain ⟨hb, ha, hbq, haq, hx⟩ := h
    obtain ⟨hs, hq, hl⟩ := match_rest px n b.asks ha haq
    simp only [limitBuy]
    split_ifs with h0
    · refine ⟨hb, hs, hbq, hq, ?_⟩
      intro x hx' y hy
      exact match_bound px n b.asks x.px (hx x hx') y hy
    · obtain ⟨hs', hq', hc⟩ := insert_wf px _ b.bids hb hbq (Nat.pos_of_ne_zero h0)
      refine ⟨hs', hs, hq', hq, ?_⟩
      intro x hx' y hy
      -- WHY: lots rested, so matching stopped before `y`: `y` is above the limit `px`.
      have hpy : px < y.px := (hl.resolve_left h0) y hy
      exact hc y.px hpy (fun z hz => match_bound px n b.asks z.px (hx z hz) y hy) x hx'

/- SKELETON · inv_limitSell   (replace `sorry` with `by`, then these steps)
  Prove milestone 5 and `inv_limitBuy` first.
  1. `(limitSell px n b).2` is, by definition, `mirror (limitBuy (-px) n (mirror b)).2`.
     So one `exact` with three lemmas, read from the outside in: milestone 5, then
     `inv_limitBuy` at `-px`, then milestone 5 for `b`:                                R19
-/
-- BEGIN SPEC
theorem inv_limitSell (px : ℤ) (n : ℕ) (b : Book) (h : Inv b) : Inv (limitSell px n b).2 :=
-- END SPEC
  by
    -- WHY: `(limitSell px n b).2` unfolds to `mirror (limitBuy (-px) n (mirror b)).2`.
    exact inv_mirror _ (inv_limitBuy (-px) n _ (inv_mirror b h))

/- SKELETON · inv_cancelBid   (replace `sorry` with `by`, then these steps)
  Prove milestone 4 first.
  1. Split `h` into its five parts; milestone 4 for the bids as `hs hq hc`:         R8, R12
  2. Give the five parts; not crossed: for a bid `x` left and an ask `y`,
     `hc y.px` with `hx` for every old bid:                                            R9
-/
-- BEGIN SPEC
theorem inv_cancelBid (px : ℤ) (n : ℕ) (b : Book) (h : Inv b) : Inv (cancelBid px n b) :=
-- END SPEC
  by
    obtain ⟨hb, ha, hbq, haq, hx⟩ := h
    obtain ⟨hs, hq, hc⟩ := cancel_wf px n b.bids hb hbq
    exact ⟨hs, ha, hq, haq, fun x hx' y hy => hc y.px (fun z hz => hx z hz y hy) x hx'⟩

/- SKELETON · inv_cancelAsk   (replace `sorry` with `by`, then these steps)
  1. As for `inv_limitSell`: milestone 5, `inv_cancelBid` at `-px`, milestone 5:      R19
-/
-- BEGIN SPEC
theorem inv_cancelAsk (px : ℤ) (n : ℕ) (b : Book) (h : Inv b) : Inv (cancelAsk px n b) :=
-- END SPEC
  by
    exact inv_mirror _ (inv_cancelBid (-px) n _ (inv_mirror b h))

-- Helper (see the SKELETON of `inv_reachable`): one operation keeps `Inv`.
theorem inv_exec (b : Book) (o : Op) (h : Inv b) : Inv (exec b o) := by
  cases o with
  | buy px n => exact inv_limitBuy px n b h
  | sell px n => exact inv_limitSell px n b h
  | cancelBid px n => exact inv_cancelBid px n b h
  | cancelAsk px n => exact inv_cancelAsk px n b h

-- Helper: `Inv` survives a whole run, from any well-formed book.
theorem inv_run (os : List Op) (b : Book) (h : Inv b) : Inv (run b os) := by
  -- WHY: `generalizing b`: the tail runs from `exec b o`, not from `b`.
  induction os generalizing b with
  | nil => exact h
  | cons o os ih => exact ih (exec b o) (inv_exec b o h)

/- SKELETON · inv_reachable   (replace `sorry` with `by`, then these steps)
  1. FIRST two helpers of your own, above this theorem (outside the spec regions):
       theorem inv_exec (b : Book) (o : Op) (h : Inv b) : Inv (exec b o)
     by cases on `o`, one theorem of (1) per operation:                                R20
       theorem inv_run (os : List Op) (b : Book) (h : Inv b) : Inv (run b os)
     by induction on `os`, letting `b` vary (the tail runs from `exec b o`):           R1
       nil: the goal is `h`
       cons o os ih: the goal is `ih` at `exec b o`, applied to `inv_exec`         R12, R19
  2. inv_reachable: `inv_run` from `emptyBook`; the empty book's `Inv` closes by
     `simp` with `Inv` and `emptyBook`                                                  R3
  Checkpoint: in `inv_run`'s cons case the goal is
    Inv (run b (o :: os))
-/
-- BEGIN SPEC
theorem inv_reachable (os : List Op) : Inv (run emptyBook os) :=
-- END SPEC
  by
    exact inv_run os emptyBook (by simp [Inv, emptyBook])

-- Helper (see the SKELETON of `no_trade_through`): matching fills at prices `≤ px`, and every
-- lot is either filled or left over.
theorem match_fills (px : ℤ) (n : ℕ) (asks : List Level) :
    (∀ f ∈ (matchAsks px n asks).fills, f.1 ≤ px) ∧
      filled (matchAsks px n asks).fills + (matchAsks px n asks).left = n := by
  induction asks generalizing n with
  | nil => cases n <;> simp [matchAsks, filled]
  | cons a asks ih =>
    cases n with
    | zero => simp [matchAsks, filled]
    | succ n =>
      simp only [matchAsks]
      split_ifs with h1 h2
      · simp [filled]
      · simp [filled]
        omega
      · obtain ⟨ih1, ih2⟩ := ih (n + 1 - a.qty)
        rw [List.forall_mem_cons]
        refine ⟨⟨by omega, ih1⟩, ?_⟩
        simp only [filled]
        omega

/- SKELETON · no_trade_through   (replace `sorry` with `by`, then these steps)
  1. FIRST a helper of your own, above this theorem (outside the spec regions):
       theorem match_fills (px : ℤ) (n : ℕ) (asks : List Level) :
           (∀ f ∈ (matchAsks px n asks).fills, f.1 ≤ px) ∧
             filled (matchAsks px n asks).fills + (matchAsks px n asks).left = n
     Proof: the induction of milestone 2 (R1, R2, R3, R4, R5). Stop: `simp [filled]`.
     Partial fill: `simp [filled]`, then `omega` on its own line (`simp [filled] <;> omega`
     works too, but the linter warns "Used `tac1 <;> tac2` where `(tac1; tac2)` would
     suffice": harmless). Whole fill: take `ih (n + 1 - a.qty)` apart, unfold the head fill
     with R7 and `filled`, then omega. Part (4) below uses its second half.
  2. no_trade_through: split the `∧`:                                         constructor
     buy side: the fills of `limitBuy` are `matchAsks`'s; the first half of the helper  R19
     sell side: `intro f hf`; unfold `limitSell` and `List.mem_map` in `hf`, and take
       out the buy fill `g` with `f = (-g.1, g.2)`:                            R4, R21, R22
       the buy side's bound for `g` at `-px` (of the mirror's asks), then omega
       (it reads `(-g.1, g.2).1` as `-g.1` by itself; `simp only` shows that first) R11, R4
  Checkpoint: after taking `g` out, the goal is
    px ≤ (-g.1, g.2).1
-/
-- BEGIN SPEC
theorem no_trade_through (px : ℤ) (n : ℕ) (b : Book) :
    (∀ f ∈ (limitBuy px n b).1, f.1 ≤ px) ∧ (∀ f ∈ (limitSell px n b).1, px ≤ f.1) :=
-- END SPEC
  by
    constructor
    · exact (match_fills px n b.asks).1
    · intro f hf
      simp only [limitSell, List.mem_map] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      -- WHY: in the mirror the sell is a buy at `-px`, so its fills are at prices `≤ -px`.
      have := (match_fills (-px) n (mirror b).asks).1 g hg
      simp only
      omega

-- Helper (see the SKELETON of `lots_conserved`): resting `k` lots adds `k` to the depth.
theorem insert_depth (px : ℤ) (k : ℕ) (bids : List Level) :
    depth (insertBid px k bids) = k + depth bids := by
  induction bids with
  | nil => simp [insertBid, depth]
  | cons b bids ih =>
    simp only [insertBid]
    split_ifs with h1 h2
    · simp only [depth]
    · simp only [depth]
      omega
    · simp only [depth]
      omega

/- SKELETON · lots_conserved   (replace `sorry` with `by`, then these steps)
  1. FIRST a helper of your own: resting `k` lots adds `k` to the depth.
       theorem insert_depth (px : ℤ) (k : ℕ) (bids : List Level) :
           depth (insertBid px k bids) = k + depth bids
     Proof: induction on the bids (R1); nil by `simp` (R3); cons: unfold one step of
     `insertBid`, split the `if`s (R4, R5), then `simp only [depth]` in each branch (R4).
     In the new-level-in-front branch that already closes the goal (both sides become the
     same sum), so an `omega` after it fails with "No goals to be solved". The merge and
     keep-head branches need `omega` after it (R11); keep-head is then
       b.qty + depth (insertBid px k bids) = k + (b.qty + depth bids)
     and `omega` uses `ih`. (`split_ifs with h1 h2 <;> simp only [depth] <;> omega` does all
     three at once: `<;>` runs `omega` only on the goals that are left.)
  2. lots_conserved: the second half of `match_fills` (see `no_trade_through`) as `h`:  R12
     unfold `limitBuy`, split on `left = 0`:                                        R4, R5
       nothing rests: omega                                                            R11
       the leftover rests: rewrite with `insert_depth`, then omega               rw, R11
  Checkpoint: in the second case, before the rewrite, the goal is
    filled (matchAsks px n b.asks).fills + depth (insertBid px (matchAsks px n b.asks).left b.bids) = n + depth b.bids
-/
-- BEGIN SPEC
theorem lots_conserved (px : ℤ) (n : ℕ) (b : Book) :
    filled (limitBuy px n b).1 + depth (limitBuy px n b).2.bids = n + depth b.bids :=
-- END SPEC
  by
    have h := (match_fills px n b.asks).2
    simp only [limitBuy]
    split_ifs with h0
    · omega
    · rw [insert_depth]
      omega

end H206

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every list function here recurses on the list, so every fact about it is an induction on the
    list (R1), with `generalizing n` when the tail is matched with fewer lots and `cases n` (R2)
    because `matchAsks n …` does not unfold for a variable `n`. Facts about sortedness need a
    price bound carried through the function, which is what milestones 2–4's `c` parts are.
    The sell side and `cancelAsk` are free once the buy side, `cancelBid` and the mirror are done.
H2. Shape of each cons case: `rw [List.pairwise_cons] at hs` and `rw [List.forall_mem_cons] at hq`
    (R6, R7), `obtain` the parts (R8), `simp only [f]` then `split_ifs with h1 h2` (R4, R5), then
    in each branch `simp only [List.pairwise_cons, List.forall_mem_cons]` on the goal and an
    `exact ⟨…⟩` (R9) built from the parts, `ih …` (R12), `lt_trans` (R10) and `by omega` (R11).
    In merge/cancel branches `subst h2` (R13) first. For `inv_mirror`: `List.pairwise_map`,
    `List.forall_mem_map` (R14, R15) and `Pairwise.imp` (R16).
H3. `inv_limitBuy`'s resting case (`¬h0`):
      `obtain ⟨hs', hq', hc⟩ := insert_wf px _ b.bids hb hbq (Nat.pos_of_ne_zero h0)`,
      `refine ⟨hs', hs, hq', hq, ?_⟩`, `intro x hx' y hy`,
      `exact hc y.px ((hl.resolve_left h0) y hy) (fun z hz => match_bound px n b.asks z.px (hx z hz) y hy) x hx'`.
    `inv_limitSell`: `exact inv_mirror _ (inv_limitBuy (-px) n _ (inv_mirror b h))`.
    `inv_run` cons: `exact ih (exec b o) (inv_exec b o h)`.
    Sell side of (3): `obtain ⟨g, hg, rfl⟩ := hf`, `have := (match_fills (-px) n (mirror b).asks).1 g hg`,
    `simp only`, `omega`.
-/
