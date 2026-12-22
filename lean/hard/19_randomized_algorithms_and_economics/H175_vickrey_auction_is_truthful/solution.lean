/- H175 | Vickrey auction with n bidders | 1-1.5 h | mechanism design, dominant strategy, second price, tie-breaking, Function.update, Finset.sup, Finset.exists_max_image, ∃!, split_ifs, lt_trichotomy, omega, mathlib
GOAL
  A sealed-bid auction of one item among `n` bidders, numbered by `Fin n`. `b j : ℕ` is the bid of
  bidder `j` in cents. `Wins b i`: bidder `i` has the highest bid, and a tie goes to the lowest index.
  `price b i` is the highest bid among the others (`Finset.sup` is the maximum of `b` over a finite set,
  and `0` for the empty set). `util v b i : ℤ` is the utility of bidder `i` when the item is worth `v`
  to him: `v - price b i` if he wins and `0` if he loses. `Function.update b i x` is the bid list `b`
  with the bid of `i` replaced by `x`. Prove that bidding the true value `v` is a dominant strategy (no
  bid `x` ever earns more, whatever the others bid), and that every auction with at least one bidder
  (`[NeZero n]` says `n ≠ 0`) has exactly one winner (`∃!` means "there is exactly one").

GUIDE
  Entries R1–R27: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H175

-- BEGIN SPEC
-- Bidder `i` beats every lower index strictly and every higher index at least weakly.
def Wins {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : Prop :=
  (∀ j, j < i → b j < b i) ∧ ∀ j, i < j → b j ≤ b i

-- `if Wins b i then … else …` needs a way to decide `Wins b i`.
instance decWins {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : Decidable (Wins b i) := by
  unfold Wins; infer_instance

-- The second price: the highest bid among the bidders other than `i`.
def price {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : ℕ := (Finset.univ.erase i).sup b

-- Value minus price for the winner, 0 for a loser. The subtraction is in `ℤ`.
def util {n : ℕ} (v : ℕ) (b : Fin n → ℕ) (i : Fin n) : ℤ :=
  if Wins b i then (v : ℤ) - price b i else 0
-- END SPEC

/- SKELETON · price_update   (milestone 1; truthful rewrites with it)
  1. Replace `price` by its body (optional: R2 also works without it):         R1
       ⊢ (Finset.univ.erase i).sup (Function.update b i x) = (Finset.univ.erase i).sup b
  2. Same set on both sides, so compare the two bid lists on that set:         R2 → R3
       hj : j ∈ Finset.univ.erase i ⊢ Function.update b i x j = b j
  3. `j` is not `i`, so the update does not touch it:                          R4 → R5
-/
-- MILESTONE (optional: change or delete)
-- the price does not depend on your own bid
theorem price_update {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    price (Function.update b i x) i = price b i := by
  unfold price
  apply Finset.sup_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/- SKELETON · wins_iff_threshold   (milestone 2; milestones 3 and 4 start with it)
  1. Replace `Wins` by its body and evaluate the update at `i` itself:         R1 → R6
       ⊢ ((∀ j < i, Function.update b i x j < x) ∧ ∀ (j : Fin n), i < j → Function.update b i x j ≤ x) ↔
           (∀ j < i, b j < x) ∧ ∀ (j : Fin n), i < j → b j ≤ x
  2. Both sides have the same shape. Compare part by part:                     R7
  3. In each part, fix `j` and its hypothesis `hj`:                            R8
       hj : j < i ⊢ Function.update b i x j < x ↔ b j < x                      (first part)
  4. Again `j` is not `i`. Mind the direction of the `≠`:                      R9 → R5
-/
-- MILESTONE (optional: change or delete)
-- winning means passing a threshold that only the other bids determine
theorem wins_iff_threshold {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    Wins (Function.update b i x) i ↔ (∀ j, j < i → b j < x) ∧ ∀ j, i < j → b j ≤ x := by
  unfold Wins
  rw [Function.update_self]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun j hj => ?_
    rw [Function.update_of_ne hj.ne]
  · refine forall₂_congr fun j hj => ?_
    -- WHY: `hj : i < j` gives `i ≠ j`; `update_of_ne` wants `j ≠ i`, hence the prime.
    rw [Function.update_of_ne hj.ne']

/- SKELETON · lose_means_high_rival   (milestone 3; truthful uses it when `v` loses)
  1. Suppose not, and use `h` to turn `False` into "`v` wins":                 R10 → R11
  2. Milestone 2 states that with thresholds:                                  R12
       hc : ¬v ≤ price b i ⊢ (∀ j < i, b j < v) ∧ ∀ (j : Fin n), i < j → b j ≤ v
  3. Both parts follow from one fact. Prove it with `have`:
       key : ∀ j, j ≠ i → b j < v
       a rival's bid is at most the maximum over the rivals, then arithmetic   R3 → R14 → R13 → R15
  4. Use `key` in each part:                                                   R16 → R9, R17
-/
-- MILESTONE (optional: change or delete)
-- if bidding `v` loses, the item would have cost at least `v`
theorem lose_means_high_rival {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (v : ℕ)
    (h : ¬ Wins (Function.update b i v) i) : v ≤ price b i := by
  by_contra hc
  apply h
  rw [wins_iff_threshold]
  have key : ∀ j, j ≠ i → b j < v := by
    intro j hj
    -- WHY: the type is written out so that `omega` sees `price b i`, not its body.
    have hle : b j ≤ price b i :=
      Finset.le_sup (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact key j hj.ne
  · exact (key j hj.ne').le

/- SKELETON · win_means_price_le   (milestone 4; truthful uses it when `v` wins)
  1. Milestone 2 inside `h`, then name its two parts:                          R12 → R18
  2. A maximum is at most `x` when every element is:                           R19 → R3
       h1 : ∀ j < i, b j < x, h2 : ∀ (j : Fin n), i < j → b j ≤ x, hj : j ∈ Finset.univ.erase i ⊢ b j ≤ x
  3. `j` is not `i`, so it is below or above. One part of `h` covers each:     R4 → R20 → R17
-/
-- MILESTONE (optional: change or delete)
-- a winner never pays more than his own bid
theorem win_means_price_le {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (x : ℕ)
    (h : Wins (Function.update b i x) i) : price b i ≤ x := by
  rw [wins_iff_threshold] at h
  obtain ⟨h1, h2⟩ := h
  apply Finset.sup_le
  intro j hj
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
  · exact (h1 j hlt).le
  · exact h2 j hgt

/- SKELETON · truthful
  1. Replace `util` by its body, then milestone 1 once for each bid:           R1, rw [milestone 1]
       ⊢ (if Wins (Function.update b i x) i then ↑v - ↑(price b i) else 0) ≤
           if Wins (Function.update b i v) i then ↑v - ↑(price b i) else 0
  2. Does `x` win? Does `v` win? Four goals:                                   R21
  3. Same outcome for both bids: the two sides are equal:                      R15
  4. Only `x` wins, or only `v` wins: add the milestone (3 or 4) that speaks
     about bidding `v`, then arithmetic:                                       `have`, R15
-/
-- BEGIN SPEC
theorem truthful {n : ℕ} (v : ℕ) (b : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    util v (Function.update b i x) i ≤ util v (Function.update b i v) i :=
-- END SPEC
  by
    unfold util
    rw [price_update, price_update]
    split_ifs with hx hv hv
    · omega
    · have h1 := lose_means_high_rival b i v hv
      omega
    · have h1 := win_means_price_le b i v hv
      omega
    · omega

/- SKELETON · exists_first_max   (milestone 5; unique_winner starts with it)
  1. Some bidder `m` has a maximal bid (`Fin n` is nonempty, `0` is in it):    R22
       hm : ∀ x' ∈ Finset.univ, b x' ≤ b m
  2. So the set of all bidders with a maximal bid is nonempty. State it:       R24
       hne : (Finset.univ.filter fun j => ∀ k, b k ≤ b j).Nonempty
  3. Take the smallest index in that set:                                      R23
       hw : w ∈ {j | ∀ (k : Fin n), b k ≤ b j}
  4. Give `w`; both parts are memberships read in one direction or the other:  R16, R24
-/
-- MILESTONE (optional: change or delete)
-- among the bidders with a maximal bid there is a first one
theorem exists_first_max {n : ℕ} [NeZero n] (b : Fin n → ℕ) :
    ∃ w, (∀ k, b k ≤ b w) ∧ ∀ j, (∀ k, b k ≤ b j) → w ≤ j := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ b ⟨0, Finset.mem_univ 0⟩
  have hne : (Finset.univ.filter fun j => ∀ k, b k ≤ b j).Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun k => hm k (Finset.mem_univ k)⟩⟩
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ id hne
  refine ⟨w, (Finset.mem_filter.mp hw).2, fun j hj => ?_⟩
  exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/- SKELETON · unique_winner
  1. Take the `w` of milestone 5 and name its two facts:                       R18
       hmax : ∀ (k : Fin n), b k ≤ b w, hfirst : ∀ (j : Fin n), (∀ (k : Fin n), b k ≤ b j) → w ≤ j
  2. Prove `hw : Wins b w` with `have`:                                        R16
       higher indices: `hmax` is enough
       lower indices, hj : j < w ⊢ b j < b w: suppose not. Then `j` has a
       maximal bid too, which contradicts `hfirst`:                            R10 → R15
  3. `w` is the witness; what is left is uniqueness:                           R25 → R3
       hw : Wins b w, hy : Wins b y ⊢ y = w
  4. Compare `y` and `w`. When they differ, each of them claims to beat the
     other; read off both claims and find the contradiction:                   R26 → R27 → R15
-/
-- BEGIN SPEC
theorem unique_winner {n : ℕ} [NeZero n] (b : Fin n → ℕ) : ∃! i, Wins b i :=
-- END SPEC
  by
    obtain ⟨w, hmax, hfirst⟩ := exists_first_max b
    have hw : Wins b w := by
      refine ⟨fun j hj => ?_, fun j _ => hmax j⟩
      by_contra hc
      have hall : ∀ k, b k ≤ b j := by
        intro k
        have h1 := hmax k
        omega
      have hle := hfirst j hall
      omega
    refine ⟨w, hw, ?_⟩
    intro y hy
    rcases lt_trichotomy y w with h | h | h
    · have h1 := hw.1 y h
      have h2 := hy.2 w h
      omega
    · exact h
    · have h1 := hy.1 w h
      have h2 := hw.2 y h
      omega

end H175

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Your bid decides whether you win, never what you pay (milestone 1). So there is one fixed price `p`,
    and winning is worth `v - p` whatever you bid. If bidding `v` wins, then `v - p` is at least 0; if it
    loses, `v - p` is at most 0 (milestones 4 and 3). For the winner: the highest bid may occur several
    times, so choose the lowest index among those bidders.
H2. Milestone 1 is R1 → R2 → R3 → R4 → R5. Milestone 2 is R1 → R6 → R7, then R8 → R9 → R5 twice.
    Milestones 3 and 4 rewrite with milestone 2 and then use R13 (each bid ≤ the maximum) and R19 (the
    maximum ≤ a bound). `truthful` is R21 followed by R15 in every goal, after a `have` from milestone 3
    or 4 in the two mixed ones. In `unique_winner`, two winners `y < w` give `b y < b w` (from `w`) and
    `b w ≤ b y` (from `y`).
H3. Milestone 1 ends with `rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]`.
    Milestone 3, inside `key`: `have hle : b j ≤ price b i :=`
    `Finset.le_sup (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)`, then `omega`.
    `truthful`: `unfold util; rw [price_update, price_update]; split_ifs with hx hv hv`; in the second goal
    `have h1 := lose_means_high_rival b i v hv`, in the third `have h1 := win_means_price_le b i v hv`.
    `unique_winner`: after `rcases lt_trichotomy y w with h | h | h`, the first goal is
    `have h1 := hw.1 y h`, `have h2 := hy.2 w h`, `omega`.
-/
