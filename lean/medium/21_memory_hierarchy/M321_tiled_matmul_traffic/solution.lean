/- M321 | Tiled matmul: traffic, reuse and the best tile | 15-20 min | tiled matmul, ideal cache, data reuse, Finset product, Finset.filter, Finset.sum_const, Finset.card_product, Nat division, Nat.div_eq_iff, Nat.div_le_div_left, omega, mathlib
GOAL
  `C = A * B` for n × n matrices, tiled into b × b tiles (`0 < b`, `b ∣ n`, so `n / b` tiles per side).
  `tile b I J` is the set of positions (row, column) of tile-row `I`, tile-column `J`. The
  output-stationary schedule, for each output tile (I, J) and each K < n / b, loads A-tile (I, K) and
  B-tile (K, J) from slow memory, then stores C-tile (I, J) once; `traffic n b` is the number of words
  it moves, `loadsA n b i k` the number of its steps (I, J, K) that load A's element (i, k). Prove:
  (1) `traffic n b * b = 2 * n ^ 3 + n ^ 2 * b`; (2) every element of A (i, k < n) is loaded exactly
  `n / b` times; (3) among the tile sizes that fit (`Fits n M b`: `0 < b`, `b ∣ n`, and three tiles,
  `3 * b ^ 2` words, fit in an SRAM of `M` words), the largest one moves the fewest words.

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M321

-- BEGIN SPEC
-- The b × b tile in tile-row I and tile-column J: the positions (row, column) with
-- I * b ≤ row < I * b + b and J * b ≤ column < J * b + b.
def tile (b I J : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (I * b) (I * b + b) ×ˢ Finset.Ico (J * b) (J * b + b)

-- Words moved by the output-stationary schedule with n / b tiles per side: for every output tile
-- (I, J) and every K, load A-tile (I, K) and B-tile (K, J); then store C-tile (I, J) once.
def traffic (n b : ℕ) : ℕ :=
  ∑ I ∈ Finset.range (n / b), ∑ J ∈ Finset.range (n / b),
    ((∑ K ∈ Finset.range (n / b), ((tile b I K).card + (tile b K J).card)) + (tile b I J).card)

-- The steps (I, J, K) of that schedule, one per inner-loop iteration.
def steps (n b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (n / b) ×ˢ Finset.range (n / b) ×ˢ Finset.range (n / b)

-- How many steps load A's element (i, k): those whose A-tile (I, K) contains it.
def loadsA (n b i k : ℕ) : ℕ :=
  ((steps n b).filter (fun t => (i, k) ∈ tile b t.1 t.2.2)).card

-- Tile size b is usable: positive, divides n, and an A-, a B- and a C-tile (3 * b ^ 2 words)
-- fit in an SRAM of M words.
def Fits (n M b : ℕ) : Prop := 0 < b ∧ b ∣ n ∧ 3 * b ^ 2 ≤ M
-- END SPEC

/- SKELETON · traffic_mul
  On paper: every tile holds b * b words. With q = n / b tiles per side the schedule makes q * q * q
  steps of 2 * (b * b) words and q * q stores of b * b words, so with n = b * q
  traffic * b = (2 * q³ * b² + q² * b²) * b = 2 * n ^ 3 + n ^ 2 * b.
  1. Write n as b * q, on hbn:                                            R1
  2. Unfold `traffic` and `tile`; count each tile, then each sum
     (one `simp only [traffic, tile, …]` with all six lemmas):           R2, R3, R4, R5, R6, R7
     checkpoint   ⊢ b * q / b * (b * q / b * (b * q / b * (b * b + b * b) + b * b)) * b =
                      2 * (b * q) ^ 3 + (b * q) ^ 2 * b
  3. Cancel `b * q / b` (one `rw` rewrites all three copies):            R8
     checkpoint   ⊢ q * (q * (q * (b * b + b * b) + b * b)) * b = 2 * (b * q) ^ 3 + (b * q) ^ 2 * b
  4. Finish:                                                              ring
-/
-- BEGIN SPEC
theorem traffic_mul (n b : ℕ) (hb : 0 < b) (hbn : b ∣ n) :
    traffic n b * b = 2 * n ^ 3 + n ^ 2 * b :=
-- END SPEC
  by
    obtain ⟨q, rfl⟩ := hbn
    simp only [traffic, tile, Finset.card_product, Nat.card_Ico, Nat.add_sub_cancel_left,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    -- WHY: all three `b * q / b` are the same term, so one `rw` cancels them all.
    rw [Nat.mul_div_cancel_left q hb]
    ring

/- SKELETON · loadsA_eq
  On paper: (i, k) lies in A-tile (I, K) exactly when I = i / b and K = k / b. So the steps that load
  it are (i / b, J, k / b) for each of the n / b values of J: the filtered set is the product
  {i / b} ×ˢ range (n / b) ×ˢ {k / b}, whose card is 1 * (n / b * 1).
  1. Prove the tile test once, for every I and K:                        R9
       mem : ∀ I K, (i, k) ∈ tile b I K ↔ i / b = I ∧ k / b = K
       proof: R9; simp only [tile, R10, R11]; R12 twice (on `i / b`, then `k / b`); R13
  2. The two tile indices are in range, R14 on `hi`, then on `hk`:        R14
     checkpoint   hI : i / b < n / b
  3. State the filtered set as a product, by membership of (I, J, K):     R15
       e : (steps n b).filter (fun t => (i, k) ∈ tile b t.1 t.2.2)
             = {i / b} ×ˢ Finset.range (n / b) ×ˢ {k / b}
       proof: simp only [steps, R16, R10, R17, R18, mem]
       checkpoint   ⊢ (I < n / b ∧ J < n / b ∧ K < n / b) ∧ i / b = I ∧ k / b = K ↔
                        I = i / b ∧ J < n / b ∧ K = k / b
       then finish with hI and hK                                        R13
  4. rw [loadsA, e], then count the product:                              R2 (twice), R19 (twice), R6
     checkpoint   ⊢ 1 * (n / b * 1) = n / b
  5. Finish:                                                              R13
-/
-- BEGIN SPEC
theorem loadsA_eq (n b i k : ℕ) (hb : 0 < b) (hbn : b ∣ n) (hi : i < n) (hk : k < n) :
    loadsA n b i k = n / b :=
-- END SPEC
  by
    have mem : ∀ I K, (i, k) ∈ tile b I K ↔ i / b = I ∧ k / b = K := by
      intro I K
      simp only [tile, Finset.mem_product, Finset.mem_Ico]
      -- WHY: `Nat.div_eq_iff` states "in tile I" as two bounds on `I * b`, which omega compares.
      rw [Nat.div_eq_iff hb, Nat.div_eq_iff hb]
      omega
    have hI := Nat.div_lt_div_of_lt_of_dvd hbn hi
    have hK := Nat.div_lt_div_of_lt_of_dvd hbn hk
    have e : (steps n b).filter (fun t => (i, k) ∈ tile b t.1 t.2.2)
        = {i / b} ×ˢ Finset.range (n / b) ×ˢ {k / b} := by
      ext ⟨I, J, K⟩
      simp only [steps, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton, mem]
      -- WHY: the range conditions on I and K follow from `hI`, `hK` once I = i / b, K = k / b.
      omega
    rw [loadsA, e, Finset.card_product, Finset.card_product, Finset.card_singleton,
      Finset.card_singleton, Finset.card_range]
    omega

/- SKELETON · largest_tile_best
  On paper: by Part 1, traffic n d = (2 * n ^ 3 + n ^ 2 * d) / d = 2 * n ^ 3 / d + n ^ 2 for every
  usable d. The second term does not depend on d, and the first shrinks as d grows. The largest
  usable tile b is at least every usable c, so it has the least traffic.
  1. Take the other tile `c` and its `hc`:                                R9
     `b` is at least `c`: hmax on `hc`, before step 2 takes `hc` apart
       hle : c ≤ b
  2. Take `hb` and `hc` apart; `Fits` is an `∧` of three facts, and
     the SRAM one is not needed any more:                                 R20
  3. Prove the traffic formula once, for every usable d:
       form : ∀ d, 0 < d → d ∣ n → traffic n d = 2 * n ^ 3 / d + n ^ 2
       proof: R21 on Part 1 at d (its `d ≠ 0` by R13):                    R9, R21
         checkpoint   h : traffic n d = (2 * n ^ 3 + n ^ 2 * d) / d
       then R22 at `h`, and `exact h`:                                    R22
  4. rw [form b …, form c …]:
     checkpoint   ⊢ 2 * n ^ 3 / b + n ^ 2 ≤ 2 * n ^ 3 / c + n ^ 2
  5. A bigger divisor gives a smaller quotient: R23 on `hle`, `hc`'s
     `0 < c`, with `a := 2 * n ^ 3`:                                      R23
  6. Finish:                                                              R13
-/
-- BEGIN SPEC
theorem largest_tile_best (n M b : ℕ) (hb : Fits n M b) (hmax : ∀ c, Fits n M c → c ≤ b) :
    ∀ c, Fits n M c → traffic n b ≤ traffic n c :=
-- END SPEC
  by
    intro c hc
    have hle := hmax c hc
    obtain ⟨hb0, hbn, -⟩ := hb
    obtain ⟨hc0, hcn, -⟩ := hc
    have form : ∀ d, 0 < d → d ∣ n → traffic n d = 2 * n ^ 3 / d + n ^ 2 := by
      intro d hd hdn
      -- WHY: Part 1 multiplied out; dividing back is exact because Part 1 is an equation.
      have h := Nat.eq_div_of_mul_eq_left (by omega) (traffic_mul n d hd hdn)
      rw [Nat.add_mul_div_right _ _ hd] at h
      exact h
    rw [form b hb0 hbn, form c hc0 hcn]
    -- WHY: the smaller divisor `c` gives the larger quotient, the core of "bigger tiles win".
    have h := Nat.div_le_div_left (a := 2 * n ^ 3) hle hc0
    omega

end M321

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is counting: after `obtain ⟨q, rfl⟩ := hbn` every tile card and every `∑` of a constant
    has a closed form (R2–R7), and `b * q / b` cancels (R8). Part 2 is a set equation in disguise:
    which (I, J, K) have (i, k) in their A-tile? Part 3 needs a formula for `traffic n d` with `d`
    only in a denominator.
H2. Part 2: first `mem : ∀ I K, (i, k) ∈ tile b I K ↔ i / b = I ∧ k / b = K` (unfold, then
    `rw [Nat.div_eq_iff hb, Nat.div_eq_iff hb]; omega`). Then show the filtered set equals
    `{i / b} ×ˢ Finset.range (n / b) ×ˢ {k / b}` with `ext ⟨I, J, K⟩`, `simp only [...]` and omega,
    using `Nat.div_lt_div_of_lt_of_dvd hbn hi` for `i / b < n / b`. Part 3: from Part 1,
    `Nat.eq_div_of_mul_eq_left` gives `traffic n d = (2 * n ^ 3 + n ^ 2 * d) / d`.
H3. Part 3: `rw [Nat.add_mul_div_right _ _ hd] at h` turns that into `2 * n ^ 3 / d + n ^ 2`; after
    `rw [form b hb0 hbn, form c hc0 hcn]`, `have := Nat.div_le_div_left (a := 2 * n ^ 3) hle hc0`
    and `omega`. Part 1 ends `rw [Nat.mul_div_cancel_left q hb]; ring`.
-/
