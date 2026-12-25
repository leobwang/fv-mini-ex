/- M345 | Causal mask: skip, mask or pass each KV block | 15-20 min | FlashAttention-2 causal loop model, Triton causal mask, Finset.range sums, Finset.sum_congr, Finset.sum_eq_zero, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_lt_sum, if_pos, if_neg, split_ifs, Nat.mul_le_mul_left, Nat.mul_div_le, Nat.lt_mul_div_succ, Nat.div_lt_iff_lt_mul, Nat.pos_of_mul_pos_left, Nat.exists_eq_add_of_le, Nat.mod_add_div, omega, mathlib
GOAL
  One query row `i` of causal attention (it may only see keys `j ≤ i`) in Triton's FlashAttention-2
  kernel, with query blocks and KV blocks of the same width `B` (BLOCK_M = BLOCK_N; with the
  tutorial's 128 and 64 the masked diagonal stage would cover two KV blocks). KV block `bj` holds
  keys `c + B * bj` for `c < B`, and `g j : ℝ` is what key `j` adds to one entry of row i's output
  (e.g. exp(s_ij − m) · V[j][d] for score s_ij, the row's final max m and entry (j, d) of the value
  matrix V; the rescaling by the running max between blocks is left out). A masked key adds 0.
  `masked B i g bj` is block `bj` with the mask, `unmasked B g bj` without it. `naive nb B i g`
  masks all `nb` blocks of a context of `nb * B` keys; `kernel B i g` passes the blocks before the
  diagonal block `i / B` (ℕ division, the block holding key i) unmasked, masks only the diagonal
  block, and skips the rest.
  Prove (1) blocks below the diagonal need no mask, (2) blocks above it add 0, (3) `kernel = naive`
  when `i < nb * B` (so `0 < B`), and (4) the diagonal block needs its mask whenever it holds a key
  after i, which is when `i % B + 1 < B` (ℕ remainder: i is key `i % B` of its block).
  Two sittings are possible: finish (1) and (2), the blocks on either side of the diagonal, then (3) and (4).

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M345

-- BEGIN SPEC
-- Triton tutorial 06-fused-attention.py, `_attn_fwd_inner`, paraphrased for one query row
-- `offs_m = i` and BLOCK_M = BLOCK_N = B. STAGE 2 (diagonal) block:
-- `mask = offs_m[:, None] >= (start_n + offs_n[None, :])` and
-- `qk = qk * qk_scale + tl.where(mask, 0, -1.0e6)`, with `start_n = B * bj`, `offs_n = c`: key
-- `c + B * bj` counts only if it is ≤ i. A masked key's weight exp2(−1e6 − m) is taken as exactly 0
-- (the older FA2 tutorial wrote `tl.where(mask, qk, float("-inf"))`).
def masked (B i : ℕ) (g : ℕ → ℝ) (bj : ℕ) : ℝ :=
  ∑ c ∈ Finset.range B, if c + B * bj ≤ i then g (c + B * bj) else 0

-- STAGE 1 (off-diagonal) block, `qk = tl.dot(q, k)` with no mask: every key `c + B * bj` adds `g`.
def unmasked (B : ℕ) (g : ℕ → ℝ) (bj : ℕ) : ℝ :=
  ∑ c ∈ Finset.range B, g (c + B * bj)

-- Reference: the non-causal range `lo, hi = 0, N_CTX` over all `nb` KV blocks (N_CTX = nb * B),
-- with the causal mask applied in every block.
def naive (nb B i : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ bj ∈ Finset.range nb, masked B i g bj

-- The causal loop for the query block `start_m = i / B`: STAGE 1 `lo, hi = 0, start_m * BLOCK_M`
-- runs blocks 0 … i / B − 1 unmasked, then STAGE 2
-- `lo, hi = start_m * BLOCK_M, (start_m + 1) * BLOCK_M` runs the diagonal block i / B masked; the
-- blocks after it are never loaded.
def kernel (B i : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ bj ∈ Finset.range (i / B), unmasked B g bj + masked B i g (i / B)
-- END SPEC

/- SKELETON · pass_below
  1. Equal sums over `range B` → one key `c`, with `hc : c < B` (`apply`
     sees through `masked` and `unmasked` by itself):                        R2, R3
  2. The key is visible, `c + B * bj ≤ i`:
       block bj + 1 starts no later than block i / B                         R4
       block i / B starts at or before i                                     R5
       distribute `B * (bj + 1)`, so `omega` sees `B * bj`                   R6
  3. Take the `then` branch, proving its condition with `omega`; the
     rewrite closes the goal:                                                R8, R7
-/
-- BEGIN SPEC
theorem pass_below (B i : ℕ) (g : ℕ → ℝ) (bj : ℕ) (h : bj < i / B) :
    masked B i g bj = unmasked B g bj :=
-- END SPEC
  by
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    -- WHY: `bj < i / B` is `bj + 1 ≤ i / B`, so the lemma scales it to the start of block bj + 1.
    have h1 : B * (bj + 1) ≤ B * (i / B) := Nat.mul_le_mul_left B h
    have h2 : B * (i / B) ≤ i := Nat.mul_div_le i B
    -- WHY: omega treats `B * (bj + 1)` and `B * bj` as unrelated unknowns until this is distributed.
    rw [Nat.mul_add_one] at h1
    rw [if_pos (by omega)]

/- SKELETON · skip_above
  1. A sum `= 0` → one key `c` with `hc : c < B`, so `0 < B` (`apply` sees
     through `masked` by itself):                                            R9, R3
  2. The key is hidden, `¬ c + B * bj ≤ i`:
       the block after i / B starts after i (needs `0 < B`, by omega)        R10, R7
       block bj starts no earlier than block i / B + 1                        R4
  3. Take the `else` branch, proving its condition with `omega`; the
     rewrite closes the goal:                                                R8, R7
-/
-- BEGIN SPEC
theorem skip_above (B i : ℕ) (g : ℕ → ℝ) (bj : ℕ) (h : i / B < bj) :
    masked B i g bj = 0 :=
-- END SPEC
  by
    apply Finset.sum_eq_zero
    intro c hc
    rw [Finset.mem_range] at hc
    -- WHY: the lemma needs `0 < B`, which `c < B` gives.
    have h1 : i < B * (i / B + 1) := Nat.lt_mul_div_succ i (by omega)
    have h2 : B * (i / B + 1) ≤ B * bj := Nat.mul_le_mul_left B h
    rw [if_neg (by omega)]

/- SKELETON · kernel_eq_naive
  1. `0 < B`, since the context of `nb * B` keys holds key i:               R7, R11
  2. The diagonal block is one of the nb blocks, `i / B + 1 ≤ nb`:           R12
  3. Write nb as `i / B + 1 + r` (nb leaves the context):                    R13
  4. Unfold `naive`, split its sum at `i / B + 1` (the only `range (_ + _)`),
     split off the diagonal block (the only `range (_ + 1)`), unfold `kernel`: R1, R14, R15, R1
  5. Prove two facts with `intro`, then Part 1 / Part 2:
       below : ∀ bj ∈ Finset.range (i / B), masked B i g bj = unmasked B g bj   R3, Part 1
       above : ∀ k ∈ Finset.range r, masked B i g (i / B + 1 + k) = 0          Part 2, R7
     (`omega` gives Part 2's `i / B < i / B + 1 + k`)
  6. Rewrite the masked sum below the diagonal with `below` (only the right
     side has it), the tail with `above`, then `+ 0`; the rewrite closes
     the goal:                                                               R16, R17, R18
-/
-- BEGIN SPEC
theorem kernel_eq_naive (nb B i : ℕ) (g : ℕ → ℝ) (hi : i < nb * B) :
    kernel B i g = naive nb B i g :=
-- END SPEC
  by
    -- WHY: to `omega`, `nb * B` is one unknown, and `i < nb * B` makes it positive.
    have h0 : 0 < nb * B := by omega
    have hB : 0 < B := Nat.pos_of_mul_pos_left h0
    have hq : i / B + 1 ≤ nb := (Nat.div_lt_iff_lt_mul hB).2 hi
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
    -- WHY: `sum_range_add` only fits `range (i / B + 1 + r)`, and `sum_range_succ` only `range (i / B + 1)`.
    rw [naive, Finset.sum_range_add, Finset.sum_range_succ, kernel]
    have below : ∀ bj ∈ Finset.range (i / B), masked B i g bj = unmasked B g bj := by
      intro bj hbj
      rw [Finset.mem_range] at hbj
      exact pass_below B i g bj hbj
    have above : ∀ k ∈ Finset.range r, masked B i g (i / B + 1 + k) = 0 := by
      intro k _
      exact skip_above B i g (i / B + 1 + k) (by omega)
    rw [Finset.sum_congr rfl below, Finset.sum_eq_zero above, add_zero]

/- SKELETON · diagonal_needs_mask
  1. Choose a constant `g`, so that each sum counts the keys it lets in:    refine ⟨_, ?_⟩
  2. Prove `≠` from `<`: the masked block lets in fewer keys:                R19
  3. Compare the sums term by term; two goals, `hle` and `hlt`:              R20
  4. hle: `intro c hc`, then split the `if` and close each branch
     (`split_ifs <;> norm_num`):                                             R21, R22
  5. hlt: name the key right after i in its block, `i % B + 1`:              R23
       it is in `range B`                                                    R3, then `h`
       it is masked: `i % B + B * (i / B) = i`, so take the `else` branch    R24, R8, R7
       what is left is `0 <` the constant `g` at that key                    R22
-/
-- BEGIN SPEC
theorem diagonal_needs_mask (B i : ℕ) (h : i % B + 1 < B) :
    ∃ g : ℕ → ℝ, masked B i g (i / B) ≠ unmasked B g (i / B) :=
-- END SPEC
  by
    -- WHY: with every key adding 1, each sum counts the keys it lets in.
    refine ⟨fun _ => 1, ?_⟩
    apply ne_of_lt
    apply Finset.sum_lt_sum
    · intro c hc
      split_ifs <;> norm_num
    -- WHY: key `i % B + 1 + B * (i / B)` is `i + 1`, inside the diagonal block by `h`, after the query.
    · refine ⟨i % B + 1, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact h
      · have h1 : i % B + B * (i / B) = i := Nat.mod_add_div i B
        rw [if_neg (by omega)]
        norm_num

end M345

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Parts 1 and 2 are about one key `c` of one block: compare where block `bj` lies with where `i`
    lies (`B * (i / B) ≤ i < B * (i / B + 1)`). Part 3 cuts the naive loop into the blocks before the
    diagonal, the diagonal one, and the rest. Part 4: with `g` constant 1 both sums count keys, and
    the key `i % B + 1` of the diagonal block is after `i`.
H2. Part 1: `apply Finset.sum_congr rfl` (R2), then R4, R5, R6 and
    `rw [if_pos (by omega)]`. Part 2: `apply Finset.sum_eq_zero` (R9), then R10, R4 and
    `rw [if_neg (by omega)]`. Part 3: R11 for `0 < B`, R12, R13, split the sum (R14, R15), then
    rewrite with Parts 1 and 2 (R16, R17). Part 4: `g := fun _ => 1`, then R19, R20; `hle` by R21
    with R22, `hlt` with the witness `i % B + 1` (R23) and R24.
H3. Part 1: `have h1 : B * (bj + 1) ≤ B * (i / B) := Nat.mul_le_mul_left B h`,
    `have h2 : B * (i / B) ≤ i := Nat.mul_div_le i B`, `rw [Nat.mul_add_one] at h1`.
    Part 2: `have h1 : i < B * (i / B + 1) := Nat.lt_mul_div_succ i (by omega)`,
    `have h2 : B * (i / B + 1) ≤ B * bj := Nat.mul_le_mul_left B h`.
    Part 3: `have h0 : 0 < nb * B := by omega`, `have hB : 0 < B := Nat.pos_of_mul_pos_left h0`,
    `have hq : i / B + 1 ≤ nb := (Nat.div_lt_iff_lt_mul hB).2 hi`,
    `obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq`,
    `rw [naive, Finset.sum_range_add, Finset.sum_range_succ, kernel]`, prove `below` and `above`,
    then `rw [Finset.sum_congr rfl below, Finset.sum_eq_zero above, add_zero]`.
    Part 4: `refine ⟨fun _ => 1, ?_⟩`, `apply ne_of_lt`, `apply Finset.sum_lt_sum`;
    `hle`: `intro c hc`, `split_ifs <;> norm_num`; `hlt`: `refine ⟨i % B + 1, ?_, ?_⟩`, then
    `rw [Finset.mem_range]; exact h` and
    `have h1 : i % B + B * (i / B) = i := Nat.mod_add_div i B`, `rw [if_neg (by omega)]`, `norm_num`.
-/
