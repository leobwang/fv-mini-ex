/- E176 | Global thread id decodes to block and thread | 2-3 min | Nat div/mod, unfold, rw with a side condition, Nat.add_mul_div_left, Nat.add_mul_mod_self_left, GPU kernels
GOAL
  A 1-D CUDA launch (x dimension only) runs blocks of `bd` threads (`blockDim.x`). Thread `t`
  (`threadIdx.x`, with `t < bd`) of block `b` (`blockIdx.x`) has global id `gid b t bd = t + bd * b`.
  Prove that the id decodes back: `gid / bd = b` and `gid % bd = t`. Then the warp instance: a warp is
  32 consecutive threads, so thread `tid = l + 32 * w` with lane `l < 32` is in warp `tid / 32 = w`
  and has lane id `tid % 32 = l`. All numbers are `Nat`; `/` rounds down and `%` is the remainder.
  Two sittings are possible: finish the block and the thread first (`block_of_gid`, `thread_of_gid`), then
  the warp instance, which only applies them.

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E176

-- BEGIN SPEC
-- CUDA: `int gid = threadIdx.x + blockDim.x * blockIdx.x;`   (b = blockIdx.x, t = threadIdx.x, bd = blockDim.x)
def gid (b t bd : Nat) : Nat := t + bd * b

-- CUDA: `int warp = threadIdx.x / 32;`   (warp id of thread `tid` inside its block)
def warpOf (tid : Nat) : Nat := tid / 32

-- CUDA: `int lane = threadIdx.x % 32;`   (lane id of thread `tid` inside its warp)
def laneOf (tid : Nat) : Nat := tid % 32
-- END SPEC

/- SKELETON · block_of_gid
  1. Unfold `gid`, so the goal is `(t + bd * b) / bd = b`                                    R1
  2. Prove `0 < bd` from `ht` (a block with a thread `t` in it is not empty)                 R2
  3. Split the quotient: `(t + bd * b) / bd` → `t / bd + b`, using step 2                    R3
  4. `t / bd` → `0`, using `ht`                                                              R4
  5. `0 + b` → `b` (`rw` then closes `b = b`)                                                R5
-/
-- BEGIN SPEC
theorem block_of_gid (b t bd : Nat) (ht : t < bd) : gid b t bd / bd = b :=
-- END SPEC
  by
  unfold gid
  have h0 : 0 < bd := Nat.zero_lt_of_lt ht
  rw [Nat.add_mul_div_left t b h0]
  rw [Nat.div_eq_of_lt ht]
  rw [Nat.zero_add]

/- SKELETON · thread_of_gid
  1. Unfold `gid`                                                                            R1
  2. Drop the multiple of `bd`: `(t + bd * b) % bd` → `t % bd`                               R6
  3. `t % bd` → `t`, using `ht` (`rw` then closes `t = t`)                                   R7
-/
-- BEGIN SPEC
theorem thread_of_gid (b t bd : Nat) (ht : t < bd) : gid b t bd % bd = t :=
-- END SPEC
  by
  unfold gid
  rw [Nat.add_mul_mod_self_left]
  rw [Nat.mod_eq_of_lt ht]

/- SKELETON · warp_lane_decode
  1. Both halves are the two theorems above at `bd = 32`, block `w`, thread `l`. `exact`
     unfolds `warpOf`, `laneOf` and `gid` while comparing (`gid w l 32` is `l + 32 * w`),
     so no `unfold` is needed: give it the pair of instances                                  R8
-/
-- BEGIN SPEC
theorem warp_lane_decode (w l : Nat) (hl : l < 32) :
    warpOf (l + 32 * w) = w ∧ laneOf (l + 32 * w) = l :=
-- END SPEC
  by
  exact ⟨block_of_gid w l 32 hl, thread_of_gid w l 32 hl⟩

end E176

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. After unfolding `gid`, the goals are `(t + bd * b) / bd = b` and `(t + bd * b) % bd = t`. `omega`
    cannot do this (`bd * b` is a product of two variables); the library lemmas for `(x + y * z) / y`
    and `(x + y * z) % y` can.
H2. Quotient: `rw [Nat.add_mul_div_left t b h0]` with `h0 : 0 < bd`, then `rw [Nat.div_eq_of_lt ht]`
    and `Nat.zero_add`. Remainder: `rw [Nat.add_mul_mod_self_left]`, then `rw [Nat.mod_eq_of_lt ht]`.
    The warp theorem is the first two with `bd := 32`.
H3. `have h0 : 0 < bd := Nat.zero_lt_of_lt ht`. Warp, in one line:
    `exact ⟨block_of_gid w l 32 hl, thread_of_gid w l 32 hl⟩`.
-/
