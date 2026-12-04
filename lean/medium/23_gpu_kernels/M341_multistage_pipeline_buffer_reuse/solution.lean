/- M341 | Multistage cp.async pipeline: when is buffer reuse safe? | 15-20 min | cp.async multistage pipeline model, write-after-read hazard, List.foldl state machine, induction generalizing, List.range_add, List.foldl_append, Function.update, Nat.sub_mod_eq_zero_of_mod_eq, Nat.div_add_mod, mathlib
GOAL
  A multistage GEMM main loop (CUTLASS sm80 `MmaMultistage`) keeps prefetched K-tiles in a ring of S
  shared-memory stages: tile j is copied (cp.async) into stage j % S, replacing what was there (`load`).
  With prefetch distance D, the prologue loads tiles 0, …, D − 1, and iteration t = 0, 1, … waits for
  tile t, passes a `__syncthreads()` barrier, loads tile t + D, then computes on stage t % S. A ring is
  `buf : ℕ → ℕ` (stage ↦ id of the tile it holds; `init` is the ring before the prologue), and
  `bufAt S D t init` is the ring when iteration t computes. `Safe S D`: every iteration reads its own
  tile, i.e. no prefetch overwrote a stage before it was read (no write-after-read hazard). Prove that
  loads missing a stage leave it unchanged (`load_miss`), that D < S is safe (`safe_of_lt`), and that
  every D ≥ S (S > 0) is unsafe (`not_safe_of_le`): D = S − 1 is the largest safe distance.
  Model: the whole CTA (thread block) runs as one thread. This order makes that sound: the barrier
  comes before the load, so for 1 ≤ D < S every warp has finished the `mma` that read the stage a load
  reuses. A copy completes when issued (`cp.async.wait_group` latency is out of scope), and t has no
  upper bound (the kernel stops at KT, the number of K-tiles).

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M341

-- BEGIN SPEC
-- `cp.async.cg.shared.global [smem + (j % S)*TILE], [gA + j*TILE], 16;` (`__pipeline_memcpy_async`):
-- tile `j` of the K loop goes to stage `j % S` of the ring, replacing the tile that stage held.
def load (S : ℕ) (buf : ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  Function.update buf (j % S) j

-- CUTLASS sm80 `MmaMultistage` (`cutlass/gemm/threadblock/mma_multistage.h`, D = Stages − 1):
-- `for (j = 0; j < D; ++j) load(j);`  then
-- `for (t = 0; ; ++t) { cp.async.wait_group(D - 1); __syncthreads(); load(t + D); mma(smem[t % S]); }`:
-- the ring when iteration `t` reaches `mma`, after the loads of tiles 0, 1, …, t + D in this order.
def bufAt (S D t : ℕ) (init : ℕ → ℕ) : ℕ → ℕ :=
  (List.range (t + D + 1)).foldl (load S) init

-- `mma(smem[t % S])` reads tile `t`, for every iteration and every initial ring: no prefetch has
-- overwritten stage `t % S` before iteration `t` read it.
def Safe (S D : ℕ) : Prop :=
  ∀ (t : ℕ) (init : ℕ → ℕ), bufAt S D t init (t % S) = t
-- END SPEC

variable {S D : ℕ}

/- SKELETON · load_miss
  1. Induct on the list of loads, keeping `buf` general: in the step the IH
     is needed for the ring after the first load, not for `buf`:              R2
  2. nil: no load, both sides are `buf b`:                                    rfl
  3. cons j l: split the hypothesis into "j misses b" and "l misses b":      R3, R4
  4. Do the first load, then use the IH at the new ring `load S buf j`:       R5, rw [ih _ hl]
  5. Unfold `load`; the written stage `j % S` is not `b`, so the update
     returns the old entry and the rewrite closes the goal:                  R1, R6
-/
-- BEGIN SPEC
theorem load_miss (b : ℕ) (l : List ℕ) (buf : ℕ → ℕ) (h : ∀ j ∈ l, j % S ≠ b) :
    l.foldl (load S) buf b = buf b :=
-- END SPEC
  by
    -- WHY: without `generalizing buf` the IH speaks about `buf`, but after the first load the ring is
    -- `load S buf j`.
    induction l generalizing buf with
    | nil => rfl
    | cons j l ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨hj, hl⟩ := h
      rw [List.foldl_cons, ih _ hl, load, Function.update_of_ne hj.symm]

/- SKELETON · safe_of_lt
  1. Open `Safe`: name the iteration and the initial ring:                     R8
  2. Unfold `bufAt`; turn `t + D + 1` into `t + 1 + D`; split the loads into
     tiles 0, …, t and the D prefetches t + 1, …, t + D; fold in two parts:    R1, R9 → R10 → R11
  3. The prefetches miss stage t % S: rw [load_miss]. It rewrites the OUTER
     fold (over the prefetches; the inner one is its starting ring) and adds
     the side goal `∀ j ∈ List.map …, j % S ≠ t % S`:                         R12
  4. Main goal: split off the last load of 0, …, t, which writes tile t to
     stage t % S; the rewrite closes the goal:                               R13 → R11 → R5 → R1 → R7
  5. Side goal: name j, its membership and the equation; turn the
     membership into `j = t + 1 + k` with `k < D`:                            R14, R15, R16
  6. The equation says S divides (t + 1 + k) − t, so S ≤ k + 1 ≤ D < S:        R17 → R18, then R19
-/
-- BEGIN SPEC
theorem safe_of_lt (hD : D < S) : Safe S D :=
-- END SPEC
  by
    intro t init
    -- WHY: `rw [load_miss]` hits the outer fold (over the D prefetches) and leaves its hypothesis as a
    -- second goal.
    rw [bufAt, Nat.add_right_comm, List.range_add, List.foldl_append, load_miss]
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, load,
        Function.update_self]
    · intro j hj heq
      rw [List.mem_map] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      rw [List.mem_range] at hk
      -- WHY: `omega` cannot reason about `% S` with a variable `S`; turn the equation into `S ∣ …`.
      have h1 := Nat.sub_mod_eq_zero_of_mod_eq heq
      have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
      omega

/- SKELETON · not_safe_of_le
  1. Assume `h : Safe S D`; the goal is `False`:                               R20
  2. Use `safe_of_lt` with distance D % S < S at iteration S * (D / S),
     from the ring `fun _ => 0`: have h1 := safe_of_lt … (S * (D / S)) …     R21
  3. Use `h` at iteration 0 from the same ring: have h0 := h 0 (fun _ => 0)   R20
  4. In h1: unfold `bufAt`; stage `S * (D / S) % S` is 0 and the loads are
     0, …, D, because `S * (D / S) + D % S = D`:                              R1, R22, R23
  5. In h0: unfold `bufAt`, simplify `0 % S` and `0 + D`; now h0 and h1 read
     the same stage after the same loads, so S * (D / S) = 0:                 R1, R24
  6. But S * (D / S) > 0 because 0 < S ≤ D; conclude:                          R25, R19
-/
-- BEGIN SPEC
theorem not_safe_of_le (hS : 0 < S) (hD : S ≤ D) : ¬ Safe S D :=
-- END SPEC
  by
    intro h
    -- WHY: iteration S * (D / S) at distance D % S performs the loads 0, …, D, as iteration 0 at
    -- distance D does, but must find tile S * (D / S) ≠ 0 in stage 0.
    have h1 := safe_of_lt (Nat.mod_lt D hS) (S * (D / S)) (fun _ => 0)
    have h0 := h 0 (fun _ => 0)
    rw [bufAt, Nat.mul_mod_right, Nat.div_add_mod] at h1
    rw [bufAt, Nat.zero_mod, Nat.zero_add] at h0
    have h2 := Nat.mul_pos hS (Nat.div_pos hD hS)
    -- WHY: `omega` treats the fold `List.foldl … (List.range (D + 1)) 0` as one unknown number, equal
    -- to 0 by h0 and to S * (D / S) by h1.
    omega

end M341

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `load_miss` is an induction on the list of loads. `safe_of_lt`: the loads 0, …, t + D are "up to t"
    (the last of them puts tile t in stage t % S) followed by D prefetches that all miss that stage
    (`load_miss`). `not_safe_of_le`: iteration S * (D / S) at distance D % S performs the same loads
    0, …, D as iteration 0 at distance D.
H2. `load_miss`: `induction l generalizing buf`, then the IH and `Function.update_of_ne` (R2, R6).
    `safe_of_lt`: `List.range_add` after `Nat.add_right_comm`, then `List.foldl_append` and
    `rw [load_miss]` (R9–R12); prefetch t + 1 + k hits stage t % S only if S ∣ k + 1 (R17, R18).
    `not_safe_of_le`: `safe_of_lt` at distance `D % S` (R21), then `Nat.div_add_mod` (R23).
H3. `load_miss`: `induction l generalizing buf with | nil => rfl | cons j l ih => …`, and in the cons case
    `rw [List.forall_mem_cons] at h; obtain ⟨hj, hl⟩ := h;
    rw [List.foldl_cons, ih _ hl, load, Function.update_of_ne hj.symm]`.
    `safe_of_lt`: `intro t init;
    rw [bufAt, Nat.add_right_comm, List.range_add, List.foldl_append, load_miss]`;
    goal 1: `rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, load,
    Function.update_self]`; goal 2: `intro j hj heq; rw [List.mem_map] at hj; obtain ⟨k, hk, rfl⟩ := hj;
    rw [List.mem_range] at hk; have h1 := Nat.sub_mod_eq_zero_of_mod_eq heq;
    have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1); omega`.
    `not_safe_of_le`: `intro h; have h1 := safe_of_lt (Nat.mod_lt D hS) (S * (D / S)) (fun _ => 0);
    have h0 := h 0 (fun _ => 0); rw [bufAt, Nat.mul_mod_right, Nat.div_add_mod] at h1;
    rw [bufAt, Nat.zero_mod, Nat.zero_add] at h0; have h2 := Nat.mul_pos hS (Nat.div_pos hD hS); omega`.
-/
