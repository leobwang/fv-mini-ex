/- M320 | MoE decode reads the union of routed experts | 15-20 min | roofline model, MoE decode, Finset.biUnion, Finset.card_le_card, Finset.card_biUnion_le, Finset.card_le_univ, Finset.eq_univ_of_forall, Fin, Nat.cast_le, le_min, calc, div_le_div_of_nonneg_left, positivity, linarith, mathlib
GOAL
  A mixture-of-experts (MoE) layer has E experts of e bytes each plus `shared` bytes that every
  token uses. A decode step for a batch of b tokens routes token t to the set `route t` of experts
  (`route : Fin b → Finset (Fin E)`), each of size topK. The step reads the shared bytes once and
  every expert in the read set U = ⋃ₜ route t once (KV-cache bytes are left out). Roofline time is
  M319's `kTime P β F Q = max (F / P) (Q / β)` (peak P flop/s, bandwidth β byte/s), and
  tokens/s = b / step time. Prove: (1) topK ≤ |U| ≤ min (b·topK) E, for b ≥ 1;
  (2) tokens/s ≤ β·b / (shared + topK·e), the active-parameter bound (stated for b ≥ 1 so that
  (1) applies; at b = 0 both sides are 0);
  (3) if every expert is routed to by some token, then U is all E experts and tokens/s equals the
  throughput b / kTime P β (2·A·b) (shared + E·e) of a dense layer that reads all of them.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M320

-- BEGIN SPEC
-- Roofline time (s) of a kernel with F flops and Q bytes on peak P flop/s and bandwidth β byte/s.
noncomputable def kTime (P β F Q : ℝ) : ℝ := max (F / P) (Q / β)

-- Read set of one MoE decode step: every expert that some token of the batch is routed to.
def readSet {b E : ℕ} (route : Fin b → Finset (Fin E)) : Finset (Fin E) :=
  Finset.univ.biUnion route

-- MoE decode step, batch b: 2 flops per active parameter (A per token) per token; reads the
-- shared bytes once plus e bytes for each expert in the read set.
noncomputable def moeStepTime {b E : ℕ} (P β A shared e : ℝ) (route : Fin b → Finset (Fin E)) :
    ℝ :=
  kTime P β (2 * A * b) (shared + (readSet route).card * e)

-- Decode throughput in tokens per second: one token per sequence per step.
noncomputable def moeTokensPerSec {b E : ℕ} (P β A shared e : ℝ)
    (route : Fin b → Finset (Fin E)) : ℝ :=
  b / moeStepTime P β A shared e route
-- END SPEC

/- SKELETON · readSet_card
  On paper: token 0 alone is routed to topK experts, all inside the read set, so |U| ≥ topK. The
  read set is a union of b sets of size topK, so |U| ≤ b * topK; and it is a set of experts, of
  which there are E.
  1. Unfold the read set:                                                          R1
     checkpoint   ⊢ topK ≤ (Finset.univ.biUnion route).card ∧
                      (Finset.univ.biUnion route).card ≤ min (b * topK) E
  2. Split the `∧` (`constructor`), then the `min` in the second goal:            R2
  3. `topK ≤ …`: token 0 is `⟨0, hb⟩ : Fin b`; it is in `Finset.univ`, so its
     experts lie in the union, so their number is at most the union's:          R4, R3 → R5 → R6
       h : (route ⟨0, hb⟩).card ≤ (Finset.univ.biUnion route).card
     then `hk` turns the left side into `topK` (rw … at h), and `exact h`:        R7
  4. `… ≤ b * topK`: the union bound with `s := Finset.univ`, `t := route`, then
     `hk` makes every term `topK` and simp sums the constant:                     R8, R9
     checkpoint   h : (Finset.univ.biUnion route).card ≤ b * topK
  5. `… ≤ E`: every set of experts is at most all of `Fin E`, then count `Fin E`:  R10, R11
     checkpoint   h : (Finset.univ.biUnion route).card ≤ E
-/
-- BEGIN SPEC
theorem readSet_card {b E topK : ℕ} (route : Fin b → Finset (Fin E)) (hb : 0 < b)
    (hk : ∀ t, (route t).card = topK) :
    topK ≤ (readSet route).card ∧ (readSet route).card ≤ min (b * topK) E :=
-- END SPEC
  by
    rw [readSet]
    constructor
    · -- WHY: `Fin b` may be empty; `hb` is what lets us name token 0.
      have h := Finset.card_le_card (Finset.subset_biUnion_of_mem route (Finset.mem_univ ⟨0, hb⟩))
      rw [hk] at h
      exact h
    · apply le_min
      · -- WHY: `s` and `t` are implicit in `card_biUnion_le`; name them so `have` knows the union.
        have h := Finset.card_biUnion_le (s := Finset.univ) (t := route)
        simp [hk] at h
        exact h
      · have h := Finset.card_le_univ (Finset.univ.biUnion route)
        rw [Fintype.card_fin] at h
        exact h

/- SKELETON · tokensPerSec_le_active
  On paper: the step reads at least shared + topK * e bytes (one token's experts, Part 1), and
  tokens/s ≤ β * b / bytes read (M319 Part 1). So
    b / max (compute) (bytes / β)  ≤  b / (bytes / β)  =  β * b / bytes  ≤  β * b / (shared + topK * e).
  1. Part 1's lower bound, cast into ℝ (`(readSet_card route hb hk).1` is the ℕ fact):   R12
       hU : (topK : ℝ) ≤ (readSet route).card
  2. Multiply it by `e` (R13 turns `he` into `0 ≤ e`):                                  R14, R13
       hQ : ↑topK * e ≤ ↑(readSet route).card * e
  3. Unfold the three definitions, outermost first:                                    R1
     checkpoint   ⊢ ↑b / max (2 * A * ↑b / P) ((shared + ↑(readSet route).card * e) / β) ≤
                      β * ↑b / (shared + ↑topK * e)
  4. `calc` through two middle terms (the `bytes` of the paper line is
     `shared + ↑(readSet route).card * e`):                                            R15
       _ ≤ ↑b / (bytes / β)          drop the compute term: R16 with R17, R17, R18
       _ = β * ↑b / bytes            R19, then R20 on `↑b * β`
       _ ≤ β * ↑b / (shared + ↑topK * e)
                                     R16 with R17, R17; the third goal is
     checkpoint   ⊢ shared + ↑topK * e ≤ shared + ↑(readSet route).card * e
     which `hQ` gives:                                                                 R21
-/
-- BEGIN SPEC
theorem tokensPerSec_le_active {b E topK : ℕ} (P β A shared e : ℝ)
    (route : Fin b → Finset (Fin E)) (hb : 0 < b) (hk : ∀ t, (route t).card = topK)
    (hβ : 0 < β) (hs : 0 < shared) (he : 0 < e) :
    moeTokensPerSec P β A shared e route ≤ β * b / (shared + topK * e) :=
-- END SPEC
  by
    -- WHY: the ℕ bound must be cast into ℝ before it can meet `e` and the division.
    have hU : (topK : ℝ) ≤ (readSet route).card := Nat.cast_le.mpr (readSet_card route hb hk).1
    have hQ := mul_le_mul_of_nonneg_right hU he.le
    rw [moeTokensPerSec, moeStepTime, kTime]
    calc _ ≤ (b : ℝ) / ((shared + (readSet route).card * e) / β) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
      _ = β * b / (shared + (readSet route).card * e) := by
          -- WHY: `mul_comm b β` would read the product in ℕ; the cast must be written.
          rw [div_div_eq_mul_div, mul_comm (b : ℝ) β]
      _ ≤ β * b / (shared + topK * e) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith

/- SKELETON · tokensPerSec_eq_dense
  On paper: every expert x is in some token's set, so x is in the read set; the read set is all
  of `Fin E`, E experts, and the step reads exactly the bytes of a dense layer holding all of them.
  1. Prove first   hall : readSet route = Finset.univ
       reduce to "every x is in it" and introduce x:                              R22, intro x
       get the token that x is routed to: obtain ⟨t, ht⟩ := hcov x
       unfold the read set and say what union membership means:                  R1, R23
       checkpoint   ⊢ ∃ a ∈ Finset.univ, x ∈ route a
       give the token, its membership in univ, and ht:                           R24 with R3
  2. Unfold, substitute `hall`, count `Fin E`, all in one `rw` list, in this order:
     moeTokensPerSec, moeStepTime, hall (R1), then R25, R11. After the first three names
     checkpoint   ⊢ ↑b / kTime P β (2 * A * ↑b) (shared + ↑Finset.univ.card * e) =
                      ↑b / kTime P β (2 * A * ↑b) (shared + ↑E * e)
     and after R25, R11 both sides are the same, so `rw` closes the goal itself:   R1, R25, R11
-/
-- BEGIN SPEC
theorem tokensPerSec_eq_dense {b E : ℕ} (P β A shared e : ℝ) (route : Fin b → Finset (Fin E))
    (hcov : ∀ x, ∃ t, x ∈ route t) :
    moeTokensPerSec P β A shared e route = b / kTime P β (2 * A * b) (shared + E * e) :=
-- END SPEC
  by
    have hall : readSet route = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      obtain ⟨t, ht⟩ := hcov x
      rw [readSet, Finset.mem_biUnion]
      exact ⟨t, Finset.mem_univ t, ht⟩
    -- WHY: `hall` can only fire once `moeStepTime` is unfolded and `readSet route` is visible;
    -- `Finset.univ.card` is not `E` by `rfl` here, so it must be counted (R25, R11).
    rw [moeTokensPerSec, moeStepTime, hall, Finset.card_univ, Fintype.card_fin]

end M320

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is three facts about one finite set: one member lies inside a union
    (`Finset.subset_biUnion_of_mem`, R5), a union is at most the sum of the sizes
    (`Finset.card_biUnion_le`, R8), and a set of `Fin E` has at most E elements
    (`Finset.card_le_univ`, R10). Part 2 is M319's quotient-by-a-max argument once the bytes
    are known to be at least `shared + topK * e` (Part 1, cast into ℝ). Part 3 shows that the read
    set is `Finset.univ` (`Finset.eq_univ_of_forall`, R22) and then only rewrites.
H2. Part 1: `rw [readSet]`, `constructor`, `apply le_min` on the second goal; each of the three goals
    starts with `have h := …` and is closed by `exact h` after one rewrite of `h`.
    Part 2: `have hU : (topK : ℝ) ≤ (readSet route).card := Nat.cast_le.mpr (readSet_card route hb hk).1`,
    then `rw [moeTokensPerSec, moeStepTime, kTime]` and a three-line `calc`.
    Part 3: `hall` by `Finset.eq_univ_of_forall` and `Finset.mem_biUnion`.
H3. Part 1, first goal: `have h := Finset.card_le_card (Finset.subset_biUnion_of_mem route
    (Finset.mem_univ ⟨0, hb⟩))`, `rw [hk] at h`. Second: `have h := Finset.card_biUnion_le
    (s := Finset.univ) (t := route)`, `simp [hk] at h`. Third: `have h := Finset.card_le_univ
    (Finset.univ.biUnion route)`, `rw [Fintype.card_fin] at h`.
    Part 2's steps: `div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)`,
    `rw [div_div_eq_mul_div, mul_comm (b : ℝ) β]`, and
    `apply div_le_div_of_nonneg_left (by positivity) (by positivity)` then `linarith` with
    `hQ := mul_le_mul_of_nonneg_right hU he.le` in the context.
    Part 3: `rw [moeTokensPerSec, moeStepTime, hall, Finset.card_univ, Fintype.card_fin]`.
-/
