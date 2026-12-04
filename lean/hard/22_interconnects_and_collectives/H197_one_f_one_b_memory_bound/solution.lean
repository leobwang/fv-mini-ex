/- H197 | 1F1B: a valid stage order with at most p − s activations in flight | 1.5-2 h | pipeline parallelism, 1F1B, PipeDream-flush, activation memory, inductive types, List.flatMap, List.take_append, List.countP, List.Perm, prefix reasoning, induction, omega, mathlib
GOAL
  Pipeline parallelism: p stages, one batch of m microbatches. Stage `s < p` runs a forward `F k` and
  a backward `B k` for every microbatch `k < m`. A forward stores k's activation and the backward frees
  it, so after the first j ops `L.take j` of the stage's op list L, the stage holds `inflight (L.take j)`
  = (number of forwards) − (number of backwards) among those j ops. The 1F1B order
  `ops p s m` runs `w = warm p s m = min (p − s) m` forwards, then the pairs (B k, F (w + k)), then the
  last w backwards. Prove: `ops p s m` is a permutation (`List.Perm`, same elements up to order) of all
  m forwards and m backwards; every prefix that contains `B k` contains `F k`; every prefix holds
  between 0 and w ≤ p − s activations; and w is reached, while GPipe (all F, then all B) reaches m.

GUIDE
  Entries R1–R34: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H197

/- MODEL: PipeDream-flush (the 1F1B schedule of Megatron-LM), reduced to this subset.
  · Stages are `s < p` and microbatches are `k < m`, natural numbers. An op of stage s is a forward
    `Op.F k` or a backward `Op.B k` of microbatch k; a stage's work is a `List Op`, run left to right.
  · Links: none modeled. Only one stage's own op order is: no messages between stages, no timing,
    no cross-stage ordering or deadlock check. "Valid" means valid for this stage (B k after F k on
    it, every op exactly once). No crashes, no losses.
  · A forward STORES an activation and a backward FREES one: `inflight l` counts what is held after l.
  · 1F1B: `warmup` runs w = min (p − s) m forwards, `steady` runs m − w pairs (backward k, then
    forward w + k), `cooldown` runs the w backwards still owed. Megatron-LM counts p − s − 1 warm-up
    forwards and writes the steady pair as forward-then-backward: the op order is the same.
  · GPipe (`gpipe m`) runs all m forwards, then all m backwards. Each order has 2m ops.
  · The only freedom is the order of a stage's 2m ops: `ops` fixes one, and the theorems check it.
-/

-- BEGIN SPEC
-- A forward or a backward pass of microbatch `k` on this stage.
inductive Op where
  | F (k : ℕ)
  | B (k : ℕ)
  deriving DecidableEq, Repr

def Op.isF : Op → Bool
  | .F _ => true
  | .B _ => false

def Op.isB : Op → Bool
  | .F _ => false
  | .B _ => true

-- Activations held after running `l`: forwards done minus backwards done.
def inflight (l : List Op) : ℤ := (l.countP Op.isF : ℤ) - (l.countP Op.isB : ℤ)

-- The forwards stage `s` runs before its first backward. (Megatron-LM: num_warmup_microbatches
-- = min (p - s - 1) m, then its steady loop starts with one more forward if any is left.)
def warm (p s m : ℕ) : ℕ := min (p - s) m

-- Warm-up: F 0, …, F (w - 1).
def warmup (w : ℕ) : List Op := (List.range w).map Op.F

-- Steady state, r pairs: B k, then F (w + k).
def steady (w r : ℕ) : List Op := (List.range r).flatMap fun k => [Op.B k, Op.F (w + k)]

-- Cool-down: B r, …, B (r + w - 1).
def cooldown (w r : ℕ) : List Op := (List.range w).map fun k => Op.B (r + k)

-- The 1F1B order of stage `s`.
def ops (p s m : ℕ) : List Op :=
  warmup (warm p s m) ++ steady (warm p s m) (m - warm p s m) ++
    cooldown (warm p s m) (m - warm p s m)

-- The GPipe order: every forward, then every backward.
def gpipe (m : ℕ) : List Op := (List.range m).map Op.F ++ (List.range m).map Op.B
-- END SPEC

/- SKELETON · inflight_append   (milestone 1: used by milestone 3 and ops_inflight_bounds)
  1. Unfold `inflight`; each count over `l₁ ++ l₂` is a sum of two counts:        R1
  2. Move the casts ℕ → ℤ inward, so ↑(a + b) becomes ↑a + ↑b:                    R2
  3. What is left is an identity of commutative rings:                          ring
-/
-- MILESTONE (optional: change or delete)
theorem inflight_append (l₁ l₂ : List Op) :
    inflight (l₁ ++ l₂) = inflight l₁ + inflight l₂ := by
  simp only [inflight, List.countP_append]
  push_cast
  ring

/- SKELETON · steady_succ   (milestone 2: used by milestones 3, 4 and 5)
  One more steady pair goes at the END of the list, so induction on r can peel it off.
  1. Unfold `steady`, write `List.range (r + 1)` as `List.range r ++ [r]` and split
     the flatMap over `++`:                                                       R3
       checkpoint   ⊢ … ++ List.flatMap (fun k => [Op.B k, Op.F (w + k)]) [r] = … ++ [Op.B r, Op.F (w + r)]
  2. A flatMap over the one-element list `[r]` is that element's pair:          rfl
-/
-- MILESTONE (optional: change or delete)
theorem steady_succ (w r : ℕ) : steady w (r + 1) = steady w r ++ [Op.B r, Op.F (w + r)] := by
  simp only [steady, List.range_succ, List.flatMap_append]
  rfl

/- SKELETON · steady_inflight   (milestone 3: used by ops_inflight_bounds)
  Prove milestones 1 and 2 first. In the steady phase every backward is followed at once by a
  forward, so the whole phase changes `inflight` by 0, and a prefix by 0 or −1.
  1. Induction on r:                                                              R4
  2. r = 0: `steady w 0` is `[]`; unfold `steady` and `inflight`:               simp
  3. r + 1: split the induction hypothesis into its two parts, rewrite with
     milestone 2, and split the goal into the total and the `∀ j` part:          R5, rw, R6
  4. Total: milestone 1 and the hypothesis; the pair [B r, F _] adds 0:          rw, simp
  5. Prefix j: split the `take` over `++`, then milestone 1:                      R7, rw
       checkpoint   ⊢ -1 ≤ inflight (List.take j (steady w r)) + inflight (List.take (j - (steady w r).length) [Op.B r, Op.F (w + r)]) ∧ …
     Case on whether the prefix ends inside the old list:                         R8
       inside: the second `take` is `take 0`; then the hypothesis at j:          R9, R12
       past it: the first `take` is the whole old list (side goal by R13);
       the second takes 0, 1 or ≥ 2 ops of the pair, one goal each:              R10, R11, simp
-/
-- MILESTONE (optional: change or delete)
theorem steady_inflight (w r : ℕ) :
    inflight (steady w r) = 0 ∧
      ∀ j, -1 ≤ inflight ((steady w r).take j) ∧ inflight ((steady w r).take j) ≤ 0 := by
  induction r with
  | zero => simp [steady, inflight]
  | succ r ih =>
    obtain ⟨h0, hj⟩ := ih
    rw [steady_succ]
    refine ⟨?_, fun j => ?_⟩
    · rw [inflight_append, h0]
      simp [inflight, Op.isF, Op.isB]
    · rw [List.take_append, inflight_append]
      by_cases hle : j ≤ (steady w r).length
      · rw [Nat.sub_eq_zero_of_le hle]
        simpa [inflight] using hj j
      · rw [List.take_of_length_le (by omega), h0]
        -- WHY: a prefix of a two-op list takes 0, 1 or both ops: one goal per case.
        rcases j - (steady w r).length with _ | _ | i <;> simp [inflight, Op.isF, Op.isB]

/- SKELETON · steady_fwd   (milestone 4: used by ops_fwd_before_bwd)
  Prove milestone 2 first. For k ≥ w, F k is the second op of pair k − w, which comes before
  pair k, the one that starts with B k. (k < w is the warm-up's business, not this lemma's.)
  1. Induction on r. `h` mentions r, so `induction` carries it into the hypothesis:  R4
  2. r = 0: `h` says B k is in a prefix of `[]`:                                  R15
  3. r + 1: milestone 2, then split the `take`, in `h` and in the goal:           R14, R7
       checkpoint   h : Op.B k ∈ List.take i (steady w r) ++ List.take (i - (steady w r).length) [Op.B r, Op.F (w + r)]
     Case on i ≤ (steady w r).length:                                             R8
       yes: both second `take`s are `take 0` (R9, R14); drop `take 0` and
            `++ []` in `h` and the goal; then the hypothesis:                     simp only, exact
       no: both first `take`s are the whole old list (R10, R14). Then k ≤ r,
         from two cases of `h`:                                                   R16
           B k in the old list (R10 left no `take` there):                        R15, R13
           B k in a prefix of the pair: out of the `take` first:                  R17, R15, R13
       F k is in the old list: its left part, then name the pair k − w:        R18, R19
-/
-- MILESTONE (optional: change or delete)
theorem steady_fwd (w r : ℕ) (hw : 0 < w) (i k : ℕ) (hk : w ≤ k)
    (h : Op.B k ∈ (steady w r).take i) : Op.F k ∈ (steady w r).take i := by
  induction r with
  | zero => simp [steady] at h
  | succ r ih =>
    rw [steady_succ, List.take_append] at h ⊢
    by_cases hle : i ≤ (steady w r).length
    · rw [Nat.sub_eq_zero_of_le hle] at h ⊢
      simp only [List.take_zero, List.append_nil] at h ⊢
      exact ih h
    · rw [List.take_of_length_le (by omega)] at h ⊢
      have hkr : k ≤ r := by
        rcases List.mem_append.1 h with h | h
        · simp [steady] at h
          omega
        · have h' := List.mem_of_mem_take h
          simp at h'
          omega
      refine List.mem_append_left _ ?_
      simp only [steady, List.mem_flatMap, List.mem_range]
      exact ⟨k - w, by omega, by simp; omega⟩

/- SKELETON · steady_perm   (milestone 5: used by ops_perm)
  Prove milestone 2 first. The steady phase is a reordering of its backwards followed by its forwards.
  1. Induction on r:                                                              R4
  2. r = 0: both sides are `[]`:                                                 simp
  3. r + 1: milestone 2 on the left; on the right, peel the last index off
     both ranges and push `map` through `++`:                                     rw, R3, R20
  4. Replace `steady w r` by the hypothesis's reordering, keeping a goal:         R21, R22
  5. Regroup `++` to the right and drop the common front (the old backwards):     R23, R22
       checkpoint   ⊢ (List.map (fun k => Op.F (w + k)) (List.range r) ++ [Op.B r, Op.F (w + r)]).Perm ([Op.B r] ++ (List.map (fun k => Op.F (w + k)) (List.range r) ++ [Op.F (w + r)]))
  6. B r moves from the middle to the front:                                      R24
-/
-- MILESTONE (optional: change or delete)
theorem steady_perm (w r : ℕ) :
    (steady w r).Perm ((List.range r).map Op.B ++ (List.range r).map fun k => Op.F (w + k)) := by
  induction r with
  | zero => simp [steady]
  | succ r ih =>
    rw [steady_succ]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    refine (ih.append_right _).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact List.perm_middle

/- SKELETON · ops_perm
  In this theorem and the three below, `:=` ends the spec and the hole is the `sorry` on the line
  after `-- END SPEC`: replace it with `by` and indented tactics (the milestones already start with
  `:= by`). Without `by`, Lean reads the first tactic as a term: `intro h` gives "Unknown
  identifier `intro`", and a first `have` is read as a term-mode `have`, so the error lands on the
  next tactic ("Unknown identifier `exact`").
  Prove milestone 5 first. Every microbatch gets one forward and one backward.
  1. First, for arbitrary w and r (a `have key : ∀ w r, … := by`), prove
       (warmup w ++ steady w r ++ cooldown w r).Perm
         ((List.range (w + r)).map Op.F ++ (List.range (r + w)).map Op.B)
     a. Split both ranges at their first summand; `map` through `++`, `map` of `map`:  R25, R20
       checkpoint   ⊢ (warmup w ++ steady w r ++ cooldown w r).Perm (List.map Op.F (List.range w) ++ List.map (Op.F ∘ fun x => w + x) (List.range r) ++ (List.map Op.B (List.range r) ++ List.map (Op.B ∘ fun x => r + x) (List.range w)))
     b. Replace `steady w r` by milestone 5, inside two `++`s:                    R21, R22
     c. Unfold `warmup`, `cooldown`, regroup, drop the warm-up forwards:          R23, R22
     d. Regroup to the left; with the cool-down kept at the end, swap the
        steady backwards and forwards:                                             R23, R26, R22
  2. Use `key` at w = warm p s m and r = m − w. Turn w + (m − w) and
     (m − w) + w into m, with w ≤ m:                                              R27, R28
-/
-- BEGIN SPEC
theorem ops_perm (p s m : ℕ) :
    (ops p s m).Perm ((List.range m).map Op.F ++ (List.range m).map Op.B) :=
-- END SPEC
  by
    have key : ∀ w r, (warmup w ++ steady w r ++ cooldown w r).Perm
        ((List.range (w + r)).map Op.F ++ (List.range (r + w)).map Op.B) := by
      intro w r
      rw [List.range_add, List.range_add]
      simp only [List.map_append, List.map_map]
      refine (((steady_perm w r).append_left _).append_right _).trans ?_
      simp only [warmup, cooldown, List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    have h := key (warm p s m) (m - warm p s m)
    have hwm : warm p s m ≤ m := min_le_right _ _
    rwa [Nat.add_sub_cancel' hwm, Nat.sub_add_cancel hwm] at h

/- SKELETON · ops_fwd_before_bwd
  Prove milestone 4 first. (Start the proof with `by` after `-- END SPEC`.)
  1. Introduce `h`. The case m = 0 has no ops: split it off, then `h` is false:    R29, R15
  2. Facts: 0 < warm p s m (from s < p and 0 < m), and warm p s m ≤ m:            R30, R13, R27
  3. Unfold `ops` in `h` and the goal; name the two counts w and r, so the
     arithmetic sees plain variables:                                             R14, R31
  4. The lengths: (warmup w).length = w and (steady w r).length = 2 * r
     (`simp` leaves `r * 2 = 2 * r`). Split both `take`s, in `h` and the goal:     R7, R14
       checkpoint   h : Op.B k ∈ List.take j (warmup w) ++ List.take (j - w) (steady w r) ++ List.take (j - (w + 2 * r)) (cooldown w r)
  5. Three cases of `h`, one per phase:                                            R16
     warm-up: it holds no backward:                                                R17, R15
     steady, k ≥ w: milestone 4, placed in the middle block:                      R18
     steady, k < w: the prefix is longer than w (else the steady part is
       `take 0`: R32, R9, R15), so F k is in the warm-up's prefix:                 R18, R33, simp, R13
     cool-down: the prefix is longer than w + 2 * r (same argument), and
       k < r + w: R17, then R15 leaves `∃ a < w, r + a = k`, which R13
       takes apart by itself. The warm-up and steady blocks are whole:           R10
       F k is in the warm-up (k < w) or in the steady phase:                     R8, R18, R19
-/
-- BEGIN SPEC
theorem ops_fwd_before_bwd (p s m : ℕ) (hs : s < p) (j k : ℕ) :
    Op.B k ∈ (ops p s m).take j → Op.F k ∈ (ops p s m).take j :=
-- END SPEC
  by
    intro h
    -- WHY: for m = 0 the stage has no ops, and w = 0 rules out milestone 4 (it needs 0 < w).
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [ops, warm, steady, warmup, cooldown] at h
    have hw : 0 < warm p s m := by unfold warm; omega
    have hwm : warm p s m ≤ m := min_le_right _ _
    simp only [ops] at h ⊢
    generalize warm p s m = w at *
    generalize m - w = r at *
    have hA : (warmup w).length = w := by simp [warmup]
    have hS : (steady w r).length = 2 * r := by simp [steady]; omega
    rw [List.take_append, List.take_append, List.length_append, hA, hS] at h ⊢
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · have h' := List.mem_of_mem_take h
        simp [warmup] at h'
      · by_cases hk : w ≤ k
        · exact List.mem_append_left _ (List.mem_append_right _ (steady_fwd w r hw _ k hk h))
        · have hj : w < j := by
            by_contra hj
            rw [Nat.sub_eq_zero_of_le (by omega)] at h
            simp at h
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          rw [warmup, ← List.map_take, List.take_range]
          simp
          omega
    · have hj : w + 2 * r < j := by
        by_contra hj
        rw [Nat.sub_eq_zero_of_le (by omega)] at h
        simp at h
      have hkm : k < r + w := by
        have h' := List.mem_of_mem_take h
        simp [cooldown] at h'
        omega
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      refine List.mem_append_left _ ?_
      by_cases hk : w ≤ k
      · refine List.mem_append_right _ ?_
        simp only [steady, List.mem_flatMap, List.mem_range]
        exact ⟨k - w, by omega, by simp; omega⟩
      · exact List.mem_append_left _ (by simp [warmup]; omega)

/- SKELETON · ops_inflight_bounds
  Prove milestones 1 and 3 first. (Start the proof with `by` after `-- END SPEC`.)
  1. Facts: 0 < warm p s m ∨ m = 0, and warm p s m ≤ m:                           R30, R13, R27
  2. Unfold `ops`; name the counts w and r, keeping `hr : m - w = r`:             R31
  3. Closed forms, for every i (each a `have`, proved by R33, then simp with R34):
       inflight ((warmup w).take i) = ↑(min i w)
       inflight ((cooldown w r).take i) = -↑(min i w)
     and the lengths, as in ops_fwd_before_bwd step 4.
  4. Split both `take`s, then milestone 1 twice and the closed forms:             R7, rw
       checkpoint   ⊢ 0 ≤ ↑(min j w) + inflight (List.take (j - w) (steady w r)) + -↑(min (j - (w + 2 * r)) w) ∧ …
  5. Three facts about the steady term, from milestone 3:                         R5
       it lies in [−1, 0];  it is 0 when j ≤ w (R9);  it is 0 when w + 2 * r ≤ j (R10)
  6. Linear arithmetic with `min` and ℕ subtraction:                             R13
-/
-- BEGIN SPEC
theorem ops_inflight_bounds (p s m : ℕ) (hs : s < p) (j : ℕ) :
    0 ≤ inflight ((ops p s m).take j) ∧ inflight ((ops p s m).take j) ≤ warm p s m :=
-- END SPEC
  by
    have hw : 0 < warm p s m ∨ m = 0 := by unfold warm; omega
    have hwm : warm p s m ≤ m := min_le_right _ _
    simp only [ops]
    generalize warm p s m = w at *
    -- WHY: keep `hr`: when m = 0, omega needs it to see r = 0.
    generalize hr : m - w = r at *
    have hA : ∀ i, inflight ((warmup w).take i) = (min i w : ℕ) := by
      intro i
      rw [warmup, ← List.map_take, List.take_range]
      simp [inflight, List.countP_map, Function.comp_def, Op.isF, Op.isB]
    have hC : ∀ i, inflight ((cooldown w r).take i) = -(min i w : ℕ) := by
      intro i
      rw [cooldown, ← List.map_take, List.take_range]
      simp [inflight, List.countP_map, Function.comp_def, Op.isF, Op.isB]
    have hL : (warmup w).length = w := by simp [warmup]
    have hS : (steady w r).length = 2 * r := by simp [steady]; omega
    rw [List.take_append, List.take_append, List.length_append, hL, hS, inflight_append,
      inflight_append, hA, hC]
    obtain ⟨h0, hT⟩ := steady_inflight w r
    have h1 := hT (j - w)
    have h2 : j ≤ w → inflight ((steady w r).take (j - w)) = 0 := by
      intro hj
      rw [Nat.sub_eq_zero_of_le hj]
      simp [inflight]
    have h3 : w + 2 * r ≤ j → inflight ((steady w r).take (j - w)) = 0 := by
      intro hj
      rw [List.take_of_length_le (by omega), h0]
    omega

/- SKELETON · ops_peak
  (Start the proof with `by` after `-- END SPEC`.) Which prefix holds the most activations?
  1. Give both witnesses at once: the end of 1F1B's warm-up, the end of GPipe's forwards:  R6
  2. Each goal: one simp that unfolds both orders (`ops`, `gpipe`), `warmup` and `inflight`,
     and counts a mapped list. It splits the `take` over `++` by itself (no R7):
                                                                                  simp with R34
-/
-- BEGIN SPEC
theorem ops_peak (p s m : ℕ) :
    (∃ j, inflight ((ops p s m).take j) = warm p s m) ∧
      ∃ j, inflight ((gpipe m).take j) = m :=
-- END SPEC
  by
    refine ⟨⟨warm p s m, ?_⟩, ⟨m, ?_⟩⟩
    · simp [ops, gpipe, warmup, inflight, List.countP_map, Function.comp_def, Op.isF, Op.isB]
    · simp [ops, gpipe, warmup, inflight, List.countP_map, Function.comp_def, Op.isF, Op.isB]

end H197

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split every prefix at the phase boundaries: `List.take_append` (R7) turns
    `(A ++ S ++ C).take j` into `A.take j ++ S.take (j - |A|) ++ C.take (j - (|A| + |S|))`, and
    milestone 1 turns `inflight` of that into a sum. The steady phase is where the work is: prove
    its facts (milestones 3–5) by induction on the number of pairs, peeling the last pair off with
    milestone 2.
H2. Prefix bounds: a warm-up prefix holds min j w, a cool-down prefix −min i w (R33, R34), a steady
    prefix −1 or 0, and 0 at both ends of the phase; then `omega` (R13). Perm: `have key : ∀ w r, …`
    with `List.range_add` (R25), milestone 5 and `List.perm_append_comm` (R26). Dependency: one case
    per phase of `h` (R16); milestone 4 handles k ≥ w, the warm-up k < w.
H3. Milestone 3's prefix step: `rw [List.take_append, inflight_append]`, then
    `by_cases hle : j ≤ (steady w r).length`; past the old list,
    `rw [List.take_of_length_le (by omega), h0]` and
    `rcases j - (steady w r).length with _ | _ | i <;> simp [inflight, Op.isF, Op.isB]`.
    Peak: `refine ⟨⟨warm p s m, ?_⟩, ⟨m, ?_⟩⟩`, then on each of the two goals
    `simp [ops, gpipe, warmup, inflight, List.countP_map, Function.comp_def, Op.isF, Op.isB]`.
-/
