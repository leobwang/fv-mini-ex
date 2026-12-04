/- M338 | Shared-memory tree reduction with __syncthreads | 15-20 min | CUDA tree reduction model, barrier phase, race freedom, induction generalizing, Finset.sum_range_add, Finset.sum_add_distrib, Finset.sum_congr, List.foldl, List.Perm, List.Nodup, Function.update, by_cases, subst, omega, mathlib
GOAL
  CUDA's shared-memory block reduction over ℤ: the sequential-addressing kernel (Harris, "Optimizing
  Parallel Reduction in CUDA", kernel 3; `reduce2` in NVIDIA's cuda-samples). Shared memory is
  `sh : ℕ → ℤ` (slot ↦ value). One barrier phase with stride s,
  `if (ti < s) sdata[ti] += sdata[ti + s]; __syncthreads();`, is `phase s sh`: thread ti stores
  `phase s sh ti`, and every read sees `sh`, the memory at the previous barrier. `reduce k sh` runs the
  strides 2^(k-1), …, 2, 1 of a CTA (thread block) of 2^k threads, largest stride first. Prove
  (1) slot 0 then holds `∑ ti ∈ Finset.range (2 ^ k), sh ti`, the sum of slots 0, …, 2^k − 1; and
  (2) the phase is race-free: running its active threads 0, …, s − 1 in place, one at a time, in ANY
  order gives the barrier result. `seqPhase s order sh` runs the threads of the list `order` left to
  right; thread ti writes with `Function.update m ti v` (memory m with slot ti set to v) and sees the
  writes of the threads before it. `order.Perm (List.range s)` says that `order` lists 0, …, s − 1,
  each exactly once, in some order. (A racy phase such as `sdata[ti] += sdata[ti + 1]` fails (2):
  its result depends on the order.)

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M338

-- BEGIN SPEC
-- Sequential-addressing reduction (Harris, "Optimizing Parallel Reduction in CUDA", kernel 3).
-- `if (ti < s) sdata[ti] += sdata[ti + s]; __syncthreads();`: one barrier phase with stride `s`.
-- Thread `ti` stores `phase s sh ti`; every read sees `sh`, the memory at the previous barrier.
def phase (s : ℕ) (sh : ℕ → ℤ) (ti : ℕ) : ℤ :=
  if ti < s then sh ti + sh (ti + s) else sh ti

-- `for (s = blockDim.x / 2; s > 0; s >>= 1) { phase s }` with `blockDim.x = 2^k`: the strides
-- 2^(k-1), …, 2, 1, largest first; then `if (ti == 0) out[blockIdx.x] = sdata[0];` reads slot 0.
def reduce : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, sh => sh
  | k + 1, sh => reduce k (phase (2 ^ k) sh)

-- `for (ti : order) sdata[ti] += sdata[ti + s];`: the same phase with no barrier, one schedule of
-- it: the threads of `order` run in place, one at a time, each seeing the earlier threads' writes.
def seqPhase (s : ℕ) (order : List ℕ) (sh : ℕ → ℤ) : ℕ → ℤ :=
  order.foldl (fun m ti => Function.update m ti (m ti + m (ti + s))) sh
-- END SPEC

/- SKELETON · reduce_eq_sum
  1. Induction on k, keeping `sh` general: the step runs `reduce k` on the
     NEW memory `phase (2 ^ k) sh`, so `ih` must hold for every memory:      R1
  2. k = 0: unfold `reduce`; `2 ^ 0 = 1` and the one-term sum (automatic):   R2
  3. k + 1, left side: unfold one level of `reduce`, then use `ih`:          R2, rw [ih]
  4. Right side: 2^(k+1) = 2^k + 2^k, split the sum into the first and the
     second half, and merge the two halves into one sum:                     R3 → R4 → R5 → R6
  5. Compare the two sums term by term, for ti ∈ range (2 ^ k):              R7, R8
  6. Unfold `phase` and take its `then` branch (ti < 2^k); the two sides
     then differ by `ti + 2 ^ k` vs `2 ^ k + ti`, and the rewrite closes
     the goal:                                                               R9, R10
-/
-- BEGIN SPEC
theorem reduce_eq_sum (k : ℕ) (sh : ℕ → ℤ) :
    reduce k sh 0 = ∑ ti ∈ Finset.range (2 ^ k), sh ti :=
-- END SPEC
  by
    -- WHY: `ih` is used at the memory `phase (2 ^ k) sh`, not at `sh`.
    induction k generalizing sh with
    | zero => simp [reduce]
    | succ k ih =>
      rw [reduce, ih, pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ti hti
      rw [Finset.mem_range] at hti
      rw [phase, if_pos hti, add_comm ti]

/- SKELETON · seqPhase_eq_phase
  1. Prove a helper for every thread list l and every memory m (after the
     first thread the rest of the list runs on a NEW memory): if l has no
     repeats and its threads are below s, running l in place leaves slot a
     holding `m a + m (a + s)` if a ∈ l, and `m a` otherwise.
       key : ∀ (l : List ℕ) (m : ℕ → ℤ), l.Nodup → (∀ t ∈ l, t < s) →
           l.foldl (…the seqPhase step…) m = fun a => if a ∈ l then … else m a
     by `intro l`, then induction on l (ih is about every m):               R11
     l = []: (automatic):                                                    simp
     l = t :: l: introduce m and the two hypotheses, and split each into
            t's part and l's part:                                           R13, R14
            thread t runs first, then the rest, by `ih` at the new memory:   R12, rw [ih …]
            memory equation → one slot a:                                    funext a
            case on whether thread a runs after t:                           R15
              a ∈ l: a reads slots a and a + s, and t wrote neither:
                     a ≠ t (no repeats) and a + s ≠ t (since t < s):         R16, R19
                     both reads skip t's write; the `if`s on a ∈ l and
                     a ∈ t :: l both hold:                                   R17, R18
              a ∉ l: case on a = t:                                          R15
                a = t: slot a holds t's own write:                           R16, R17, R18
                a ≠ t: nobody wrote slot a:                                  R17, R18
  2. From `order ~ List.range s`: `order` has no repeats, and every thread
     in it is below s:                                                       R20, R21
  3. Memory equation → one slot ti; unfold `seqPhase`, use `key` at
     `order`, unfold `phase`; turning `ti ∈ order` into `ti < s` closes
     the goal:                                                               funext ti, R2, rw [key …], R21
-/
-- BEGIN SPEC
theorem seqPhase_eq_phase (s : ℕ) (order : List ℕ) (horder : order.Perm (List.range s))
    (sh : ℕ → ℤ) : seqPhase s order sh = phase s sh :=
-- END SPEC
  by
    -- WHY: after thread t the rest of the list runs on a new memory, so `key` is about every `m`;
    -- `order ~ List.range s` does not pass to a tail, so `key` assumes what it gives instead.
    have key : ∀ (l : List ℕ) (m : ℕ → ℤ), l.Nodup → (∀ t ∈ l, t < s) →
        l.foldl (fun m ti => Function.update m ti (m ti + m (ti + s))) m
          = fun a => if a ∈ l then m a + m (a + s) else m a := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih =>
        intro m hnd hlt
        rw [List.nodup_cons] at hnd
        rw [List.forall_mem_cons] at hlt
        rw [List.foldl_cons, ih _ hnd.2 hlt.2]
        funext a
        by_cases ha : a ∈ l
        · -- WHY: thread a runs after t and reads slots a and a + s; t wrote only slot t.
          have h1 : a ≠ t := by
            intro h
            subst h
            exact hnd.1 ha
          have h2 : a + s ≠ t := by omega
          simp [ha, h1, h2]
        · by_cases hat : a = t
          · subst hat
            simp [ha]
          · simp [ha, hat]
    have hnd : order.Nodup := by
      rw [horder.nodup_iff]
      exact List.nodup_range
    have hlt : ∀ t ∈ order, t < s := by
      intro t ht
      rw [horder.mem_iff, List.mem_range] at ht
      exact ht
    funext ti
    rw [seqPhase, key order sh hnd hlt, phase]
    simp only [horder.mem_iff, List.mem_range]

end M338

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is an induction on k, and Part 2 an induction on the list of threads that run. In both, the
    memory changes in the step (a phase ran; the first thread wrote), so the induction hypothesis must
    hold for every memory. In Part 2 the hypothesis `order ~ List.range s` does not pass to a tail of
    the list: state the helper with what it gives instead, no repeats and every thread below s.
H2. Part 1: `induction k generalizing sh`; in the step, unfold `reduce` and use `ih`, then split the
    right-hand sum in two halves (R3–R6) and compare term by term (R7–R10). Part 2: prove `key` (see
    the SKELETON) by `intro l; induction l` with R13, R14, R12, `funext a` and two `by_cases` (R15);
    the case a ∈ l needs `a ≠ t` (from `t ∉ l`, R16) and `a + s ≠ t` (R19). Then get `order.Nodup`
    (R20) and `∀ t ∈ order, t < s` (R21), and finish with `funext ti; rw [seqPhase, key …, phase]`.
H3. Part 1 step: `rw [reduce, ih, pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]`,
    `apply Finset.sum_congr rfl`, `intro ti hti`, `rw [Finset.mem_range] at hti`,
    `rw [phase, if_pos hti, add_comm ti]`. Part 2, step of `key`: `intro m hnd hlt`,
    `rw [List.nodup_cons] at hnd`, `rw [List.forall_mem_cons] at hlt`,
    `rw [List.foldl_cons, ih _ hnd.2 hlt.2]`, `funext a`, `by_cases ha : a ∈ l`; then
    `have h1 : a ≠ t := by intro h; subst h; exact hnd.1 ha`, `have h2 : a + s ≠ t := by omega`,
    `simp [ha, h1, h2]`; else `by_cases hat : a = t`, `subst hat; simp [ha]` and `simp [ha, hat]`.
    Main: `have hnd : order.Nodup := by rw [horder.nodup_iff]; exact List.nodup_range`,
    `have hlt : ∀ t ∈ order, t < s := by intro t ht; rw [horder.mem_iff, List.mem_range] at ht;
    exact ht`, `funext ti`, `rw [seqPhase, key order sh hnd hlt, phase]`,
    `simp only [horder.mem_iff, List.mem_range]`.
-/
