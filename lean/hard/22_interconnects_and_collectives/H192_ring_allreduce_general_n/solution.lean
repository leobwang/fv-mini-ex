/- H192 | Ring all-reduce is correct for every n | 1.5-2 h | ring all-reduce, reduce-scatter, all-gather, ZMod, NeZero, recursion on steps, induction generalizing, cast injectivity, ZMod.natCast_eq_natCast_iff', Finset.sum_range_succ', Finset.sum_nbij', split_ifs, omega, mathlib [R49]
GOAL
  Ring all-reduce (M323's schedule) on n ≠ 0 nodes `ZMod n`, over reliable synchronous links: `final x`
  runs n - 1 reduce-scatter, then n - 1 all-gather steps on `x j c`, chunk `c` of node `j` (see MODEL).
  Prove every node ends with every chunk summed over all nodes: `final x j c = ∑ i, x i c`.

GUIDE
  Entries R1–R30: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H192

/- MODEL: NCCL's ring all-reduce, reduced to this subset.
  · Nodes and chunks are both `ZMod n`, the integers mod n (+ and - wrap around), with `[NeZero n]`
    (n ≠ 0) where a sum over all nodes is taken. The data is `x : ZMod n → ZMod n → R`, read (node,
    chunk), with `R` any `AddCommMonoid` (a `0` and an associative, commutative `+`: ℕ, ℤ, ℝ).
  · Links are the directed ring `prev j → j` with `prev j = j - 1`, reliable and synchronous. At every
    step every node sends exactly one chunk to its successor, and every step takes one time unit. No
    crashes, no losses.
  · Reduce-scatter, steps 0, …, n - 2 (`rsStep`): node `i` sends chunk `rsSched s i = i - s`, and the
    receiver ADDS the incoming chunk to its own copy.
  · All-gather, steps 0, …, n - 2 (`agStep`): node `i` sends chunk `agSched s i = i + 1 - s`, and the
    receiver OVERWRITES its copy with the incoming chunk.
  · That is 2·(n − 1) steps, as in NCCL; `run step b t` applies steps 0, …, t - 1 to the table `b`.
    The schedule is frozen too: the only freedom is the proof.
-/

-- BEGIN SPEC
-- The node upstream of `j` on the ring: it sends to `j`.
def prev {n : ℕ} (i : ZMod n) : ZMod n := i - 1

-- The chunk node `i` sends at step `s` of reduce-scatter, and of all-gather.
def rsSched {n : ℕ} (s : ℕ) (i : ZMod n) : ZMod n := i - (s : ZMod n)
def agSched {n : ℕ} (s : ℕ) (i : ZMod n) : ZMod n := i + 1 - (s : ZMod n)

-- Reduce-scatter step `s`: node `j` ADDS the chunk its upstream node sends.
def rsStep {n : ℕ} {R : Type} [AddCommMonoid R] (s : ℕ) (b : ZMod n → ZMod n → R)
    (j c : ZMod n) : R :=
  if c = rsSched s (prev j) then b j c + b (prev j) c else b j c

-- All-gather step `s`: node `j` OVERWRITES its copy with the chunk its upstream node sends.
def agStep {n : ℕ} {R : Type} [AddCommMonoid R] (s : ℕ) (b : ZMod n → ZMod n → R)
    (j c : ZMod n) : R :=
  if c = agSched s (prev j) then b (prev j) c else b j c

-- Steps 0, …, t - 1 of `step`, applied to the table `b` in that order.
def run {n : ℕ} {R : Type} (step : ℕ → (ZMod n → ZMod n → R) → ZMod n → ZMod n → R)
    (b : ZMod n → ZMod n → R) : ℕ → ZMod n → ZMod n → R
  | 0 => b
  | t + 1 => step t (run step b t)

-- n - 1 reduce-scatter steps, then n - 1 all-gather steps.
def final {n : ℕ} {R : Type} [AddCommMonoid R] (x : ZMod n → ZMod n → R) :
    ZMod n → ZMod n → R :=
  run agStep (run rsStep x (n - 1)) (n - 1)
-- END SPEC

/- SKELETON · rs_untouched   (milestone 1: used by rs_partial)
  After s reduce-scatter steps node j has added to the chunks j - 1, …, j - s only. The
  chunk j - (t + 1) for s ≤ t < n - 1 still holds node j's input.
  1. Induction on s (j stays fixed):                                                  R1
       zero: `run` at 0 is the input table                                           rfl
  2. succ s: first prove the guard's chunk in the form of the goal's chunk,
       e : rsSched s (prev j) = j - ((s + 1 : ℕ) : ZMod n)
     unfold rsSched and prev, push the cast through `+ 1`, close in the ring:  R2, R3, ring
  3. Unfold one step of `run`, then `rsStep`, then use e:                       R2, rw [e]
       checkpoint   ⊢ (if j - ↑(t + 1) = j - ↑(s + 1) then run rsStep x s j (j - ↑(t + 1)) +
                        run rsStep x s (prev j) (j - ↑(t + 1)) else run rsStep x s j (j - ↑(t + 1))) =
                        x j (j - ↑(t + 1))
  4. The guard is false; the else branch is ih (s ≤ t from s + 1 ≤ t):            R4, R9
  5. The side goal: cancel j, turn the cast equation into `%`, drop both `%`
     (t + 1 < n and s + 1 < n), then arithmetic:                           R6, R7, R8, R9
       checkpoint   ⊢ ¬t + 1 = s + 1
-/
-- MILESTONE (optional: change or delete)
theorem rs_untouched {n : ℕ} {R : Type} [AddCommMonoid R] (x : ZMod n → ZMod n → R)
    (j : ZMod n) {s t : ℕ} (hst : s ≤ t) (ht : t + 1 < n) :
    run rsStep x s j (j - ((t + 1 : ℕ) : ZMod n)) = x j (j - ((t + 1 : ℕ) : ZMod n)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have e : rsSched s (prev j) = j - ((s + 1 : ℕ) : ZMod n) := by
      rw [rsSched, prev]
      push_cast
      ring
    rw [run, rsStep, e, if_neg]
    · exact ih (by omega)
    · -- WHY: casts are injective only below n: `t + 1 < n` and `s + 1 < n` drop both `% n`.
      rw [sub_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ht,
        Nat.mod_eq_of_lt (by omega)]
      omega

/- SKELETON · rs_partial   (milestone 2: used by rs_owned)
  Prove milestone 1 first. After s steps node j's chunk j - s holds the inputs of the s + 1
  nodes j, j - 1, …, j - s: the partial sum travels one hop per step and picks up one addend.
  1. Induction on s, with j free (the step needs ih at the upstream node prev j):    R10
       zero: unfold `run`; both sides reduce to x j j                         simp [run]
       checkpoint   ih : s ≤ n - 1 → ∀ (j : ZMod n), run rsStep x s j (j - ↑s) =
                        ∑ k ∈ Finset.range (s + 1), x (j - ↑k) (j - ↑s)
     hs mentions s, so the induction moves it into ih AHEAD of j: ih takes the bound
     first, then the node (R10, "Argument order of ih").
  2. succ s: the same fact e as in milestone 1; unfold one step and `rsStep`,
     use e; the guard is now `j - ↑(s + 1) = j - ↑(s + 1)` (the same term on
     both sides), so R5 with `if_pos rfl`:                                R2, rw [e], R5
       checkpoint   ⊢ run rsStep x s j (j - ↑(s + 1)) + run rsStep x s (prev j) (j - ↑(s + 1)) =
                        ∑ k ∈ Finset.range (s + 1 + 1), x (j - ↑k) (j - ↑(s + 1))
  3. Node j's own addend is still its input (milestone 1 at t = s); peel the
     k = 0 term off the sum:                                      rw [rs_untouched …], R11
       checkpoint   ⊢ x j (j - ↑(s + 1)) + run rsStep x s (prev j) (j - ↑(s + 1)) =
                        ∑ k ∈ Finset.range (s + 1), x (j - ↑(k + 1)) (j - ↑(s + 1)) + x (j - ↑0) (j - ↑(s + 1))
  4. Prove hc : j - ((s + 1 : ℕ) : ZMod n) = prev j - s (R2, R3, ring). Rewrite with
     hc, then ih (the bound s ≤ n - 1, then the node prev j), then swap the left sum:
                                                                         rw [hc, ih …], R12
       checkpoint   ⊢ ∑ k ∈ Finset.range (s + 1), x (prev j - ↑k) (prev j - ↑s) + x j (prev j - ↑s) =
                        ∑ k ∈ Finset.range (s + 1), x (j - ↑(k + 1)) (prev j - ↑s) + x (j - ↑0) (prev j - ↑s)
  5. Match the two sides of `+`:                                                    R13
       the sums, term by term, then the first argument of x:       R14, R13, R2, R3, ring
       the single terms:                                                            R15
-/
-- MILESTONE (optional: change or delete)
theorem rs_partial {n : ℕ} {R : Type} [AddCommMonoid R] (x : ZMod n → ZMod n → R) {s : ℕ}
    (hs : s ≤ n - 1) (j : ZMod n) :
    run rsStep x s j (j - s) = ∑ k ∈ Finset.range (s + 1), x (j - k) (j - s) := by
  -- WHY: `generalizing j`: the step uses the hypothesis at the upstream node `prev j`.
  induction s generalizing j with
  | zero => simp [run]
  | succ s ih =>
    have e : rsSched s (prev j) = j - ((s + 1 : ℕ) : ZMod n) := by
      rw [rsSched, prev]
      push_cast
      ring
    have hc : j - ((s + 1 : ℕ) : ZMod n) = prev j - s := by
      rw [prev]
      push_cast
      ring
    rw [run, rsStep, e, if_pos rfl, rs_untouched x j le_rfl (by omega), Finset.sum_range_succ',
      hc, ih (by omega) (prev j), add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [prev]
      push_cast
      ring
    · rw [Nat.cast_zero, sub_zero]

/- SKELETON · sum_range_sub   (milestone 3: used by rs_owned)
  The n hops k = 0, …, n - 1 back from j visit every node once: k ↦ j - k is a bijection from
  range n onto ZMod n, with inverse i ↦ (j - i).val.
  1. Apply the bijection lemma with those two maps; five goals:                    R16
  2. hi: j - ↑k is in univ:                                                         R17
  3. hj: (j - i).val is in range n; turn membership into `<`, then the bound:  R18, R19
  4. left_neg: from hk : k ∈ range n (R18 at hk), cancel j, then the address of
     a cast below n:                                                          R20, R21
       checkpoint   ⊢ (↑k).val = k
  5. right_neg: cast the address back, then cancel j:                         R22, R20
  6. h: the summands are the same term:                                            rfl
-/
-- MILESTONE (optional: change or delete)
theorem sum_range_sub {n : ℕ} [NeZero n] {R : Type} [AddCommMonoid R] (f : ZMod n → R)
    (j : ZMod n) : ∑ k ∈ Finset.range n, f (j - k) = ∑ i, f i := by
  apply Finset.sum_nbij' (fun (k : ℕ) => j - (k : ZMod n)) (fun i => (j - i).val)
  · intro k _
    exact Finset.mem_univ _
  · intro i _
    rw [Finset.mem_range]
    exact ZMod.val_lt _
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [sub_sub_cancel, ZMod.val_natCast_of_lt hk]
  · intro i _
    rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  · intro k _
    rfl

/- SKELETON · rs_owned   (milestone 4: used by ag_spread)
  Prove milestones 2 and 3 first. After n - 1 steps node j owns chunk j + 1, fully reduced.
  1. Prove hc : j - ((n - 1 : ℕ) : ZMod n) = j + 1: split the cast (R23), then
     ↑n = 0 (R24); the ring closes it:                                       R23, R24, ring
       checkpoint   ⊢ j - (0 - ↑1) = j + 1
  2. Milestone 2 at s = n - 1, as a hypothesis:                       have h := rs_partial …
  3. In h, rewrite the chunk with hc and n - 1 + 1 to n:                          R25, R26
       checkpoint   h : run rsStep x (n - 1) j (j + 1) = ∑ k ∈ Finset.range n, x (j - ↑k) (j + 1)
  4. Rewrite the goal with h, then milestone 3 at f := fun i => x i (j + 1):
                                                             rw [h, sum_range_sub …]
-/
-- MILESTONE (optional: change or delete)
theorem rs_owned {n : ℕ} [NeZero n] {R : Type} [AddCommMonoid R] (x : ZMod n → ZMod n → R)
    (j : ZMod n) : run rsStep x (n - 1) j (j + 1) = ∑ i, x i (j + 1) := by
  -- WHY: `↑(n - 1)` is not `↑n - 1` until `1 ≤ n` is supplied; then `↑n = 0` in ZMod n.
  have hc : j - ((n - 1 : ℕ) : ZMod n) = j + 1 := by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self]
    ring
  have h := rs_partial x le_rfl j
  rw [hc, Nat.sub_add_cancel NeZero.one_le] at h
  rw [h, sum_range_sub (fun i => x i (j + 1)) j]

/- SKELETON · ag_spread   (milestone 5: used by final_eq_sum)
  Prove milestone 4 first. After s all-gather steps node j holds the s + 1 fully reduced
  chunks j + 1, j, …, j + 1 - s: each step it copies one more from upstream. No bound on s is
  needed (unlike milestone 2): past n - 1 steps the chunks wrap around to ones already reduced.
  1. Induction on s, with j and d free:                                             R10
       checkpoint   ih : ∀ (j : ZMod n) {d : ℕ}, d ≤ s → run agStep (run rsStep x (n - 1)) s j (j + 1 - ↑d) =
                        ∑ i, x i (j + 1 - ↑d)
     d stays implicit: give ih the node and the bound, and Lean reads d off the bound's
     type (or name them, ih (j := …) (d := …) …; R10, "Argument order of ih").
  2. zero: d = 0 (from d ≤ 0); unfold `run` at 0, drop `- ↑0`; milestone 4:   R27, R2, R15
  3. succ s: unfold one step and `agStep`, then split on the guard:            R2, R28
       checkpoint   h : j + 1 - ↑d = agSched s (prev j)
                    ⊢ run agStep (run rsStep x (n - 1)) s (prev j) (j + 1 - ↑d) = ∑ i, x i (j + 1 - ↑d)
  4. Guard true: the chunk IS the one prev j sent. Rewrite with h, unfold agSched;
     the goal is ih at prev j with d := s:                              rw [h, agSched, ih …]
  5. Guard false: show d ≤ s first (if not, d = s + 1, and then the guard holds by
     unfolding agSched and prev, R3 and ring); then ih at j:          R29, R27, R30, R2, R3
-/
-- MILESTONE (optional: change or delete)
theorem ag_spread {n : ℕ} [NeZero n] {R : Type} [AddCommMonoid R] (x : ZMod n → ZMod n → R)
    {s : ℕ} (j : ZMod n) {d : ℕ} (hd : d ≤ s) :
    run agStep (run rsStep x (n - 1)) s j (j + 1 - d) = ∑ i, x i (j + 1 - d) := by
  induction s generalizing j d with
  | zero =>
    obtain rfl : d = 0 := by omega
    rw [run, Nat.cast_zero, sub_zero]
    exact rs_owned x j
  | succ s ih =>
    rw [run, agStep]
    split_ifs with h
    · rw [h, agSched, ih (prev j) le_rfl]
    · have hd' : d ≤ s := by
        by_contra hds
        obtain rfl : d = s + 1 := by omega
        apply h
        rw [agSched, prev]
        push_cast
        ring
      exact ih j hd'

/- SKELETON · final_eq_sum
  `:=` ends the spec and the hole is the `sorry` on the line after `-- END SPEC`: replace it with
  `by` and indented tactics (the milestones already start with `:= by`). Without `by`, Lean reads
  the tactics as a term: `have hc : … := by …` still parses (as a term), and the first `rw` after
  it gives "Unknown identifier `rw`".
  Prove milestone 5 first. Every chunk c is j + 1 - d for the hop count d = (j + 1 - c).val.
  1. hc : j + 1 - (((j + 1 - c).val : ℕ) : ZMod n) = c, by R22 and ring
  2. hd : (j + 1 - c).val ≤ n - 1, from the bound R19 and R9
  3. Unfold `final`, then write c as j + 1 - ↑d (rw [← hc]):                   R2, rw [← hc]
       checkpoint   ⊢ run agStep (run rsStep x (n - 1)) (n - 1) j (j + 1 - ↑(j + 1 - c).val) =
                        ∑ i, x i (j + 1 - ↑(j + 1 - c).val)
  4. Milestone 5 at s = n - 1                                                   exact ag_spread …
-/
-- BEGIN SPEC
theorem final_eq_sum {n : ℕ} [NeZero n] {R : Type} [AddCommMonoid R]
    (x : ZMod n → ZMod n → R) (j c : ZMod n) : final x j c = ∑ i, x i c :=
-- END SPEC
  by
    have hc : j + 1 - (((j + 1 - c).val : ℕ) : ZMod n) = c := by
      rw [ZMod.natCast_zmod_val]
      ring
    have hd : (j + 1 - c).val ≤ n - 1 := by
      have := ZMod.val_lt (j + 1 - c)
      omega
    rw [final, ← hc]
    exact ag_spread x j hd

end H192

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow one chunk. In reduce-scatter the partial sum of chunk j - s sits at node j after s steps
    and has picked up s + 1 addends (milestone 2); node j's own addend is still its input because
    reduce-scatter has not touched that chunk at node j yet (milestone 1: casts below n are
    injective, R6–R8). In all-gather, node j holds chunks j + 1, j, …, j + 1 - s after s steps
    (milestone 5). Both inductions need the node free (R10): the step reads the upstream node.
H2. Milestone 2 at s = n - 1 gives a sum over `range n` of x (j - k); ↑(n - 1) = -1 in ZMod n
    (R23, R24), so the chunk is j + 1. Reindex with `Finset.sum_nbij'` (R16) and the inverse
    i ↦ (j - i).val (milestone 3). The main theorem: c = j + 1 - ↑(j + 1 - c).val (R22), and that
    hop count is ≤ n - 1 (R19).
H3. Milestone 1, step: `rw [run, rsStep, e, if_neg]`, `exact ih (by omega)`, and the side goal by
    `rw [sub_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega)]`
    then `omega`. Milestone 2, step: `rw [run, rsStep, e, if_pos rfl, rs_untouched x j le_rfl (by omega),
    Finset.sum_range_succ', hc, ih (by omega) (prev j), add_comm]`, then `congr 1`.
    Milestone 5, step: `rw [run, agStep]; split_ifs with h`; true: `rw [h, agSched, ih (prev j) le_rfl]`.
-/
