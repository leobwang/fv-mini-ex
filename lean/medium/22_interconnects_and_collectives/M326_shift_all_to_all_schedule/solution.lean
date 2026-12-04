/- M326 | The shift all-to-all schedule delivers every block exactly once | 10-15 min | all-to-all, MoE dispatch, ZMod, ZMod.val, ∃!, beta_reduce, rintro, omega, mathlib
GOAL
  `n` nodes (`[NeZero n]`, i.e. n ≠ 0) are numbered by `ZMod n`, the integers mod n. At step `s`, for s
  in `Finset.Ico 1 n` (1 ≤ s < n), node `i` sends one block to `dest s i = i + s`, over reliable
  synchronous links (no loss, duplication or reordering). Prove: no step sends a block to its own
  node; in every step each node receives from exactly one node (`∃! i`, "there is exactly one i");
  and for i ≠ j exactly one step carries node i's block for node j.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M326

/- MODEL: the all-to-all of mixture-of-experts expert parallelism, run with the shift schedule
  (MPI's pairwise all-to-all for any n: at step s, send to rank + s, receive from rank − s), reduced
  to this subset.
  · Nodes are `ZMod n`. Node `i` holds one block for every node `j`: the tokens it routes to the
    experts on node `j`. The block for `j = i` stays local and is never sent.
  · Links: every ordered pair `i → j` has a direct link, reliable and synchronous. At every step every
    node sends exactly one block, and every step takes one time unit. No crashes, no losses.
  · Step `s` (s = 1, …, n − 1): node `i` SENDS its block for node `dest s i = i + s`, and the receiver
    STORES it in its slot for source `i`. Nothing is added and nothing is overwritten. The slots are
    not modelled as state: `delivers_once` says each slot is written by exactly one step, and
    `no_incast` that each node receives exactly one block per step.
  · That is n − 1 steps. Within the shift schedule, the only freedom is the order of the shifts; here
    it is fixed as s = 1, 2, …, n − 1. Other all-to-all schedules (XOR exchange for n a power of two,
    Bruck, all sends posted at once) are out of scope.
-/

-- BEGIN SPEC
-- The receiver of node i's block at step s: the node s places downstream on the ring.
def dest {n : ℕ} (s : ℕ) (i : ZMod n) : ZMod n := i + s
-- END SPEC

/- SKELETON · no_self_send
  In this theorem and the two spec theorems below, `:=` ends the spec and the hole is the
  `sorry` on the line after `-- END SPEC`: replace it with `by` and indented tactics.
  Without `by`, Lean reads the first tactic as a term: `rw [Finset.mem_Ico] at hs` gives
  "Unknown identifier `rw`", `intro h` gives "Unknown identifier `intro`".
  The shift s is a number below n, so it is not 0 in ZMod n.
  1. Unpack the range of s:                                          R1 (context form)
  2. Assume the block comes home:                                                     R2
       checkpoint   h : dest s i = i ⊢ False
  3. Unfold `dest` in h and cancel i:                                             R3, R4
       checkpoint   h : ↑s = 0
  4. The address of ↑s is s itself, since s < n:                                      R5
  5. In that fact, replace ↑s by 0 and take the address of 0:                   rw, R6
       checkpoint   hv : 0 = s
  6. Now 1 ≤ s and 0 = s contradict each other:                                      R7
-/
-- BEGIN SPEC
-- No self-sends: no step of the schedule sends a block back to its own node.
theorem no_self_send {n : ℕ} [NeZero n] (i : ZMod n) (s : ℕ) (hs : s ∈ Finset.Ico 1 n) :
    dest s i ≠ i :=
-- END SPEC
  by
    rw [Finset.mem_Ico] at hs
    intro h
    rw [dest, add_eq_left] at h
    -- WHY: `↑s = 0` in ZMod n says only that n divides s; the address of ↑s pins s down, as s < n.
    have hv := ZMod.val_natCast_of_lt hs.2
    rw [h, ZMod.val_zero] at hv
    omega

/- SKELETON · no_incast
  The sender to node j at step s is j - s.
  1. Give the witness; one goal says it works, one says it is the only one:          R8
  2. It works. Substitute it into the property first, or `rw` fails:                  R9
       checkpoint   ⊢ dest s (j - ↑s) = j
     then unfold `dest` and close the identity:                                 R3, ring
  3. It is the only one. Take a sender i and its equation h:                         R10
       checkpoint   h : dest s i = j ⊢ i = j - ↑s
     replace j by what h says it is, unfold `dest`, close:                rw [← h], R3, ring
-/
-- BEGIN SPEC
-- No incast: in every step, every node receives exactly one block.
theorem no_incast {n : ℕ} [NeZero n] (s : ℕ) (j : ZMod n) : ∃! i, dest s i = j :=
-- END SPEC
  by
    refine ⟨j - s, ?_, ?_⟩
    · -- WHY: the goal is `(fun i => dest s i = j) (j - ↑s)`; `rw [dest]` cannot see inside it.
      beta_reduce
      rw [dest]
      ring
    · intro i h
      rw [← h]
      rw [dest]
      ring

/- SKELETON · delivers_once
  The step that carries i's block for j is the address of the distance j - i.
  1. Give the witness `(j - i).val` and split its two properties at once:            R8
       three goals: the range, the landing, the uniqueness
  2. The range. Unpack it in the goal, then collect two facts for R7:      R1 (goal form)
       h1 : (j - i).val ≠ 0          (R14, then R15, then R16 with hij)
       h2 : (j - i).val < n          (R12)
       and close:                                                                     R7
  3. The landing. Unfold `dest`, cast the address back, close:              R3, R13, ring
  4. The uniqueness. Take a step t, its range ht and its equation h:                  R11
       checkpoint   ht : t ∈ Finset.Ico 1 n, h : dest t i = j ⊢ t = (j - i).val
     unpack ht; replace j by what h says; unfold `dest`; cancel i:    R1, rw [← h], R3, R17
       checkpoint   ⊢ t = (↑t).val
     rewrite the address of ↑t to t (needs ht.2 : t < n); that closes it:   R5 (rewrite form)
-/
-- BEGIN SPEC
-- Delivery: for i ≠ j, exactly one step s in 1 … n-1 sends node i's block to node j.
theorem delivers_once {n : ℕ} [NeZero n] (i j : ZMod n) (hij : i ≠ j) :
    ∃! s, s ∈ Finset.Ico 1 n ∧ dest s i = j :=
-- END SPEC
  by
    refine ⟨(j - i).val, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_Ico]
      -- WHY: the witness is ≥ 1 only because i ≠ j: for j = i the distance is node 0, address 0.
      have h1 : (j - i).val ≠ 0 := by
        rw [ne_eq, ZMod.val_eq_zero, sub_eq_zero]
        exact hij.symm
      have h2 := ZMod.val_lt (j - i)
      omega
    · rw [dest, ZMod.natCast_zmod_val]
      ring
    · rintro t ⟨ht, h⟩
      rw [Finset.mem_Ico] at ht
      rw [← h, dest, add_sub_cancel_left]
      -- WHY: `↑t` alone says only t mod n; the bound t < n makes its address t itself.
      rw [ZMod.val_natCast_of_lt ht.2]

end M326

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two ideas carry all three: `∃!` (a witness plus "every other one equals it", R8) and the round
    trip between ℕ and `ZMod n`: a number below n survives it (R5), and a node's address `a.val`
    casts back to the node (R13). `no_incast` needs only `ring` in `ZMod n`.
H2. `no_self_send`: from `i + ↑s = i` get `↑s = 0` (R4), then `ZMod.val_natCast_of_lt` turns that
    into `0 = s`. `no_incast`: witness `j - s` (R8), `beta_reduce` before `rw [dest]` (R9).
    `delivers_once`: witness `(j - i).val`, with `refine ⟨(j - i).val, ⟨?_, ?_⟩, ?_⟩`.
H3. `no_self_send`: once `h : ↑s = 0`, the key line is `have hv := ZMod.val_natCast_of_lt hs.2`;
    rewrite `h` and then R6 inside `hv`. `delivers_once`, range: `h1` comes from
    `rw [ne_eq, ZMod.val_eq_zero, sub_eq_zero]` and `hij.symm`. Uniqueness: after
    `rw [← h, dest, add_sub_cancel_left]` the goal is `t = (↑t).val`, which is R5 as a rewrite.
-/
