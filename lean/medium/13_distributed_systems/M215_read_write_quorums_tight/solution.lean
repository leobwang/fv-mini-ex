/- M215 | Read/write quorums: R + W > N, and it is tight | 10-15 min | distributed, quorum, Finset, Finset.card, complement, Disjoint, Finset.filter, Fin.card_filter_val_lt, Finset.card_compl, omega, mathlib [R42]
GOAL
  A replicated store has `n` replicas, named by `Fin n = {0, …, n - 1}`. A write waits for `W` replicas,
  a read asks `R` replicas. So a read quorum is a set `Q : Finset (Fin n)` with `R ≤ Q.card`, and a write
  quorum is one with `W ≤ Q.card` (`Q.card` is the number of members). Prove:
  (1) if `n < R + W`, every read quorum shares a replica with every write quorum, so a read always
      reaches a replica that has the latest completed write;
  (2) the bound is tight: if `R + W ≤ n`, some read quorum and some write quorum are disjoint, so a
      read can miss that write completely.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M215

-- BEGIN SPEC
-- Replicas are `Fin n`; a quorum is a finite set of replicas.
-- A read quorum has at least `R` members, a write quorum at least `W`.
def IsReadQuorum {n : ℕ} (R : ℕ) (Q : Finset (Fin n)) : Prop := R ≤ Q.card
def IsWriteQuorum {n : ℕ} (W : ℕ) (Q : Finset (Fin n)) : Prop := W ≤ Q.card
-- END SPEC

/- SKELETON · read_meets_write
  1. Turn both quorum hypotheses into inequalities between numbers:         R1 (twice)
       hr : R ≤ Qr.card,  hw : W ≤ Qw.card
  2. "They share a replica" follows from counting inside the set of all
     replicas, which contains both quorums:                                 R2, with R3 for each quorum
       ⊢ Finset.univ.card < Qr.card + Qw.card
  3. The set of all replicas has `n` members:                               R4 → R5
       ⊢ n < Qr.card + Qw.card
  4. What is left is linear arithmetic from h, hr and hw:                   R6
-/
-- BEGIN SPEC
theorem read_meets_write {n R W : ℕ} (h : n < R + W) (Qr Qw : Finset (Fin n))
    (hr : IsReadQuorum R Qr) (hw : IsWriteQuorum W Qw) : (Qr ∩ Qw).Nonempty :=
-- END SPEC
  by
    unfold IsReadQuorum at hr
    unfold IsWriteQuorum at hw
    apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ Qr) (Finset.subset_univ Qw)
    rw [Finset.card_univ, Fintype.card_fin]
    omega

/- SKELETON · disjoint_quorums_exist
  1. Pick the read quorum: the first `R` replicas. Prove its size once, as a fact `hcard`:
       hcard : (Finset.univ.filter (fun i : Fin n => i.val < R)).card = R
     The library gives the size as a `min`; `h` removes the `min`:          R7 → R8
  2. Give that set and "every other replica" (its complement, written `ᶜ`) as the two
     witnesses. One goal is left for each part of the `∧`:                  R9
  3. The first set is a read quorum:                                        R10, then rw [hcard] (R11)
  4. The second set is a write quorum. Count the complement:                R10, R12 → R5, rw [hcard]
       ⊢ W ≤ n - R                                                          R6
  5. A set and its complement are disjoint:                                 R13
-/
-- BEGIN SPEC
theorem disjoint_quorums_exist {n R W : ℕ} (h : R + W ≤ n) :
    ∃ Qr Qw : Finset (Fin n), IsReadQuorum R Qr ∧ IsWriteQuorum W Qw ∧ Disjoint Qr Qw :=
-- END SPEC
  by
    have hcard : (Finset.univ.filter (fun i : Fin n => i.val < R)).card = R := by
      rw [Fin.card_filter_val_lt]
      omega
    refine ⟨Finset.univ.filter (fun i : Fin n => i.val < R),
      (Finset.univ.filter (fun i : Fin n => i.val < R))ᶜ, ?_, ?_, ?_⟩
    · unfold IsReadQuorum
      rw [hcard]
    · unfold IsWriteQuorum
      rw [Finset.card_compl, Fintype.card_fin, hcard]
      omega
    · exact disjoint_compl_right

end M215

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Two sets of replicas whose sizes add up to more than `n` must overlap: look for a `Finset`
    lemma that concludes `(t ∩ u).Nonempty` (R2). (2) You choose the two sets. Any `R` replicas will
    do for the read; which replicas can the write use so that the two never meet?
H2. (1) `unfold` the two definitions (R1), `apply` the counting lemma with `Finset.subset_univ` for
    each quorum (R2, R3), rewrite the size of `Finset.univ` to `n` (R4, R5), then `omega`.
    (2) Read from the replicas with index below `R` and write to the complement of that set. First
    prove that the first set has exactly `R` members (R7, R8); both size goals use this fact.
H3. (1) `apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ Qr) (Finset.subset_univ Qw)`.
    (2) `refine ⟨Finset.univ.filter (fun i : Fin n => i.val < R),
      (Finset.univ.filter (fun i : Fin n => i.val < R))ᶜ, ?_, ?_, ?_⟩`; in the second goal, after
    `unfold IsWriteQuorum`, use `rw [Finset.card_compl, Fintype.card_fin, hcard]`.
-/
