/- M148 | Three-qubit bit-flip code | 20 min | quantum error correction, syndromes, projectors, density matrix, linearity, fin_cases, mathlib
GOAL
  Encode `α|000⟩ + β|111⟩`. An error `e` flips one qubit, or none. Measuring two parities gives one of
  four outcomes, the syndrome `σ`, and tells you which qubit to flip back. `branch σ v` is the vector
  left after outcome `σ` and its correction; its squared length is the probability of that outcome.
  Prove: (1) after a single error `e` the outcome that points at `e` gives back the code state, and the
  other outcomes give the zero vector, so they never happen; (2) after a superposition of errors with
  amplitudes `c e`, every outcome gives a multiple of the code state; (3) if `∑ |c e|² = 1`, the state
  after correction, with the outcome forgotten, is exactly the code state. Its density matrix is the
  sum of the density matrices `rho` of the four branches (not of the four vectors: see the cheatsheet).

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M148

-- BEGIN SPEC
abbrev Q3 := Fin 2 × Fin 2 × Fin 2

/-- the code state `α|000⟩ + β|111⟩` -/
def enc (α β : ℂ) : Q3 → ℂ := fun p => if p = (0, 0, 0) then α else if p = (1, 1, 1) then β else 0

/-- a bit flip on qubit `k` (`none` = no error), as a map on basis labels -/
def flip : Option (Fin 3) → Q3 → Q3
  | none, p => p
  | some 0, p => (p.1 + 1, p.2.1, p.2.2)
  | some 1, p => (p.1, p.2.1 + 1, p.2.2)
  | some 2, p => (p.1, p.2.1, p.2.2 + 1)

/-- apply the error `e` to a state -/
def err (e : Option (Fin 3)) (v : Q3 → ℂ) : Q3 → ℂ := fun p => v (flip e p)

/-- the syndrome: the parities `(q₀ ⊕ q₁, q₁ ⊕ q₂)` -/
def synd (p : Q3) : Fin 2 × Fin 2 := (p.1 + p.2.1, p.2.1 + p.2.2)

/-- projector onto the syndrome-`σ` subspace -/
def proj (σ : Fin 2 × Fin 2) (v : Q3 → ℂ) : Q3 → ℂ := fun p => if synd p = σ then v p else 0

/-- which flip to undo for each syndrome -/
def guess (σ : Fin 2 × Fin 2) : Option (Fin 3) :=
  if σ = (0, 0) then none else if σ = (1, 0) then some 0 else if σ = (1, 1) then some 1 else some 2

/-- outcome `σ` of the syndrome measurement, then its correction. Not normalised: the squared length
of `branch σ v` is the probability of outcome `σ` -/
def branch (σ : Fin 2 × Fin 2) (v : Q3 → ℂ) : Q3 → ℂ := err (guess σ) (proj σ v)

/-- the density matrix `v v†` of a state vector `v`: entry `(p, q)` is `v p` times the conjugate of `v q` -/
def rho (v : Q3 → ℂ) : Matrix Q3 Q3 ℂ := fun p q => v p * star (v q)
-- END SPEC

/- SKELETON · corrects
  1. Function equation → one label, its three bits named; name the two
     bits of `σ` as well:                                                   R1, obtain ⟨s, t⟩ := σ
  2. Split the error: `none` / `some e`, then `e : Fin 3` only where it
     exists (the `none` goal has no `e`):                                   R2, R4 (fin_cases: R3)
  3. In every goal split all five bits (`<;>`, TACTIC_STATES):             fin_cases s, t, a, b, c
  4. Close each of the 4 × 4 × 8 = 128 cases with ONE `simp` that names all
     seven definitions (it applies R5, R6 by itself)
-/
-- BEGIN SPEC
theorem corrects (α β : ℂ) (e : Option (Fin 3)) (σ : Fin 2 × Fin 2) :
    branch σ (err e (enc α β)) = if guess σ = e then enc α β else 0 :=
-- END SPEC
  by
    funext ⟨a, b, c⟩
    obtain ⟨s, t⟩ := σ
    rcases e with _ | e
    all_goals (try fin_cases e)
    all_goals (fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [branch, err, flip, enc, proj, synd, guess])

/-- one branch (project, then correct) is a linear map -/
theorem branch_lin {ι : Type} [Fintype ι] (σ : Fin 2 × Fin 2) (c : ι → ℂ) (v : ι → Q3 → ℂ) :
    branch σ (∑ e, c e • v e) = ∑ e, c e • branch σ (v e) := by
  funext p
  simp only [branch, err, proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/- SKELETON · corrects_superposition
  1. MILESTONE first: a helper lemma placed above this SKELETON, outside the spec regions:
       branch_lin {ι : Type} [Fintype ι] (σ : Fin 2 × Fin 2) (c : ι → ℂ) (v : ι → Q3 → ℂ) :
         branch σ (∑ e, c e • v e) = ∑ e, c e • branch σ (v e)
     a. pointwise:                                                          R1 (as `funext p`)
     b. unfold branch, err, proj and push the point inside the sums:        R7, R8, R9
     c. split the `if`, then `simp` in both goals:                          R10
  2. The theorem: rewrite with the milestone, then every term with
     `corrects` (the `e` is bound by `∑`, so not plain `rw`), and move
     the scalar into the `if`:                                              rw [branch_lin], R11, R12, R13
     Checkpoint: `(∑ x, if guess σ = x then c x • enc α β else 0) = c (guess σ) • enc α β`.
  3. Only one term of that sum is not zero:                                 R14, then simp
-/
-- BEGIN SPEC
theorem corrects_superposition (α β : ℂ) (c : Option (Fin 3) → ℂ) (σ : Fin 2 × Fin 2) :
    branch σ (∑ e, c e • err e (enc α β)) = c (guess σ) • enc α β :=
-- END SPEC
  by
    rw [branch_lin]
    simp_rw [corrects, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq]
    simp

/-- a scalar `z` on the vector is `|z|²` on its density matrix -/
theorem rho_smul (z : ℂ) (v : Q3 → ℂ) : rho (z • v) = (Complex.normSq z : ℂ) • rho v := by
  ext p q
  rw [← Complex.mul_conj]
  simp [rho]
  ring

/- SKELETON · recovers
  1. MILESTONE first, above this SKELETON: a scalar `z` on the vector is `|z|²` on its density matrix
       rho_smul (z : ℂ) (v : Q3 → ℂ) : rho (z • v) = (Complex.normSq z : ℂ) • rho v
     entry by entry (`ext p q`); write `|z|²` as `z * conj z`; unfold:      R16 (right to left), simp [rho] (R15)
     then `ring`.
  2. The four syndromes point at the four errors, each once, so
       h : ∑ σ, Complex.normSq (c (guess σ)) = 1
     Write out the sum in the goal, then the sum in `hc`:                   R21, R22 with guess; R19, R20 at hc
     then `linarith`.
  3. In the goal rewrite every branch with `corrects_superposition`, then
     with the milestone:                                                    R11
     Checkpoint: `∑ x, ↑(Complex.normSq (c (guess x))) • rho (enc α β) = rho (enc α β)`.
  4. Pull the common matrix out of the sum, move the cast `↑` outside,
     use `h`:                                                               R17, R18 (both right to left), rw [h], R23
-/
-- BEGIN SPEC
theorem recovers (α β : ℂ) (c : Option (Fin 3) → ℂ) (hc : ∑ e, Complex.normSq (c e) = 1) :
    ∑ σ, rho (branch σ (∑ e, c e • err e (enc α β))) = rho (enc α β) :=
-- END SPEC
  by
    have h : ∑ σ, Complex.normSq (c (guess σ)) = 1 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, guess]
      simp [Fintype.sum_option, Fin.sum_univ_three] at hc
      linarith
    simp_rw [corrects_superposition, rho_smul]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, h, Complex.ofReal_one, one_smul]

end M148

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `corrects` is a finite check: 4 syndromes × 4 errors × 8 labels, each closed by evaluation. For
    `corrects_superposition` do not start over: a branch is a linear map (milestone `branch_lin` in the
    SKELETON), so `corrects` settles each term, and the terms with `guess σ ≠ e` vanish. In `recovers`
    every branch is a multiple of the same vector, so every `rho` is a multiple of the same matrix.
H2. `corrects`: `funext ⟨a, b, c⟩`, `obtain ⟨s, t⟩ := σ`, `rcases e with _ | e`,
    `all_goals (try fin_cases e)`, then split `s t a b c` and `simp` with all seven definitions.
    `branch_lin`: `funext p`; unfold with `Finset.sum_apply, Pi.smul_apply, smul_eq_mul`; `split_ifs`.
    `corrects_superposition`: `simp_rw` with `corrects`, then `Finset.sum_ite_eq`. `recovers`: the milestone
    `rho_smul` turns the sum into `(∑ σ, |c (guess σ)|²) • rho (enc α β)`, and that number is 1.
H3. `corrects`, after the splits of `e`:
      `all_goals (fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
         simp [branch, err, flip, enc, proj, synd, guess])`
    `branch_lin`, after unfolding: `split_ifs <;> simp`.
    `corrects_superposition`: `rw [branch_lin]`, `simp_rw [corrects, smul_ite, smul_zero]`,
    `rw [Finset.sum_ite_eq]`, `simp`.
    `rho_smul`: `ext p q`, `rw [← Complex.mul_conj]`, `simp [rho]`, `ring`. `recovers`, after `h`:
    `simp_rw [corrects_superposition, rho_smul]`, then `rw [← Finset.sum_smul, ← Complex.ofReal_sum, h, …]`.
-/
