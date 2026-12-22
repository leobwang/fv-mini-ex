/- E140 | A distance-vector round is never worse than a neighbour's offer | 1-2 min | routing, distance vector, ENat (ℕ∞), Finset.inf, Finset.inf_le, if_neg, mathlib
GOAL
  A network has `n` nodes, the elements of `Fin n`. `c v u : ℕ∞` is the cost of the link from `v` to `u`
  (`⊤`, infinity, means no link), `d` is the destination, and `D u` is node `u`'s current estimate of its
  distance to `d`. In one synchronous round every node `v ≠ d` takes the cheapest offer `c v u + D u` over
  all nodes `u`, and `d` itself takes `0`; `round c d D v` is the new estimate of `v`. Prove that for
  `v ≠ d` the new estimate is at most the offer of every node `u`.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E140

-- BEGIN SPEC
-- One synchronous distance-vector round: the new estimate of node `v`.
noncomputable def round {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (D : Fin n → ℕ∞)
    (v : Fin n) : ℕ∞ :=
  if v = d then 0 else Finset.univ.inf (fun u => c v u + D u)
-- END SPEC

/- SKELETON · round_le
  1. Replace `round c d D v` by its definition, an `if`:                     R1
  2. `hv` says the condition `v = d` is false, so keep the `else` branch:    R2
       now: ⊢ (Finset.univ.inf fun u => c v u + D u) ≤ c v u + D u
  3. A minimum over a set is at most the value at any member of the set:     R3
       now: ⊢ u ∈ Finset.univ
  4. Every node is in `Finset.univ`:                                         R4
-/
-- BEGIN SPEC
theorem round_le {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (D : Fin n → ℕ∞) (v : Fin n)
    (hv : v ≠ d) (u : Fin n) : round c d D v ≤ c v u + D u :=
-- END SPEC
  by
    unfold round
    rw [if_neg hv]
    exact Finset.inf_le (Finset.mem_univ u)

end E140

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look inside `round` (R1). Which branch of the `if` applies when `v ≠ d` (R2)?
H2. The `else` branch is a minimum over all nodes, and `c v u + D u` is one of the values it ranges over.
    Mathlib's `Finset.inf_le` (R3) says a minimum is at most each of its values.
H3. `unfold round`, then `rw [if_neg hv]`. The last step is `Finset.inf_le` applied to a proof of
    `u ∈ Finset.univ`, which is `Finset.mem_univ u` (R4).
-/
