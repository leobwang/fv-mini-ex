/- M231 | Count to infinity, and poisoned reverse | 15-20 min | networks, routing, distance vector, ENat (ℕ∞), Finset.inf, Fin.univ_succ, Function.iterate, induction, push_cast, gcongr, mathlib
GOAL
  Three nodes in a line, 0 – 1 – 2, estimate their distance to node 2 by distance-vector routing: in each
  round, node 2 (the destination) sets its own estimate to 0, and every other node takes the cheapest offer of its
  neighbours. Then the link between 1 and 2 fails, so the true distance of 0 and 1 is `⊤` (infinity: unreachable).
  Prove two facts about the rounds after the failure.
  `count_to_infinity`: with plain rounds, nodes 0 and 1 never find out. After `k` rounds both estimates are
  still finite, yet at least `k + 1`, so they grow forever.
  `poisoned`: with poisoned reverse (a node offers `⊤` to the neighbour it routes through), both estimates
  are `⊤` after 2 rounds and stay `⊤`.
BANNED: simp_all, aesop, try?

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M231

/- MODEL: synchronous rounds. In one round all nodes compute new estimates from the old estimates `D`.
  · `ℕ∞` is ℕ with one extra element `⊤`. `x + ⊤ = ⊤`, and `⊤` as a link cost means there is no link.
  · `u` offers `v` the cost `c v u + D u`: the link from `v` to `u`, then the rest of the way.
    `Finset.univ.inf (fun u => …)` is the minimum over all nodes `u`.
  · The destination `d` ignores all offers: its distance to itself is 0, so it always sets its estimate to 0.
  · `f^[k] x` applies `f` to `x` exactly `k` times.
  · `![a, b, c]` is the function on `Fin 3` with values `a` at 0, `b` at 1 and `c` at 2.
  · Next hops (`nh u` is the neighbour that `u` routes through) are held at their values from before the
    failure. No message is lost, and no node crashes.
-/

-- BEGIN SPEC
-- One plain round: the new estimate of node `v`, for destination `d`.
noncomputable def round {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (D : Fin n → ℕ∞)
    (v : Fin n) : ℕ∞ :=
  if v = d then 0 else Finset.univ.inf (fun u => c v u + D u)

-- One round with poisoned reverse: `u` offers `⊤` to `v` if `u` itself routes through `v`.
noncomputable def prRound {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (nh : Fin n → Fin n)
    (D : Fin n → ℕ∞) (v : Fin n) : ℕ∞ :=
  if v = d then 0 else Finset.univ.inf (fun u => c v u + (if nh u = v then ⊤ else D u))

-- Link costs after the failure: only the link between 0 and 1 is left.
def c (u v : Fin 3) : ℕ∞ :=
  if (u.val, v.val) = (0, 1) ∨ (u.val, v.val) = (1, 0) then 1 else ⊤

-- The estimates from before the failure: correct then, out of date now.
def stale : Fin 3 → ℕ∞ := ![2, 1, 0]

-- The next hops from before the failure: 0 routes through 1, and 1 routes directly to 2.
def nh : Fin 3 → Fin 3 := ![1, 2, 2]

-- The estimates after `k` plain rounds.
noncomputable def dv (k : ℕ) : Fin 3 → ℕ∞ := (round c 2)^[k] stale
-- END SPEC

/- SKELETON · count_to_infinity
  Replace the `sorry` by `by` and indented tactics.
  1. Work out one round for each of the two nodes, for ANY estimates `D`, before the induction:   R1
       h0 : ∀ D, round c 2 D 0 = 1 + D 1
       h1 : ∀ D, round c 2 D 1 = 1 + D 0
     Each one: take `D`, then `simp` with the definitions and the lemma that lists `Fin 3`:       R2, R3
  2. Induction on `k`:                                                                            R4
  3. Zero rounds: everything is concrete.                                                         R5
  4. One more round.
       split the induction hypothesis into its four facts                                         R6
       state that round `k + 1` is one round applied to `dv k`:                                   R7
         hs : dv (k + 1) = round c 2 (dv k)
       rewrite with `hs`, `h0`, `h1`, then move the cast inside                                   rw, R8
       checkpoint: ⊢ 1 + dv k 1 ≠ ⊤ ∧ 1 + dv k 0 ≠ ⊤ ∧ ↑k + 1 + 1 ≤ 1 + dv k 1 ∧ ↑k + 1 + 1 ≤ 1 + dv k 0
       split into four goals                                                                      R9
       the two `≠ ⊤` goals: a sum is finite when both parts are                                   R10, R11
       the two `≤` goals: put the 1 on the same side of `+`, then cancel it                       R12 → R13
     Each node's new estimate comes from the OTHER node's old one, so check which fact you use.
-/
-- BEGIN SPEC
theorem count_to_infinity :
    ∀ k : ℕ, dv k 0 ≠ ⊤ ∧ dv k 1 ≠ ⊤ ∧ (k : ℕ∞) + 1 ≤ dv k 0 ∧ (k : ℕ∞) + 1 ≤ dv k 1 :=
-- END SPEC
  by
    have h0 : ∀ D, round c 2 D 0 = 1 + D 1 := by
      intro D
      simp [round, c, Fin.univ_succ]
    have h1 : ∀ D, round c 2 D 1 = 1 + D 0 := by
      intro D
      simp [round, c, Fin.univ_succ]
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      obtain ⟨t0, t1, l0, l1⟩ := ih
      have hs : dv (k + 1) = round c 2 (dv k) := Function.iterate_succ_apply' _ _ _
      rw [hs, h0, h1]
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact WithTop.add_ne_top.2 ⟨ENat.one_ne_top, t1⟩
      · exact WithTop.add_ne_top.2 ⟨ENat.one_ne_top, t0⟩
      · rw [add_comm]
        gcongr
      · rw [add_comm]
        gcongr

/- SKELETON · poisoned
  1. Two concrete facts, computed by Lean:                                                        R5
       h2 : (prRound c 2 nh)^[2] stale = ![⊤, ⊤, 0]
       hf : prRound c 2 nh ![⊤, ⊤, 0] = ![⊤, ⊤, 0]         (one more round changes nothing)
  2. Take `k` and `hk : k ≥ 2`, and write `k` as `m + 2`:                                         R14
  3. Split the `m + 2` rounds into 2 rounds followed by `m` rounds:                               R15
       checkpoint: ⊢ (prRound c 2 nh)^[m] ((prRound c 2 nh)^[2] stale) = ![⊤, ⊤, 0]
  4. Replace the first 2 rounds by their result:                                                  rw [h2]
  5. `m` rounds from a point that one round does not change:                                      R16
  (R17 is another route: induction that starts at 2.)
-/
-- BEGIN SPEC
theorem poisoned : ∀ k ≥ 2, (prRound c 2 nh)^[k] stale = ![⊤, ⊤, 0] :=
-- END SPEC
  by
    have h2 : (prRound c 2 nh)^[2] stale = ![⊤, ⊤, 0] := by decide
    have hf : prRound c 2 nh ![⊤, ⊤, 0] = ![⊤, ⊤, 0] := by decide
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_add_apply, h2]
    exact Function.iterate_fixed hf m

end M231

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. After the failure, node 0 hears a finite offer only from 1, and node 1 only from 0. So one round sends the
    estimates `(a, b)` to `(1 + b, 1 + a)`. Prove that first (R1–R3); the rest is induction (R4). With poisoned
    reverse, compute a few rounds by hand: when do the estimates stop changing?
H2. First theorem: in the step, get `dv (k + 1) = round c 2 (dv k)` from `Function.iterate_succ_apply'` (R7).
    Rewrite with it and the two formulas, then `push_cast` (R8) and split (R9). Use `WithTop.add_ne_top` (R10) and
    `gcongr` (R13). Second theorem: `decide` (R5) gives the value after 2 rounds and the fixed point. Then
    `Function.iterate_add_apply` (R15) and `Function.iterate_fixed` (R16) finish.
H3. `have h0 : ∀ D, round c 2 D 0 = 1 + D 1 := by intro D; simp [round, c, Fin.univ_succ]`, and the same for `h1`.
    Finite: `exact WithTop.add_ne_top.2 ⟨ENat.one_ne_top, t1⟩` with `t1 : dv k 1 ≠ ⊤`.
    Bound: `rw [add_comm]`, then `gcongr`.
    Second theorem: `obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk`, then
    `rw [Function.iterate_add_apply, h2]`, then `exact Function.iterate_fixed hf m`.
-/
