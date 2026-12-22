/- M229 | Next hops chosen on shortest paths cannot loop | 10-15 min | networks, routing, next-hop table, loop freedom, Function.iterate, iterate_succ_apply', potential function, induction, by_cases, omega, mathlib
GOAL
  Every node `v` of a network has a distance label `D v : ℕ` to one destination `d`, and a next hop `nh v`:
  the node to which it forwards a packet for `d`. The link from `v` to `u` costs `c v u`. The table is
  consistent with the labels: for `v ≠ d`, `D v = c v (nh v) + D (nh v)`, as when `nh v` is the first node
  on a shortest path from `v` to `d`. Prove that if every link cost is positive, a packet from `v` is at `d`
  after `D v` hops, and no node but `d` ever gets a packet back. Then show that zero costs allow a loop.
BANNED: grind, try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M229

/- MODEL: one packet, one destination `d`, and a table that does not change while the packet travels.
  · `V` is the type of nodes. One hop takes the packet from `v` to `nh v`.
  · `nh^[k] v` is `nh` applied `k` times to `v`: where a packet that starts at `v` is after `k` hops.
  · A packet at `d` stays there (`nh d = d`). So "`nh^[k] v = v` with `0 < k`" is a loop unless `v = d`.
  · No packet is lost and no link or node fails.
  · `c` gives a cost to every pair of nodes; nothing records which links exist. Give a pair without a link any
    positive cost: only the costs `c v (nh v)` matter, and `nh v` should be a real neighbour of `v`.
-/

-- BEGIN SPEC
-- The next-hop table `nh` fits the distance labels `D` for destination `d` and link costs `c`.
def Consistent {V : Type} (c : V → V → ℕ) (d : V) (D : V → ℕ) (nh : V → V) : Prop :=
  D d = 0 ∧                                     -- the destination is at distance 0 from itself
  nh d = d ∧                                    -- a delivered packet stays where it is
  ∀ v, v ≠ d → D v = c v (nh v) + D (nh v)      -- label = cost of the first link + label of the next hop
-- END SPEC

/- SKELETON · loop_free
  In both theorems, replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Name the three parts of `h`. The proof never needs the first one, `D d = 0`: write `_`.  R1
     checkpoint   hdd : nh d = d,   hstep : ∀ (v : V), v ≠ d → D v = c v (nh v) + D (nh v)
  2. Before splitting the goal, prove with `have` the fact that both halves need. After `k` hops
     the packet has arrived, or the label has dropped by at least `k`:
       key : ∀ v k, nh^[k] v = d ∨ D (nh^[k] v) + k ≤ D v
     `intro v k`, then induction on `k`:                                                   R2
     zero: the right side holds by computation:                                      R3 → R4
     succ: write the last hop as an outer `nh`:                                            R5
       checkpoint   ih : nh^[k] v = d ∨ D (nh^[k] v) + k ≤ D v
                    ⊢ nh (nh^[k] v) = d ∨ D (nh (nh^[k] v)) + (k + 1) ≤ D v
       then ask whether the packet had already arrived after `k` hops:                     R6
       a. `hw : nh^[k] v = d`: it stays there:                          R3, rw [hw], then `hdd`
       b. `hw : ¬nh^[k] v = d`: collect three facts, then compute:       R3, R7 → R8 → R8 → R9
          checkpoint   hle : D (nh^[k] v) + k ≤ D v
                       heq : D (nh^[k] v) = c (nh^[k] v) (nh (nh^[k] v)) + D (nh (nh^[k] v))
                       hpos : 0 < c (nh^[k] v) (nh (nh^[k] v))
                       ⊢ D (nh (nh^[k] v)) + (k + 1) ≤ D v
  3. Split the goal with `refine ⟨?_, ?_⟩`.
     Delivery: use `key` for the number of hops in the goal:                         R10 → R11
       checkpoint   h : D (nh^[D v] v) + D v ≤ D v, hne : ¬nh^[D v] v = d ⊢ False
       By `h`, the label of `nh^[D v] v` is 0 (`D d = 0` plays no part). For a node other than `d`
       that is impossible:                                                             R8 → R8 → R9
     No loop: use `key` for the loop's length `k`, then `hv : nh^[k] v = v`:         R10 → R12
       checkpoint, in the second case   h : D v + k ≤ D v ⊢ v = d                         R9
-/
-- BEGIN SPEC
theorem loop_free {V : Type} {c : V → V → ℕ} {d : V} {D : V → ℕ} {nh : V → V}
    (hc : ∀ v u, 0 < c v u) (h : Consistent c d D nh) :
    (∀ v, nh^[D v] v = d) ∧ (∀ v k, 0 < k → nh^[k] v = v → v = d) :=
-- END SPEC
  by
    obtain ⟨_, hdd, hstep⟩ := h
    have key : ∀ v k, nh^[k] v = d ∨ D (nh^[k] v) + k ≤ D v := by
      intro v k
      induction k with
      | zero =>
        right
        exact le_rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        by_cases hw : nh^[k] v = d
        · left
          rw [hw]
          exact hdd
        · right
          have hle := ih.resolve_left hw
          have heq := hstep _ hw
          -- WHY: `omega` knows nothing about `c`, so name the one cost that matters.
          have hpos := hc (nh^[k] v) (nh (nh^[k] v))
          omega
    refine ⟨?_, ?_⟩
    · intro v
      rcases key v (D v) with h | h
      · exact h
      · by_contra hne
        have heq := hstep _ hne
        have hpos := hc (nh^[D v] v) (nh (nh^[D v] v))
        omega
    · intro v k hk hv
      rcases key v k with h | h
      · rw [hv] at h
        exact h
      · rw [hv] at h
        omega

/- SKELETON · zero_cost_loops
  Three nodes, destination 2. Find costs, labels and a table that are consistent although the packets of
  nodes 0 and 1 never arrive.
  1. Give the costs, the labels and the table, and leave the three facts as goals:        R13
     checkpoint, the last two goals for the table `![1, 0, 2]`:
       ⊢ ![1, 0, 2] 0 ≠ 0
       ⊢ ![1, 0, 2] ^[2] 0 = 0
  2. Each goal is a finite computation. In the first one, unfold `Consistent` before:      R14
-/
-- BEGIN SPEC
theorem zero_cost_loops : ∃ (c : Fin 3 → Fin 3 → ℕ) (D : Fin 3 → ℕ) (nh : Fin 3 → Fin 3),
    Consistent c 2 D nh ∧ nh 0 ≠ 0 ∧ nh^[2] 0 = 0 :=
-- END SPEC
  by
    refine ⟨fun _ _ => 0, fun _ => 0, ![1, 0, 2], ?_, ?_, ?_⟩
    · unfold Consistent
      decide
    · decide
    · decide

end M229

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A positive link cost makes the label strictly smaller at every hop. A natural number `D v` can drop at
    most `D v` times, and a packet that returned to `v` would find a label smaller than itself.
    For the second theorem: what may the label do at a hop that costs nothing?
H2. `key` (step 2) says this for `k` hops, by induction on `k`: W1 shows the counting, W2 the `∨`, and
    `key` needs both at once. Its left side is needed because no hop leaves `d`. Use it twice: with
    `k := D v` for delivery, and with the loop's length `k` for loop freedom. Second theorem: all costs 0,
    all labels 0, nodes 0 and 1 point at each other (R13).
H3. In case b of `succ`: `have hle := ih.resolve_left hw`, `have heq := hstep _ hw`,
    `have hpos := hc (nh^[k] v) (nh (nh^[k] v))`, then `omega`.
    Delivery: `rcases key v (D v) with h | h`. No loop: `rcases key v k with h | h`, then `rw [hv] at h`.
    Second theorem: `refine ⟨fun _ _ => 0, fun _ => 0, ![1, 0, 2], ?_, ?_, ?_⟩`; `decide` closes each goal,
    the first after `unfold Consistent`.
-/
