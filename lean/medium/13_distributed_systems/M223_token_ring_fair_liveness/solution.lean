/- M223 | Fair token ring: every node gets the token infinitely often | 20 min | distributed, token ring, trace, liveness, fairness, leads-to, Nat.find, Nat.le_induction, by_contra, obtain, rcases, Fin arithmetic, omega, mathlib
GOAL
  Three nodes `0, 1, 2` stand in a ring and share one token; only the node that holds the token may use
  a shared resource. A trace `σ : ℕ → Fin 3` records a whole infinite run: `σ t` is the holder at time
  `t`. `Fin 3 = {0, 1, 2}`, and its `+` wraps around (`2 + 1 = 0`), so `σ t + 1` is the next node on the
  ring. `IsTrace σ`: at each time step the holder keeps the token or passes it to the next node.
  `Fair σ`: nobody keeps the token forever, that is, after every time `t` there is a time `t' ≥ t` at
  which the token moves. Prove that every node `p` holds the token infinitely often:
  for every time `t` there is a time `t' ≥ t` with `σ t' = p`.
  This is a liveness property ("something good happens again and again"): no node waits forever for its
  turn. It needs fairness: if node 0 keeps the token forever, `IsTrace σ` holds and node 1 starves.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M223

-- BEGIN SPEC
-- One step of time: the holder keeps the token, or passes it to the next node of the ring.
def IsTrace (σ : ℕ → Fin 3) : Prop := ∀ t, σ (t + 1) = σ t ∨ σ (t + 1) = σ t + 1

-- Fairness: at every time `t`, the token still has a move ahead of it. It moves at time `t'` when the
-- holders at `t'` and `t' + 1` differ.
def Fair (σ : ℕ → Fin 3) : Prop := ∀ t, ∃ t' ≥ t, σ (t' + 1) ≠ σ t'
-- END SPEC

/- SKELETON · next_node_gets_token   (milestone: from any time on, the next node gets the token)
  1. Fairness at time `t` gives some move at or after `t`                                    R1
       hex : ∃ t' ≥ t, σ (t' + 1) ≠ σ t'
  2. Take the FIRST such move and call its time `u`                                          R2 → R3 → R4
     Checkpoint: hu : u ≥ t,  hne : σ (u + 1) ≠ σ u,
                 hmin : ∀ m < u, ¬(m ≥ t ∧ σ (m + 1) ≠ σ m)
  3. Up to time `u` the holder has not changed. Prove this as a fact:
       hconst : ∀ k ≥ t, k ≤ u → σ k = σ t
     by induction on `k`, starting at `t`                                                    R5
     Checkpoint: two goals.
       base:  ⊢ t ≤ u → σ t = σ t
       succ:  from  ih : k ≤ u → σ k = σ t,  prove  k + 1 ≤ u → σ (k + 1) = σ t
     In `succ`, first show `hstay : σ (k + 1) = σ k`: a move at time `k` would come before
     the first one                                                                           R6 → R7, R8
     then rewrite with `hstay` and use `ih`                                                  R8
  4. The next node has the token at time `u + 1`                                             R9, R8
       ⊢ σ (u + 1) = σ t + 1
  5. What did the step at time `u` do?                                                       R10
     Checkpoint: two goals. One has `h : σ (u + 1) = σ u`, which contradicts `hne`           R11
     The other has `h : σ (u + 1) = σ u + 1`: rewrite with `h`, then with `hconst` at `u`
-/
-- MILESTONE (optional: change or delete)
theorem next_node_gets_token (σ : ℕ → Fin 3) (hσ : IsTrace σ) (hf : Fair σ) (t : ℕ) :
    ∃ t' ≥ t, σ t' = σ t + 1 := by
  have hex := hf t
  obtain ⟨u, ⟨hu, hne⟩, hmin⟩ : ∃ u, (u ≥ t ∧ σ (u + 1) ≠ σ u) ∧
      ∀ m < u, ¬(m ≥ t ∧ σ (m + 1) ≠ σ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hconst : ∀ k ≥ t, k ≤ u → σ k = σ t := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rfl
    | succ k hk ih =>
      intro hle
      have hstay : σ (k + 1) = σ k := by
        by_contra hc
        exact hmin k (by omega) ⟨hk, hc⟩
      rw [hstay]
      exact ih (by omega)
  refine ⟨u + 1, by omega, ?_⟩
  rcases hσ u with h | h
  · exact absurd h hne
  · rw [h, hconst u hu (by omega)]

/- SKELETON · every_node_infinitely_often
  No induction and no fairness argument here: use the milestone above.
  1. `intro p t`. Apply it at time `t`, then again at the time `a` it gives you               R12 (twice)
     Checkpoint: ha : a ≥ t,  h1 : σ a = σ t + 1,  hb : b ≥ a,  h2 : σ b = σ a + 1
  2. The ring has only three nodes, so `p` is one of the three holders:                      R8
       hp : p = σ t ∨ p = σ t + 1 ∨ p = σ t + 1 + 1
  3. One goal for each of the three                                                          R10
     Checkpoint: three goals, each `⊢ ∃ t' ≥ t, σ t' = p`
  4. In each, give the right time: `t`, `a` or `b`                                           R9, R8
-/
-- BEGIN SPEC
theorem every_node_infinitely_often (σ : ℕ → Fin 3) (hσ : IsTrace σ) (hf : Fair σ) :
    ∀ (p : Fin 3) (t : ℕ), ∃ t' ≥ t, σ t' = p :=
-- END SPEC
  by
    intro p t
    obtain ⟨a, ha, h1⟩ := next_node_gets_token σ hσ hf t
    obtain ⟨b, hb, h2⟩ := next_node_gets_token σ hσ hf a
    have hp : p = σ t ∨ p = σ t + 1 ∨ p = σ t + 1 + 1 := by omega
    rcases hp with h | h | h
    · exact ⟨t, by omega, h.symm⟩
    · exact ⟨a, ha, by rw [h1, h]⟩
    · exact ⟨b, by omega, by rw [h2, h1, h]⟩

end M223

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not chase the node `p` directly. Show that the token always reaches the NEXT node, then use that
    twice: on a ring of three, `p` is the holder now, the next one, or the one after that. For the next
    node, look at the first time at which the token moves: until then nothing has changed.
H2. "The first time" is `Nat.find` (R2–R4). That the holder is constant until then is an induction that
    starts at `t` instead of 0: `Nat.le_induction` (R5), with `by_contra` (R6) in the step. The step at
    the first move is a case split on `hσ u` (R10). For the main theorem: `obtain` twice (R12), `omega`
    for the three nodes (R8), and `rcases` (R10).
H3. The first move:
      obtain ⟨u, ⟨hu, hne⟩, hmin⟩ : ∃ u, (u ≥ t ∧ σ (u + 1) ≠ σ u) ∧
          ∀ m < u, ¬(m ≥ t ∧ σ (m + 1) ≠ σ m) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    In case `succ`, after `intro hle`: `by_contra hc; exact hmin k (by omega) ⟨hk, hc⟩` proves `hstay`.
    Main theorem: `have hp : p = σ t ∨ p = σ t + 1 ∨ p = σ t + 1 + 1 := by omega`.
-/
