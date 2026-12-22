/- M230 | Updating routes destination-first keeps every packet delivered | 20 min | networks, routing, next-hop tables, loop freedom, Function.iterate, strong induction, Nat.strong_induction_on, by_cases, counterexample, invariant, decide, mathlib
GOAL
  Every switch `v` forwards packets for one destination `d` to its *next hop*. A network moves from the
  table `old` to the table `new` one switch at a time. Each table alone delivers. Prove that the mix of
  the two also delivers from every switch if switches are updated destination-first (a switch changes
  only after its new next hop has changed, or if that next hop is `d`). Then find three switches where
  an update in the wrong order makes a loop.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M230

/- MODEL: next-hop forwarding towards one fixed destination `d`, on any type `V` of switches.
  · A table is a function `f : V → V`, and `f v` is the switch that gets the packet after `v`.
    `f^[k] v` (`f` applied `k` times) is where a packet from `v` is after `k` hops.
  · `Ranked d f r`: `d` keeps its packets, and every other hop makes the natural number `r` smaller.
    So `f` has no loop. `old` has a rank `ro` and `new` has a rank `rn`; the two are unrelated.
  · `upd v = true`: switch `v` already uses `new`. Every other switch still uses `old`.
  · `DestFirst d new upd`: what an update in destination-first order guarantees at every moment. The
    new next hop of an updated switch is itself updated, or is `d`.
  · The mix is a snapshot: no switch changes while a packet travels. Links and switches do not fail.
-/

-- BEGIN SPEC
-- From every switch, some number of hops leads to `d`.
def Delivers {V : Type} (d : V) (f : V → V) : Prop := ∀ v, ∃ k : ℕ, f^[k] v = d

-- `r` is a rank for the table `f`: it drops at every hop, except at `d`.
def Ranked {V : Type} (d : V) (f : V → V) (r : V → ℕ) : Prop :=
  f d = d ∧ ∀ v, v ≠ d → r (f v) < r v

-- The table in force while only the switches in `upd` have been updated.
def mixed {V : Type} (old new : V → V) (upd : V → Bool) (v : V) : V :=
  if upd v = true then new v else old v

-- An updated switch forwards to an updated switch or to `d`.
def DestFirst {V : Type} (d : V) (new : V → V) (upd : V → Bool) : Prop :=
  ∀ v, upd v = true → v ≠ d → upd (new v) = true ∨ new v = d
-- END SPEC

/- SKELETON · ordered_update_delivers
  Replace `sorry` by `by` and indented tactics.
  1. Phase 1, a fact about UPDATED switches only. State it first, with `have`:
       h1 : ∀ v, upd v = true → ∃ k : ℕ, (mixed old new upd)^[k] v = d
     a. Strong induction on the rank `rn v`:                                    R1 → R2 → R3
        checkpoint   ih : ∀ m < rn v, ∀ (v : V), rn v = m → upd v = true →
                            ∃ k, (mixed old new upd)^[k] v = d
                     ⊢ upd v = true → ∃ k, (mixed old new upd)^[k] v = d
        Name the premise: `intro hv`.
     b. `v = d`: zero hops.                                                          R4, R5
     c. `v ≠ d`: compute one hop, then ask what is known about the switch it reaches:
          hm : mixed old new upd v = new v                                               R6
          hnext : ∃ k : ℕ, (mixed old new upd)^[k] (new v) = d
        For `hnext`, `DestFirst` gives two cases:                                        R7
          `new v` is updated: the induction hypothesis                                   R8
          `new v` is `d`: zero hops                                                      R5
     d. One hop more than `hnext`:                                    R9 → R10 → R11 → rw [hm]
        checkpoint, before R11   ⊢ (mixed old new upd)^[k + 1] v = d
  2. Phase 2, any switch `v`: strong induction again, now on `ro v`:            R1 → R2 → R3
     a. `v` is updated: this is phase 1.                                                 R4
     b. `v = d`: as in 1b.                                                           R4, R5
     c. Otherwise `v` still uses `old`. The induction hypothesis covers `old v`, updated
        or not. Then as in 1c and 1d:                      R6, R8 → R9 → R10 → R11 → rw [hm]
-/
-- BEGIN SPEC
theorem ordered_update_delivers {V : Type} {d : V} {old new : V → V} {ro rn : V → ℕ}
    {upd : V → Bool} (ho : Ranked d old ro) (hn : Ranked d new rn)
    (hu : DestFirst d new upd) : Delivers d (mixed old new upd) :=
-- END SPEC
  by
    have h1 : ∀ v, upd v = true → ∃ k : ℕ, (mixed old new upd)^[k] v = d := by
      intro v
      induction hr : rn v using Nat.strong_induction_on generalizing v with
      | _ n ih =>
        subst hr
        intro hv
        by_cases hd : v = d
        · exact ⟨0, hd⟩
        have hm : mixed old new upd v = new v := if_pos hv
        have hnext : ∃ k : ℕ, (mixed old new upd)^[k] (new v) = d := by
          rcases hu v hv hd with h | h
          · exact ih (rn (new v)) (hn.2 v hd) (new v) rfl h
          · exact ⟨0, h⟩
        obtain ⟨k, hk⟩ := hnext
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, hm]
        exact hk
    intro v
    induction hr : ro v using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      subst hr
      by_cases hv : upd v = true
      · exact h1 v hv
      by_cases hd : v = d
      · exact ⟨0, hd⟩
      have hm : mixed old new upd v = old v := if_neg hv
      -- WHY: `old v` may already be updated. `ih` does not care, because phase 2 covers every switch.
      obtain ⟨k, hk⟩ := ih (ro (old v)) (ho.2 v hd) (old v) rfl
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, hm]
      exact hk

/- SKELETON · unordered_update_loops
  1. On paper: choose `old` and `new` on switches 0, 1, 2, each ending at 2, and one updated
     switch, so that the mix sends 0 to 1 and 1 to 0. Give each table a rank.
  2. Enter the five functions as `![a, b, c]`:                                          R12
     The two `Ranked` goals are finite checks:                                          R13
  3. The last goal is a negation:                                                       R14
     checkpoint   h : Delivers 2 (mixed ![…] ![…] ![…]) ⊢ False
  4. A packet from 0 never leaves {0, 1}. With `m` for your `mixed ![…] ![…] ![…]`, state
       hinv : ∀ k : ℕ, m^[k] 0 = 0 ∨ m^[k] 0 = 1
     and prove it by ordinary induction on `k`:                               R1, R15, R16
     checkpoint, after R16   ih : m^[k] 0 = 0 ∨ m^[k] 0 = 1
                             ⊢ m (m^[k] 0) = 0 ∨ m (m^[k] 0) = 1
     Split `ih` (R7), rewrite with each half, and compute the hop:                      R17
     (`t <;> u` runs `u` on every goal that `t` leaves.)
  5. `h 0` gives a `k` with `m^[k] 0 = 2` (R9). Compare with `hinv k`:            R7, R18
-/
-- BEGIN SPEC
theorem unordered_update_loops :
    ∃ (old new : Fin 3 → Fin 3) (ro rn : Fin 3 → ℕ) (upd : Fin 3 → Bool),
      Ranked 2 old ro ∧ Ranked 2 new rn ∧ ¬ Delivers 2 (mixed old new upd) :=
-- END SPEC
  by
    -- old: 0 → 1 → 2.  new: 1 → 0 → 2.  Only switch 1 is updated, so the mix has 0 → 1 → 0.
    refine ⟨![1, 2, 2], ![2, 0, 2], ![2, 1, 0], ![1, 2, 0], ![false, true, false], ?_, ?_, ?_⟩
    · unfold Ranked; decide
    · unfold Ranked; decide
    intro h
    have hinv : ∀ k : ℕ, (mixed ![1, 2, 2] ![2, 0, 2] ![false, true, false])^[k] (0 : Fin 3) = 0 ∨
        (mixed ![1, 2, 2] ![2, 0, 2] ![false, true, false])^[k] (0 : Fin 3) = 1 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h0 | h0 <;> rw [h0] <;> decide
    obtain ⟨k, hk⟩ := h 0
    rcases hinv k with h0 | h0 <;> rw [h0] at hk <;> exact absurd hk (by decide)

end M230

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: neither rank drops at every hop of the mix, so one induction is not enough. But once a
    packet reaches an updated switch, it meets only updated switches until `d`. Settle those first.
    Part 2: one of the hops 0 → 1 and 1 → 0 must be old and the other new, for example 0 → 1 old and
    1 → 0 new. Each table alone still ends at 2.
H2. Part 1: `induction hr : rn v using Nat.strong_induction_on generalizing v with` (R2) inside `h1`, then
    the same with `ro v`. The rank facts are `hn.2 v hd` and `ho.2 v hd`; they are what R8 asks for.
    W1 is one whole phase on another function.
    Part 2: one choice: `old` is 0 → 1 → 2, `new` is 1 → 0 → 2, and only switch 1 is updated.
    The rank of a switch is its distance to 2. W2 is steps 3–5 on another function.
H3. Part 1, `hnext`: `rcases hu v hv hd with h | h`, then `exact ih (rn (new v)) (hn.2 v hd) (new v) rfl h`
    and `exact ⟨0, h⟩`. Phase 2: `obtain ⟨k, hk⟩ := ih (ro (old v)) (ho.2 v hd) (old v) rfl`, then
    `refine ⟨k + 1, ?_⟩` and `rw [Function.iterate_succ_apply, hm]`.
    Part 2: `refine ⟨![1, 2, 2], ![2, 0, 2], ![2, 1, 0], ![1, 2, 0], ![false, true, false], ?_, ?_, ?_⟩`;
    in `hinv`, `rw [Function.iterate_succ_apply']`, then
    `rcases ih with h0 | h0 <;> rw [h0] <;> decide`.
-/
