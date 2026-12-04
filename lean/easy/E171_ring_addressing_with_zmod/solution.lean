/- E171 | Ring addressing with ZMod n | 2-3 min | ZMod, NeZero, ZMod.val, ring, ZMod.natCast_self, Function.bijective_iff_has_inverse, mathlib
GOAL
  A ring of n nodes (n : ℕ with `[NeZero n]`, i.e. n ≠ 0) has the node set `ZMod n`, the integers mod n,
  where + and - wrap around. Node i sends to `next i = i + 1` and receives from `prev i = i - 1`.
  Prove: every node has an address `i.val < n` (a natural number) that names it; `next` and `prev`
  undo each other; n hops return home (`i + (n : ZMod n) = i`); and `next` is a bijection.

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E171

-- BEGIN SPEC
-- A ring of n nodes, numbered by ZMod n (+ and - wrap around mod n: on 4 nodes, 3 + 1 = 0).
-- Each node sends to its downstream neighbour `next i` and receives from its upstream `prev i`.
def next {n : ℕ} (i : ZMod n) : ZMod n := i + 1
def prev {n : ℕ} (i : ZMod n) : ZMod n := i - 1
-- END SPEC

/- SKELETON · address
  1. Split the two conjuncts:                                             refine ⟨?_, ?_⟩
  2. The address is below n (needs [NeZero n]):                           R1
  3. Casting the address back gives the node (needs [NeZero n]):          R2
-/
-- BEGIN SPEC
-- Node i's address is the natural number `i.val`, in 0 … n-1, and the address names the node.
theorem address {n : ℕ} [NeZero n] (i : ZMod n) : i.val < n ∧ (i.val : ZMod n) = i :=
-- END SPEC
  by
    refine ⟨?_, ?_⟩
    · exact ZMod.val_lt i
    · exact ZMod.natCast_zmod_val i

/- SKELETON · next_prev
  1. Unfold `next`, then `prev`:                                          R3
     checkpoint   ⊢ i - 1 + 1 = i
  2. Close the identity in the commutative ring ZMod n:                   R4
-/
-- BEGIN SPEC
theorem next_prev {n : ℕ} [NeZero n] (i : ZMod n) : next (prev i) = i :=
-- END SPEC
  by
    rw [next, prev]
    ring

/- SKELETON · prev_next
  1. Unfold `prev`, then `next`:                                          R3
     checkpoint   ⊢ i + 1 - 1 = i
  2. Close the identity:                                                  R4
-/
-- BEGIN SPEC
theorem prev_next {n : ℕ} [NeZero n] (i : ZMod n) : prev (next i) = i :=
-- END SPEC
  by
    rw [prev, next]
    ring

/- SKELETON · hops_home
  1. The cast of n into ZMod n is 0:                                      R5
     checkpoint   ⊢ i + 0 = i
  2. Drop the `+ 0`:                                                      R6
-/
-- BEGIN SPEC
-- Hopping n times along the ring adds n to the node number: the message is back home.
theorem hops_home {n : ℕ} [NeZero n] (i : ZMod n) : i + (n : ZMod n) = i :=
-- END SPEC
  by
    rw [ZMod.natCast_self, add_zero]

/- SKELETON · next_bijective
  1. Bijective ↔ there is a two-sided inverse:                            R7
     checkpoint   ⊢ ∃ g, Function.LeftInverse g next ∧ Function.RightInverse g next
  2. The inverse is `prev`; the two inverse laws are two theorems above:   R8, R9
-/
-- BEGIN SPEC
-- Every node has exactly one upstream node (injective) and is someone's downstream (surjective).
theorem next_bijective {n : ℕ} [NeZero n] : Function.Bijective (next : ZMod n → ZMod n) :=
-- END SPEC
  by
    rw [Function.bijective_iff_has_inverse]
    -- WHY: `prev_next : ∀ i, prev (next i) = i` is literally `Function.LeftInverse prev next`.
    exact ⟨prev, prev_next, next_prev⟩

end E171

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `address` is two library facts about `ZMod.val` (R1, R2). The others are ring arithmetic once
    `next` and `prev` are unfolded (R3, R4), the cast fact `(n : ZMod n) = 0` (R5), and, for
    the bijection, a two-sided inverse (R7).
H2. `refine ⟨?_, ?_⟩` then `ZMod.val_lt` and `ZMod.natCast_zmod_val`. `rw [next, prev]` (or
    `rw [prev, next]`) then `ring`. `rw [ZMod.natCast_self, add_zero]`.
H3. `rw [Function.bijective_iff_has_inverse]` and give the inverse with its two laws:
    `exact ⟨prev, prev_next, next_prev⟩` (R8, R9: `prev_next` is a `LeftInverse prev next` as it stands).
-/
