/- M314 | A cache-sized stride thrashes a direct-mapped cache | 15-20 min | direct-mapped cache, set-associative cache, LRU, conflict misses, Function.update, Nat division, induction, generalizing the state, simp, mathlib
GOAL
  A cache with `S > 0` sets and lines of `B > 0` words sends address `a` to set `a / B % S` with tag
  `a / B / S`. `alt S B a n` repeats `a, a + S * B` `n` times; the stride `S * B` is the size of the
  direct-mapped cache. Prove: (1) both addresses share a set, with tags differing by 1; (2) from empty,
  the direct-mapped cache misses all `2 * n` accesses; (3) for `n ≥ 1` the 2-way LRU cache misses twice.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M314

-- BEGIN SPEC
-- The set that address a maps to: its line a / B, modulo the number of sets S.
def setIdx (S B a : ℕ) : ℕ := a / B % S

-- The tag stored for address a: its line number without the set bits.
def tagOf (S B a : ℕ) : ℕ := a / B / S

-- The trace a, a + S * B, a, a + S * B, … with n pairs (stride S * B: S sets of B words).
def alt (S B a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => a :: (a + S * B) :: alt S B a n

-- Direct-mapped step: the set of a now holds a's tag (on a hit it already did).
def dmStep (S B : ℕ) (c : ℕ → Option ℕ) (a : ℕ) : ℕ → Option ℕ :=
  Function.update c (setIdx S B a) (some (tagOf S B a))

-- Misses of the direct-mapped cache on σ from the state c (set ↦ the tag it holds, if any).
def dmMisses (S B : ℕ) : (ℕ → Option ℕ) → List ℕ → ℕ
  | _, [] => 0
  | c, a :: σ =>
    (if c (setIdx S B a) = some (tagOf S B a) then 0 else 1) + dmMisses S B (dmStep S B c a) σ

-- One LRU step: `x` to the front, then keep the `k` most recent pages.
def lruStep {α : Type} [DecidableEq α] (k : ℕ) (c : List α) (x : α) : List α :=
  (x :: c.erase x).take k

-- k-way set-associative step: the set of a runs one LRU step on a's tag.
def saStep (S B k : ℕ) (c : ℕ → List ℕ) (a : ℕ) : ℕ → List ℕ :=
  Function.update c (setIdx S B a) (lruStep k (c (setIdx S B a)) (tagOf S B a))

-- Misses of the k-way LRU cache on σ from the state c (set ↦ its tags, most recent first).
def saMisses (S B k : ℕ) : (ℕ → List ℕ) → List ℕ → ℕ
  | _, [] => 0
  | c, a :: σ =>
    (if tagOf S B a ∈ c (setIdx S B a) then 0 else 1) + saMisses S B k (saStep S B k c a) σ
-- END SPEC

/- SKELETON · stride_conflict
  1. On paper: `a + S * B` lies exactly `S` lines after `a`, so its line is `a / B + S`. Adding `S`
     leaves the remainder mod `S` alone and adds 1 to the quotient by `S`.
  2. Unfold both names in the goal:                                                          R1
  3. Pull the `S` whole lines out of `(a + S * B) / B` (uses hB; one `rw` rewrites both
     copies):                                                                                R2
     checkpoint   ⊢ (a / B + S) % S = a / B % S ∧ (a / B + S) / S = a / B / S + 1
  4. Split the `∧`:                                                               constructor
  5. The set: drop the `+ S` inside `% S`:                                                   R3
  6. The tag: `(x + S) / S` is one more (uses hS):                                           R4
-/
-- BEGIN SPEC
theorem stride_conflict (S B a : ℕ) (hS : 0 < S) (hB : 0 < B) :
    setIdx S B (a + S * B) = setIdx S B a ∧ tagOf S B (a + S * B) = tagOf S B a + 1 :=
-- END SPEC
  by
    unfold setIdx tagOf
    -- WHY: one rewrite fixes both copies of `(a + S * B) / B`; the stride is written `S * B`
    -- so that it matches the lemma's `y * z` with `z = B`.
    rw [Nat.add_mul_div_right a S hB]
    constructor
    · rw [Nat.add_mod_right]
    · rw [Nat.add_div_right _ hS]

/- SKELETON · dm_thrash
  1. On paper, with `s = setIdx S B a` and `t = tagOf S B a` (Part 1: `a + S * B` also uses set
     `s`, with tag `t + 1`):
       access       set s before    result   set s after
       a            none            miss     some t
       a + S * B    some t          miss     some (t + 1)
       a            some (t + 1)    miss     some t
       …
     Before each pair, set `s` does not hold `some t`. The state after a pair is not the empty
     cache, so prove the count for EVERY state with that property, not just the empty one.
  2. Get Part 1's two facts as `hs` (set) and `ht` (tag):                                    R5
  3. State the generalized claim, then `intro m` and induct on m:                            R6
       key : ∀ m (c : ℕ → Option ℕ), <invariant on c (setIdx S B a)> →
               dmMisses S B c (alt S B a m) = 2 * m
  4. m = 0: both sides compute to 0:                                             intro c _; rfl
  5. m + 1: `intro c hc`, then run the pair:
       unfold one pair of `alt` and two steps of `dmMisses`                                  R7
       the first access misses, by hc                                                        R8
       unfold `dmStep`, send `a + S * B` to set s with hs and ht, read the
       updated set:                                       simp only [dmStep, hs, ht, R9]
       ih at the new state, its premise by simp                                              R10, R11
     checkpoint   ⊢ 1 + ((if some (tagOf S B a) = some (tagOf S B a + 1) then 0 else 1) + 2 * m) = 2 * (m + 1)
       the second access misses too; finish                                                  R11, R12
  6. Use `key` on the empty cache `fun _ => none`, its premise by simp:                      R11
-/
-- BEGIN SPEC
theorem dm_thrash (S B a n : ℕ) (hS : 0 < S) (hB : 0 < B) :
    dmMisses S B (fun _ => none) (alt S B a n) = 2 * n :=
-- END SPEC
  by
    obtain ⟨hs, ht⟩ := stride_conflict S B a hS hB
    -- WHY: the state after a pair is not the empty cache, so the claim must hold for every state
    -- satisfying the invariant; an `ih` about `fun _ => none` only would be useless.
    have key : ∀ m (c : ℕ → Option ℕ), c (setIdx S B a) ≠ some (tagOf S B a) →
        dmMisses S B c (alt S B a m) = 2 * m := by
      intro m
      induction m with
      | zero => intro c _; rfl
      | succ m ih =>
        intro c hc
        simp only [alt, dmMisses]
        rw [if_neg hc]
        simp only [dmStep, hs, ht, Function.update_self]
        rw [ih _ (by simp)]
        simp
        omega
    exact key n _ (by simp)

/- SKELETON · two_way_no_thrash
  1. On paper, `s` and `t` as in Part 2; a set lists its tags most recent first:
       access       set s before    result   set s after
       a            []              miss     [t]
       a + S * B    [t]             miss     [t + 1, t]
       a            [t + 1, t]      hit      [t, t + 1]
       a + S * B    [t, t + 1]      hit      [t + 1, t]
     After the first pair, set `s` is back to the same list after every pair.
  2. Part 1's facts `hs`, `ht`:                                                              R5
  3. key : ∀ m (c : ℕ → List ℕ), <set s after a pair> → saMisses S B 2 c (alt S B a m) = 0,
     by `intro m` and induction on m:                                                        R6
       m = 0:                                                                    intro c _; rfl
       m + 1: `intro c hc`; unfold the pair and the steps, read the updated set,
              rewrite set s with hc:                  R7 (with saStep, hs, ht, R9 and hc)
              ih at the new state, premise by `simp [lruStep]`                               R10, R14, R15
              both accesses hit:                      simp [lruStep]                         R14, R15
  4. Split n; `n = 0` contradicts hn:                                                        R13, R12
  5. n = m + 1: unfold the first pair from the empty cache as in 3, then `key` at the new
     state, premise by `simp [lruStep]`:                                                     R7, R10
     checkpoint   ⊢ (if tagOf S B a ∈ [] then 0 else 1) + ((if tagOf S B a + 1 ∈ lruStep 2 [] (tagOf S B a) then 0 else 1) + 0) = 2
       count the two misses:                                  simp [lruStep]                 R14, R15
-/
-- BEGIN SPEC
theorem two_way_no_thrash (S B a n : ℕ) (hS : 0 < S) (hB : 0 < B) (hn : 0 < n) :
    saMisses S B 2 (fun _ => []) (alt S B a n) = 2 :=
-- END SPEC
  by
    obtain ⟨hs, ht⟩ := stride_conflict S B a hS hB
    -- WHY: after the first pair the set always holds both tags, newest first; that list is
    -- the invariant, and from it every later access hits.
    have key : ∀ m (c : ℕ → List ℕ), c (setIdx S B a) = [tagOf S B a + 1, tagOf S B a] →
        saMisses S B 2 c (alt S B a m) = 0 := by
      intro m
      induction m with
      | zero => intro c _; rfl
      | succ m ih =>
        intro c hc
        simp only [alt, saMisses, saStep, hs, ht, Function.update_self, hc]
        rw [ih _ (by simp [lruStep])]
        simp [lruStep]
    rcases n with _ | m
    · omega
    · simp only [alt, saMisses, saStep, hs, ht, Function.update_self]
      rw [key m _ (by simp [lruStep])]
      simp [lruStep]

end M314

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is `unfold` plus three rewrites. Parts 2 and 3 are inductions on the number of pairs, but
    the cache after a pair is not empty: an induction on the theorem as stated gets an `ih` about the
    empty cache only, which is useless. Prove a claim for every state that satisfies an invariant.
H2. Read the invariant off the SKELETON's table, at the start of each pair. Direct-mapped: set `s`
    never holds `a`'s tag then (it is empty at first, later it holds `a + S * B`'s tag). 2-way: after
    the first pair, set `s` always holds both tags, `a + S * B`'s first.
H3. have key : ∀ m (c : ℕ → Option ℕ), c (setIdx S B a) ≠ some (tagOf S B a) →
        dmMisses S B c (alt S B a m) = 2 * m
    and for Part 3 the premise `c (setIdx S B a) = [tagOf S B a + 1, tagOf S B a]` with `= 0` misses.
    In the step, `rw [ih _ (by simp)]` uses `ih` at the state the pair leaves behind.
-/
