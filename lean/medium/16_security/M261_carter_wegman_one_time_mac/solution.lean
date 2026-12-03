/- M261 | Carter-Wegman one-time MAC | 20 min | ZMod field, ExistsUnique, field_simp, linear_combination, Finset.filter, Finset.card_bij', message authentication, mathlib
GOAL
  A one-time MAC (message authentication code) over `ZMod p`, the integers mod a prime `p` (a field).
  The secret key is a pair `k = (a, b)` and the tag of a message `m` is `tag k m = a * m + b`.
  `∃! k, P k` says exactly one `k` satisfies `P`; `Finset.univ.filter P` is the finite set of all keys
  satisfying `P`, and `.card` is its size. Prove: for messages `m ≠ m'` and any tags `t, t'`, exactly
  one key tags `m` as `t` and `m'` as `t'` (`pair_unique`), and exactly `p` keys tag `m` as `t`
  (`consistent_keys`). Together: a forger who saw one valid pair `(m, t)` and submits `(m', t')` with
  `m' ≠ m` is accepted by exactly 1 of the `p` keys still possible. The given theorem `forge_prob`
  states that ratio over `ℚ`: the forgery succeeds with probability `1 / p`.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M261

-- BEGIN SPEC
def tag {p : ℕ} (k : ZMod p × ZMod p) (m : ZMod p) : ZMod p := k.1 * m + k.2
-- END SPEC

/- SKELETON · pair_unique
  1. Turn `hm` into the form the division lemmas want:  hd : m - m' ≠ 0            R1
  2. Solve `a * m + b = t` and `a * m' + b = t'` for `a` and `b` on paper. Give that
     key with one `refine`: three goals (tags `m` as `t`, tags `m'` as `t'`, unique)  R2
  3. Goal 1: unfold `tag`, then `ring`                                               R3, ring
  4. Goal 2: unfold `tag`; `ring` cannot cancel a division, so clear it first         R3, R5, ring
  5. Goal 3: name the other key `k` and its two equations, unfold `tag` in both       R6, R4
       prove its first coordinate first:  ha : k.1 = (your `a`)                       R7 → R8
       split the pair equation: `exact ha`, then the second coordinate              R9, R8
-/
-- BEGIN SPEC
theorem pair_unique {p : ℕ} [Fact p.Prime] (m m' t t' : ZMod p) (hm : m ≠ m') :
    ∃! k : ZMod p × ZMod p, tag k m = t ∧ tag k m' = t' :=
-- END SPEC
  by
    have hd : m - m' ≠ 0 := sub_ne_zero.mpr hm
    refine ⟨((t - t') / (m - m'), t - (t - t') / (m - m') * m), ⟨?_, ?_⟩, ?_⟩
    · simp only [tag]
      ring
    · simp only [tag]
      field_simp
      ring
    · rintro k ⟨h₁, h₂⟩
      simp only [tag] at h₁ h₂
      have ha : k.1 = (t - t') / (m - m') := by
        rw [eq_div_iff hd]
        linear_combination h₁ - h₂
      ext
      · exact ha
      · linear_combination h₁ - m * ha

/- SKELETON · consistent_keys
  1. Prove  h : (the filtered set).card = (Finset.univ : Finset (ZMod p)).card.
     A consistent key is fixed by its first coordinate, so give `card_bij'` the map
     key ↦ its first coordinate, and back: `a` ↦ the consistent key starting with `a`  R10
       goal 1 (lands in `univ`): `simp`                                              R11
       goal 4 (first coordinate of the rebuilt key): `simp` computes `(a, …).1`
       goal 2 (the rebuilt key is consistent): `simp` with `tag`                     R12
       goal 3 (rebuilding `k` gives `k`): intro, unfold the membership hypothesis
       and `tag` in it, split the pair, then the second coordinate (mind the sign)   R12, R4, R9, R8
  2. rw [h], then `univ.card` → `Fintype.card (ZMod p)` → `p`                        R13, R14
     (`rw [← ZMod.card p]` on the original goal fails: see Traps)
-/
-- BEGIN SPEC
theorem consistent_keys {p : ℕ} [Fact p.Prime] (m t : ZMod p) :
    (Finset.univ.filter fun k : ZMod p × ZMod p => tag k m = t).card = p :=
-- END SPEC
  by
    have h : (Finset.univ.filter fun k : ZMod p × ZMod p => tag k m = t).card
        = (Finset.univ : Finset (ZMod p)).card := by
      refine Finset.card_bij' (fun k _ => k.1) (fun a _ => (a, t - a * m)) ?_ ?_ ?_ ?_
      · simp
      · simp [tag]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tag] at hk
        ext
        · rfl
        -- WHY: the goal is `t - k.1 * m = k.2`, the reverse of `hk`, hence `-hk`.
        · linear_combination -hk
      · simp
    -- WHY: not `rw [← ZMod.card p]` first: `p` also sits in the type `ZMod p` (motive error).
    rw [h, Finset.card_univ, ZMod.card]

/- SKELETON · forge_prob  (GIVEN: proved below from your two theorems; nothing to fill in)
  Keys are uniform, so the forger's success chance is
  (keys accepting both pairs) / (keys consistent with what it saw), counted over `ℚ`.
  1. `obtain` the one key from `pair_unique`: the keys accepting both pairs are `{k}`
  2. rewrite the two counts: `{k}` has 1 element, `consistent_keys` gives `p`
-/
-- BEGIN SPEC
theorem forge_prob {p : ℕ} [Fact p.Prime] (m m' t t' : ZMod p) (hm : m ≠ m') :
    ((Finset.univ.filter fun k : ZMod p × ZMod p => tag k m = t ∧ tag k m' = t').card : ℚ)
      / (Finset.univ.filter fun k : ZMod p × ZMod p => tag k m = t).card = 1 / p := by
  -- the one key that `pair_unique` provides: the set of keys accepting both pairs is `{k}`
  obtain ⟨k, hk, hu⟩ := pair_unique m m' t t' hm
  have h1 : (Finset.univ.filter fun j : ZMod p × ZMod p => tag j m = t ∧ tag j m' = t') = {k} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨by simpa using hk, fun j hj => hu j (by simpa using hj)⟩
  rw [h1, consistent_keys, Finset.card_singleton, Nat.cast_one]
-- END SPEC

end M261

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `pair_unique`: subtract the two equations, `a * (m - m') = t - t'`, so `a = (t - t') / (m - m')`
    (fine in a field, since `m - m' ≠ 0`) and then `b = t - a * m`. `consistent_keys`: a consistent key
    `(a, b)` has `b = t - a * m`, so `a` alone fixes it: count first coordinates.
H2. `refine ⟨((t - t') / (m - m'), t - (t - t') / (m - m') * m), ⟨?_, ?_⟩, ?_⟩` (R2). Uniqueness:
    `rintro k ⟨h₁, h₂⟩`, `simp only [tag] at h₁ h₂` (R6, R4), then `ha` by `rw [eq_div_iff hd]` and
    `linear_combination h₁ - h₂` (R7, R8).
    Counting: `refine Finset.card_bij' (fun k _ => k.1) (fun a _ => (a, t - a * m)) ?_ ?_ ?_ ?_` (R10).
H3. End of uniqueness: `ext`, `exact ha`, `linear_combination h₁ - m * ha`. Third `card_bij'` goal:
    `intro k hk`, `simp only [Finset.mem_filter, Finset.mem_univ, true_and, tag] at hk`, `ext`, `rfl`,
    `linear_combination -hk`; finish with `rw [h, Finset.card_univ, ZMod.card]`.
-/
