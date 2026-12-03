/- M259 | Reusing a pad leaks the message difference | 10-15 min | PMF, PMF.map, map_comp, map_const, funext, congrArg, exists_ne, one-time pad, mathlib
GOAL
  M258's pad over a finite commutative group `G` encrypts by `enc k m = m + k`. `twoTime m` is the
  distribution (`PMF`) of the ciphertext pair when ONE uniform key `k` encrypts both messages of
  `m = (m.1, m.2)`. Prove `twoTime_diff`: its image (`PMF.map`) under `c ↦ c.1 - c.2` is the point mass
  (`PMF.pure`) at `m.1 - m.2`, so the attacker learns the difference for sure; and `twoTime_insecure`: if
  `G` has two different elements (`Nontrivial G`), the ciphertext distribution depends on the messages.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M259

-- BEGIN SPEC
def enc {G : Type} [AddGroup G] (k m : G) : G := m + k

noncomputable def twoTime {G : Type} [AddCommGroup G] [Fintype G] (m : G × G) : PMF (G × G) :=
  (PMF.uniformOfFintype G).map fun k => (enc k m.1, enc k m.2)
-- END SPEC

/- SKELETON · twoTime_diff
  1. Open `twoTime`: the goal becomes a `map` of a `map`                     R1
  2. Merge the two maps into one map of a composed function                 R2
  3. Prove first that the composed function is constant:
       h : (fun c => …) ∘ (fun k => …) = Function.const G (m.1 - m.2)
     Write `Function.const`, not `fun _ => …`: `rw [PMF.map_const]` in step 4
     matches only that literal form.
     proof: one argument `k` at a time, then `simp` with `enc`              R3, R4 → R5
  4. rw [h], then a map of a constant function is a point mass               rw [h], R6
-/
-- BEGIN SPEC
theorem twoTime_diff {G : Type} [AddCommGroup G] [Fintype G] (m : G × G) :
    (twoTime m).map (fun c => c.1 - c.2) = PMF.pure (m.1 - m.2) :=
-- END SPEC
  by
    unfold twoTime
    rw [PMF.map_comp]
    -- WHY: `rw [PMF.map_const]` matches `Function.const` literally; `fun _ => m.1 - m.2` would not match.
    have h : (fun c : G × G => c.1 - c.2) ∘ (fun k => (enc k m.1, enc k m.2)) =
        Function.const G (m.1 - m.2) := by
      funext k
      simp [enc]
    rw [h, PMF.map_const]

/- SKELETON · twoTime_insecure
  1. Assume the distributions are all equal; the goal is `False`             R7
  2. Get an element `x` with `x ≠ 0`                                         R8
  3. Use the assumption at the pairs `(x, 0)` and `(0, 0)`, and apply the
     attacker's `map (fun c => c.1 - c.2)` to both sides                     R9
  4. Rewrite both sides with `twoTime_diff`, one `rw` per side              R10
  5. Two point masses are equal: evaluate both at `x`, then `simp`          R11 → R12
  6. `x = 0` contradicts `x ≠ 0`                                             R13
-/
-- BEGIN SPEC
theorem twoTime_insecure {G : Type} [AddCommGroup G] [Fintype G] [Nontrivial G] :
    ¬ ∀ m m' : G × G, twoTime m = twoTime m' :=
-- END SPEC
  by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : G)
    have h1 := congrArg (PMF.map fun c => c.1 - c.2) (h (x, 0) (0, 0))
    rw [twoTime_diff, twoTime_diff] at h1
    -- WHY: `simp` cannot cancel `PMF.pure` on both sides; compare the two masses at one point.
    have h2 := DFunLike.congr_fun h1 x
    simp at h2
    exact hx h2

end M259

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `twoTime_diff`: after `unfold twoTime` (R1) the goal is `map g (map f p) = pure …`; `PMF.map_comp`
    (R2) makes it `map (g ∘ f) p`. The key `k` cancels in `(m.1 + k) - (m.2 + k)`, so `g ∘ f` is constant.
    `twoTime_insecure`: compare `(x, 0)` with `(0, 0)` for some `x ≠ 0`; their differences are `x` and `0`.
H2. `PMF.map_const : map (Function.const α b) p = pure b` (R6) finishes `twoTime_diff` once the composed
    function is rewritten to `Function.const G (m.1 - m.2)`. For `twoTime_insecure`, `congrArg` (R9) turns
    `twoTime (x, 0) = twoTime (0, 0)` into an equation of the attacker's views, which `twoTime_diff` turns
    into `pure (x - 0) = pure (0 - 0)` (written with `.1`, `.2`). `simp` does not know `pure` is injective.
H3. The key fact for `twoTime_diff`:
    `have h : (fun c : G × G => c.1 - c.2) ∘ (fun k => (enc k m.1, enc k m.2)) = Function.const G (m.1 - m.2)`.
    The key line for `twoTime_insecure`: `have h1 := congrArg (PMF.map fun c => c.1 - c.2) (h (x, 0) (0, 0))`;
    after the two rewrites, compare the masses at `x` with `DFunLike.congr_fun h1 x` (R11).
-/
