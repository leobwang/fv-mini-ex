/- H199 | Welford and Chan: one-pass and parallel variance equal the two-pass formula | 1-1.5 h | Welford's algorithm, Chan's parallel merge, LayerNorm statistics kernel, structure, representation predicate, List.foldl, induction generalizing, by_cases on the empty list, subst, push_cast, field_simp, structure ext, mathlib
GOAL
  A LayerNorm statistics kernel (reals, never floats) keeps, per thread, a Welford state `W` with
  fields `n` (count), `mean` and `m2` (the sum of squared deviations from the mean). `push s x` is one
  step of Welford's update; `welford xs` runs it over a thread's values `xs : List ℝ` from (0, 0, 0).
  `chan a b` is Chan's count-weighted merge of two states (warp shuffle, then across warps), and
  `mu xs = xs.sum / xs.length` is the two-pass mean (0 on `[]`, since Lean's `x / 0 = 0`). Prove
  (1) `welford xs` has `n = xs.length`, `mean = mu xs` and `m2 = ∑ (x - mu xs)²` over xs (the two-pass
  formula, so `m2 / n` is the population variance); (2) `chan (welford xs) (welford ys) = welford (xs ++ ys)`:
  merging two threads' states gives the state of all their values, so any merge tree does.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H199

-- BEGIN SPEC
-- One thread's running statistics (`mu`, `sigma2`, `count` in apex's `cuWelfordOnlineSum` below).
-- Modeling choice: the kernel keeps `count` as a float; here it is a natural number `n`.
@[ext] structure W where
  n : ℕ
  mean : ℝ
  m2 : ℝ

-- `cuWelfordOnlineSum(curr, mu, sigma2, count)`: `count = count + 1; delta = curr - mu;`
-- `lmean = mu + delta / count; mu = lmean; delta2 = curr - lmean; sigma2 = sigma2 + delta * delta2;`
noncomputable def push (s : W) (x : ℝ) : W :=
  ⟨s.n + 1, s.mean + (x - s.mean) / ((s.n + 1 : ℕ) : ℝ),
    s.m2 + (x - s.mean) * (x - (s.mean + (x - s.mean) / ((s.n + 1 : ℕ) : ℝ)))⟩

-- `mu = 0; sigma2 = 0; count = 0; for (i = tid; …) cuWelfordOnlineSum(x[i], mu, sigma2, count);`
-- one thread's pass over its values, in order.
noncomputable def welford (xs : List ℝ) : W :=
  xs.foldl push ⟨0, 0, 0⟩

-- `cuChanOnlineSum(muB, sigma2B, countB, mu, sigma2, count)`: `delta = muB - mu;`
-- `count = count + countB; nX = count; if (nX > 0) { nA = nA / nX; nB = nB / nX;`
-- `mu = nA*mu + nB*muB; sigma2 = sigma2 + sigma2B + delta*delta*nA*nB*nX; } else { mu = 0; sigma2 = 0; }`
-- (state a is (mu, sigma2, count) before the merge, b is the partner's (muB, sigma2B, countB)).
noncomputable def chan (a b : W) : W :=
  if a.n + b.n = 0 then ⟨0, 0, 0⟩ else
    ⟨a.n + b.n,
      a.n / ((a.n + b.n : ℕ) : ℝ) * a.mean + b.n / ((a.n + b.n : ℕ) : ℝ) * b.mean,
      a.m2 + b.m2 + (b.mean - a.mean) * (b.mean - a.mean) * (a.n / ((a.n + b.n : ℕ) : ℝ)) *
        (b.n / ((a.n + b.n : ℕ) : ℝ)) * ((a.n + b.n : ℕ) : ℝ)⟩

-- The two-pass reference, pass 1: `mean = sum(x) / N`.
noncomputable def mu (xs : List ℝ) : ℝ := xs.sum / xs.length
-- END SPEC

-- MILESTONE (optional: change or delete; push_rep, foldl_rep, welford_rep and chan_rep use WRep)
-- The invariant, in sufficient statistics: the state is determined by the count, the sum and the
-- sum of squares of its values. Keep the divisions: at xs = [] they read 0 (Lean's x / 0 = 0),
-- which pins mean and m2 to 0 there; a multiplied-out form would leave them free.
def WRep (s : W) (xs : List ℝ) : Prop :=
  s.n = xs.length ∧ s.mean = xs.sum / xs.length ∧
    s.m2 = (xs.map (· ^ 2)).sum - xs.sum ^ 2 / xs.length

/- SKELETON · two_pass   (milestone 1)
  1. Induction on xs (c stays fixed, nothing to generalize)                         R1
  2. nil: every sum and length is 0 (automatic)                                     R4
  3. cons y ys: expand map, sum and length on `y :: ys`, with `ih` in the same
     `simp only` list (it rewrites the `ys` sum `∑ (x - c) ^ 2`)                    R2
  4. Move the cast inward: `↑(ys.length + 1)` → `↑ys.length + 1`                    R3
  5. `ring` closes the goal
-/
-- MILESTONE (optional: change or delete)
-- Expanding the square: the two-pass sum in terms of count, sum and sum of squares.
theorem two_pass (xs : List ℝ) (c : ℝ) :
    (xs.map fun x => (x - c) ^ 2).sum =
      (xs.map (· ^ 2)).sum - 2 * c * xs.sum + xs.length * c ^ 2 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    -- WHY: `ih` can sit in the same list: it fires once `sum_cons` has exposed the `ys` sum.
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

/- SKELETON · push_rep   (milestone 2)
  1. Take `h` apart into its three field equations hn, hm, hq                       R5
  2. Split on whether xs is empty                                                   R6
  3. xs = []: replace xs by [] everywhere; `simp` with WRep, push and the three
     equations reads the fields and evaluates the empty sums (automatic)    R7, R4, R9
  4. xs ≠ []: first the fact the divisions need,
       hl : (xs.length : ℝ) ≠ 0                                                     R8
  5. The same `simp`: it reads the fields of `⟨…⟩`, splits the length and the sums
     of `xs ++ [x]` and moves the casts. The count conjunct closes; the mean and
     m2 equations are left, joined by `∧`                                      R9, R10
  6. `constructor`; in each goal clear the denominators, then `ring`               R11
-/
-- MILESTONE (optional: change or delete)
-- One Welford step keeps the invariant: one more value at the end.
theorem push_rep {s : W} {xs : List ℝ} (x : ℝ) (h : WRep s xs) : WRep (push s x) (xs ++ [x]) := by
  obtain ⟨hn, hm, hq⟩ := h
  by_cases hne : xs = []
  · subst hne
    simp [WRep, push, hn, hm, hq]
  · -- WHY: `field_simp` only clears a denominator it can prove nonzero; give it the fact.
    have hl : (xs.length : ℝ) ≠ 0 := by simpa using hne
    simp [WRep, push, hn, hm, hq]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/- SKELETON · foldl_rep   (milestone 3; uses milestone 2)
  1. Induction on xs, generalizing s and pre: after one step both the state
     and the prefix change, so ih must hold for every s and pre                    R12
  2. nil: no step runs and `pre ++ []` is pre; then `exact h`                 R13, R14
  3. cons y ys: run the first step, and regroup `pre ++ y :: ys` as
     `pre ++ [y] ++ ys`                                                       R13, R14
  4. `exact` ih at the state `push s y` and the prefix `pre ++ [y]`; its
     hypothesis is milestone 2 applied to `h`                                      R12
-/
-- MILESTONE (optional: change or delete)
-- The loop invariant, from any start state that represents a prefix.
theorem foldl_rep (xs : List ℝ) (s : W) (pre : List ℝ) (h : WRep s pre) :
    WRep (xs.foldl push s) (pre ++ xs) := by
  -- WHY: one step changes both the state and the prefix, so ih must be about every s and pre.
  induction xs generalizing s pre with
  | nil =>
    rw [List.foldl_nil, List.append_nil]
    exact h
  | cons y ys ih =>
    rw [List.foldl_cons, List.append_cons]
    exact ih (push s y) (pre ++ [y]) (push_rep y h)

/- SKELETON · welford_rep   (milestone 4; uses milestone 3)
  1. `exact` milestone 3 at the start state ⟨0, 0, 0⟩ and the prefix []. Its
     hypothesis `WRep ⟨0, 0, 0⟩ []` is all zeros: `(by simp [WRep])`.
     `welford xs` is that `foldl` and `[] ++ xs` is `xs` by definition, so
     no rewriting is needed                                                R4, R9, R15
-/
-- MILESTONE (optional: change or delete)
theorem welford_rep (xs : List ℝ) : WRep (welford xs) xs := by
  -- WHY: `welford xs` unfolds to this `foldl` and `[] ++ xs` computes to `xs`: no rewriting needed.
  exact foldl_rep xs ⟨0, 0, 0⟩ [] (by simp [WRep])

/- SKELETON · chan_rep   (milestone 5)
  1. Take `ha` and `hb` apart                                                       R5
  2. Split on xs = [], then in each case on ys = [] (four cases). Replace a list
     by [] as soon as you know it is empty                                      R6, R7
  3. A case with an empty list (replace it by [] first): `simp` with WRep, chan,
     the equations, and the `¬ … = []` fact of the other list if it has one.
     The fact decides the `if` and gives `↑n / ↑n = 1` (automatic)         R4, R9, R16
  4. Both nonempty: hlx, hly : the two lengths are ≠ 0 as reals                     R8
  5. The same `simp`, with `hx` so that it decides the `if`
     (`xs.length + ys.length = 0` becomes `xs = [] ∧ ys = []`): the mean and
     m2 equations are left, joined by `∧`                                 R9, R10, R16
  6. `constructor`; mean: clearing the denominators closes it;
     m2: clear the denominators, then `ring`                                       R11
-/
-- MILESTONE (optional: change or delete)
-- Chan's merge keeps the invariant: the merged state represents the concatenation.
theorem chan_rep {a b : W} {xs ys : List ℝ} (ha : WRep a xs) (hb : WRep b ys) :
    WRep (chan a b) (xs ++ ys) := by
  obtain ⟨han, ham, haq⟩ := ha
  obtain ⟨hbn, hbm, hbq⟩ := hb
  by_cases hx : xs = []
  · subst hx
    by_cases hy : ys = []
    · subst hy
      simp [WRep, chan, han, hbn]
    · simp [WRep, chan, han, hbn, ham, hbm, haq, hbq, hy]
  by_cases hy : ys = []
  · subst hy
    simp [WRep, chan, han, hbn, ham, hbm, haq, hbq, hx]
  have hlx : (xs.length : ℝ) ≠ 0 := by simpa using hx
  have hly : (ys.length : ℝ) ≠ 0 := by simpa using hy
  -- WHY: `hx` lets simp decide the `if`: `xs.length + ys.length = 0` would force `xs = []`.
  simp [WRep, chan, han, hbn, ham, hbm, haq, hbq, hx]
  constructor
  · field_simp
  · field_simp
    ring

/- SKELETON · welford_two_pass
  Prove milestones 1, 3 and 4 first.
  1. Milestone 4 at xs, taken apart into hn, hm, hq                                 R5
  2. The first two conjuncts are hn and hm: `refine ⟨hn, hm, ?_⟩`
  3. `rw [hq, two_pass, mu]`: hq replaces `(welford xs).m2`; `two_pass` rewrites
     the right side's sum, the only sum of the shape `(x - c) ^ 2` (the left one
     is `x ^ 2`); `mu` then unfolds every `mu xs`                                  R17
  4. No split on xs = [] here: with S = xs.sum and n = xs.length the goal is
     `Σx² - S²/↑n = Σx² - 2*(S/↑n)*S + ↑n*(S/↑n)^2`, true at n = 0 too (x / 0 = 0).
     `field_simp` turns `↑n * (S/↑n)^2` into `S^2/↑n` with no `≠ 0` fact, then
     `ring` closes the goal (`ring` alone cannot: it sees `↑n * (↑n)⁻¹ ^ 2`)        R11
-/
-- BEGIN SPEC
-- One thread: Welford's one pass gives the two-pass count, mean and sum of squared deviations.
theorem welford_two_pass (xs : List ℝ) :
    (welford xs).n = xs.length ∧ (welford xs).mean = mu xs ∧
      (welford xs).m2 = (xs.map fun x => (x - mu xs) ^ 2).sum :=
-- END SPEC
  by
    obtain ⟨hn, hm, hq⟩ := welford_rep xs
    refine ⟨hn, hm, ?_⟩
    -- WHY: `two_pass` matches only the right side's sum: the left one is `x ^ 2`, not `(x - c) ^ 2`.
    rw [hq, two_pass, mu]
    -- WHY: no split on `xs = []`: the identity holds at length 0, and `field_simp` needs no `≠ 0`
    -- fact to turn `↑n * (S / ↑n) ^ 2` into `S ^ 2 / ↑n`.
    field_simp
    ring

/- SKELETON · chan_welford
  Prove milestones 4 and 5 first.
  1. Milestone 5 at the two thread states (milestone 4 twice), taken apart:
     h1, h2, h3 about `chan (welford xs) (welford ys)`                              R5
  2. Milestone 4 at `xs ++ ys`, taken apart: h1', h2', h3' about the right side     R5
  3. A `W` is its three fields: `ext` gives one goal per field                     R18
  4. In each goal, `rw` with the two equations for that field; both sides become
     the same expression in `xs ++ ys`, so the rewrite closes the goal
-/
-- BEGIN SPEC
-- Two threads (or warps): Chan's merge of their states is the state of all their values.
theorem chan_welford (xs ys : List ℝ) : chan (welford xs) (welford ys) = welford (xs ++ ys) :=
-- END SPEC
  by
    obtain ⟨h1, h2, h3⟩ := chan_rep (welford_rep xs) (welford_rep ys)
    obtain ⟨h1', h2', h3'⟩ := welford_rep (xs ++ ys)
    ext
    · rw [h1, h1']
    · rw [h2, h2']
    · rw [h3, h3']

end H199

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not compute with `push` and `chan` directly. Track what a state stands for: its count, sum
    and sum of squares (`WRep`). Show one `push` and one `chan` keep `WRep`, run that through the
    `foldl`, and get (1) from `two_pass` and (2) because `WRep` fixes all three fields. Every
    algebra step is "clear the denominators, then `ring`". In push_rep and chan_rep a denominator
    `xs.length` may be 0: split on `xs = []` first. welford_two_pass needs no split.
H2. two_pass: `induction xs` (R1); cons: R2 with `ih` in the list, `push_cast` (R3), `ring`.
    push_rep and chan_rep: `obtain` (R5), `by_cases hx : xs = []` (R6); an empty list: `subst` (R7) and
    one `simp [WRep, push, …]` (R4, R9); otherwise `have hl : (xs.length : ℝ) ≠ 0 := by simpa using hx`
    (R8), the same `simp` (R9, R10; for chan add `hx` so the `if` is decided, R16), then `constructor`
    and `field_simp` + `ring` (R11). foldl_rep: `induction xs generalizing s pre` (R12) with
    `List.foldl_cons`, `List.append_cons` (R13, R14). welford_rep: one `exact` (R15).
    welford_two_pass: `rw [hq, two_pass, mu]` (R17), then `field_simp` and `ring` (R11), no split.
    chan_welford: `ext` (R18).
H3. two_pass cons: `simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring`.
    push_rep: `obtain ⟨hn, hm, hq⟩ := h; by_cases hne : xs = []`, then `· subst hne; simp [WRep, push, hn, hm, hq]`;
    otherwise `have hl : (xs.length : ℝ) ≠ 0 := by simpa using hne; simp [WRep, push, hn, hm, hq]; constructor`,
    and `field_simp; ring` in each goal.
    foldl_rep: nil `rw [List.foldl_nil, List.append_nil]; exact h`; cons
    `rw [List.foldl_cons, List.append_cons]; exact ih (push s y) (pre ++ [y]) (push_rep y h)`.
    welford_rep: `exact foldl_rep xs ⟨0, 0, 0⟩ [] (by simp [WRep])`.
    chan_rep: after the two `obtain`s, `by_cases hx : xs = []` and `by_cases hy : ys = []`. Cases with an
    empty list: `subst` it, `simp [WRep, chan, han, hbn, ham, hbm, haq, hbq, hy]` (or `hx`; both empty:
    `simp [WRep, chan, han, hbn]`). Both nonempty: hlx, hly, `simp [WRep, chan, han, hbn, ham, hbm, haq, hbq, hx]`,
    `constructor`, then `field_simp` and `field_simp; ring`.
    welford_two_pass: `obtain ⟨hn, hm, hq⟩ := welford_rep xs; refine ⟨hn, hm, ?_⟩; rw [hq, two_pass, mu]`,
    then `field_simp; ring`.
    chan_welford: `obtain ⟨h1, h2, h3⟩ := chan_rep (welford_rep xs) (welford_rep ys)`,
    `obtain ⟨h1', h2', h3'⟩ := welford_rep (xs ++ ys)`, `ext`, then `rw [h1, h1']` (and h2, h3).
-/
