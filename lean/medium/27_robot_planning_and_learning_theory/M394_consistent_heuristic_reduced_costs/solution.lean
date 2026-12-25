/- M394 | The reduced-cost identity behind A* | 15-20 min | induction generalizing, recursion on x :: y :: rest, List.getLast, linarith, shortest paths, mathlib
GOAL
  `c x y` is the cost of moving from vertex `x` to vertex `y`, and `pathCost c p` adds the costs along the vertex
  list `p`. A heuristic `h` guesses the remaining cost `h x` from `x` to the target. The reduced cost of a move is
  `c x y - h x + h y`. `h` is consistent if `h x ≤ c x y + h y` for all `x` and `y`.
  Prove: (1) along a path the reduced costs add up to the old cost, minus `h` at the start, plus `h` at the end.
  (2) If `h` is consistent, no reduced cost is negative, for a move or for a path. (3) A consistent `h` that is `0`
  at the target never overestimates (it is admissible). (4) For two paths with the same first and the same last
  vertex, comparing the reduced costs gives the same answer as comparing the old costs.
  By (4) both costs have the same shortest paths, and by (2) the reduced ones are `≥ 0`, as Dijkstra's algorithm
  needs. This is the reason why A* with a consistent `h` behaves like Dijkstra's algorithm on the reduced costs.
  Neither algorithm is modelled here: the theorems are about costs and paths only.

BANNED: grind, try?, simp_all, aesop

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M394

-- BEGIN SPEC
/-- The sum of `c x y` over consecutive vertices `x`, `y` of the list. A path with 0 or 1 vertices costs 0. -/
def pathCost {V : Type} (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => c x y + pathCost c (y :: rest)

/-- The reduced cost of the move from `x` to `y`. -/
def reduced {V : Type} (c : V → V → ℝ) (h : V → ℝ) : V → V → ℝ :=
  fun x y => c x y - h x + h y

/-- One move lowers the guess by at most the cost of the move. -/
def Consistent {V : Type} (c : V → V → ℝ) (h : V → ℝ) : Prop :=
  ∀ x y, h x ≤ c x y + h y
-- END SPEC

/- SKELETON · pathCost_reduced
  1. Induction on `rest`, for every start vertex `u` at once:                R1
  2. Case `[]`: evaluate both path costs and the last vertex, then finish:   R2, R3, R7
     Checkpoint:   ⊢ 0 = 0 - h u + h u
  3. Case `y :: rest`: peel the first move off both path costs:              R2
  4. Use `ih` for the path that starts at `y`:                               R4
  5. The last vertex of `u :: y :: rest` is the last one of `y :: rest`:     R5
  6. Open `reduced`:                                                        R6
     Checkpoint (one line in the infoview):
       ⊢ c u y - h u + h y + (pathCost c (y :: rest) - h y + h ((y :: rest).getLast ⋯)) =
           c u y + pathCost c (y :: rest) - h u + h ((y :: rest).getLast ⋯)
  7. `h y` cancels. That is all of the algebra:                              R7
-/
-- BEGIN SPEC
theorem pathCost_reduced {V : Type} (c : V → V → ℝ) (h : V → ℝ) (u : V) (rest : List V) :
    pathCost (reduced c h) (u :: rest)
      = pathCost c (u :: rest) - h u + h ((u :: rest).getLast (List.cons_ne_nil u rest)) :=
-- END SPEC
  by
    induction rest generalizing u with
    | nil =>
      simp only [pathCost, List.getLast_singleton]
      ring
    | cons y rest ih =>
      simp only [pathCost]
      rw [ih y]
      rw [List.getLast_cons (List.cons_ne_nil y rest)]
      simp only [reduced]
      ring

/- SKELETON · reduced_nonneg
  1. First the fact about one move, because the second half needs it too:
       hedge : ∀ x y, 0 ≤ reduced c h x y                                  R8, R6, R9
  2. Give `hedge` as the first half. The second half is the goal:            R10
     Checkpoint:   ⊢ ∀ (p : List V), 0 ≤ pathCost (reduced c h) p
  3. Induction on `p`; in the case `x :: p`, split `p` again, because
     `pathCost` has three cases:                                            R11
  4. The lists `[]` and `[x]` cost 0:                                        R12
  5. The list `x :: y :: rest`: peel off the first move:                     R2
     Checkpoint:   ⊢ 0 ≤ reduced c h x y + pathCost (reduced c h) (y :: rest)
  6. A sum of two numbers `≥ 0`, by `hedge` and `ih`:                        R13
-/
-- BEGIN SPEC
theorem reduced_nonneg {V : Type} (c : V → V → ℝ) (h : V → ℝ) (hc : Consistent c h) :
    (∀ x y, 0 ≤ reduced c h x y) ∧ ∀ p : List V, 0 ≤ pathCost (reduced c h) p :=
-- END SPEC
  by
    have hedge : ∀ x y, 0 ≤ reduced c h x y := by
      intro x y
      have hxy := hc x y
      simp only [reduced]
      linarith
    refine ⟨hedge, ?_⟩
    intro p
    induction p with
    | nil => exact le_refl 0
    | cons x p ih =>
      cases p with
      | nil => exact le_refl 0
      | cons y rest =>
        simp only [pathCost]
        exact add_nonneg (hedge x y) ih

/- SKELETON · consistent_admissible          (no induction: combine the two theorems above)
  1. The reduced cost of this path is `≥ 0`:                                 R14
       hpos : 0 ≤ pathCost (reduced c h) (u :: rest)
  2. Rewrite `hpos` with the first theorem, then with `hlast` and `hg`:      R15
     Checkpoint:   hpos : 0 ≤ pathCost c (u :: rest) - h u + 0
  3. Finish:                                                                R9
-/
-- BEGIN SPEC
theorem consistent_admissible {V : Type} (c : V → V → ℝ) (h : V → ℝ) (hc : Consistent c h)
    (g : V) (hg : h g = 0) (u : V) (rest : List V)
    (hlast : (u :: rest).getLast (List.cons_ne_nil u rest) = g) :
    h u ≤ pathCost c (u :: rest) :=
-- END SPEC
  by
    have hpos := (reduced_nonneg c h hc).2 (u :: rest)
    rw [pathCost_reduced, hlast, hg] at hpos
    linarith

/- SKELETON · reduced_le_iff                 (no induction: use the first theorem for both paths)
  1. Rewrite the goal with the first theorem, for `p` and for `q`:          R15 (on the goal)
  2. Make the two last vertices equal with `hlast`:                          R15 (on the goal)
     Checkpoint (one line in the infoview):
       ⊢ pathCost c (u :: p) - h u + h ((u :: q).getLast ⋯) ≤ pathCost c (u :: q) - h u + h ((u :: q).getLast ⋯) ↔
           pathCost c (u :: p) ≤ pathCost c (u :: q)
  3. Two directions; name the assumption of each one `hle`:                  R16
  4. The same amount is added on both sides of `≤`:                          R9
-/
-- BEGIN SPEC
theorem reduced_le_iff {V : Type} (c : V → V → ℝ) (h : V → ℝ) (u : V) (p q : List V)
    (hlast : (u :: p).getLast (List.cons_ne_nil u p) = (u :: q).getLast (List.cons_ne_nil u q)) :
    pathCost (reduced c h) (u :: p) ≤ pathCost (reduced c h) (u :: q) ↔
      pathCost c (u :: p) ≤ pathCost c (u :: q) :=
-- END SPEC
  by
    rw [pathCost_reduced, pathCost_reduced, hlast]
    constructor
    · intro hle
      linarith
    · intro hle
      linarith

end M394

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write the reduced cost of a path `u, y, z` on paper: `h y` appears once with `+` and once with `-`. Only `h` at
    the two ends survives. So paths with the same two ends all change by the same amount, and their order stays.
H2. `pathCost_reduced`: R1 with `generalizing u`, since `ih` is needed at `y`; then R2 → R4 → R5 → R6 → R7.
    `reduced_nonneg`: `hedge` first (R8, R6, R9), then R10, R11, and R13 for the long list.
    `consistent_admissible`: R14, R15, R9.
    `reduced_le_iff`: R15 on the goal with the first theorem twice, then with `hlast`; then R16, and R9 twice.
H3. Case `y :: rest`: `simp only [pathCost]`, then `rw [ih y, List.getLast_cons (List.cons_ne_nil y rest)]`, then
    `simp only [reduced]`, then `ring`.
    `hpos` is `(reduced_nonneg c h hc).2 (u :: rest)`; then `rw [pathCost_reduced, hlast, hg] at hpos`.
    `reduced_le_iff`: `rw [pathCost_reduced, pathCost_reduced, hlast]`, then `constructor`; in each direction
    `intro hle`, then `linarith`.
-/
