/- H229 | Every path an RRT tree returns is collision-free | 1-1.5 h | robotics, motion planning, RRT, tree invariant, Relation.ReflTransGen, well-founded recursion, strong induction, List.getD, List.IsChain, List.head?, List.getLast?, structure, milestones, mathlib [R69]
GOAL
  A rapidly-exploring random tree (RRT) plans a robot's motion in the plane. A `Node` is a point with
  the index of its parent, and a tree `T` is a list of nodes: `ptOf T i` and `parOf T i` are the point
  and the parent of node `i`. It starts as the root alone, `[⟨start, 0⟩]`. One `Step` picks any existing
  node `i` and any point `q` and appends the node `⟨q, i⟩`, provided the edge check `ok (ptOf T i) q`
  passes; so the sampler and the nearest-neighbour rule are arbitrary. `Built ok start T`: some number of
  steps leads from the root alone to `T`. `pathTo T j` follows the parents from node `j` and lists the
  points from the root to `j`. `lerp p q t` is the point a fraction `t` of the way from `p` to `q`.
  Suppose `ok` is sound for the obstacle-free region `free`: if `ok p q` is true, every point of the
  segment from `p` to `q` is in `free`. Prove that for every built tree and every node `j` the path starts
  at `start` and ends at node `j`, that every two neighbours on it passed the check `ok`, and that all its
  segments lie in `free`. A path that is the root alone has no segment, so also prove: if `start` is in
  `free`, then every point of the path is in `free`.
  (That the planner finds a path when one exists, or finds a short one, is not claimed. M407 has the
  geometry behind one sound check.)

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H229

-- BEGIN SPEC
/-- A point of the plane. -/
abbrev Point := ℝ × ℝ

/-- The point a fraction `t` of the way from `p` to `q`; `t = 0` gives `p` and `t = 1` gives `q`. -/
def lerp (p q : Point) (t : ℝ) : Point :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

/-- A tree node: its point and the index of its parent. A tree is a `List Node`. -/
structure Node where
  pt : Point
  parent : ℕ

/-- The point of node `i` (a dummy value if there is no node `i`). -/
noncomputable def ptOf (T : List Node) (i : ℕ) : Point := (T.getD i ⟨(0, 0), 0⟩).pt

/-- The parent index of node `i` (a dummy value if there is no node `i`). -/
noncomputable def parOf (T : List Node) (i : ℕ) : ℕ := (T.getD i ⟨(0, 0), 0⟩).parent

/-- One planner step: any point `q`, any existing node `i`, if the edge check passes. -/
inductive Step (ok : Point → Point → Bool) : List Node → List Node → Prop
  | grow (T : List Node) (i : ℕ) (q : Point) (hi : i < T.length)
      (hq : ok (ptOf T i) q = true) : Step ok T (T ++ [⟨q, i⟩])

/-- `T` is reached from the root alone by zero or more steps. -/
def Built (ok : Point → Point → Bool) (start : Point) (T : List Node) : Prop :=
  Relation.ReflTransGen (Step ok) [⟨start, 0⟩] T

/-- The points from the root to node `j`: follow parents while the index gets smaller. -/
noncomputable def pathTo (T : List Node) (j : ℕ) : List Point :=
  if parOf T j < j then pathTo T (parOf T j) ++ [ptOf T j] else [ptOf T j]
termination_by j
-- END SPEC

/- SKELETON · old_node   (milestone 1: used by inv_built)
  A step appends at the end, so node k < T.length keeps its point and its parent.
  1. Unfold `ptOf` and `parOf`, so that `getD` is visible:                                    R1
       checkpoint   ⊢ ((T ++ [x]).getD k { pt := (0, 0), parent := 0 }).pt = (T.getD k { pt := (0, 0), parent := 0 }).pt ∧
                      ((T ++ [x]).getD k { pt := (0, 0), parent := 0 }).parent = (T.getD k { pt := (0, 0), parent := 0 }).parent
  2. Entry k of `T ++ [x]` is entry k of `T`; one rewrite changes both halves:                R2
  3. Both halves are now `a = a`:                                                exact ⟨rfl, rfl⟩
-/
-- MILESTONE (optional: change or delete)
theorem old_node (T : List Node) (x : Node) (k : ℕ) (hk : k < T.length) :
    ptOf (T ++ [x]) k = ptOf T k ∧ parOf (T ++ [x]) k = parOf T k := by
  unfold ptOf parOf
  rw [List.getD_append _ _ _ _ hk]
  exact ⟨rfl, rfl⟩

/- SKELETON · TreeInv   (milestone 2: a definition, used by milestones 3–5)
  What is true of every built tree and is enough to follow parents safely? A conjunction of facts about
  `T.length`, `ptOf T` and `parOf T`, with two roles:
  1. The root's point is the right one.
  2. For every node j of the tree except the root: where its parent sits, compared with j; and what
     the planner checked about the edge from the parent to j.
  On paper: the nodes 0 = ⟨s, 0⟩, 1 = ⟨a, 0⟩, 2 = ⟨b, 0⟩, 3 = ⟨c, 1⟩ give
     pathTo 3 = [s, a, c], with checked edges s–a and a–c.
  Say what role 2 claims for j = 1, 2, 3, then write it for all j. Test the definition on the two
  proofs that use it: it must be provable for `T ++ [⟨q, i⟩]` from `T` (milestone 3), and it must give
  the last edge of a path (milestone 5).
-/
-- MILESTONE (optional: change or delete; inv_built, path_head_last and path_chain_ok use TreeInv)
def TreeInv (ok : Point → Point → Bool) (start : Point) (T : List Node) : Prop :=
  ptOf T 0 = start ∧
    ∀ j, 0 < j → j < T.length → parOf T j < j ∧ ok (ptOf T (parOf T j)) (ptOf T j) = true

/- SKELETON · inv_built   (milestone 3: used by rrt_path_safe)
  Prove milestone 1 and define TreeInv first.
  1. Induction on the steps that built T (`induction` sees through `Built`):                  R3
       refl:  the root alone. Role 1 is `rfl`. For role 2, intro j; the length of a singleton
              is 1, so there is no j to consider:                                        R5, R6
       tail:  hstep : Step ok T T'    ih : TreeInv ok start T    ⊢ TreeInv ok start T'
  2. tail: open the step, and T' becomes the longer list; then open ih:                  R4, R7
       checkpoint   ⊢ TreeInv ok start (T ++ [{ pt := q, parent := i }])
  3. Role 1: node 0 is old, since the guard of the step, hi, gives 0 < T.length:             R6, R8
  4. Role 2, for a node j of the longer list. Turn hj into two cases:                 R5, R6, R9
       hj : j < T.length + 1
       hcase : j < T.length ∨ j = T.length
  5. j < T.length, an old node with an old parent. Take role 2 of ih at j, then rewrite with
     old_node three times: the parent of j, the point of j, the point of the parent:          R8
  6. j = T.length, the new node. Prove its two fields first:                         R1, R10
       hnew : ptOf (T ++ [⟨q, i⟩]) T.length = q ∧ parOf (T ++ [⟨q, i⟩]) T.length = i
     Then rewrite with hnew.2, hnew.1, and with old_node at i. What is left is the guard of
     the step, hi and hq:                                                                     R8
       checkpoint   ⊢ i < T.length ∧ ok (ptOf T i) q = true          (for the reference TreeInv)
-/
-- MILESTONE (optional: change or delete)
theorem inv_built {ok : Point → Point → Bool} {start : Point} {T : List Node}
    (hT : Built ok start T) : TreeInv ok start T := by
  induction hT with
  | refl =>
    refine ⟨rfl, ?_⟩
    intro j h0 hj
    rw [List.length_singleton] at hj
    omega
  | @tail T T' _ hstep ih =>
    cases hstep with
    | grow i q hi hq =>
      obtain ⟨hroot, hedge⟩ := ih
      refine ⟨?_, ?_⟩
      · have hpos : 0 < T.length := by omega
        rw [(old_node T _ 0 hpos).1]
        exact hroot
      · intro j h0 hj
        rw [List.length_append, List.length_singleton] at hj
        have hcase : j < T.length ∨ j = T.length := by omega
        rcases hcase with hlt | rfl
        · obtain ⟨hp, hk⟩ := hedge j h0 hlt
          rw [(old_node T _ j hlt).2, (old_node T _ j hlt).1,
            (old_node T _ _ (hp.trans hlt)).1]
          exact ⟨hp, hk⟩
        · have hnew : ptOf (T ++ [⟨q, i⟩]) T.length = q ∧ parOf (T ++ [⟨q, i⟩]) T.length = i := by
            unfold ptOf parOf
            rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
            exact ⟨rfl, rfl⟩
          rw [hnew.2, hnew.1, (old_node T _ i hi).1]
          exact ⟨hi, hq⟩

/- SKELETON · path_head_last   (milestone 4: used by path_chain_ok and rrt_path_safe)
  Define TreeInv first. This proof uses both of its roles.
  1. Open hT (R7). Strong induction on j, since `pathTo` jumps to the parent, not to j - 1:  R11
       ih : ∀ m < j, m < T.length →
              (pathTo T m).head? = some start ∧ (pathTo T m).getLast? = some (ptOf T m)
  2. Unfold one call of `pathTo`, and split its `if`:                                   R12, R13
  3. hp : parOf T j < j. Take the first half of ih at the parent:                             R7
       hhead : (pathTo T (parOf T j)).head? = some start
     Head and last entry of an append, then hhead:                             R14, R15, rw [hhead]
       checkpoint   ⊢ (some start).or [ptOf T j].head? = some start ∧
                      [ptOf T j].getLast?.or (pathTo T (parOf T j)).getLast? = some (ptOf T j)
     Both halves compute:                                                       exact ⟨rfl, rfl⟩
  4. hp : ¬parOf T j < j. Only the root has such a parent, by contradiction with role 2:     R16
       h0 : j = 0
     Replace j by 0, and use role 1:                                            R17, rw [hroot]
       checkpoint   ⊢ [start].head? = some start ∧ [start].getLast? = some start
     Both halves compute:                                                       exact ⟨rfl, rfl⟩
-/
-- MILESTONE (optional: change or delete)
theorem path_head_last {ok : Point → Point → Bool} {start : Point} {T : List Node}
    (hT : TreeInv ok start T) (j : ℕ) (hj : j < T.length) :
    (pathTo T j).head? = some start ∧ (pathTo T j).getLast? = some (ptOf T j) := by
  obtain ⟨hroot, hedge⟩ := hT
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [pathTo]
    split_ifs with hp
    · obtain ⟨hhead, _⟩ := ih (parOf T j) hp (hp.trans hj)
      rw [List.head?_append, List.getLast?_append, hhead]
      exact ⟨rfl, rfl⟩
    · have h0 : j = 0 := by
        by_contra hne
        exact hp (hedge j (Nat.pos_of_ne_zero hne) hj).1
      subst h0
      rw [hroot]
      exact ⟨rfl, rfl⟩

/- SKELETON · path_chain_ok   (milestone 5: used by rrt_path_safe)
  Prove milestone 4 first. `List.IsChain R l`: R holds between any two neighbours in l.
  1. Strong induction on j, one call of `pathTo`, split its `if`:                  R11, R12, R13
  2. hp : parOf T j < j. A chain on an append is three facts:                                R18
       checkpoint   ⊢ List.IsChain (fun p q => ok p q = true) (pathTo T (parOf T j)) ∧
                      List.IsChain (fun p q => ok p q = true) [ptOf T j] ∧
                        ∀ x ∈ (pathTo T (parOf T j)).getLast?, ∀ y ∈ [ptOf T j].head?, ok x y = true
     The first is ih at the parent. The second is a one-point chain:                         R19
  3. The third is the new edge. intro x hx y hy. The last point of the parent's path is known
     from milestone 4, and `[a].head?` is `some a`:                                     R20, R21
       checkpoint   hx : x ∈ some (ptOf T (parOf T j))
                    hy : y ∈ some (ptOf T j)
     Turn both into equations and substitute them:                                      R22, R17
       checkpoint   ⊢ ok (ptOf T (parOf T j)) (ptOf T j) = true
     That is role 2 of TreeInv at j. It needs j ≠ 0, which follows from hp:                   R6
  4. hp : ¬parOf T j < j. The path is one point:                                             R19
-/
-- MILESTONE (optional: change or delete)
theorem path_chain_ok {ok : Point → Point → Bool} {start : Point} {T : List Node}
    (hT : TreeInv ok start T) (j : ℕ) (hj : j < T.length) :
    List.IsChain (fun p q => ok p q = true) (pathTo T j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [pathTo]
    split_ifs with hp
    · rw [List.isChain_append]
      refine ⟨ih (parOf T j) hp (hp.trans hj), List.isChain_singleton _, ?_⟩
      intro x hx y hy
      rw [(path_head_last hT (parOf T j) (hp.trans hj)).2] at hx
      rw [List.head?_cons] at hy
      rw [Option.mem_some_iff] at hx hy
      subst hx hy
      exact (hT.2 j (Nat.zero_lt_of_lt hp) hj).2
    · exact List.isChain_singleton _

/- SKELETON · rrt_path_safe
  Prove milestones 3, 4 and 5 first.
  1. Milestone 3 turns hT into the invariant:                            have hinv := inv_built hT
  2. Milestone 4 at j gives the first two conjuncts:                                          R7
       hhead : (pathTo T j).head? = some start
       hlast : (pathTo T j).getLast? = some (ptOf T j)
  3. Milestone 5 at j gives the third conjunct:
       hchain : List.IsChain (fun p q => ok p q = true) (pathTo T j)
  4. The last conjunct is a chain for `free`. Soundness, hok, turns the relation of hchain into that
     one, edge by edge:                                                                      R23
-/
-- BEGIN SPEC
theorem rrt_path_safe (ok : Point → Point → Bool) (free : Point → Prop)
    (hok : ∀ p q, ok p q = true → ∀ t ∈ Set.Icc (0 : ℝ) 1, free (lerp p q t))
    (start : Point) (T : List Node) (hT : Built ok start T) (j : ℕ) (hj : j < T.length) :
    (pathTo T j).head? = some start ∧ (pathTo T j).getLast? = some (ptOf T j) ∧
      List.IsChain (fun p q => ok p q = true) (pathTo T j) ∧
      List.IsChain (fun p q => ∀ t ∈ Set.Icc (0 : ℝ) 1, free (lerp p q t)) (pathTo T j) :=
-- END SPEC
  by
    have hinv := inv_built hT
    obtain ⟨hhead, hlast⟩ := path_head_last hinv j hj
    have hchain := path_chain_ok hinv j hj
    exact ⟨hhead, hlast, hchain, hchain.imp hok⟩

/- SKELETON · rrt_vertices_free
  The edge check says nothing about a path of one point: it has no edge. So the points need their own
  proof, and the root needs its own hypothesis, hstart. Prove milestone 3 first.
  1. Open `inv_built hT`:                                                                     R7
       hroot : ptOf T 0 = start    hedge : role 2, for every node except the root
  2. Strong induction on j, one call of `pathTo`, split its `if`:                  R11, R12, R13
  3. hp : parOf T j < j. Take a point p of the longer path, `intro p hmem`. It is an old one or
     the last one:                                                                      R24, R9
       hold : p ∈ pathTo T (parOf T j)      ih at the parent closes the goal
       p = ptOf T j                         the point where the new edge ends:
     hok on that edge at t = 1:                                                               R25
       checkpoint   h1 : free (lerp (ptOf T (parOf T j)) (ptOf T j) 1)
                    ⊢ free (ptOf T j)
     Evaluate `lerp` at 1:                                                                    R26
  4. hp : ¬parOf T j < j. As in milestone 4, j = 0 and the point is `start`:   R24, R16, R17, hroot
-/
-- BEGIN SPEC
/-- Every point of a returned path is free, also when the path is the root alone. -/
theorem rrt_vertices_free (ok : Point → Point → Bool) (free : Point → Prop)
    (hok : ∀ p q, ok p q = true → ∀ t ∈ Set.Icc (0 : ℝ) 1, free (lerp p q t))
    (start : Point) (hstart : free start) (T : List Node) (hT : Built ok start T)
    (j : ℕ) (hj : j < T.length) : ∀ p ∈ pathTo T j, free p :=
-- END SPEC
  by
    obtain ⟨hroot, hedge⟩ := inv_built hT
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rw [pathTo]
      split_ifs with hp
      · intro p hmem
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hold | rfl
        · exact ih (parOf T j) hp (hp.trans hj) p hold
        · have h1 := hok _ _ (hedge j (Nat.zero_lt_of_lt hp) hj).2 1 ⟨zero_le_one, le_rfl⟩
          simp [lerp] at h1
          exact h1
      · intro p hmem
        rw [List.mem_singleton] at hmem
        have h0 : j = 0 := by
          by_contra hne
          exact hp (hedge j (Nat.pos_of_ne_zero hne) hj).1
        subst h0
        rw [hmem, hroot]
        exact hstart

end H229

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `pathTo` knows nothing about how the tree was built, and `Built` knows nothing about paths. Put a
    property of the tree between them: `inv_built` proves it by induction on the steps (R3), and the
    path lemmas use only the property, by strong induction on the node index (R11).
H2. The property (TreeInv): node 0 has the point `start`; every other node has a parent with a
    smaller index, and `ok` is true on the edge from the parent to the node. For a step, split
    `j < T.length` (old, R2 through `old_node`) from `j = T.length` (new, R10). For the paths, unfold
    with `rw [pathTo]` and `split_ifs` (R12, R13), then use the append lemmas R14, R15 and R18.
H3. `ptOf T 0 = start ∧
      ∀ j, 0 < j → j < T.length → parOf T j < j ∧ ok (ptOf T (parOf T j)) (ptOf T j) = true`.
    Old node in inv_built: `rw [(old_node T _ j hlt).2, (old_node T _ j hlt).1,
      (old_node T _ _ (hp.trans hlt)).1]`, where `hp : parOf T j < j`.
    New edge in path_chain_ok: `rw [(path_head_last hT (parOf T j) (hp.trans hj)).2] at hx`, then
      `rw [List.head?_cons] at hy; rw [Option.mem_some_iff] at hx hy; subst hx hy`.
    Last step of rrt_path_safe: `hchain.imp hok`, where `hchain := path_chain_ok hinv j hj`.
    New point in rrt_vertices_free: `have h1 := hok _ _ (hedge j (Nat.zero_lt_of_lt hp) hj).2 1
      ⟨zero_le_one, le_rfl⟩`, then `simp [lerp] at h1`.
-/
