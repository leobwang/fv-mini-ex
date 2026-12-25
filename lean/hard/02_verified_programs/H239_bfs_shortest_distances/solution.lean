/- H239 | BFS computes shortest distances | 1.5-2 h | graph search, queue, fuel, Array.countP, loop invariant, List.Pairwise, inductive predicate [R26]
GOAL
  A directed graph `g` has the vertices `0, …, g.size - 1`, and the list `g[u]!` holds the targets of the edges out of
  vertex `u`. `Edge g u v` says that `v` is one of these targets, so there is an edge from `u` to `v`. `Walk g s v k`
  says that there is a walk with `k` edges from `s` to `v`. Breadth-first search (BFS) from the source `s` keeps a
  queue of vertices and an array `dist` of distances. The cell `dist[v]!` is `none` until `v` is discovered, and then
  `some d`. A round removes the front `u` of the queue and calls `visit`: every target of `u` that has no distance yet
  gets the distance of `u` plus 1 and joins the back of the queue.
  Example: `bfs #[[1, 2], [3], [3], [0], [1]] 0 = #[some 0, some 1, some 1, some 2, none]`.
  For a source `s < g.size` and a graph whose targets are all vertices (`WF g`), prove that `s` gets the distance 0,
  that `bfs` stores `some d` at `v` exactly when `d` is the length of a shortest walk from `s` to `v`, and that it
  stores `none` exactly when there is no walk. The number of rounds is limited to `g.size` (the fuel), so you must
  also show that this is enough.

GUIDE
  Entries R1–R35: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H239

-- BEGIN SPEC
/-- `g[u]!` lists the targets of the edges out of vertex `u`. The vertices are `0, …, g.size - 1`. -/
abbrev Graph := Array (List Nat)

/-- There is an edge from `u` to `v`. -/
def Edge (g : Graph) (u v : Nat) : Prop := v ∈ g[u]!

/-- Every target is a vertex. Repeated targets and self-loops are allowed. -/
def WF (g : Graph) : Prop := ∀ u v, Edge g u v → v < g.size

/-- `Walk g s v k`: there is a walk with `k` edges from `s` to `v`. -/
inductive Walk (g : Graph) (s : Nat) : Nat → Nat → Prop
  | nil : Walk g s s 0
  | snoc {u v k : Nat} : Walk g s u k → Edge g u v → Walk g s v (k + 1)

/-- Scan a list of targets: one without a distance gets `d` and joins the back of the queue. -/
def visit (d : Nat) : List Nat → List Nat × Array (Option Nat) → List Nat × Array (Option Nat)
  | [], st => st
  | v :: vs, (q, dist) =>
    if dist[v]! = none then visit d vs (q ++ [v], dist.set! v (some d)) else visit d vs (q, dist)

/-- The `Nat` after `g` is fuel: the number of rounds still allowed. A round serves the front of the queue. -/
def loop (g : Graph) : Nat → List Nat × Array (Option Nat) → Array (Option Nat)
  | 0, (_, dist) => dist
  | _ + 1, ([], dist) => dist
  | f + 1, (u :: q, dist) => loop g f (visit (dist[u]!.getD 0 + 1) g[u]! (q, dist))

def bfs (g : Graph) (s : Nat) : Array (Option Nat) :=
  loop g g.size ([s], (Array.replicate g.size none).set! s (some 0))
-- END SPEC

/-- The number of cells without a distance. -/
def unset (dist : Array (Option Nat)) : Nat := dist.countP (· = none)

/- SKELETON · unset_set   (milestone 1: used by `visit_spec` and `bfs_final` to count the rounds)
  1. `hn' : dist[v] = none`, the same fact without the `!`                          R8
  2. `hpos : 0 < dist.countP (· = none)`: the cell `v` is counted. Without it
     step 4 fails, because `-` on `Nat` stops at 0                                  R11
  3. Unfold `unset`; turn `set!` into `set`, then count the changed array           R9, R10
  4. `simp` with hn' evaluates the two `if`s; finish with hpos                      R13
       Checkpoint: `⊢ Array.countP (fun x => decide (x = none)) dist - 1 + 1 =
                      Array.countP (fun x => decide (x = none)) dist`
-/
-- MILESTONE (optional: change or delete)
theorem unset_set (dist : Array (Option Nat)) (v d : Nat) (hv : v < dist.size) (hn : dist[v]! = none) :
    unset (dist.set! v (some d)) + 1 = unset dist := by
  have hn' : dist[v] = none := by simpa [hv] using hn
  have hpos : 0 < dist.countP (· = none) := by
    rw [Array.countP_pos_iff]
    exact ⟨dist[v], Array.getElem_mem hv, by simp [hn']⟩
  unfold unset
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_pos hv, Array.countP_set]
  simp [hn']
  omega

/- SKELETON · Mid   (milestone 2: you write the invariant; milestones 3 to 5 are about YOUR `Mid`)
  `Mid g s D q dist` holds at every moment of the search. `D` is the distance of the vertex in service, that is, of
  the vertex removed last. Write a conjunction of five facts, with these roles:
    size:    how many cells `dist` has;
    source:  what is stored for `s`;
    sound:   a stored distance is the length of a walk, and it is at most one level above D;
    queued:  a vertex in the queue has a stored distance, and it is not below D;
    order:   from front to back, the stored distances of the queue never go down (`List.Pairwise`, and
             `.getD 0` to get a number out of an `Option`).
  Sound and order together are the reason why BFS is right: a new vertex gets D + 1, and nothing is above that.
-/
-- MILESTONE (optional: change or delete; visit_spec, loop_spec and bfs_final use Mid)
def Mid (g : Graph) (s D : Nat) (q : List Nat) (dist : Array (Option Nat)) : Prop :=
  dist.size = g.size ∧ dist[s]! = some 0 ∧
  (∀ v d, dist[v]! = some d → Walk g s v d ∧ d ≤ D + 1) ∧
  (∀ v ∈ q, ∃ d, dist[v]! = some d ∧ D ≤ d) ∧
  q.Pairwise (fun a b => dist[a]!.getD 0 ≤ dist[b]!.getD 0)

/-- Vertex `u` is finished: every target of `u` has a distance, at most one more than that of `u`. -/
def Closed (g : Graph) (dist : Array (Option Nat)) (u : Nat) : Prop :=
  ∀ v, Edge g u v → ∃ d e, dist[u]! = some d ∧ dist[v]! = some e ∧ e ≤ d + 1

/- SKELETON · visit_spec   (milestone 3: used by `loop_spec`)
  Two small lemmas of your own come first.
  a. `set_keep`: writing a cell `v` that was `none` keeps every `dist[w]! = some d`.
     `v ≠ w`, or the same cell would be both `none` and `some d`                    R5, R4, R2
  b. `mid_push`: for `Walk g s u D`, `Edge g u v`, `v < dist.size` and `dist[v]! = none`, if `Mid g s D q dist`,
     then `Mid g s D (q ++ [v]) (dist.set! v (some (D + 1)))`. Take `Mid` apart; have ready the new cell `v`,
     and `set_keep` for all other cells; then one goal per role:                    R14, R1, R7, R37
       size:    `simp` knows that `set!` keeps the size                             R8
       source:  an old cell, `set_keep`
       sound:   is it the cell `v`? Yes: extend the walk to `u` by one edge         R3, R6, R4, R31
                No: the old fact                                                    R2, R5
       queued:  an old member of the queue, or `v` itself                           R20, R15
       order:   split at the `++`                                                   R22
                old pairs: the old order, for members of the queue only             R23
                  Checkpoint: `⊢ (dist.set! v (some (D + 1)))[a]!.getD 0 ≤
                                   (dist.set! v (some (D + 1)))[b]!.getD 0`
                a pair (a, v): the distance of `a` is ≤ D + 1, from `sound`         R20, R6
  Now `visit_spec` itself:
  1. Induction on `vs`, for every q and dist:                                       R25
  2. nil: `visit` returned (q, dist), so q' = q and dist' = dist                    R4
  3. cons: unfold `visit` in hr and split the `if`                                  R26, R27
       `v` had no distance: first `v < dist.size`, from the size part of `Mid`
         and `hw`: `v` is a target of `u` (the only step that uses `WF`)            R14, `rw`
         `ih` at the new queue and array, by mid_push                               R14
         Each of the six goals: the fact of `ih`, brought back to q and dist by
         set_keep, R1, R2 and the membership lemmas                                 R37, R19, R20, R3, R16
         The last one is milestone 1 and the length of `q ++ [v]`                   R35, R13
       `v` had one: only the third goal is new, and only for `v` itself:
         its distance exists (it is not `none`), and `sound` bounds it              R19, R17
-/

theorem set_keep (dist : Array (Option Nat)) (v w d : Nat) (x : Option Nat) (hn : dist[v]! = none)
    (h : dist[w]! = some d) : (dist.set! v x)[w]! = some d := by
  have hvw : v ≠ w := by
    intro e
    rw [e, h] at hn
    cases hn
  rw [Array.getElem!_set!_ne _ v w _ hvw]
  exact h

theorem mid_push (g : Graph) (s D u v : Nat) (q : List Nat) (dist : Array (Option Nat))
    (hu : Walk g s u D) (he : Edge g u v) (hv : v < dist.size) (hn : dist[v]! = none)
    (hm : Mid g s D q dist) : Mid g s D (q ++ [v]) (dist.set! v (some (D + 1))) := by
  obtain ⟨hsize, hsrc, hsound, hq, hsort⟩ := hm
  have hself : (dist.set! v (some (D + 1)))[v]! = some (D + 1) := Array.getElem!_set!_self _ v _ hv
  have keep := fun w d => set_keep dist v w d (some (D + 1)) hn
  refine ⟨by simpa using hsize, keep s 0 hsrc, ?_, ?_, ?_⟩
  · intro w d hd
    by_cases hw : v = w
    · subst hw
      rw [hself] at hd
      cases hd
      exact ⟨.snoc hu he, Nat.le_refl _⟩
    · rw [Array.getElem!_set!_ne _ v w _ hw] at hd
      exact hsound w d hd
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨d, hd, hle⟩ := hq w hw
      exact ⟨d, keep w d hd, hle⟩
    · rw [List.mem_singleton] at hw
      subst hw
      exact ⟨D + 1, hself, by omega⟩
  · rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · apply List.Pairwise.imp_of_mem _ hsort
      intro a b ha hb hab
      obtain ⟨x, hx, _⟩ := hq a ha
      obtain ⟨y, hy, _⟩ := hq b hb
      rw [hx, hy] at hab
      rw [keep a x hx, keep b y hy]
      exact hab
    · intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨x, hx, _⟩ := hq a ha
      rw [keep a x hx, hself]
      exact (hsound a x hx).2
-- MILESTONE (optional: change or delete)
theorem visit_spec (g : Graph) (hw : WF g) (s D u : Nat) (hu : Walk g s u D) (vs : List Nat)
    (hvs : ∀ v ∈ vs, Edge g u v) (q : List Nat) (dist : Array (Option Nat)) (hm : Mid g s D q dist)
    (q' : List Nat) (dist' : Array (Option Nat)) (hr : visit (D + 1) vs (q, dist) = (q', dist')) :
    Mid g s D q' dist' ∧
    (∀ v d : Nat, dist[v]! = some d → dist'[v]! = some d) ∧
    (∀ v ∈ vs, ∃ e, dist'[v]! = some e ∧ e ≤ D + 1) ∧
    (∀ v ∈ q, v ∈ q') ∧
    (∀ v : Nat, dist'[v]! ≠ none → dist[v]! ≠ none ∨ v ∈ q') ∧
    q'.length + unset dist' = q.length + unset dist := by
  induction vs generalizing q dist with
  | nil =>
    cases hr
    exact ⟨hm, fun _ _ h => h, by simp, fun _ h => h, fun _ h => .inl h, rfl⟩
  | cons v vs ih =>
    have he : Edge g u v := hvs v List.mem_cons_self
    have hvs' : ∀ w ∈ vs, Edge g u w := fun w h => hvs w (List.mem_cons_of_mem v h)
    unfold visit at hr
    split at hr
    · next hn =>
      have hv : v < dist.size := by rw [hm.1]; exact hw u v he
      have hc := unset_set dist v (D + 1) hv hn
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ :=
        ih hvs' _ _ (mid_push g s D u v q dist hu he hv hn hm) hr
      refine ⟨k1, ?_, ?_, ?_, ?_, ?_⟩
      · intro w d hd
        exact k2 w d (set_keep dist v w d _ hn hd)
      · intro w hw'
        rcases List.mem_cons.1 hw' with rfl | hw'
        · exact ⟨D + 1, k2 w _ (Array.getElem!_set!_self _ w _ hv), Nat.le_refl _⟩
        · exact k3 w hw'
      · intro w hw'
        exact k4 w (List.mem_append_left _ hw')
      · intro w hn'
        by_cases hvw : v = w
        · subst hvw
          exact .inr (k4 v (List.mem_append_right _ List.mem_cons_self))
        · have h := k5 w hn'
          rw [Array.getElem!_set!_ne _ v w _ hvw] at h
          exact h
      · rw [List.length_append, List.length_singleton] at k6
        omega
    · next hn =>
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ih hvs' _ _ hm hr
      refine ⟨k1, k2, ?_, k4, k5, k6⟩
      intro w hw'
      rcases List.mem_cons.1 hw' with rfl | hw'
      · obtain ⟨e, hd⟩ := Option.ne_none_iff_exists'.1 hn
        exact ⟨e, k2 w e hd, (hm.2.2.1 w e hd).2⟩
      · exact k3 w hw'

/- SKELETON · loop_spec   (milestone 4: used by `bfs_final`)
  hc: a discovered vertex still waits in the queue, or it is finished. hf: the fuel is enough, because a round
  removes one vertex from the queue and `visit` keeps queue length + unset cells the same.
  1. Induction on the fuel, for every D, q, dist                                    R25
  2. zero: hf makes the queue empty. With an empty queue, the loop returns `dist`,
     and in hc only the second case is left                                         R24, R13, R6, R18
  3. succ: is the queue empty? Yes: as in 2                                         R28
     No, the front is `u`:
       a. take `Mid` apart; let `d` be the distance of `u`, and D ≤ d               R14, R21
       b. `hm' : Mid g s d q dist`, with d for D: sound gets weaker, because D ≤ d;
          queued holds, because `u` was the smallest of the queue                   R37, R13, R19, R5
       c. unfold `loop`, put `d` in place of `dist[u]!.getD 0`, and name the result
          of `visit`: (q', dist')                                                   R26, R30, R28
            Checkpoint: `⊢ ∃ D', Mid g s D' [] (loop g f (visit (d + 1) g[u]! (q, dist))) ∧ …`
       d. milestone 3 with D = d; then use `ih`. Two goals are left:                R14, R29
            hc for q', dist': a discovered vertex `w` is new (so it is in q'), or old:
              in the old queue behind `u`: it is in q'
              `u` itself: finished now, this is the third fact of milestone 3
              finished before: still finished, because old distances are kept       R15, R19, R16
            hf for the fuel `f`                                                     R35, R13
-/
-- MILESTONE (optional: change or delete)
theorem loop_spec (g : Graph) (hw : WF g) (s f D : Nat) (q : List Nat) (dist : Array (Option Nat))
    (hm : Mid g s D q dist) (hc : ∀ u : Nat, dist[u]! ≠ none → u ∈ q ∨ Closed g dist u)
    (hf : q.length + unset dist ≤ f) :
    ∃ D', Mid g s D' [] (loop g f (q, dist)) ∧
      ∀ u : Nat, (loop g f (q, dist))[u]! ≠ none → Closed g (loop g f (q, dist)) u := by
  induction f generalizing q dist D with
  | zero =>
    have hq : q = [] := List.length_eq_zero_iff.1 (by omega)
    subst hq
    exact ⟨D, hm, fun u h => (hc u h).resolve_left List.not_mem_nil⟩
  | succ f ih =>
    cases q with
    | nil => exact ⟨D, hm, fun u h => (hc u h).resolve_left List.not_mem_nil⟩
    | cons u q =>
      obtain ⟨hsize, hsrc, hsound, hq, hsort⟩ := hm
      obtain ⟨d, hd, hDd⟩ := hq u List.mem_cons_self
      rw [List.pairwise_cons] at hsort
      have hm' : Mid g s d q dist := by
        refine ⟨hsize, hsrc, ?_, ?_, hsort.2⟩
        · intro v e hv
          have h := hsound v e hv
          exact ⟨h.1, by omega⟩
        · intro v hv
          obtain ⟨e, he, _⟩ := hq v (List.mem_cons_of_mem u hv)
          have h := hsort.1 v hv
          rw [hd, he] at h
          exact ⟨e, he, h⟩
      unfold loop
      rw [hd, Option.getD_some]
      cases hr : visit (d + 1) g[u]! (q, dist) with
      | mk q' dist' =>
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ :=
          visit_spec g hw s d u (hsound u d hd).1 g[u]! (fun _ h => h) q dist hm' q' dist' hr
        apply ih d q' dist' k1
        · intro w hn
          rcases k5 w hn with h | h
          · rcases hc w h with h | h
            · rcases List.mem_cons.1 h with rfl | h
              · right
                intro v hv
                obtain ⟨e, he, hle⟩ := k3 v hv
                exact ⟨d, e, k2 w d hd, he, hle⟩
              · exact .inl (k4 w h)
            · right
              intro v hv
              obtain ⟨a, b, ha, hb, hle⟩ := h v hv
              exact ⟨a, b, k2 w a ha, k2 v b hb, hle⟩
          · exact .inl h
        · rw [List.length_cons] at hf
          omega

/- SKELETON · bfs_final   (milestone 5: used by all three theorems)
  1. `h0`: a cell of the first array is `some 0` at `s` and `none` elsewhere, for all v, as an `if`:
     one call of `grind`                                                            R34
  2. The first array has `g.size - 1` unset cells: milestone 1 on the array of `none`s   R12
  3. Unfold `bfs`; milestone 4 with D = 0. Three goals:                             R29
       `Mid` at the start: one goal per role; the walk with 0 edges                 R37, R31, R20
         each cell: `rw [h0]`, not `simp [h0]`, which changes `set!` before h0 fits;
         then evaluate the `if` in the goal, or split it in a hypothesis            R36, R5, R27, R4
       hc: the only discovered vertex is `s`, and it is in the queue                R5, R27, R16, R18
       hf, with step 2                                                              R35, R13
         Checkpoint: `⊢ [s].length + unset ((Array.replicate (Array.size g) none).set! s (some 0)) ≤ Array.size g`
-/
-- MILESTONE (optional: change or delete)
theorem bfs_final (g : Graph) (hw : WF g) (s : Nat) (hs : s < g.size) :
    ∃ D, Mid g s D [] (bfs g s) ∧ ∀ u : Nat, (bfs g s)[u]! ≠ none → Closed g (bfs g s) u := by
  have h0 : ∀ v : Nat, ((Array.replicate g.size (none : Option Nat)).set! s (some 0))[v]! =
      if v = s then some 0 else none := by grind
  have hu : unset (Array.replicate g.size none) = g.size := by simp [unset, Array.countP_replicate]
  have hc := unset_set (Array.replicate g.size none) s 0 (by simpa using hs) (by simp [hs])
  unfold bfs
  apply loop_spec g hw s g.size 0
  · refine ⟨by simp, by rw [h0, if_pos rfl], ?_, ?_, List.pairwise_singleton _ _⟩
    · intro v d hd
      rw [h0] at hd
      split at hd
      · next hvs =>
        subst hvs
        cases hd
        exact ⟨.nil, by omega⟩
      · cases hd
    · intro v hv
      rw [List.mem_singleton] at hv
      subst hv
      exact ⟨0, by rw [h0, if_pos rfl], Nat.le_refl 0⟩
  · intro u hn
    rw [h0] at hn
    split at hn
    · next hus => exact .inl (by simp [hus])
    · exact absurd rfl hn
  · rw [List.length_singleton]
    omega

/- SKELETON · bfs_src
  Milestone 5, and the `source` part of `Mid`                                       R14
-/
-- BEGIN SPEC
theorem bfs_src (g : Graph) (hw : WF g) (s : Nat) (hs : s < g.size) : (bfs g s)[s]! = some 0 :=
-- END SPEC
  by
  obtain ⟨D, hm, _⟩ := bfs_final g hw s hs
  exact hm.2.1

/- SKELETON · bfs_dist
  1. A lemma of your own, `bfs_le`: if `Walk g s v k`, then `v` has a distance, and it is ≤ k.
     Milestone 5, then induction on the walk:                                       R14, R32
       nil:  the source                                                             `exact ⟨0, …⟩`
       snoc: `ih` gives `d` for `u`, so its cell is not `none`, so `u` is
             finished, so `v` has `e ≤ d + 1`                                       R14, R17, R5, R4, R13
  2. Left to right: `sound` gives the walk. For any other walk use `bfs_le`; both
     facts are about the same cell                                                  R14, R5, R4
  3. Right to left: `bfs_le` gives some `e ≤ d`. `sound` gives a walk with `e` edges, so d ≤ e    R14, R33
-/

theorem bfs_le (g : Graph) (hw : WF g) (s : Nat) (hs : s < g.size) (v k : Nat) (p : Walk g s v k) :
    ∃ d, (bfs g s)[v]! = some d ∧ d ≤ k := by
  obtain ⟨D, hm, hc⟩ := bfs_final g hw s hs
  induction p with
  | nil => exact ⟨0, hm.2.1, Nat.le_refl 0⟩
  | @snoc u v k p he ih =>
    obtain ⟨d, hd, hle⟩ := ih
    obtain ⟨d', e, hd', hev, hle'⟩ := hc u (by simp [hd]) v he
    rw [hd] at hd'
    cases hd'
    exact ⟨e, hev, by omega⟩
-- BEGIN SPEC
theorem bfs_dist (g : Graph) (hw : WF g) (s : Nat) (hs : s < g.size) (v d : Nat) :
    (bfs g s)[v]! = some d ↔ Walk g s v d ∧ ∀ k, Walk g s v k → d ≤ k :=
-- END SPEC
  by
  obtain ⟨D, hm, _⟩ := bfs_final g hw s hs
  constructor
  · intro h
    refine ⟨(hm.2.2.1 v d h).1, ?_⟩
    intro k p
    obtain ⟨e, he, hle⟩ := bfs_le g hw s hs v k p
    rw [h] at he
    cases he
    exact hle
  · intro ⟨p, hmin⟩
    obtain ⟨e, he, hle⟩ := bfs_le g hw s hs v d p
    have h := hmin e (hm.2.2.1 v e he).1
    rw [he, Nat.le_antisymm hle h]

/- SKELETON · bfs_unreachable
  1. Left to right: a walk would give a distance (`bfs_le`)                         R14, R5, R4
  2. Right to left: look at the cell. If it is `some d`, `sound` gives a walk       R28, R18
-/
-- BEGIN SPEC
theorem bfs_unreachable (g : Graph) (hw : WF g) (s : Nat) (hs : s < g.size) (v : Nat) :
    (bfs g s)[v]! = none ↔ ∀ k, ¬ Walk g s v k :=
-- END SPEC
  by
  constructor
  · intro h k p
    obtain ⟨e, he, _⟩ := bfs_le g hw s hs v k p
    rw [h] at he
    cases he
  · intro h
    obtain ⟨D, hm, _⟩ := bfs_final g hw s hs
    cases hd : (bfs g s)[v]! with
    | none => rfl
    | some d => exact absurd (hm.2.2.1 v d hd).1 (h d)

end H239

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on `Mid`. Run the example of the GOAL by hand and write down the queue with its distances after
    every round: they never differ by more than one level, and they are in order. The three theorems need only
    milestone 5, so you can do them first. A write to a cell is always handled by R1 and R2.
H2. `visit_spec` is an induction on `vs` with q and dist generalized (R25): `unfold visit at hr`, `split at hr` (R26,
    R27). Prove `mid_push` first. `loop_spec` is an induction on the fuel with q, dist and D generalized (R25), where
    `ih` is used with D := the distance of the removed vertex. `bfs_le` is an induction on the walk (R32).
H3. `Mid`: `dist.size = g.size ∧ dist[s]! = some 0 ∧ (∀ v d, dist[v]! = some d → Walk g s v d ∧ d ≤ D + 1) ∧
    (∀ v ∈ q, ∃ d, dist[v]! = some d ∧ D ≤ d) ∧ q.Pairwise (fun a b => dist[a]!.getD 0 ≤ dist[b]!.getD 0)`.
    In `loop_spec`: `cases hr : visit (d + 1) g[u]! (q, dist) with | mk q' dist' => …`, then
    `visit_spec g hw s d u (hsound u d hd).1 g[u]! (fun _ h => h) q dist hm' q' dist' hr`.
    In `bfs_le`: `obtain ⟨d', e, hd', hev, hle'⟩ := hc u (by simp [hd]) v he`.
-/
