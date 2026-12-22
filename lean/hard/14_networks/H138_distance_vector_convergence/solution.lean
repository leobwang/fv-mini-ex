/- H138 | Bellman–Ford distance vectors converge in n − 1 rounds | 1.5-2 h | networks, routing, distance vector, Bellman-Ford, ENat (ℕ∞), Finset.inf, List.Nodup, pigeonhole, strong induction, mathlib
GOAL
  A network has `n` nodes, the elements of `Fin n`. `c v u : ℕ∞` is the cost of the link from `v` to `u`, where
  `ℕ∞` is ℕ with one extra element `⊤` (infinity), and `⊤` means that there is no link. Every node keeps an
  estimate of its distance to the destination `d`. At the start `d` knows 0 and every other node knows `⊤`. In
  one round, every node `v ≠ d` takes the cheapest offer `c v u + (old estimate of u)` over all nodes `u`.
  `dv c d k v` is the estimate of `v` after `k` rounds. A route from `v` to `d` is a list of nodes that starts
  with `v` and ends with `d`; its cost `pathCost c p` is the sum of its link costs (`⊤` if a link is missing).
  `dv_optimal`: after `k` rounds the estimate is the cost of a cheapest route with at most `k + 1` nodes: no such
  route is cheaper, and a finite estimate is the cost of one of them.
  `dv_stable`: from round `n - 1` on, the estimates no longer change.

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H138

/- MODEL: synchronous rounds. In one round all nodes compute new estimates from the old estimates `D`.
  · No message is lost, no node crashes, and the link costs never change.
  · `Finset.univ.inf (fun u => …)` is the minimum over all nodes `u`.
  · A route may visit a node more than once. Costs may be 0, but never negative.
  · `p.head?` is `some` of the first element of `p`, `p.getLast?` is `some` of the last one. Both are `none` for
    the empty list, so a route is never empty.
-/

-- BEGIN SPEC
-- One synchronous distance-vector round: the new estimate of node `v`.
noncomputable def round {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (D : Fin n → ℕ∞)
    (v : Fin n) : ℕ∞ :=
  if v = d then 0 else Finset.univ.inf (fun u => c v u + D u)

-- The estimates of all nodes after `k` rounds.
noncomputable def dv {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) : ℕ → Fin n → ℕ∞
  | 0 => fun v => if v = d then 0 else ⊤
  | k + 1 => round c d (dv c d k)

-- The cost of a list of nodes: the sum of the link costs over consecutive pairs.
def pathCost {n : ℕ} (c : Fin n → Fin n → ℕ∞) : List (Fin n) → ℕ∞
  | [] => 0
  | [_] => 0
  | u :: v :: p => c u v + pathCost c (v :: p)

-- `p` is a route from `v` to `d`: its first node is `v` and its last node is `d`.
def IsRoute {n : ℕ} (d v : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some v ∧ p.getLast? = some d
-- END SPEC

/- SKELETON · dv_optimal   (needs no milestone)
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `k`, for every node `v`: the step uses `ih` at a NEIGHBOUR of `v`             R1
  2. zero: unfold `dv` and split the `if`                                                       R2, R3
       v = d:  the estimate 0 is below every cost; the route `[v]` attains it                   R4, R12, R13
       v ≠ d:  attained: nothing to show, `⊤ ≠ ⊤` is false                                      R14
               lower bound: `p` has at most one node. Look at its shape (R5):
                 `[]` is not a route                                                            R6
                 `[a]` would give a = v and a = d                                               R6, R14
                 two or more nodes are too long                                                 R6
  3. succ: unfold `dv` and `round`, split the `if`                                              R2, R3
       v = d:  as in zero
       v ≠ d, lower bound: `p` is `a :: b :: q` (the shapes `[]` and `[a]` go as in zero)       R5, R6
                 checkpoint: ⊢ (Finset.univ.inf fun u => c v u + dv c d k u) ≤ pathCost c (a :: b :: q)
               a = v                                                                            R6, R4
               h1 : dv c d k b ≤ pathCost c (b :: q)     from `ih b`, first part                R6
               the minimum is at most the offer of `b`, and that is at most the cost            R7 → R8 → R2 → R9
       v ≠ d, attained: some `u` attains the minimum; rewrite with this in `hfin` and the goal  R10
               the estimate of `u` is finite too                                                R11
               `ih u`, second part, gives a route `p` from `u`. The new route is `v :: p`.
               `p` is not empty and starts with `u`                                             R5, R6, R4
                 checkpoint (the cost goal): ⊢ pathCost c (v :: a :: q) = c v a + dv c d k a
               unfold `pathCost` one step, then use the cost that `ih` gave                     R2, rw
-/
-- BEGIN SPEC
theorem dv_optimal {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (k : ℕ) (v : Fin n) :
    (∀ p, IsRoute d v p → p.length ≤ k + 1 → dv c d k v ≤ pathCost c p) ∧
    (dv c d k v ≠ ⊤ → ∃ p, IsRoute d v p ∧ p.length ≤ k + 1 ∧ pathCost c p = dv c d k v) :=
-- END SPEC
  by
    induction k generalizing v with
    | zero =>
      simp only [dv]
      split_ifs with hv
      · subst hv
        exact ⟨fun p _ _ => zero_le, fun _ => ⟨[v], ⟨rfl, rfl⟩, le_rfl, rfl⟩⟩
      · refine ⟨?_, fun h => absurd rfl h⟩
        intro p hp hl
        obtain ⟨hh, hd⟩ := hp
        cases p with
        | nil => simp at hh
        | cons a q =>
          cases q with
          | nil =>
            have ha : a = v := by simpa using hh
            have ha' : a = d := by simpa using hd
            exact absurd (ha.symm.trans ha') hv
          | cons b q => simp at hl
    | succ k ih =>
      simp only [dv, round]
      split_ifs with hv
      · subst hv
        exact ⟨fun p _ _ => zero_le, fun _ => ⟨[v], ⟨rfl, rfl⟩, by simp, rfl⟩⟩
      · constructor
        · intro p hp hl
          obtain ⟨hh, hd⟩ := hp
          cases p with
          | nil => simp at hh
          | cons a q =>
            cases q with
            | nil =>
              have ha : a = v := by simpa using hh
              have ha' : a = d := by simpa using hd
              exact absurd (ha.symm.trans ha') hv
            | cons b q =>
              have ha : a = v := by simpa using hh
              subst ha
              have h1 : dv c d k b ≤ pathCost c (b :: q) :=
                (ih b).1 (b :: q) ⟨rfl, by simpa using hd⟩ (by simpa using hl)
              refine (Finset.inf_le (Finset.mem_univ b)).trans ?_
              simp only [pathCost]
              gcongr
        · intro hfin
          obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨v, Finset.mem_univ v⟩
            (fun u => c v u + dv c d k u)
          rw [hu] at hfin ⊢
          obtain ⟨p, ⟨hh, hd⟩, hl, hc⟩ := (ih u).2 (WithTop.add_ne_top.1 hfin).2
          cases p with
          | nil => simp at hh
          | cons a q =>
            have ha : a = u := by simpa using hh
            subst ha
            refine ⟨v :: a :: q, ⟨rfl, by simpa using hd⟩, by simpa using hl, ?_⟩
            simp only [pathCost]
            rw [hc]

/- SKELETON · pathCost_append   (milestone 1: used three times by `cut_cycle`)
  Cut a list at a node `x`. Both parts keep `x`, so no link is lost.
  1. Induction on `l`                                                                           R15
  2. nil: `simp` with `pathCost`
  3. cons a l: `pathCost` looks at TWO nodes, so split `l` once more                            R5
       `l` is empty: `simp` with `pathCost`
       `l` is `b :: l`: move the `::` out of the `++`, then unfold, in `ih` and in the goal     R16, R2
         checkpoint: ⊢ c a b + pathCost c (b :: (l ++ x :: m)) =
                         c a b + pathCost c (b :: (l ++ [x])) + pathCost c (x :: m)
       rewrite with `ih` and regroup the sum                                                    rw, R17
-/
-- MILESTONE (optional: change or delete)
theorem pathCost_append {n : ℕ} (c : Fin n → Fin n → ℕ∞) (l : List (Fin n)) (x : Fin n)
    (m : List (Fin n)) :
    pathCost c (l ++ x :: m) = pathCost c (l ++ [x]) + pathCost c (x :: m) := by
  induction l with
  | nil => simp [pathCost]
  | cons a l ih =>
    cases l with
    | nil => simp [pathCost]
    | cons b l =>
      simp only [List.cons_append, pathCost] at ih ⊢
      rw [ih, add_assoc]

/- SKELETON · cut_cycle   (milestone 2: used by `simple_route`)
  1. A list with a repeated element contains `[x, x]` as a sublist, for some `x`:               R18 → R19
  2. So it is `r₁ ++ r₂`, with `x` in both parts:                                               R20 → R21
  3. Open both parts at `x`: `p` is now `s ++ x :: t ++ (s' ++ x :: t')`                        R22
  4. The shorter route is `s ++ x :: t'`. Four facts:
       first node: the same as before, whether `s` is empty or not                              R5, R6
       last node:  both lists end with `x :: t'`. Use the steps on the hypothesis about
                   `p.getLast?` (`at`), then the second step on the goal                        R23 → R24
       length:     count both lists                                                             R25, `omega`
       cost:       first put `p` in the form `s ++ x :: (t ++ s' ++ x :: t')` (a `have`,
                   proof `simp`). Milestone 1 at the first `x`, in both lists                   rw
                   In `p`, bring `x` inside with `←`, then milestone 1 at the second `x`        R16, rw
                   Drop the common first part                                                   R9
                     checkpoint: ⊢ pathCost c (x :: t') ≤
                                     pathCost c (x :: (t ++ s') ++ [x]) + pathCost c (x :: t')
                   The extra summand is the cost of the cycle                                   R26
-/
-- MILESTONE (optional: change or delete)
theorem cut_cycle {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d v : Fin n) (p : List (Fin n))
    (hp : IsRoute d v p) (hn : ¬ p.Nodup) :
    ∃ q, IsRoute d v q ∧ q.length < p.length ∧ pathCost c q ≤ pathCost c p := by
  rw [List.nodup_iff_sublist] at hn
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  rw [List.cons_sublist_iff] at hx
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := hx
  rw [List.singleton_sublist] at h2
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h1
  obtain ⟨s', t', rfl⟩ := List.append_of_mem h2
  obtain ⟨hh, hl⟩ := hp
  refine ⟨s ++ x :: t', ⟨?_, ?_⟩, ?_, ?_⟩
  · cases s with
    | nil => simpa using hh
    | cons a s => simpa using hh
  · rw [← List.append_assoc, List.getLast?_append_cons] at hl
    rw [List.getLast?_append_cons]
    exact hl
  · simp only [List.length_append, List.length_cons]
    omega
  · have e : s ++ x :: t ++ (s' ++ x :: t') = s ++ x :: (t ++ s' ++ x :: t') := by simp
    rw [e, pathCost_append c s x t', pathCost_append c s x (t ++ s' ++ x :: t')]
    rw [← List.cons_append, pathCost_append c (x :: (t ++ s')) x t']
    gcongr
    exact le_add_self

/- SKELETON · simple_route   (milestone 3: used by `dv_stable`)
  1. Strong induction on the LENGTH of `p`, for every `p`                                       R27
  2. Does `p` repeat a node?                                                                    R28
       No:  `p` itself; its cost bound is `a ≤ a`                                               R12, R13
            A list without repetition has at most `n` nodes                                     R29, R30
              checkpoint: this : p.length ≤ n ⊢ p.length ≤ n
       Yes: milestone 2 gives a shorter `q`, and `ih` for `q` gives the answer.
            `ih` wants `q.length < m`: rewrite `hm : p.length = m` in the length fact           rw
            Chain the two cost bounds                                                           R8
-/
-- MILESTONE (optional: change or delete)
theorem simple_route {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d v : Fin n) (p : List (Fin n))
    (hp : IsRoute d v p) : ∃ q, IsRoute d v q ∧ q.length ≤ n ∧ pathCost c q ≤ pathCost c p := by
  induction hm : p.length using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    by_cases hn : p.Nodup
    · refine ⟨p, hp, ?_, le_rfl⟩
      have := hn.length_le_card
      rw [Fintype.card_fin] at this
      exact this
    · obtain ⟨q, hq, hlt, hle⟩ := cut_cycle c d v p hp hn
      rw [hm] at hlt
      obtain ⟨r, hr, hrn, hrq⟩ := ih q.length hlt q hq rfl
      exact ⟨r, hr, hrn, hrq.trans hle⟩

/- SKELETON · dv_mono   (milestone 4: used by `dv_stable`)
  More rounds never make an estimate worse. No induction: `dv_optimal` says it all.
  1. Is `dv c d j v` equal to `⊤`? Then everything is below it                                  R28, R31
  2. If not, it is the cost of a route with at most `j + 1` nodes (`dv_optimal`, second part).
     Rewrite the goal with that:                                                                rw [←]
       checkpoint: ⊢ dv c d k v ≤ pathCost c p
  3. The route is also short enough for `k` rounds (`dv_optimal`, first part)                   `omega`
-/
-- MILESTONE (optional: change or delete)
theorem dv_mono {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) {j k : ℕ} (h : j ≤ k) (v : Fin n) :
    dv c d k v ≤ dv c d j v := by
  by_cases hf : dv c d j v = ⊤
  · rw [hf]
    exact le_top
  · obtain ⟨p, hp, hl, hc⟩ := (dv_optimal c d j v).2 hf
    rw [← hc]
    exact (dv_optimal c d k v).1 p hp (by omega)

/- SKELETON · dv_stable
  1. Two functions are equal when they agree at every node `v`                                  R32
  2. Prove `≤` in both directions                                                               R33
  3. `dv c d k v ≤ dv c d (n - 1) v`: milestone 4
  4. `dv c d (n - 1) v ≤ dv c d k v`: if the right side is `⊤`, done                            R28, R31
     If not, it is the cost of a route `p` (`dv_optimal`, second part), but `p` can be too long
     for `n - 1` rounds.
       checkpoint: ⊢ dv c d (n - 1) v ≤ pathCost c p
     Milestone 3 gives a route `q` with at most `n` nodes that is not more expensive.
     `dv_optimal`, first part, for `q`; then chain the two bounds                               `omega`, R8
-/
-- BEGIN SPEC
theorem dv_stable {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (k : ℕ) (hk : n - 1 ≤ k) :
    dv c d k = dv c d (n - 1) :=
-- END SPEC
  by
    funext v
    apply le_antisymm
    · exact dv_mono c d hk v
    · by_cases hf : dv c d k v = ⊤
      · rw [hf]
        exact le_top
      · obtain ⟨p, hp, _, hc⟩ := (dv_optimal c d k v).2 hf
        rw [← hc]
        obtain ⟨q, hq, hqn, hqc⟩ := simple_route c d v p hp
        exact ((dv_optimal c d (n - 1) v).1 q hq (by omega)).trans hqc

end H138

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Think of a route from `v` as a first hop to some `u`, followed by a route from `u` that has one node less. This
    is what one round computes, so `dv_optimal` is an induction on `k` for all nodes at once (R1). For `dv_stable`:
    a route with more than `n` nodes visits some node twice. What does the part between the two visits cost?
H2. `dv_optimal`: the lower bound uses `Finset.inf_le` (R7) at the second node of the route. The other part uses
    `Finset.exists_mem_eq_inf` (R10) and puts `v` in front of the route that `ih` gives. `dv_stable`: with
    `cut_cycle` and strong induction on the length (R27) every route has a version with at most `n` nodes (R29).
    `dv_mono` and `dv_stable` then follow from the two parts of `dv_optimal`, without another induction.
H3. Lower bound: `refine (Finset.inf_le (Finset.mem_univ b)).trans ?_`, then `simp only [pathCost]`, then `gcongr`.
    Attained: `obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨v, Finset.mem_univ v⟩ (fun u => …)`,
    then `(ih u).2 (WithTop.add_ne_top.1 hfin).2`.
    `cut_cycle`: after `obtain ⟨r₁, r₂, rfl, h1, h2⟩ := hx` use `List.append_of_mem` on `h1` and `h2`. For the cost,
    `rw [← List.cons_append, pathCost_append c (x :: (t ++ s')) x t']` splits off the cycle.
    `simple_route`: `induction hm : p.length using Nat.strong_induction_on generalizing p with | _ m ih => …`.
-/
