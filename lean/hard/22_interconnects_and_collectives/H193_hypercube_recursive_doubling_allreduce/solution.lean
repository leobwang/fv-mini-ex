/- H193 | Recursive-doubling (butterfly) all-reduce on 2^k nodes and a warp of 32 | 1-2 h | recursive doubling, butterfly all-reduce, hypercube, __shfl_xor_sync, warp reduction, bit vectors, Function.update, Finset.filter, Finset.sum_union, Finset.sum_nbij', induction generalizing, List.Nodup, decide, #eval, mathlib
GOAL
  The 2^k nodes of a k-dimensional hypercube are the bit vectors `v : Fin k → Bool` (`v j` is bit `j` of
  the node's number). `flipAt t v` is `v` with bit `t` flipped: `v`'s partner across dimension `t`.
  Node `v` starts with `x v : R`, where `R` is any `AddCommMonoid` (a type with `0` and a commutative,
  associative `+`, such as `ℤ`, `ℝ` or `Fin m → ℝ`). Round `step t` adds every node's partner value to
  its own; `run ds x` does one round per entry of the list `ds`, first entry first. Prove: if `ds` names
  every dimension exactly once, in any order, every node ends with `∑ u, x u`, the sum over all nodes.
  Then the case k = 5, a CUDA warp of 32 lanes. Reading lane `l` as its 5 bits and shuffle offset `2^t`
  as dimension `t` is the model (MODEL below; it is not proved), so offsets 16, 8, 4, 2, 1 are the list
  [4, 3, 2, 1, 0]: every lane gets the warp sum, while [4, 3, 2, 1] (the loop stops before offset 1) and
  [4, 3, 2, 1, 1] (offset 2 unrolled twice) fail on some input.

GUIDE
  Entries R1–R32: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H193

/- MODEL: MPI's recursive-doubling (butterfly) all-reduce on 2^k ranks, and the CUDA warp reduction
  `for (int o = 16; o > 0; o /= 2) val += __shfl_xor_sync(0xffffffff, val, o);`, reduced to this subset.
  · Nodes are the bit vectors `Fin k → Bool`. Each node holds one value `x v : R`; a whole vector is
    the case `R = Fin m → ℝ`, sent in one piece, so there is no chunk index.
  · Links: in a round on dimension `t`, node `v` and its partner `flipAt t v` swap values over a
    bidirectional link, reliable and synchronous. Every round takes one time unit. No crashes, no losses.
  · A round (`step t`): every node ADDS the value it receives to its own. Nothing is overwritten.
  · `run ds` does one round per entry of `ds`, first entry first: k rounds for k dimensions.
  · The only freedom is the order of the dimensions, the list `ds`.
  · The warp, by modelling (no theorem states it): lane `l` is the node of its 5 bits, and the
    shuffle partner `l ^ (1 << t)` is `flipAt t` of it, so the loop's offsets 16, 8, 4, 2, 1 are the
    list [4, 3, 2, 1, 0]. Guide R2 shows how `n.testBit j` turns a number into its bit vector.
-/

-- BEGIN SPEC
-- The partner across dimension `t`: flip bit `t` of `v`, keep the others.
def flipAt {k : ℕ} (t : Fin k) (v : Fin k → Bool) : Fin k → Bool :=
  Function.update v t (!v t)

-- `val += __shfl_xor_sync(0xffffffff, val, 1 << t);`: each node adds its partner's value.
def step {k : ℕ} {R : Type} [AddCommMonoid R] (t : Fin k) (b : (Fin k → Bool) → R)
    (v : Fin k → Bool) : R :=
  b v + b (flipAt t v)

-- One round per dimension in the list, first entry first.
def run {k : ℕ} {R : Type} [AddCommMonoid R] :
    List (Fin k) → ((Fin k → Bool) → R) → (Fin k → Bool) → R
  | [], b => b
  | t :: ts, b => run ts (step t b)
-- END SPEC

/- SKELETON · subcube (definition body)   (milestone 1: the invariant, used by milestones 3–5)
  `subcube ts v` is the set of nodes whose starting value node `v` holds after the rounds `ts`:
  milestone 5 says `run ts x v` is the sum of `x` over it. Design it first, then test it.
  1. Rounds `[]`: node `v` holds only its own value. `run (t :: ts) x = run ts (step t x)` does
     the round on `t` FIRST: it turns each `x u` into `x u + x (flipAt t u)`, and the rounds `ts`
     then gather these pair sums over `subcube ts v`, so they gather `x` over `subcube ts v` and
     over its mirror image across `t`, `subcube ts (flipAt t v)`. Write that as an equation
     between `subcube (t :: ts) v` and two subcubes of `ts`, before you look for a closed form
     (it is milestone 3).
  2. Closed form: which bits of `u` must equal those of `v`, and which are free? One
     `Finset.univ.filter` with a predicate on `u` that mentions `ts`:                       R1
  3. Test it before proving anything: `#eval`, for k = 3, ts = [0, 1] and each of the 8 nodes,
     the pair (`run ts x v`, `∑ u ∈ subcube ts v, x u`) on the input x u = 10 ^ (number of u).
     Digit d counts node d's value, so the two sides must print the same digits:            R2
-/
-- MILESTONE (optional: change or delete; subcube_cons, sum_flip and run_eq_sum_subcube use subcube)
def subcube {k : ℕ} (ts : List (Fin k)) (v : Fin k → Bool) : Finset (Fin k → Bool) :=
  -- WHY: the bits in `ts` are free, every other bit is pinned to `v`'s. A filter over `univ` keeps
  -- the set computable, so the `#eval` test runs.
  Finset.univ.filter fun u => ∀ j, j ∉ ts → u j = v j

/- SKELETON · flipAt_flipAt   (milestone 2: used by sum_flip)
  Flipping the same bit twice gives the node back.
  1. One `simp` with the definition. It evaluates the inner update at `t`, then merges the
     two updates and drops the update that changes nothing:                                R3, R4
-/
-- MILESTONE (optional: change or delete)
theorem flipAt_flipAt {k : ℕ} (t : Fin k) (v : Fin k → Bool) : flipAt t (flipAt t v) = v := by
  simp [flipAt]

/- SKELETON · subcube_cons   (milestone 3: used by run_eq_sum_subcube)
  Stated for the filter design of milestone 1; change it if you designed another. Below,
  `Q ts v u` stands for your filter predicate for rounds `ts` and centre `v`, applied to `u`.
  The nodes that reach `v` in rounds `t :: ts` are those that reach `v` in rounds `ts`, and those
  that reach its partner; the two groups differ in bit `t`, which `ts` never touches.
  1. Split the two conjuncts:                                                         constructor
  2. The union. Set equation → membership of one node `u`; unfold `subcube`, membership in
     the union, in the filter, in `t :: ts`:                                        R5, R6, R1, R7
       checkpoint   ⊢ Q (t :: ts) v u ↔ Q ts v u ∨ Q ts (flipAt t v) u, each `Q` unfolded and
                    `j ∉ t :: ts` split into `¬j = t ∧ j ∉ ts` (exact state for R1: HINT H2)
     (→) Case on bit t of u: `u t = v t` puts u in the first group, otherwise in the second.
         Choose the side, intro what the goal quantifies over, and case on `j = t`:      R8, R9
         j = t: replace t by j. First side: the case hypothesis is the goal. Second side:
           evaluate `flipAt` at its own bit, then turn the case hypothesis around: R10, R3, R11
         j ≠ t: `flipAt` leaves bit j alone; the hypothesis gives the rest:              R12
     (←) Take the side and intro everything at once (R7 made a pair); in the second side
         rewrite with the hypothesis, then `flipAt` leaves bit j alone:                   R13, R12
  3. Disjoint. Take u in both groups; unfold membership in the two hypotheses:            R14, R1
     Use both at bit t (`ht` allows it) and chain them into `v t = flipAt t v t`:             R15
     Evaluate `flipAt` at its own bit in that hypothesis; `v t = !v t` is false:         R16, R17
-/
-- MILESTONE (optional: change or delete)
theorem subcube_cons {k : ℕ} {t : Fin k} {ts : List (Fin k)} (ht : t ∉ ts) (v : Fin k → Bool) :
    subcube (t :: ts) v = subcube ts v ∪ subcube ts (flipAt t v) ∧
      Disjoint (subcube ts v) (subcube ts (flipAt t v)) := by
  constructor
  · ext u
    simp only [subcube, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_cons, not_or]
    constructor
    · intro h
      by_cases hut : u t = v t
      · left
        intro j hj
        by_cases hjt : j = t
        · subst hjt
          exact hut
        · exact h j ⟨hjt, hj⟩
      · right
        intro j hj
        by_cases hjt : j = t
        · subst hjt
          rw [flipAt, Function.update_self]
          exact Bool.eq_not.mpr hut
        · rw [flipAt, Function.update_of_ne hjt]
          exact h j ⟨hjt, hj⟩
    · rintro (h | h) j ⟨hjt, hj⟩
      · exact h j hj
      · rw [h j hj, flipAt, Function.update_of_ne hjt]
  · rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    -- WHY: this is where `t ∉ ts` is used: both groups pin bit `t`, to opposite values.
    have h := (h1 t ht).symm.trans (h2 t ht)
    rw [flipAt, Function.update_self] at h
    simp at h

/- SKELETON · sum_flip   (milestone 4: used by run_eq_sum_subcube)
  Reindex by the partner map u ↦ flipAt t u, which is its own inverse (milestone 2).
  1. First a fact for every centre w: flipping bit t of a member of `subcube ts w` gives a
     member of `subcube ts (flipAt t w)`:
       key : ∀ w u, u ∈ subcube ts w → flipAt t u ∈ subcube ts (flipAt t w)
     proof: unfold membership in hypothesis and goal, intro what the goal quantifies over,
     case on j = t, and evaluate both `flipAt`s with the hypothesis at j:    R1, R8, R10, R3, R12
  2. Reindex with `flipAt t` both ways; five goals:                                         R18
       the map goes into the target:          key at v
       the inverse map goes back:             key at flipAt t v, then milestone 2 in it     R16
       the two maps are inverse (twice):      milestone 2
       the summands agree:                    rfl
-/
-- MILESTONE (optional: change or delete)
theorem sum_flip {k : ℕ} {R : Type} [AddCommMonoid R] (t : Fin k) (ts : List (Fin k))
    (x : (Fin k → Bool) → R) (v : Fin k → Bool) :
    ∑ u ∈ subcube ts v, x (flipAt t u) = ∑ u ∈ subcube ts (flipAt t v), x u := by
  have key : ∀ w u, u ∈ subcube ts w → flipAt t u ∈ subcube ts (flipAt t w) := by
    intro w u hu
    simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro j hj
    by_cases hjt : j = t
    · subst hjt
      simp only [flipAt, Function.update_self, hu j hj]
    · simp only [flipAt, Function.update_of_ne hjt, hu j hj]
  apply Finset.sum_nbij' (flipAt t) (flipAt t)
  · intro u hu
    exact key v u hu
  · intro u hu
    have h := key (flipAt t v) u hu
    rw [flipAt_flipAt] at h
    exact h
  · intro u _
    exact flipAt_flipAt t u
  · intro u _
    exact flipAt_flipAt t u
  · intro u _
    rfl

/- SKELETON · run_eq_sum_subcube   (milestone 5: the invariant; used by run_allreduce)
  Prove milestones 3 and 4 first.
  1. Induction on the list of rounds. `run` changes the input each round, so the induction
     hypothesis must hold for every input and node:                                         R19
  2. nil: `subcube [] v` is `{v}` (as a `have`: R5, then one `simp` with `subcube` and the
     function-equality lemma); then unfold `run`; a sum over `{v}` is one term:  R20, R21, R22
  3. cons t ts: split the no-duplicates fact; get the union and the disjointness from
     milestone 3:                                                                       R23, R24
     unfold `run` once, then the induction hypothesis at the input `step t x`:   R21, rw [ih …]
       checkpoint   ⊢ ∑ u ∈ subcube ts v, step t x u = ∑ u ∈ subcube (t :: ts) v, x u
     unfold `step` under the sum (`rw` cannot reach under ∑):                               R25
     split the sum of `+`, reindex the partner's sum (milestone 4), merge the two sums
     into one over the union, and fold the union back with milestone 3:        R26, R27 (←)
-/
-- MILESTONE (optional: change or delete)
theorem run_eq_sum_subcube {k : ℕ} {R : Type} [AddCommMonoid R] (ts : List (Fin k))
    (hnd : ts.Nodup) (x : (Fin k → Bool) → R) (v : Fin k → Bool) :
    run ts x v = ∑ u ∈ subcube ts v, x u := by
  -- WHY: `generalizing x v`: the step uses the hypothesis at the input `step t x`, not at `x`.
  induction ts generalizing x v with
  | nil =>
    have h : subcube [] v = {v} := by
      ext u
      simp [subcube, funext_iff]
    rw [run, h, Finset.sum_singleton]
  | cons t ts ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ht, hnd⟩ := hnd
    obtain ⟨hcup, hdisj⟩ := subcube_cons ht v
    rw [run, ih hnd]
    unfold step
    rw [Finset.sum_add_distrib, sum_flip, ← Finset.sum_union hdisj, ← hcup]

/- SKELETON · run_allreduce
  In this theorem and the two spec theorems below, `:=` ends the spec and the hole is the
  `sorry` on the line after `-- END SPEC`: replace it with `by` and indented tactics (the
  milestones already start with `:= by`). Without `by`, Lean reads the first tactic as a term:
  here `rw [run_eq_sum_subcube …]` gives "Unknown identifier `rw`", and `refine ⟨…⟩` in the
  next two gives "Unknown identifier `refine`".
  Prove milestone 5 first.
  1. When `ds` holds every dimension, the subcube is every node:
       h : subcube ds v = Finset.univ
     proof: a filter whose predicate holds everywhere is the whole set:                     R28
       checkpoint   ⊢ ∀ x ∈ Finset.univ, Q ds v x   (`Q` as in milestone 3; exact state: H2)
     intro everything; `hall` at the bit contradicts the last hypothesis:                    R29
  2. Rewrite with milestone 5, then with h; the sides then agree:      rw [run_eq_sum_subcube …, h]
-/
-- BEGIN SPEC
theorem run_allreduce {k : ℕ} {R : Type} [AddCommMonoid R] (ds : List (Fin k)) (hnd : ds.Nodup)
    (hall : ∀ t, t ∈ ds) (x : (Fin k → Bool) → R) (v : Fin k → Bool) :
    run ds x v = ∑ u, x u :=
-- END SPEC
  by
    have h : subcube ds v = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro u _ j hj
      exact absurd (hall j) hj
    rw [run_eq_sum_subcube ds hnd, h]

/- SKELETON · warp_allreduce
  (Start the proof with `by` after `-- END SPEC`.) Prove run_allreduce first.
  1. Split: the lane count, and the reduction for every input and lane:   refine ⟨?_, fun x v => ?_⟩
  2. 2^5 lanes: one `simp` counts the functions `Fin 5 → Bool`:                             R30
  3. The reduction: run_allreduce at the list of the CUDA loop, with its two list facts
     proved on the spot by evaluation, `(by …)` as arguments:                               R31
-/
-- BEGIN SPEC
theorem warp_allreduce :
    Fintype.card (Fin 5 → Bool) = 32 ∧
      ∀ (x : (Fin 5 → Bool) → ℤ) (v : Fin 5 → Bool), run [4, 3, 2, 1, 0] x v = ∑ u, x u :=
-- END SPEC
  by
    refine ⟨?_, fun x v => ?_⟩
    · simp
    · exact run_allreduce [4, 3, 2, 1, 0] (by decide) (by decide) x v

/- SKELETON · offset_loop_bugs
  (Start the proof with `by` after `-- END SPEC`.) Two broken warp loops; for each, give an input
  and a lane where it fails. `[4, 3, 2, 1]` is `o > 1` (offset 1 never runs); `[4, 3, 2, 1, 1]`
  is an unrolled loop with offset 2 written twice.
  1. Find the inputs with `#eval` first: print `run …` and `∑ u, x u` for a candidate input and
     lane, on BOTH lists. Bind the candidate with its type, `let x₁ : (Fin 5 → Bool) → ℤ := …`,
     or Lean cannot infer `k` ("typeclass instance problem is stuck"). Observed at lane 0
     (`fun _ => false`), the constant input `fun _ => 1` catches only the missing round, and
     the input that is 1 at lane 0 and 0 elsewhere catches only the repeated one:            R2
  2. Give both inputs and lanes at once, leaving the two `≠` goals:
                                             refine ⟨⟨x₁, v₁, ?_⟩, ⟨x₂, v₂, ?_⟩⟩
  3. Each goal has no variables left: evaluate it:                                          R32
-/
-- BEGIN SPEC
theorem offset_loop_bugs :
    (∃ (x : (Fin 5 → Bool) → ℤ) (v : Fin 5 → Bool), run [4, 3, 2, 1] x v ≠ ∑ u, x u) ∧
      (∃ (x : (Fin 5 → Bool) → ℤ) (v : Fin 5 → Bool), run [4, 3, 2, 1, 1] x v ≠ ∑ u, x u) :=
-- END SPEC
  by
    -- WHY: a constant input cannot see the repeated round: `run [4, 3, 2, 1, 1] (fun _ => 1)` is 32
    -- at every lane, the true sum. Only an input that tells lanes apart does. The one-hot input at
    -- lane 0, read at lane 0, misses the other bug: `run [4, 3, 2, 1]` gives lane 0 the sum over its
    -- subcube, which contains lane 0, so 1 = 1. Hence one input per bug.
    refine ⟨⟨fun _ => 1, fun _ => false, ?_⟩,
      ⟨fun u => if u = fun _ => false then 1 else 0, fun _ => false, ?_⟩⟩
    · decide
    · decide

end H193

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. After rounds `ts`, node `v` holds the sum over the nodes that differ from `v` only in the
    dimensions of `ts`: a subcube centred at `v`. One more round on a new dimension `t`, run first,
    doubles it: the old subcube plus its mirror image across `t`, which is the partner's subcube. So the
    invariant is "run = sum over the subcube", by induction on `ts` for every input (the round
    changes the input), and at the end the subcube is the whole cube.
H2. `subcube ts v := Finset.univ.filter fun u => ∀ j, j ∉ ts → u j = v j` (R1). The union and
    disjointness come from `by_cases` on bit `t` (R8) with `Function.update_self`/`update_of_ne`
    (R3, R12); the mirror sum is `Finset.sum_nbij' (flipAt t) (flipAt t)` (R18); the inductive step
    is `Finset.sum_add_distrib`, `sum_flip`, `← Finset.sum_union hdisj`, `← hcup` (R26, R27).
    With it, milestone 3's checkpoint after step 2 is
      ⊢ (∀ (j : Fin k), ¬j = t ∧ j ∉ ts → u j = v j) ↔ (∀ j ∉ ts, u j = v j) ∨ ∀ j ∉ ts, u j = flipAt t v j
    and run_allreduce's after R28 is `⊢ ∀ x ∈ Finset.univ, ∀ j ∉ ds, x j = v j`.
    For the bugs, at lane 0: the constant input `fun _ => 1` catches the missing round (16 ≠ 32)
    but not the repeated one (32 = 32); the input that is 1 at lane 0 and 0 elsewhere catches the
    repeated one (2 ≠ 1) but not the missing one (1 = 1: lane 0 lies in its own subcube).
H3. run_eq_sum_subcube:
      induction ts generalizing x v with
      | nil => have h : subcube [] v = {v} := by ext u; simp [subcube, funext_iff]
               rw [run, h, Finset.sum_singleton]
      | cons t ts ih =>
        rw [List.nodup_cons] at hnd; obtain ⟨ht, hnd⟩ := hnd
        obtain ⟨hcup, hdisj⟩ := subcube_cons ht v
        rw [run, ih hnd]; unfold step
        rw [Finset.sum_add_distrib, sum_flip, ← Finset.sum_union hdisj, ← hcup]
    run_allreduce: `have h : subcube ds v = Finset.univ := Finset.filter_true_of_mem fun u _ j hj =>
    absurd (hall j) hj`, then `rw [run_eq_sum_subcube ds hnd, h]`.
    offset_loop_bugs: `refine ⟨⟨fun _ => 1, fun _ => false, ?_⟩,
    ⟨fun u => if u = fun _ => false then 1 else 0, fun _ => false, ?_⟩⟩ <;> decide`.
-/
