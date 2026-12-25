/- H240 | Dijkstra on a weight matrix | 1.5-2 h | Vector, Option as a distance with ∞, minimum scan, greedy invariant, fun_induction, List.erase, induction on paths, grind [R27]
GOAL
  Dijkstra's algorithm finds the least distance from a start vertex `s` to every vertex of a directed graph with
  the vertices `0, …, n - 1`. The graph is a weight matrix `w`: `w u v = some c` is an edge from `u` to `v` of
  weight `c`, a natural number, and `w u v = none` is no edge. `Path w s v k` says that some path from `s` to `v`
  has total weight `k`. The result `dijkstra w s` is a vector of `n` distances, one per vertex; `none` is ∞.
  The algorithm keeps a list `todo` of unsettled vertices. Each round picks the one with the least finite distance
  (`pick`), settles it (removes it from `todo`), and relaxes its edges (`relax`: lowers the entry of `v` to
  `dist[u] + c` if that is less). It stops when no unsettled vertex has a finite distance.
  Prove for `dist := dijkstra w s`:
  (1) `dist[s]` is 0;
  (2) `dist[v] = some d` exactly when `d` is the least weight of a path from `s` to `v`;
  (3) `dist[v] = none` exactly when there is no path from `s` to `v`.
  You find the loop invariant yourself.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H240

-- BEGIN SPEC
/-- A directed graph on the vertices `0, …, n - 1`: `w u v = some c` is an edge `u → v` of weight `c`;
`none` is no edge. Weights are natural numbers, so none is negative. -/
abbrev Matrix (n : Nat) := Fin n → Fin n → Option Nat

/-- `Path w s v k`: some path from `s` to `v` has total weight `k`. -/
inductive Path {n : Nat} (w : Matrix n) (s : Fin n) : Fin n → Nat → Prop
  | nil : Path w s s 0
  | snoc {u v : Fin n} {k c : Nat} : Path w s u k → w u v = some c → Path w s v (k + c)

/-- `closer a b`: the distance `a` is strictly less than `b`, where `none` is ∞. -/
def closer : Option Nat → Option Nat → Bool
  | some a, some b => a < b
  | some _, none => true
  | none, _ => false

/-- One scan of the list: a vertex with the least finite distance, or `none` if all distances are ∞. -/
def pick {n : Nat} (dist : Vector (Option Nat) n) : List (Fin n) → Option (Fin n)
  | [] => none
  | v :: vs =>
    match pick dist vs with
    | none => if dist[v] = none then none else some v
    | some u => if closer dist[v] dist[u] then some v else some u

/-- Relax the edges out of `u`: lower every entry `v` to `dist[u] + c` if there is an edge `u → v` of
weight `c` and that is closer. -/
def relax {n : Nat} (w : Matrix n) (u : Fin n) (dist : Vector (Option Nat) n) :
    Vector (Option Nat) n :=
  Vector.ofFn fun v =>
    match dist[u], w u v with
    | some d, some c => if closer (some (d + c)) dist[v] then some (d + c) else dist[v]
    | _, _ => dist[v]

/-- `todo`: the vertices not settled yet. Each round settles the picked vertex and relaxes its edges. -/
def loop {n : Nat} (w : Matrix n) :
    Nat → List (Fin n) → Vector (Option Nat) n → Vector (Option Nat) n
  | 0, _, dist => dist
  | fuel + 1, todo, dist =>
    match pick dist todo with
    | none => dist
    | some u => loop w fuel (todo.erase u) (relax w u dist)

/-- At the start only `s` has a finite distance, and no vertex is settled. -/
def dijkstra {n : Nat} (w : Matrix n) (s : Fin n) : Vector (Option Nat) n :=
  loop w n (List.finRange n) ((Vector.replicate n none).set s (some 0))
-- END SPEC

/- SKELETON · pick_spec   (milestone 1: used in milestones 4 and 5)
  The scan returns a vertex of `todo` with the least finite distance, or finds that there is none.
  1. Induction along the scan: five cases                                           R1
     In cases 2–5 the scan of the rest `vs` is known: `hp : pick dist vs = …`.
     Put `hp` into `ih`; its `match` then turns into one of the two branches        R2
       Checkpoint (case 2): `ih : ∀ (v : Fin n), v ∈ vs → dist[v] = none`
  2. Case 1, the empty list                                                         simp
     Case 2, all distances are ∞: every member is `v` or in `vs`                    R8
  3. Case 3, only `v` has a finite distance: name it `a`; the other case
     contradicts `hv`                                                               R3, R9
     Answer the goal (still printed as `match some v with …`): `v` is a member,
     its distance is `a`, and it is the least                                       R7, R5, R8
  4. Case 4, `v` is closer than the pick `u` from `vs`: take `ih` apart             R4
     Name the distance of `v`, and evaluate the test `hc`; for `none` it is false   R3, R6
       Checkpoint: `hc : a < d`        answer the goal as in step 3                 R7, R5, R8
  5. Case 5, `u` stays the pick: `ih` has the answer for `vs`                       R4, R7, R5
       Checkpoint: `⊢ ∀ (v_1 : Fin n), v_1 ∈ v :: vs → ∀ (e : Nat), dist[v_1] = some e → d ≤ e`
     Only `v` itself is new. Name its distance, and evaluate `hc`                   R3, R6, R8
       Checkpoint: `hc : ¬a < d`
-/
-- MILESTONE (optional: change or delete)
theorem pick_spec {n : Nat} (dist : Vector (Option Nat) n) (todo : List (Fin n)) :
    match pick dist todo with
    | none => ∀ v ∈ todo, dist[v] = none
    | some u => u ∈ todo ∧ ∃ d, dist[u] = some d ∧ ∀ v ∈ todo, ∀ e, dist[v] = some e → d ≤ e := by
  fun_induction pick dist todo with
  | case1 => simp
  | case2 v vs hp hv ih =>
    simp only [hp] at ih
    grind
  | case3 v vs hp hv ih =>
    simp only [hp] at ih
    cases hd : dist[v] with
    | none => exact absurd hd hv
    | some a =>
      refine ⟨List.mem_cons_self, a, hd, ?_⟩
      grind
  | case4 v vs u hp hc ih =>
    simp only [hp] at ih
    obtain ⟨hu, d, hd, hmin⟩ := ih
    cases hv : dist[v] with
    | none => simp [hv, closer] at hc
    | some a =>
      simp only [hv, hd, closer, decide_eq_true_eq] at hc
      refine ⟨List.mem_cons_self, a, hv, ?_⟩
      grind
  | case5 v vs u hp hc ih =>
    simp only [hp] at ih
    obtain ⟨hu, d, hd, hmin⟩ := ih
    refine ⟨List.mem_cons_of_mem v hu, d, hd, ?_⟩
    cases hv : dist[v] with
    | none => grind
    | some a =>
      simp only [hv, hd, closer, decide_eq_true_eq] at hc
      grind

/- SKELETON · relax_spec   (milestone 2: used in milestone 4)
  All you need about `relax`, for one entry `v`: a new finite value is the old one or `d + c`; a finite entry stays
  finite and does not grow; and every edge `u → v` is relaxed afterwards.
  1. Evaluate the new entry: unfold `relax`, turn the indices into numbers, in `hd`
     too (`at hd ⊢`), and evaluate the entry of `Vector.ofFn`                       R10, R11
     Then put `hd : dist[↑u] = some d` into the goal                                `simp only [hd]`
       Checkpoint: the goal has no `relax` left. Each new entry is
       `match some d, w u v with | some d, some c => if closer (some (d + c)) dist[↑v] = true then … | …`
  2. Is there an edge? If so, is the old entry, now `dist[↑v]`, finite? Name both   R3
     Two of the three cases contain `closer`: evaluate it with `simp only [closer]`.
     `grind` can read the `decide (…) = true` that this leaves                      R6
     Each case is closed by                                                         R8
-/
-- MILESTONE (optional: change or delete)
theorem relax_spec {n : Nat} (w : Matrix n) (u : Fin n) (dist : Vector (Option Nat) n) (d : Nat)
    (hd : dist[u] = some d) (v : Fin n) :
    (∀ e, (relax w u dist)[v] = some e → dist[v] = some e ∨ ∃ c, w u v = some c ∧ e = d + c) ∧
    (∀ e, dist[v] = some e → ∃ e', (relax w u dist)[v] = some e' ∧ e' ≤ e) ∧
    (∀ c, w u v = some c → ∃ e', (relax w u dist)[v] = some e' ∧ e' ≤ d + c) := by
  simp only [relax, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hd ⊢
  simp only [hd]
  cases hw : w u v with
  | none => grind
  | some c =>
    cases hv : dist[v.val] with
    | none => simp only [closer]; grind
    | some a => simp only [closer]; grind

/- SKELETON · Inv   (milestone 3: the loop invariant, for you to find)
  `todo` holds the unsettled vertices. `Inv w s todo dist` says what holds before every round. Read off what you
  need from the end of the run, where every vertex in `todo` has distance ∞, and from the next round:
  1. the source: its entry never changes;
  2. every finite entry is honest: it comes from something real in the graph;
  3. every settled vertex (`u ∉ todo`) has a finite entry `d`, and
       a. compared with the finite entries of the unsettled vertices, `d` is … (the greedy choice);
       b. its edges have been relaxed, so along each edge `u → v` the entry of `v` is … .
  Do not put "the entry of a settled vertex is the least path weight" into `Inv`: it follows at the end.
-/
-- MILESTONE (optional: change or delete; step and loop_spec use Inv)
def Inv {n : Nat} (w : Matrix n) (s : Fin n) (todo : List (Fin n)) (dist : Vector (Option Nat) n) : Prop :=
  dist[s] = some 0 ∧
  (∀ (v : Fin n) d, dist[v] = some d → Path w s v d) ∧
  (∀ u : Fin n, u ∉ todo → ∃ d, dist[u] = some d ∧
    (∀ v ∈ todo, ∀ e, dist[v] = some e → d ≤ e) ∧
    (∀ v c, w u v = some c → ∃ e, dist[v] = some e ∧ e ≤ d + c))

/- SKELETON · step   (milestone 4: used in milestone 5)
  One round keeps the invariant. Call the distance of the picked vertex `d`.
  1. Milestone 1 for `dist` and `todo`, with `hp` put in; take it apart             R2, R4
       Checkpoint: `hu : u ∈ todo`, `hd : dist[u] = some d`,
       `hmin : ∀ (v : Fin n), v ∈ todo → ∀ (e : Nat), dist[v] = some e → d ≤ e`
     Take `hi` apart, and get milestone 2 for every entry:                          R4
       `hrelax := relax_spec w u dist d hd`
  2. Two facts about the new entries, stated once for every `v` and `e`:            R12
       keep: an old entry `e ≤ d` is still `some e`. The new value is `d + c` only
             if it is lower, and `d + c ≥ d`                                        R13, R8
       big:  the new finite entries of the vertices in `todo.erase u` are ≥ `d`     R14, R8
     Both use that no weight is negative, and this is the only place that does.
  3. The source: `keep`, since `0 ≤ d`.
     Honest entries: is the entry old, or is it `d + c`?                            R13, R17, R18
  4. A vertex `x ∉ todo.erase u`: is it `u`?                                        R15
       Yes: it has `d` by `keep`; then `big`, and the third part of `hrelax`        R13
       No: then `x ∉ todo`, so `x` was settled before, with a distance `dx`         R16, R4
           Checkpoint: `hdd : dx ≤ d`     by the greedy part of `Inv` for `u`
           its entry: `keep`. The greedy part: `hdd`, then `big`                    R19
           the edge part: the old one, and the entry of `v` did not grow            R4, R13, R19
-/
-- MILESTONE (optional: change or delete)
theorem step {n : Nat} (w : Matrix n) (s : Fin n) (todo : List (Fin n)) (dist : Vector (Option Nat) n)
    (hi : Inv w s todo dist) (u : Fin n) (hp : pick dist todo = some u) :
    Inv w s (todo.erase u) (relax w u dist) := by
  have hpick := pick_spec dist todo
  simp only [hp] at hpick
  obtain ⟨hu, d, hd, hmin⟩ := hpick
  obtain ⟨hs, hpath, hset⟩ := hi
  have hrelax := relax_spec w u dist d hd
  -- WHY: both facts need `d ≤ d + c`. With a negative weight, a settled entry could still go down.
  have keep : ∀ (v : Fin n) e, dist[v] = some e → e ≤ d → (relax w u dist)[v] = some e := by
    intro v e hv he
    obtain ⟨e', h1, h2⟩ := (hrelax v).2.1 e hv
    grind
  have big : ∀ v ∈ todo.erase u, ∀ e, (relax w u dist)[v] = some e → d ≤ e := by
    intro v hv e he
    have hv' := List.mem_of_mem_erase hv
    grind
  refine ⟨keep s 0 hs (Nat.zero_le d), ?_, ?_⟩
  · intro v e he
    rcases (hrelax v).1 e he with h | ⟨c, hc, rfl⟩
    · exact hpath v e h
    · exact .snoc (hpath u d hd) hc
  · intro x hx
    by_cases hxu : x = u
    · subst hxu
      exact ⟨d, keep x d hd (Nat.le_refl d), big, fun v => (hrelax v).2.2⟩
    · rw [List.mem_erase_of_ne hxu] at hx
      obtain ⟨dx, hdx, hle, hrel⟩ := hset x hx
      have hdd : dx ≤ d := hle u hu d hd
      refine ⟨dx, keep x dx hdx hdd, fun v hv e he => Nat.le_trans hdd (big v hv e he), ?_⟩
      intro v c hc
      obtain ⟨e, he, hec⟩ := hrel v c hc
      obtain ⟨e', he', hle'⟩ := (hrelax v).2.1 e he
      exact ⟨e', he', by omega⟩

/- SKELETON · loop_spec   (milestone 5: used in all three theorems)
  When the loop stops, the invariant holds for some list `todo'` of unsettled vertices, all with distance ∞.
  1. Induction along the loop: three cases, one per way through one round.
     Mind the order of the names: `fuel todo dist` come first                       R1
     Now `grind` with milestones 1 and 4 by name closes all three cases             R8
     Steps 2–4 do the same by hand.
  2. Case 1, no fuel: `hf` says that `todo` is empty                                R5, R8
  3. Case 2, nothing to pick: milestone 1, with `hp` put in, is the claim           R2, R5
  4. Case 3, `u` was picked: `ih`, with milestone 4 for its first premise           R20
       Checkpoint: `⊢ (todo.erase u).length ≤ fuel`
     It is one shorter, because `u ∈ todo` (milestone 1)                            R2, R21, R19
-/
-- MILESTONE (optional: change or delete)
theorem loop_spec {n : Nat} (w : Matrix n) (s : Fin n) (fuel : Nat) (todo : List (Fin n))
    (dist : Vector (Option Nat) n) (hi : Inv w s todo dist) (hf : todo.length ≤ fuel) :
    ∃ todo', Inv w s todo' (loop w fuel todo dist) ∧
      ∀ v ∈ todo', (loop w fuel todo dist)[v] = none := by
  fun_induction loop w fuel todo dist with
  | case1 todo dist => exact ⟨todo, hi, by grind⟩
  | case2 fuel todo dist hp =>
    have hpick := pick_spec dist todo
    simp only [hp] at hpick
    exact ⟨todo, hi, hpick⟩
  | case3 fuel todo dist u hp ih =>
    have hpick := pick_spec dist todo
    simp only [hp] at hpick
    apply ih (step w s todo dist hi u hp)
    rw [List.length_erase_of_mem hpick.1]
    omega

/-- The invariant at the start, carried through the loop. -/
theorem dijkstra_inv {n : Nat} (w : Matrix n) (s : Fin n) :
    ∃ todo, Inv w s todo (dijkstra w s) ∧ ∀ v ∈ todo, (dijkstra w s)[v] = none := by
  have h0 : ∀ v : Fin n, ((Vector.replicate n (none : Option Nat)).set s (some 0))[v] =
      if s = v then some 0 else none := by
    intro v
    simp only [Fin.getElem_fin, Vector.getElem_set, Vector.getElem_replicate, Fin.ext_iff]
  apply loop_spec
  · refine ⟨by simp, ?_, ?_⟩
    · intro v d hd
      rw [h0] at hd
      split at hd
      · next h =>
        cases hd
        subst h
        exact .nil
      · cases hd
    · intro u hu
      exact absurd (List.mem_finRange u) hu
  · simp

/- SKELETON · dijkstra_src
  A lemma of your own comes first, for all three theorems:
    `dijkstra_inv`: `∃ todo, Inv w s todo (dijkstra w s) ∧ ∀ v ∈ todo, (dijkstra w s)[v] = none`
  1. A fact `h0` about the start vector: its entry at `v` is
     `if s = v then some 0 else none`                                               R12, R10, R22
  2. Apply milestone 5. Two goals: `Inv` at the start, and the fuel                 R20
       fuel: the length of `List.finRange n`                                        R23
     `Inv` at the start: one goal per part                                          R5
       source: `simp`
       honest: rewrite the entry with h0, one case per branch. `some 0 = some d`
       makes `d` the number 0, and `none = some d` is impossible                    R24, R26, R15, R18
       settled: there is no settled vertex, since every vertex is in the list       R23, R9
  The theorem is the first part of `Inv` in `dijkstra_inv`                          R4
-/
-- BEGIN SPEC
theorem dijkstra_src {n : Nat} (w : Matrix n) (s : Fin n) : (dijkstra w s)[s] = some 0 :=
-- END SPEC
  by
    obtain ⟨_, ⟨hs, _, _⟩, _⟩ := dijkstra_inv w s
    exact hs

/-- No path is shorter than the result: follow the path, one relaxed edge at a time. -/
theorem dijkstra_bound {n : Nat} (w : Matrix n) (s v : Fin n) (k : Nat) (p : Path w s v k) :
    ∃ d, (dijkstra w s)[v] = some d ∧ d ≤ k := by
  obtain ⟨todo, ⟨hs, _, hset⟩, hnone⟩ := dijkstra_inv w s
  induction p with
  | nil => exact ⟨0, hs, Nat.le_refl 0⟩
  | @snoc u v k c _ hc ih =>
    obtain ⟨d, hd, hdk⟩ := ih
    have hu : u ∉ todo := by
      intro hu
      rw [hnone u hu] at hd
      cases hd
    obtain ⟨d', hd', _, hrel⟩ := hset u hu
    rw [hd] at hd'
    cases hd'
    obtain ⟨e, he, hec⟩ := hrel v c hc
    exact ⟨e, he, by omega⟩

/- SKELETON · dijkstra_least
  A lemma of your own comes first, also for the next theorem:
    `dijkstra_bound`: `Path w s v k → ∃ d, (dijkstra w s)[v] = some d ∧ d ≤ k`
  1. `dijkstra_inv`, taken apart; then induction on the path                        R4, R25
  2. The path `nil`: the source part of `Inv`                                       R5
  3. The path `snoc`, from `s` to `u` and over the edge `u → v`: `ih` gives `d`     R4
       Checkpoint: `hd : (dijkstra w s)[u] = some d`, `hdk : d ≤ k`
     `u` is not in `todo`: there every entry is `none`                              R12, R26
     So `u` is settled. Its distance from `Inv` is the same `d`                     R4, R26
     Its edges are relaxed; add up                                                  R13, R19
  The theorem, with `dijkstra_inv` taken apart:
  4. Two directions                                                                 R27
  5. →: `d` is honest, which gives the path. For the bound, take a path of weight
     `k`; `dijkstra_bound` gives an entry `≤ k`, and that entry is `d`              R5, R13, R26
  6. ←: `dijkstra_bound` gives an entry `e ≤ d`; it is honest, so `d ≤ e`           R27, R13
       Checkpoint: after `rw [he]`, `⊢ some e = some d`                             R28
-/
-- BEGIN SPEC
theorem dijkstra_least {n : Nat} (w : Matrix n) (s v : Fin n) (d : Nat) :
    (dijkstra w s)[v] = some d ↔ Path w s v d ∧ ∀ k, Path w s v k → d ≤ k :=
-- END SPEC
  by
    obtain ⟨_, ⟨_, hpath, _⟩, _⟩ := dijkstra_inv w s
    constructor
    · intro hd
      refine ⟨hpath v d hd, fun k p => ?_⟩
      obtain ⟨e, he, hek⟩ := dijkstra_bound w s v k p
      rw [hd] at he
      cases he
      exact hek
    · intro ⟨p, hmin⟩
      obtain ⟨e, he, hed⟩ := dijkstra_bound w s v d p
      have hde := hmin e (hpath v e he)
      rw [he]
      rw [Nat.le_antisymm hed hde]

/- SKELETON · dijkstra_unreachable
  1. Two directions                                                                 R27
  2. →: a path would give a finite entry, by `dijkstra_bound`                       R13, R26
  3. ←: name the entry. For `some d`, the entry is honest, so there is a path      R4, R3, R9
-/
-- BEGIN SPEC
theorem dijkstra_unreachable {n : Nat} (w : Matrix n) (s v : Fin n) :
    (dijkstra w s)[v] = none ↔ ∀ k, ¬ Path w s v k :=
-- END SPEC
  by
    constructor
    · intro hv k p
      obtain ⟨e, he, _⟩ := dijkstra_bound w s v k p
      rw [hv] at he
      cases he
    · intro h
      obtain ⟨_, ⟨_, hpath, _⟩, _⟩ := dijkstra_inv w s
      cases hv : (dijkstra w s)[v] with
      | none => rfl
      | some d => exact absurd (hpath v d hv) (h d)

end H240

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at the picked vertex `u` with distance `d`. Every unsettled finite entry is ≥ `d`, and relaxing writes
    only values `d + c ≥ d`. So no entry that is ≤ `d` ever changes again. This works only if all settled entries
    are ≤ `d` too: that comparison has to be in `Inv`. At the end every unsettled entry is ∞, so every vertex with a
    finite entry is settled, and its edges are relaxed. Then follow any path from `s`, one edge at a time.
H2. Milestones 1 and 5: `fun_induction` (R1), and `simp only [hp] at …` in each case (R2). For milestone 5,
    `<;> grind [pick_spec, step]` after the `fun_induction` is enough (R8). Milestone 2: one `simp only … at hd ⊢`
    with `relax` and the lemmas of R10 and R11, then `simp only [hd]`, `cases` on the edge and on the old entry (R3),
    `simp only [closer]` (R6), `grind` (R8).
    Milestone 4: prove `keep` and `big` first (R12); each is one line with milestone 2 and `grind`. The third part
    of `Inv` says for `u ∉ todo`: `dist[u] = some d` for a `d` that is ≤ every finite entry in `todo`, and for each
    edge `u → v` of weight `c`, `v` has a finite entry `≤ d + c`. Theorems: `dijkstra_inv`, then `dijkstra_bound`
    by induction on the path (R25).
H3. The invariant:
      `dist[s] = some 0 ∧ (∀ (v : Fin n) d, dist[v] = some d → Path w s v d) ∧
       (∀ u : Fin n, u ∉ todo → ∃ d, dist[u] = some d ∧ (∀ v ∈ todo, ∀ e, dist[v] = some e → d ≤ e) ∧
         (∀ v c, w u v = some c → ∃ e, dist[v] = some e ∧ e ≤ d + c))`
    `keep : ∀ (v : Fin n) e, dist[v] = some e → e ≤ d → (relax w u dist)[v] = some e`: `intro v e hv he`,
    `obtain ⟨e', h1, h2⟩ := (hrelax v).2.1 e hv`, `grind`.
-/
