# Dafny 22 · Robot planning and supervisory control

Catalog section for `dafny/medium|hard/22_robot_planning_and_supervisory_control/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E141, E142, M263)

- **Grid model, word for word in every grid problem.** Use `datatype Cell = Cell(r: int, c: int)` (row r, column c, any integers) with the comment `// A grid cell: row r, column c.` Use `predicate Adj4(a: Cell, b: Cell)` with the comment `// 4-connectivity: b is one step from a along a grid axis.`, and copy its two-disjunct body exactly from E141/M263. `Adj4` is not ghost, so code may call it.
- **Bounds and occupancy.** When the grid is given as `h, w: nat`, bounds are `predicate InGrid(x: Cell, h: nat, w: nat) { 0 <= x.r < h && 0 <= x.c < w }`. When the grid is an `occ: array2<bool>` (true = occupied), use `ghost predicate Free(occ: array2<bool>, x: Cell) reads occ { 0 <= x.r < occ.Length0 && 0 <= x.c < occ.Length1 && !occ[x.r, x.c] }`. `Free` puts its bounds inline and does not call `InGrid`. Keep `Free` ghost: code reads `occ` itself, and the cheatsheet says so.
- **M263 does not match the catalog.** The catalog entry still says `CheckPath` / `ValidPath(occ, p, s, g)`. The built problem is instead `method SafePrefix(occ, p) returns (k: nat)`, the longest safe prefix. Its four ensures are: `k <= |p|`; every `p[i]` with i < k is Free; `forall i :: 0 <= i < k - 1 ==> Adj4(p[i], p[i + 1])`; and `k < |p| ==> !Free(occ, p[k]) || (0 < k && !Adj4(p[k - 1], p[k]))`. There is no `ValidPath` in the topic. A later problem that needs path validity (M265's `Walk`, M266, H151) restates "consecutive cells are Adj4" in that index form, `forall i :: 0 <= i < |p| - 1 ==> Adj4(p[i], p[i + 1])`. Update the M263 catalog entry.
- **Shield.** The shape is a function, not a method: `Shield(safe: seq<bool>, a: nat, fallback: nat): nat` (E142). Actions are indices into a safe-set `seq<bool>`. Minimal interference is stated as `safe[a] ==> Shield(…) == a`. H152 extends this text and keeps the name `Shield`.
- **Dynamics.** Use frozen step functions plus a frozen fold over an event or input `seq`, as the catalog's Modeling rules say. None was built in the pilot, so the first writer of M268 or M269 fixes the fold's name and records it here.
- **Files.** Use the four files. The header line is `// ID | Title | time | tag, tag, …, robotics`, then `GOAL`, `GUIDE` (lists the entries), `SKELETON · <Name>`, `BEGIN SPEC` … `END SPEC`, and HINTS H1–H3 below the spoiler rule. Only core Dafny 4.11: no imports, no Std, and each problem defines its own Option. The spec region is self-contained, with each shared definition (and its one-line comment) repeated verbatim, and no problem ID appears in it.
- **Guide and cheatsheet layout.** The guide has `module <ID>Guide { … }` with a "guide's own objects" block, then Part R (one construct each, toggle line `// ◀ Rk`, probes `// ? …`), then Part W (combinations). The cheatsheet has these sections:
  - Assumed / New here
  - "The domain in one paragraph". This paragraph names which definitions are word for word from earlier problems, and what is not modelled.
  - How to read an entry
  - Reading the verifier output (a table with the exact Dafny messages)
  - `## Part 1 · \`Name\``, with `###` subsections
  - Traps
  - `## Cheatsheet`
- **Guide placeholder objects.** Never use `Cell`, `occ`, `Adj4` or `Free` in a guide. The pilot's substitutes:
  - E141: `Pt(x, y)` / `InBox` / `DiagAdj` (diagonal moves) in place of the cell, grid and 4-adjacency.
  - M263: height map `h: array2<int>`, `Pos(x, y)`, ghost `Below(h, q, cap)` reads h (stands in for `Free`), and ordinary `Gentle(a, b)` (stands in for `Adj4`).
  - E142: a speed governor `limit[g]` in place of the safe set.
  - Later problems: keep this split (ghost-with-reads stand-in vs. callable stand-in) and pick objects that are not grid cells.
- **SKELETON style.** Write numbered steps, each ending with the entry tags (`R2, W1`). Then a "Checkpoints." paragraph. Each checkpoint names one removed piece and gives the exact Dafny message plus where it lands (line, or related location the matching ensures). End with "Try a checkpoint on a copy of this file: tools/check-file <copy>." The learner confirmed all 7 M263 checkpoints on a real verifier run. Keep every checkpoint backed by a real run.
- **Measured facts** (Dafny 4.11):
  - The "every element/pair before i" invariant (pair form `forall j :: 0 <= j < i - 1 ==> P(s[j], s[j + 1])`) plus an early `return i` closes first-bad-index specs with no proof step. Z3 matches the new pair (i-1, i) by itself.
  - Reading an `array2` with no bounds test gives two errors: "index 0 out of range" and "index 1 out of range".
  - A dropped invariant is reported once per failing ensures, at ONE return path. Which path changes: with one invariant dropped it shows at the first `return i`; with both dropped, both errors show at `return |p|`. State both cases whenever a checkpoint depends on this.
  - A missing early-return test gives "invariant could not be proved to be maintained".
  - `if !Free(..) { return i; }` gives "return statement is not allowed in this context (because it is guarded by a specification-only expression)" plus "assignment to non-ghost variable…".
  - A set comprehension must range over a literal of candidates (`y in {…} && InGrid(y, h, w)`). The unbounded form is rejected as "must be finite".
  - Dropping the filter adds a no-trigger warning.
  - `|comprehension|` is unknown without a lemma.
- **The bounds-test toggle.** `guide_sync.py` has no row kind for the two array2 index messages, so a bounds test cannot be a `// ◀` toggle. Show it with before/after `// ?` probes, and put the error text in the SKELETON checkpoints.
- **What the learner flagged.** Nothing misleading. Write invariants in index form (`forall j :: 0 <= j < i ==> …`), never `p[..i]` slices, and say once in the cheatsheet why: they then match the index-form ensures with k replaced by i. Keep the medium a close extension of W1 plus one R entry, which gave about 6-8 minutes and 1 verifier run. Hard problems must not exceed the 40-run limit.
- **Catalog traps to state wherever they occur** (all probed):
  - a nat local inferred as int;
  - untyped `t` in `forall c, t` over `set<(Cell, nat)>` becomes int;
  - negating a nat;
  - unbounded datatype comprehension;
  - an inline `exists` over arithmetic has no trigger, so wrap it in a named ghost predicate.

I made no edits. The two lines that are not settled yet are the catalog mismatch for M263 (`SafePrefix` was built, the catalog still says `CheckPath` / `ValidPath`) and the dynamics fold name, which the first writer of M268 or M269 has to set.


**Scope:** Dafny topic 22 is about the safety of robot planners and supervisors over discrete integer models: grid and graph planners (path validity, configuration-space inflation, heuristics, RRT, MAPF), task-plan checking (STRIPS), runtime assurance (shields, simplex monitors, watchdogs, safety games), sound over-approximation (interval reachability, ReLU policy bounds), and the mapping and middleware pieces a planner trusts (log-odds grids, voxel filtering, ROS 2 KEEP_LAST queues, timestamp pairing). Simulation belongs to Dafny topic 23: simulator kernels, discrete-event scheduling, deterministic replay, integrators, AABB overlap and tunneling collision all go there. Here, simulation appears only as frozen discrete-time plant step functions that a safety claim is stated over (watchdog travel, simplex plant, reachability tube). Other boundaries: generic BFS, Dijkstra and walk lemmas on adjacency lists are 06; the generic greatest-fixpoint characterization of safety is 09 H063; protocol state machines are 11 and 12; schedulers are 20; continuous ODEs, liveness and probabilistic completeness are Lean.

**Libraries and features:** Only the core Dafny 4.11.0 language. Std is not available under the checker's flags, so each problem defines its own Option. Features used: datatypes and match, tuples, set/map/seq with comprehensions over literal candidates, array2<bool>/array2<int>, function-typed parameters (Cell -> nat) and lambdas, ghost predicates with forall-n semantics, {:induction false}, recursive lemmas, :| witnesses, `while true` with decreases |W|, break, and set-cardinality helper lemmas. Integers only: no real, no floats, no bv.

**Modeling rules** (every problem in this topic states these):

- Discrete time only. Time is an integer tick counter. Every dynamics, monitor or plant step is a frozen step function plus a frozen fold (Run/Iter/Traj/Grow) over an input or event sequence. No ODEs, no real, no floats, no trigonometry. Every motion is along a grid axis (a heading would be a 90-degree step).
- Geometry is over Z and 2-D. Voxel keys are the only 3-D object. Grid cells are `datatype Cell(r: int, c: int)`. Occupancy is array2<bool> with true = occupied. Free, Adj4 (4-connectivity) and ValidPath(occ, p, s, g) use the same frozen text in every problem that needs them (ValidPath appears only in occupancy_path_checker; Adj4 also in grid_four_neighbors and manhattan_heuristic_admissible).
- Collision semantics (RRT only). Hits(p, q, b) means some lattice point of the axis-aligned integer segment pq lies in the closed integer box b. SweptHits and its equivalence lemma are given in the spec, already proved (GPU-style rule). Exact box-overlap tests and tunneling are Dafny 23's lesson, not this topic's.
- Planner specs state safety of the output (valid, collision-free, in goal) and rule out a trivial 'return None' in one of two ways: a None certificate (no valid path exists), or a frozen functional model of the planner (RRT's Grow fold) that None must agree with. No planner in this topic claims optimality. Sampling planners claim no completeness or optimality; their random samples are an input sequence.
- Supervisory control: the recoverable or safe set is defined semantically (a ghost forall-n predicate, or the largest controlled invariant). The compiled monitor is proved equal to it or sound for it. A shield must interfere minimally: its output equals the agent's action whenever that action is safe. A shield used inside a lemma is a function, not a method.
- Exact operators only. Safety games are over finite state and action sets with set-valued (adversarial) successors. No probabilities, no sampled estimates.
- Multi-agent time uses wait-at-goal semantics: Pos(p, t) := if t < |p| then p[t] else p[|p|-1]. Conflicts are vertex or swap (edge) conflicts quantified over all t: nat (infinite horizon), never over a fixed horizon.
- Interval arithmetic uses closed integer intervals I(lo, hi) with a sign-split Scale(c, b). Specs claim soundness (containment) only, never tightness.
- Real standards are reduced to named subsets frozen in the GOAL. ROS 2 QoS: history KEEP_LAST(depth d >= 1), one publisher, one subscription, no loss besides history overwrite; reliability and durability are not modelled. Timestamp sync: greedy tolerance pairing of two sorted streams, not message_filters ApproximateTime. STRIPS: set-based facts, delete-before-add as in PDDL.
- Each problem file is self-contained: shared definitions are repeated verbatim inside its spec region. No problem ID appears in a spec region.
- Hard problems whose invariant the learner designs (mapf_reservation_table's TableInv) follow BUILD_SPEC 3.7: the obligations are frozen, the invariant is a hole, and a frozen InitInv obligation rules out Inv = false.
- Dafny traps to state in cheatsheets (all probed): (1) `var cur := k` with k: nat gives an int local, so add `0 <= cur` or declare `cur: nat`. (2) Untyped bound variables in `forall c, t` over a set<(Cell, nat)> are int, so annotate `t: nat`. (3) Negating a nat (`-A` with `const A: nat`, `-step` with `step: nat`, `vs[k] - 1` in a seq<nat>) violates nat: use int constants, `-(step as int)`, or write `vs[k+1] + 1 == vs[k]`. (4) An unbounded set comprehension over a datatype is rejected; comprehend over a literal of candidates instead. (5) An inline `exists kp, kq ::` over arithmetic has no trigger (an error under warnings-as-errors); wrap the body in a named ghost predicate.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E141 | Grid neighbours, 4-connected | easy | 2-3 min |  |
| E142 | A safe-RL shield | easy | 1-2 min |  |
| M263 | Occupancy-grid path checker | medium | 6-10 min |  |
| M264 | Configuration space of a square robot | medium | 15-20 min |  |
| M265 | Manhattan heuristic is admissible on a 4-grid | medium | 6-10 min |  |
| M266 | First conflict between two agents' plans | medium | 12-18 min |  |
| M267 | STRIPS plan validator | medium | 10-15 min |  |
| M268 | A heartbeat watchdog bounds unsupervised travel | medium | 8-12 min |  |
| M269 | Simplex monitor: recoverable set by braking | medium | 15-20 min |  |
| M270 | Interval reachability for a 2-D integer linear plant | medium | 12-18 min |  |
| M271 | ReLU policy output stays within actuator limits | medium | 12-18 min |  |
| M272 | Clamped log-odds occupancy updates | medium | 8-12 min |  |
| M273 | Voxel-grid downsampling | medium | 12-18 min |  |
| M274 | ROS 2 KEEP_LAST(depth) subscription queue | medium | 15-20 min |  |
| H150 | RRT whose every edge is collision-free | hard | 45-90 min |  |
| H151 | Prioritized MAPF with an exact reservation table | hard | 60-120 min |  |
| H152 | Solve a safety game, then shield an agent | hard | 40-75 min |  |
| H153 | Sensor timestamp pairing: valid, injective, maximal | hard | 30-60 min |  |
| H154 | Integer trapezoidal velocity profile that stops at the goal | hard | 45-90 min |  |

#### E141 · Grid neighbours, 4-connected

`grid_four_neighbors` · easy · 2-3 min

- **Spec:** Over `datatype Cell = Cell(r: int, c: int)` with frozen `InGrid(x, h, w) := 0 <= x.r < h && 0 <= x.c < w` and `Adj4(a, b)` (same row and columns differ by 1, or same column and rows differ by 1), write `function Neighbors(x: Cell, h: nat, w: nat): set<Cell>` whose frozen ensures is `forall y :: y in Neighbors(x, h, w) <==> InGrid(y, h, w) && Adj4(x, y)`.
- **Constructs:** set comprehension over a set literal of candidates, function ensures
- **Notes:** p14_easy.dfy verifies the literal-candidates comprehension. Trap (p24, re-run at 10M): `set y: Cell | InGrid(y,h,w) && Adj4(x,y)` is rejected as possibly infinite, and the cheatsheet explains why the candidates are listed. This problem introduces Cell/InGrid/Adj4 for the grid problems.

#### E142 · A safe-RL shield

`action_shield` · easy · 1-2 min

- **Spec:** Actions are indices into `safe: seq<bool>`, the safe set for the current state. Write `function Shield(safe: seq<bool>, a: nat, fallback: nat): nat` with requires `a < |safe| && fallback < |safe| && safe[fallback]` and frozen ensures `Shield(safe, a, fallback) < |safe| && safe[Shield(safe, a, fallback)]` and `safe[a] ==> Shield(safe, a, fallback) == a` (minimal interference).
- **Constructs:** function requires/ensures, if-then-else expression
- **Notes:** The second ensures rules out 'always return fallback'. This is the one-step shield of shielded RL (Alshiekh et al.). safety_game_shield computes the safe set this shield needs and generalizes the fallback to an action search.

#### M263 · Occupancy-grid path checker

`occupancy_path_checker` · medium · 6-10 min

- **Spec:** Over `occ: array2<bool>` (true = occupied), frozen `Free(occ, x)` (in bounds and not occupied), `Adj4`, and `ghost predicate ValidPath(occ, p, s, g) := |p| >= 1 && p[0] == s && p[|p|-1] == g && every p[i] is Free && consecutive cells are Adj4`. Write `method CheckPath(occ: array2<bool>, p: seq<Cell>, s: Cell, g: Cell) returns (ok: bool)` with `ensures ok <==> ValidPath(occ, p, s, g)`.
- **Constructs:** array2 indexing with bounds guards, a loop with two prefix invariants (free cells, adjacent pairs), early return, reads clause on a ghost predicate
- **Notes:** p15_pathcheck.dfy: about 15 lines verify. The iff rules out constant answers. This problem fixes the frozen ValidPath text (grid planning itself is covered by 06/H040, M070 and E093). It is the plan validator that a supervisor runs before executing a plan.

#### M264 · Configuration space of a square robot

`cspace_footprint_inflation` · medium · 15-20 min

- **Spec:** A k x k robot footprint has its top-left cell at configuration (r, c). Frozen `FootFree(occ, k, r, c)` says the footprint lies inside the map and all k*k cells are unoccupied. Write `method Inflate(occ: array2<bool>, k: nat) returns (cf: array2<bool>)` with requires `1 <= k <= occ.Length0 && k <= occ.Length1` and ensures `fresh(cf)`, `cf.Length0 == occ.Length0 - k + 1 && cf.Length1 == occ.Length1 - k + 1`, and `forall r, c :: 0 <= r < cf.Length0 && 0 <= c < cf.Length1 ==> (cf[r, c] <==> FootFree(occ, k, r, c))`. True in cf means the configuration is free, so a point-robot planner on cf plans for the footprint.
- **Constructs:** new array2, four nested loops with quantified row/column/footprint invariants, break out of an inner scan
- **Notes:** p16b_inflate.dfy verifies. Trap (p16): `while i < r + k && ok`, which increments only when ok, fails termination, so the hints steer to break or an unconditional increment. The lesson is the configuration-space (Minkowski) view of obstacles; no other problem teaches it. A helper function for the footprint scan is allowed.

#### M265 · Manhattan heuristic is admissible on a 4-grid

`manhattan_heuristic_admissible` · medium · 6-10 min

- **Spec:** Setting: 4-connected walks (`Walk(p)`: |p| >= 1 and consecutive cells Adj4), a per-cell traversal cost `cost: Cell -> nat` with `forall z :: cost(z) >= 1`, front-recursive `Cost(cost, p)` (the sum of the costs of the cells entered, so p[0] is excluded), and the Manhattan heuristic `H(x, g)`. One-step consistency is given as a frozen proved lemma. Prove `lemma {:induction false} Admissible(cost, p, g)`: `Walk(p) && p[|p|-1] == g ==> H(p[0], g) <= Cost(cost, p)`. Then prove `lemma NotAdmissible8()`: with 8-connected unit-cost moves (`Adj8`, cost |p| - 1), some walk to g has `H(p[0], g) > |p| - 1`.
- **Constructs:** function-typed parameter, {:induction false} recursion on p[1..] combined with a one-step lemma, existential counterexample
- **Notes:** Retimed from 10-15: the solution is one recursive call, one lemma call and a two-cell witness. p18_manhattan.dfy: Consistent verifies EMPTY, so it is frozen context, not a hole. The empty Admissible fails. Witness [Cell(0,0), Cell(1,1)]. The A* hard it once led to was removed as a near-duplicate of 06/H045; A* reduced costs is a listed gap in dafny.md. It differs from 06 by the heuristic and the grid metric.

#### M266 · First conflict between two agents' plans

`mapf_first_conflict` · medium · 12-18 min

- **Spec:** Timed paths `seq<Cell>` use wait-at-goal semantics `Pos(p, t) := if t < |p| then p[t] else p[|p|-1]`. Frozen `ConflictAt(a, b, t)` is a vertex conflict `Pos(a, t) == Pos(b, t)` or a swap conflict `Pos(a, t) == Pos(b, t + 1) && Pos(a, t + 1) == Pos(b, t)`. Write `method FirstConflict(a, b) returns (t: int)` (both nonempty) with ensures `t >= -1`, `t == -1 ==> forall u: nat :: !ConflictAt(a, b, u)`, and `t >= 0 ==> ConflictAt(a, b, t) && forall u: nat :: u < t ==> !ConflictAt(a, b, u)`.
- **Constructs:** loop up to the horizon max(|a|, |b|) with a no-conflict-so-far invariant, a forall statement reducing every u >= horizon to horizon - 1, nat-quantified postconditions
- **Notes:** p06_conflict.dfy verifies. p06b.dfy: without the post-loop horizon forall, the -1 postcondition fails, so the infinite-horizon argument is the necessary step and the lesson. This is CBS's conflict check and the warm-up for mapf_reservation_table. Trap: quantify u: nat explicitly.

#### M267 · STRIPS plan validator

`strips_plan_checker` · medium · 10-15 min

- **Spec:** Frozen `type Fact = nat`, `datatype Action = Action(pre: set<Fact>, add: set<Fact>, del: set<Fact>)`, `Apply(s, a) := (s - a.del) + a.add` (delete then add, as in PDDL), and recursive `Executable(s, plan)`, `Final(s, plan)` and `Valid(s, plan, goal)` (executable and goal <= Final). Write `method Check(s0, plan, goal) returns (ok: bool, bad: int)` ensuring `ok <==> Valid(s0, plan, goal)` plus a diagnostic: if !ok and bad >= 0, then bad < |plan|, Executable(s0, plan[..bad]) and !(plan[bad].pre <= Final(s0, plan[..bad])); if !ok and bad == -1, then Executable(s0, plan) and !(goal <= Final(s0, plan)); and !ok ==> bad >= -1.
- **Constructs:** set difference/union/subset, a loop with a 'remaining validity' invariant (Valid(s0, plan, goal) <==> Valid(s, plan[i..], goal)), prefix slices with Final(s0, plan[..i]) == s and a Final-snoc helper, diagnostic out-parameter
- **Notes:** p05_strips.dfy: the ok-only checker verifies with the remaining-validity invariant, so the diagnostic index (which needs the prefix invariant and a Final-snoc helper) is what keeps this above easy. Added the explicit `bad >= -1` clause so the two cases are exhaustive. This is the only symbolic task-planning problem in the topic (Lean 27 has a STRIPS problem in Lean; no Dafny overlap).

#### M268 · A heartbeat watchdog bounds unsupervised travel

`heartbeat_watchdog_travel_bound` · medium · 8-12 min

- **Spec:** Frozen discrete-time model: `const T := 5` (timeout ticks), `const VMax := 3` (cells per tick), events `Tick(v)` (the planner requests velocity v) and `Heartbeat`, and state `St(now, lastHB, x, xHB)`, where xHB is the position at the last heartbeat. `Cmd(s, v)` is 0 once `now - lastHB >= T` and otherwise v saturated to [-VMax, VMax]. `Run(evs)` folds the events from St(0, 0, 0, 0), recursing on the prefix (last element). Prove `lemma {:induction false} TravelBound(evs)`: `Abs(Run(evs).x - Run(evs).xHB) <= VMax * T`, so the robot never moves more than VMax*T cells after losing its supervisor.
- **Constructs:** strengthening the induction hypothesis (the bound grows with Min(now - lastHB, T)), recursion on evs[..|evs|-1], match on events
- **Notes:** p13_watchdog.dfy: the empty lemma fails. A helper with `s.lastHB <= s.now && Abs(s.x - s.xHB) <= VMax * Min(s.now - s.lastHB, T)` and one recursive call verifies; finding that strengthening is the lesson. The constants keep VMax*T linear. Safety only: no claim that a heartbeat eventually arrives.

#### M269 · Simplex monitor: recoverable set by braking

`simplex_braking_monitor` · medium · 15-20 min

- **Spec:** Frozen 1-D plant: `const A: int := 2`, `P(x: int, v: nat)`, and `Step(s, a)` for -A <= a <= A, with x' = x + v and v' = max(0, v + a). The safety controller is `Brake() = -A`, `Iter(s, n)` is n braking steps, and `ghost predicate BrakeSafe(s, wall) := forall n: nat :: Iter(s, n).x <= wall` is the recoverable set. Write the compiled `function Ok(s, wall): bool` and prove `lemma OkIff: Ok(s, wall) <==> BrakeSafe(s, wall)`. With the frozen monitor `Monitor(s, a, wall) := if Ok(Step(s, a), wall) then a else Brake()`, prove `lemma MonitorSafe`: `BrakeSafe(s, wall) && -A <= a <= A ==> BrakeSafe(Step(s, Monitor(s, a, wall)), wall)`.
- **Constructs:** designing a recursive spec function (stopping distance and stop time), {:induction false} upper-bound and attainment lemmas, forall-n introduction, an index-shift lemma for Iter
- **Notes:** Reviewer re-run at 10M: p23_simplex_iff.dfy, 16 verified (StopDist/Steps, Upper, Reach, OkIff, MonitorSafe). p23b: the empty OkIff fails. The learner finds the finite test for an infinite-horizon property; the run loop alone was automatic (p02b), which is why it is not the exercise. Trap: `const A: nat` breaks `-A`. Continuous simplex (Sha) is Lean territory; this is the discrete integer plant.

#### M270 · Interval reachability for a 2-D integer linear plant

`interval_reachability_2d` · medium · 12-18 min

- **Spec:** Frozen: closed intervals `I(lo, hi)` with `In`, the sign-split `Scale(c, b)` and `Add`, scalar `ScaleSound` given proved; a 2-D plant x' = M x + bvec*u with integer `M2(a11, a12, a21, a22)`, `b1, b2` and input interval U; boxes `B2(a: I, b: I)` with `InB`; `StepB` (the interval image of a box); `Tube(B0, n)` (StepB iterated n times); and `Traj(x0, us, n)` (the concrete state after the first n inputs). Prove `StepSound` (InB(x, B) && In(u, U) ==> InB(StepX(x, u), StepB(B))); `{:induction false} ReachSound` (InB(x0, B0), every us[k] in U, and n <= |us| ==> InB(Traj(x0, us, n), Tube(B0, n))); and the corollary `TubeSafe`: if Tube(B0, n).a.hi <= xmax for all n <= |us|, then every Traj(x0, us, n).a <= xmax.
- **Constructs:** composing six scalar soundness facts per step (the empty composition runs out of resources), induction over time steps, a safety corollary from an over-approximation
- **Notes:** Reviewer re-run at 10M: p03 scalar ScaleSound verifies EMPTY, so it stays given; p03b: the empty StepSound is 'Verification out of resource', and 6 ScaleSound calls verify. Soundness only, no tightness. This differs from relu_policy_actuator_bound by induction over time (a reachable tube with a plant input), not over layers.

#### M271 · ReLU policy output stays within actuator limits

`relu_policy_actuator_bound` · medium · 12-18 min

- **Spec:** Frozen integer-weight network: front-recursive `Dot(w, x)` and its interval version `DotI(w, B)`, `Relu`/`ReluI`, `Layer(W, bias, x)` (the seq of Relu(Dot(W[i], x) + bias[i])) with `LayerI`, a two-layer scalar policy `Net(W1, b1, w2, b2, x)` (ReLU hidden layer, then a linear output) with `NetI`, and `InAll(x, B)`. Prove `{:induction false} DotSound` (|w| == |x| == |B| and InAll(x, B) ==> In(Dot(w, x), DotI(w, B))), `LayerSound`, `NetSound`, and the corollary `ActuatorBound`: if -umax <= NetI(...).lo and NetI(...).hi <= umax, then every input x with InAll(x, B) gives -umax <= Net(..., x) <= umax.
- **Constructs:** seq dot-product induction, forall statement over output neurons, layer composition, ReLU monotonicity
- **Notes:** p04_relu.dfy: the empty DotSound and LayerSound fail; one recursive call and a forall statement calling DotSound verify. ReluMono is automatic. Integer weights only. This is interval bound propagation for certifying a learned controller before a shield or simplex accepts it. Lean 17 has the real-valued IBP; this is the executable integer version.

#### M272 · Clamped log-odds occupancy updates

`log_odds_clamped_fusion` · medium · 8-12 min

- **Spec:** Frozen constants `LMin = -20`, `LMax = 35` (scaled integer log-odds), `Clamp`, `Upd(l, u) := Clamp(l + u)`, and front-recursive `Fold(l, us)` over a sequence of sensor updates (positive = hit, negative = miss). Prove `{:induction false} Bounds` (LMin <= l <= LMax ==> LMin <= Fold(l, us) <= LMax); `{:induction false} Mono` (l1 <= l2, |us| == |vs| and us[i] <= vs[i] pointwise ==> Fold(l1, us) <= Fold(l2, vs): more hit evidence never lowers occupancy); and `NotCommute`: some l in bounds and updates a, b have Fold(l, [a, b]) != Fold(l, [b, a]).
- **Constructs:** induction over a fold with two sequences in lockstep, monotonicity of Clamp, concrete counterexample for an exists
- **Notes:** Reviewer r1_logodds.dfy at 10M: Bounds and Mono fail with empty bodies EVEN under default induction, and each verifies with one recursive call. NotCommute: Fold(0, [40, -5]) == 30 vs Fold(0, [-5, 40]) == 35. The tempting claim 'updates commute' is FALSE once clamping is on; the problem teaches that and states monotonicity as the true fact. It sits at the low end of medium (three short lemmas, three distinct constructs). Retimed from 10-15.

#### M273 · Voxel-grid downsampling

`voxel_grid_downsample` · medium · 12-18 min

- **Spec:** Integer 3-D points `Pt(x, y, z)` (millimetres) and voxel size s > 0, with frozen `Key(p, s) := Pt(p.x / s, p.y / s, p.z / s)` (Dafny's / is floor division for s > 0). Write `method Downsample(pts: seq<Pt>, s: int) returns (out: seq<Pt>)` with requires s > 0 and ensures: every out[k] is in pts; no two output points share a key (`forall k, l :: 0 <= k < l < |out| ==> Key(out[k], s) != Key(out[l], s)`); and every input's voxel is represented (`forall i :: 0 <= i < |pts| ==> exists k :: 0 <= k < |out| && Key(out[k], s) == Key(pts[i], s)`).
- **Constructs:** a compiled seen-set alongside a seq accumulator, a membership invariant with exists, an explicit index proof after append, a final forall statement for the exists postcondition
- **Notes:** p08_voxel.dfy: with map output the problem is nearly free, so the spec uses a seq, like a PCL VoxelGrid output cloud. p20c.dfy verifies with invariant `forall q :: q in seen <==> exists k :: ... Key(out[k], s) == q` plus an explicit forall after the append. `Key(p,s).x * s <= p.x < Key(p,s).x * s + s` verifies empty, so a 'within its voxel' clause adds nothing and is omitted. Centroid output is not modelled. This is a perception piece (see open questions).

#### M274 · ROS 2 KEEP_LAST(depth) subscription queue

`ros2_keep_last_queue` · medium · 15-20 min

- **Spec:** Named QoS subset: history KEEP_LAST with depth d >= 1, one publisher, one subscription, no loss besides history overwrite (reliability and durability are not modelled). Messages are identified by publish sequence numbers. Frozen: `St(q, next, out)`; `StepE(d, s, e)` for `Pub` (append next, drop the oldest if |q| > d, increment next) and `Take` (if q is nonempty, move the oldest into out); `Run(d, evs)` (a fold that recurses on the prefix); `Incr` (strictly increasing); and the invariant `Inv(d, s) := |s.q| <= d && Incr(s.out + s.q) && every number in s.out + s.q is < s.next`. Prove `{:induction false} RunInv(d, evs)`, and the corollaries `InOrderOnce` (Incr(Run(d, evs).out): delivered in publish order, never twice) and `NewestKept` (after a Pub event, the last queued number is next - 1).
- **Constructs:** {:induction false} induction on evs[..|evs|-1], index-mapping helpers for snoc and drop-oldest on concatenations, a membership-subset assert, match on events
- **Notes:** p09d_keeplast.dfy: RunInv with IncrSnoc/IncrDrop helpers and one membership assert verifies (8 verified); the empty version fails. Inv is frozen per BUILD_SPEC 3.7 (medium). The lesson is the semantic difference between KEEP_LAST and an unbounded queue: drops happen only at the old end. It overlaps 04 H025 (circular buffer class) only in name: here the content is order and drop semantics, not array indices.

#### H150 · RRT whose every edge is collision-free

`rrt_axis_aligned_tree` · hard · 45-90 min

- **Spec:** Frozen and given proved: Pt, Box, InBox, OnSeg, AxisAligned, `ghost predicate Hits(p, q, b)` (some lattice point of segment pq is in the closed box b), the loop-free `SweptHits` with `lemma SweptHitsIff: AxisAligned(p, q) ==> (SweptHits(p, q, b) <==> Hits(p, q, b))`. Also frozen: `EdgeFree(p, q, obs)`, Manhattan `Dist`, `Steer(f, x, step: nat)` (move toward x along the x-axis by at most step if f.x != x.x, otherwise along y), `Nearest(nodes, x)` (the least index of minimal Dist), `Tree(nodes, parent)`, ghost `ExtendT(t, obs, x, step)` (append Steer(nodes[n], x, step) with parent n = Nearest if that edge is EdgeFree, else unchanged), `Grow(t, obs, xs, step)` (fold ExtendT over the sample stream), and `TreeOk(t, obs)` (|nodes| >= 1, |parent| == |nodes|, and for k >= 1, parent[k] < k && EdgeFree(nodes[parent[k]], nodes[k], obs)). ExtendT is defined through a frozen `AttachT(t, obs, x, step, n)` (requires n < |nodes|; append Steer(nodes[n], x, step) under parent n if that edge is EdgeFree, else unchanged) with n = Nearest(nodes, x), and the frozen, given-proved `lemma AttachSafe: TreeOk(t, obs) && n < |t.nodes| ==> TreeOk(AttachT(t, obs, x, step, n), obs)` states safety for any nearest-neighbour choice (BUILD_SPEC §13; it verifies with an empty body, so it is not a learner obligation). Write `method Extend(t, obs, x, step) returns (t': Tree)` ensuring `t' == ExtendT(t, obs, x, step)`; `method Extract(t, k)` (requires TreeOk), returning a path from nodes[0] to nodes[k] whose consecutive pairs are all EdgeFree; and `method Plan(start, goalBox, obs, samples, step) returns (res: Option<seq<Pt>>)` ensuring that Some(path) starts at start, has EdgeFree consecutive pairs and ends in goalBox, and `res.None? ==> no node of Grow(Tree([start], [0]), obs, samples, step) is in goalBox`.
- **Constructs:** growing parallel seqs as a tree with an ordering invariant, a nearest-neighbour scan proved equal to a recursive argmin, a collision loop over obstacles using a given lemma, parent-pointer extraction with decreases, a driver loop over an input sample stream related to a ghost fold
- **Milestones:**
  1. NearestScan: a loop with invariant j == Nearest(nodes[..i], x) returns Nearest(nodes, x)
  2. EdgeCheck: a loop over obs using SweptHits and SweptHitsIff (Steer output is axis-aligned automatically) decides EdgeFree
  3. ExtendKeepsTree: TreeOk(t, obs) ==> TreeOk(ExtendT(t, obs, x, step), obs), and by induction the same for Grow
  4. ExtractPath: the parent walk from k reaches 0 (parent[k] < k), and every edge on it is a tree edge, hence EdgeFree
  5. PlanLoop: after i samples the compiled tree equals Grow over samples[..i], and no node is in goalBox yet
- **Notes:** Reshaped. In the draft, None needed only 'some TreeOk tree with no node in goalBox', so returning None with the one-node tree was a trivial solution. Now the frozen Grow fold pins which tree None is about, and Nearest is frozen with least-index tie-breaking, which resolves the draft's open question. Reviewer r3_rrt_spec.dfy verifies Nearest/ExtendT/Grow, the compiled NearestScan, and an empty SteerAligned (so that is not a milestone). Traps: `-step` with step: nat violates nat (use `-(step as int)`); `var cur := k` is int (p22). p21_rrt verifies TreeOk, Extend and Extract. The segment-vs-box lemma is given because box overlap and tunneling are Dafny 23's lesson. Safety only: no probabilistic-completeness or optimality claims; the samples are the random stream, given as input.

#### H151 · Prioritized MAPF with an exact reservation table

`mapf_reservation_table` · hard · 60-120 min

- **Spec:** Frozen, with the same text as mapf_first_conflict: Pos and ConflictAt. Also frozen: `NoConflict(p, q) := forall t: nat :: !ConflictAt(p, q, t)`, `PairwiseFree(plans)`, and `datatype Table = Table(vres: set<(Cell, nat)>, eres: set<(Cell, Cell, nat)>, last: map<Cell, nat>, park: map<Cell, nat>)` with `Empty`. The learner writes `ghost predicate TableInv(tb, plans)` (a hole), a compiled `Check(tb, p): bool`, and `Add(tb, p): Table`. The learner proves the frozen obligations `InitInv: TableInv(Empty, [])`; `CheckExact: TableInv(tb, plans) && |p| >= 1 && all plans nonempty ==> (Check(tb, p) <==> forall i :: 0 <= i < |plans| ==> NoConflict(p, plans[i]))`; and `AddInv: TableInv(tb, plans) && |p| >= 1 ==> TableInv(Add(tb, p), plans + [p])`. Finally, write `method Commit(cands: seq<seq<Cell>>) returns (committed: seq<seq<Cell>>)` (every candidate nonempty), which accepts each candidate iff Check, and ensures PairwiseFree(committed), that committed is a subsequence of cands in order, and that every rejected candidate conflicts with a plan committed before it.
- **Constructs:** a learner-designed abstraction invariant over tuple sets and maps, compiled set/map membership checks, infinite-horizon case analysis (moving vs parked agents), set comprehensions over plan indices, a driver loop
- **Milestones:**
  1. PosTail: for t >= |p| - 1, Pos(p, t) == p[|p| - 1] (parked agents occupy their goal forever)
  2. VertexPart: under TableInv, p has a vertex conflict with some plan at t < |p| iff (p[t], t) in vres or p[t] is parked from a time <= t
  3. SwapPart: a swap conflict at t < |p| - 1 holds iff (p[t + 1], p[t], t) in eres (swaps with parked agents are already vertex conflicts)
  4. ParkPart: p parked at g from T = |p| - 1 collides with a plan iff g in park or (g in last and last[g] >= T)
  5. AddInv: adding p's vertex, edge, last-visit (keep the max) and park (keep the min) entries preserves TableInv
- **Notes:** Solution path: TableInv is four exact abstraction clauses (vres, eres, last = maximum visit time per cell, park = earliest parking time per goal cell; AddInv is unconditional, so park must keep the minimum when two plans park at one cell). Check is made of the VertexPart, SwapPart and ParkPart loops. CheckExact splits a conflict time into t < |p| vs t >= |p| - 1 using PosTail. p25_mapf.dfy verifies (at 10M) only the vres clause, its preservation, and a compiled vertex check; the eres/last/park clauses are not probed, so the time is plausible but not demonstrated. Trap: annotate `t: nat` in bound variables. BUILD_SPEC 3.7 hard style: TableInv is a hole, and InitInv rules out Inv = false.

#### H152 · Solve a safety game, then shield an agent

`safety_game_shield` · hard · 40-75 min

- **Spec:** A finite safety game has states 0..n-1, actions 0..m-1, and `succ: seq<seq<set<nat>>>` (succ[s][a] is the set of states the disturbance may pick). Frozen: `WF`, `CanStay(s, W) := exists a :: 0 <= a < m && succ[s][a] <= W`, `CtrlInv(C)` (every s in C is < n and CanStay(s, C)), and `safe: set<nat>`. Write `method Solve(n, m, succ, safe) returns (W: set<nat>)` ensuring `W <= safe`, `CtrlInv(W)`, and maximality (`forall C :: C <= safe && CtrlInv(C) ==> C <= W`). Write the compiled `function Shield(m, succ, W, s, a): nat` (requires s < |succ|, |succ[s]| == m, a < m, CanStay(s, W)) with ensures `Shield(...) < m && succ[s][Shield(...)] <= W` and `succ[s][a] <= W ==> Shield(...) == a`. Prove `lemma ShieldedRun`: if CtrlInv(W), W <= safe, states[0] in W, |props| == |states| - 1 with props[i] < m, and, for every i < |props| with states[i] in W, states[i+1] in succ[states[i]][Shield(m, succ, W, states[i], props[i])] (the `states[i] in W` guard is needed for well-formedness: without it neither Shield's CanStay precondition nor the succ index can be proved, and the requires clause is rejected), then every states[i] is in safe.
- **Constructs:** greatest-fixpoint iteration on sets (while true, decreases |W|), a set comprehension with an inner exists, strict-subset cardinality, a maximality invariant over all controlled invariants, a recursive action-search function, run induction
- **Milestones:**
  1. CardLt: A < B ==> |A| < |B| (cardinality monotonicity is not automatic)
  2. PreKeepsCtrlInv: if C <= safe is a controlled invariant and C <= W, then C <= Pre(W)
  3. FixpointCtrlInv: Pre(W) == W ==> CtrlInv(W)
  4. ShieldPick: a recursive search over actions finds a staying action when the proposal does not stay (it exists by CtrlInv)
  5. RunInW: shielded runs stay in W by induction on the run length, hence in safe
- **Notes:** Changed Shield from a method to a function: the draft's ShieldedRun lemma called a method, which Dafny cannot do. Reviewer r4_shield.dfy verifies a recursive Search with `requires exists a :: k <= a < m && ...` and Shield with both ensures (4 verified). p10_game.dfy verifies Solve with the maximality invariant at 10M in about 25 lines. Exact operator: adversarial set-valued successors, no probabilities. This is the computation behind action_shield's safe set. Distinct from 09 H063 (the generic gfp characterization of safety): here the fixpoint is computed by an algorithm in a two-player game, with maximality.

#### H153 · Sensor timestamp pairing: valid, injective, maximal

`timestamp_sync_maximal` · hard · 30-60 min

- **Spec:** Two strictly increasing integer timestamp streams a, b (microseconds) and a tolerance tol: nat, with frozen `Close(x, y, tol) := Abs(x - y) <= tol`, `Matching(a, b, tol, m)` (every pair (i, j) in m is in range and Close, and both indices strictly increase along m, so no message is paired twice and order is preserved), `UsedA/UsedB`, and `Maximal(a, b, tol, m)` (no unused a[i] and unused b[j] are Close). Write `method Sync(a, b, tol) returns (m: seq<(nat, nat)>)` requiring Incr(a) and Incr(b), and ensuring Matching and Maximal. The GOAL names the greedy two-pointer algorithm: pair when Close, otherwise advance the smaller timestamp.
- **Constructs:** a two-pointer loop with a sum decreases, cross invariants over unused indices, monotonicity of a ghost 'used' predicate under append, forall proofs for skipped elements using sortedness
- **Milestones:**
  1. UsedMonotone: !UsedA(m + [x], i) ==> !UsedA(m, i), and the same for B
  2. SkipA: Incr(b), !Close(a[i], b[j], tol) and a[i] < b[j] ==> a[i] is not Close to any b[j'] with j' >= j
  3. SkipB: the symmetric fact for skipping b[j]
  4. CrossInv: every unused a-index below i and every unused b-index below j is Close to no unused partner
- **Notes:** p17_sync.dfy: without the skip proofs the cross invariant is not maintained. p17b_sync.dfy verifies with the SkipA/SkipB foralls and the used-monotonicity foralls (about 45 lines). Maximality is what rules out returning []. Named subset: two topics, tolerance pairing; not message_filters ApproximateTime. Safety only. This is a middleware piece (see open questions).

#### H154 · Integer trapezoidal velocity profile that stops at the goal

`trapezoidal_velocity_profile` · hard · 45-90 min

- **Spec:** Discrete time with a_max = 1 (units chosen so) and position x_{k+1} = x_k + vs[k]. Frozen: front-recursive `Sum(vs: seq<nat>)`, `ghost predicate Shape(vs, kp, kq)` (kp <= kq < |vs|; vs[k] == k for k <= kp, the ramp up; vs[k] == kp on [kp, kq], the plateau; for kq <= k < |vs| - 1, either vs[k+1] + 1 == vs[k] or (vs[k+1] == vs[k] and k > kq), the descent; and at most one such repeat in the descent), and `Trapezoid(vs, D, vmax) := |vs| >= 1 && vs[|vs|-1] == 0 && Sum(vs) == D && every vs[k] <= vmax && exists kp, kq :: Shape(vs, kp, kq) && (kp == vmax || (kp + 1) * (kp + 1) > D)`. Write `method Profile(D: nat, vmax: nat) returns (vs: seq<nat>)` requiring vmax >= 1 and ensuring Trapezoid(vs, D, vmax). It starts and ends at rest, never exceeds v_max, changes speed by at most a_max per tick, stops exactly at the goal (positions are monotone, so there is no overshoot), and peaks as high as the distance allows.
- **Constructs:** seq construction by concatenation (ramp up, plateau, ramp down with one repeated speed), front-recursive Sum with an append lemma, a nonlinear peak-loop invariant, a remainder loop instead of / and %, index reasoning across concatenation boundaries
- **Milestones:**
  1. SumApp: Sum(a + b) == Sum(a) + Sum(b)
  2. RampSum: Sum(Up(p) + Down(p)) == p * p, where Up(p) = 0..p and Down(p) = p-1..0
  3. PeakLoop: the largest p <= vmax with p * p <= D, so p == vmax or (p + 1) * (p + 1) > D
  4. Remainder: D - p*p == c*p + r with 0 <= r < p by a subtract loop; c extra plateau copies of p, plus one extra r inserted into Down(p), give the sum
  5. ShapeConcat: Up(p) + plateau + Down(p) with r inserted satisfies Shape with kp = p and kq = p + c
- **Notes:** Reshaped: the draft's 'unimodal + peak-maximal' spec allowed dwelling at low speed (for example 0,1,1,...,1,2,3,...); the frozen Shape pins strict ramps and at most one repeat, which answers the draft's open question. Reviewer r2_trap_spec.dfy at 10M: Trapezoid([0,1,2,3,2,2,1,0], 11, 3) is provable, !Trapezoid([0,1,1,1,1,0], 4, 3) is provable, and the stub `vs := [0]` fails. Traps found: `vs[k] - 1` over nat (write `vs[k+1] + 1 == vs[k]`), and an inline exists over kp, kq has no trigger (hence the named Shape). p11_trap.dfy verifies SumApp, RampSum and the peak loop. D == 0 gives [0]. Not claimed: time-optimality over all profiles. Safety only (v_max, a_max, stop at the goal).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Checker flags at the pin (reviewer re-run at the learner limit 10M) | yes | The reviewer re-ran p24, p01, p03, p03b, p07, p10, p11, p12, p21, p23 and p25 with `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2`. Every result matched the drafter's 5M claims. New reviewer probes are in scratchpad/catalog_robotics/dafny_22/review/ (r1-r4). |
| Set comprehension over a literal of candidate cells (grid_four_neighbors) | yes | p14_easy.dfy: `set y \| y in {Cell(x.r - 1, x.c), Cell(x.r + 1, x.c), Cell(x.r, x.c - 1), Cell(x.r, x.c + 1)} && InGrid(y, h, w)` proves the iff ensures (3 verified). |
| Unbounded set comprehension over a datatype | **no** | Reviewer re-run of p24_setcomp.dfy at 10M: `set y: Cell \| InGrid(y, h, w) && Adj4(x, y)` gives 'Error: the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'y'' (1 resolution error). |
| Mission-supervisor inductive invariant is automatic (tier check) | yes | Reviewer re-run of p01_mission.dfy at 10M: 'finished with 2 verified, 0 errors'. The InvNext lemma has an empty body, so the mission FSM stays easy. |
| Simplex: compiled Ok equals the ghost forall-n BrakeSafe; the run loop alone is automatic | yes | Reviewer re-run of p23_simplex_iff.dfy at 10M: 16 verified, 0 errors (StopDist/Steps, Upper, Reach, OkIff, MonitorSafe). Drafter's p23b.dfy: empty OkIff fails. p02b: the run loop verifies without help, which is why it is not the exercise. |
| Scalar interval scaling is automatic; 2-D step composition is not | yes | Reviewer re-run at 10M: p03_interval.dfy `lemma ScaleSoundEmpty(c, x, b) requires In(x, b) ensures In(c * x, Scale(c, b)) {}` gives 1 verified. p03b_interval.dfy gives 'Error: Verification out of resource (StepSoundEmpty)' and 3 verified (StepSound with 6 ScaleSound calls). |
| Clamped log-odds lemmas are not automatic, even with default induction | yes | Reviewer r1_logodds.dfy at 10M: `{:induction false} Bounds` with one recursive call `Bounds(Upd(l, us[0]), us[1..])` verifies. BoundsAuto and MonoAuto with DEFAULT induction and empty bodies fail ('a postcondition could not be proved', 3 errors). Drafter's p07 NotCommute witness Fold(0,[40,-5]) == 30 vs Fold(0,[-5,40]) == 35 verifies. |
| Subset-type trap: negating a nat | **no** | Drafter's p02: `const A: nat := 2` makes `-A` fail with 'result of operation might violate subset type constraint for 'nat''. Reviewer r3_rrt_spec.dfy hit the same error for `Max(-step, ...)` with step: nat (lines 14-15), fixed by `-(step as int)`. Reviewer r2_trap_spec.dfy hit it for `vs[k + 1] == vs[k] - 1` over seq<nat>, fixed by `vs[k + 1] + 1 == vs[k]`. |
| Inline exists over two arithmetic witnesses has no trigger | **no** | Reviewer r2_trap_spec.dfy, first version: `exists kp: nat, kq: nat :: kp <= kq < \|vs\| && ...` gives 'Warning: Could not find a trigger for this quantifier' (an error under the checker). Fixed by a named `ghost predicate Shape(vs, kp, kq)` and `exists kp: nat, kq: nat :: Shape(vs, kp, kq) && ...`. |
| Pinned trapezoid shape spec: accepts the intended profile, rejects a crawl, stub fails | yes | Reviewer r2_trap_spec.dfy at 10M: `lemma Ex() ensures Trapezoid([0,1,2,3,2,2,1,0], 11, 3)` verifies with `assert Sum(vs) == 11; assert Shape(vs, 3, 3);`. `lemma Bad() ensures !Trapezoid([0,1,1,1,1,0], 4, 3)` verifies via `:\|` and `assert kp <= 1`. The stub `vs := [0]` fails (2 errors). Total: 7 verified, 2 errors. |
| RRT as a frozen deterministic model: least-index Nearest, ExtendT, Grow fold | yes | Reviewer r3_rrt_spec.dfy at 10M: Nearest (recursive argmin, least index on ties), ghost ExtendT, Grow, and a compiled NearestScan with `invariant 1 <= i <= \|nodes\| && j == Nearest(nodes[..i], x)` plus `assert nodes[..i+1][..i] == nodes[..i]` verify. SteerAligned verifies EMPTY, so it is not a milestone. NearestMin verifies empty under default induction and fails with {:induction false}. Total: 10 verified, 1 error (the intended one). |
| RRT tree invariant and parent-pointer extraction | yes | Reviewer re-run of p21_rrt.dfy at 10M: 6 verified, 0 errors (TreeOk, Extend preserving it, Extract with decreases cur, once `0 <= cur < \|nodes\|` is stated). |
| Segment-vs-box equivalence (used as given spec text in the RRT hard) | yes | Reviewer re-run of p12_sweep.dfy at 10M: 6 verified, 1 error. The only failure is the empty-body stub. The witness `Pt(Max(Min(p.x,q.x), b.x0), Max(Min(p.y,q.y), b.y0))` proves SweptHits <==> Hits. |
| Safety-game fixpoint with maximality invariant | yes | Reviewer re-run of p10_game.dfy at 10M: 7 verified, 0 errors (CardLt via `assert B == A + (B - A)`, Pre comprehension with exists, Solve with the invariant `forall C :: C <= safe && CtrlInv(n, m, succ, C) ==> C <= W`). |
| Shield as a compiled function (so ShieldedRun can mention it) | yes | Reviewer r4_shield.dfy at 10M: `function Search(m, succ, W, s, k)` with `requires exists a :: k <= a < m && succ[s][a] <= W`, decreases m - k, and `function Shield` with both frozen ensures (in W; equals a when a stays) verify: 4 verified, 0 errors. |
| Trapezoid ramp sum and peak loop | yes | Reviewer re-run of p11_trap.dfy at 10M: 7 verified, 0 errors (SumApp, `{:induction false} RampSum: Sum(Up(p) + Down(p)) == p * p` with `assert p * p == (p - 1) * (p - 1) + p + (p - 1)`, peak loop `invariant p <= vmax && p * p <= D`). |
| MAPF reservation table: tuple-set comprehension and typed bound variables | yes | Reviewer re-run of p25_mapf.dfy at 10M: 7 verified, 0 errors (vres update `set t \| 0 <= t < \|p\| :: (p[t], t)`, the abstraction clause with `forall c: Cell, t: nat`, and a compiled vertex check with map lookup). Not probed: the eres/last/park clauses and CheckExact, so feasibility is plausible, not demonstrated. |
| Other drafter probes not re-run (accepted from the draft's evidence) | yes | p15_pathcheck (3 verified), p16b_inflate (3 verified; p16 shows the `while ... && ok` termination trap), p18_manhattan (Consistent verifies empty; Admissible needs a recursive call), p06/p06b (the horizon forall is necessary), p05/p05b STRIPS, p13_watchdog (the empty TravelBound fails; the strengthened version verifies), p04_relu, p20c voxel seq (8/3 verified), p09d_keeplast (8 verified), p17b_sync (6 verified), p19_astar (spec resolves). |

**Open questions for the topic pilot:**

- Simulation boundary with Dafny 23 (settled): Dafny 23 keeps the AABB overlap easy (`23/aabb_overlap_witness`) and the sampled-detection speed bound (`23/no_tunneling_speed_bound`), so this topic dropped swept_collision_no_tunneling. If either leaves Dafny 23, bring the dropped medium back here.
- The perception and middleware entries (log_odds_clamped_fusion, voxel_grid_downsample, ros2_keep_last_queue, timestamp_sync_maximal) are not planning or supervisory control, but they stay in 22: Dafny 23 covers simulators, not the robot software stack.
- (settled) astar_consistent_heuristic was removed as a near-duplicate of 06/H045; the reweighting telescope is a medium gap in dafny.md.
- mapf_reservation_table's CheckExact was probed only for its vertex part. Should the build agent prototype the eres/last/park clauses before committing to 60-120 min, with a fallback that drops swap conflicts from the table (keeping them in a direct pairwise check)?
- simplex_braking_monitor fixes A = 2 to keep the arithmetic linear. Is a parameter A >= 1 wanted (it makes the StopDist termination and the lemmas somewhat harder)?

<details><summary>Reviewer's changes to the draft</summary>

- Simulation boundary: Dafny 23 owns simulator kernels, DES, replay, integrators, AABB overlap and tunneling. The scope now states that boundary, and the draft's first open question is resolved.
- DROPPED swept_collision_no_tunneling (medium). Its core lemma, the clamped-point witness for an axis-aligned segment vs a box, is box-box overlap, which is Dafny 23's AABB easy (`23/aabb_overlap_witness`). Its tunneling lesson is Dafny 23's `no_tunneling_speed_bound`. SweptHits and its equivalence lemma now appear as given proved spec text in rrt_axis_aligned_tree. Mediums go from 13 to 12.
- rrt_axis_aligned_tree: fixed a trivial solution. In the draft, None needed only 'some TreeOk tree with no goal node', so returning None with the one-node tree passed. Froze a deterministic model (Nearest with least-index ties, ExtendT, Grow fold); Extend must equal ExtendT, and None must hold for Grow over all samples. Replaced the SteerAligned milestone (it verifies empty, r3) with EdgeCheck and PlanLoop, and recorded the `-step` with step: nat trap.
- safety_game_shield: Shield became a compiled recursive function (probed in r4_shield.dfy), because the draft's ShieldedRun lemma referred to a method, which a Dafny lemma cannot call. Stated the ShieldedRun hypotheses precisely (CtrlInv(W), W <= safe, |props| == |states| - 1).
- trapezoidal_velocity_profile: replaced the loose unimodal + peak-maximal spec, which allowed dwelling at speed 1, with a frozen Shape predicate (strict ramp up, plateau at the peak, descent by 1 with at most one repeat). Probed in r2_trap_spec.dfy: the intended profile is accepted, a crawl is rejected, the stub fails. Fixed the nat-subtraction and trigger traps in the spec text. Updated the milestones (ShapeConcat replaces UnimodalConcat). This resolves the draft's H7 open question.
- manhattan_heuristic_admissible retimed from 10-15 to 6-10 min, and log_odds_clamped_fusion from 10-15 to 8-12 min. Both are honest low-end mediums. r1 shows the log-odds lemmas are not automatic even under default induction.
- strips_plan_checker: added `!ok ==> bad >= -1` so the diagnostic cases are exhaustive.
- mapf_reservation_table: AddInv now requires |p| >= 1; Commit's ensures add 'committed is an in-order subsequence of cands' and 'every candidate nonempty'. The notes say park must keep the minimum time (AddInv is unconditional) and that only the vertex part was probed.
- astar_consistent_heuristic: added the reduced-cost view (A* = Dijkstra on W[u][v] - h[u] + h[v]) to the HeurAlongPath milestone and to the solution path.
- Cross-catalog duplicate notes: safety_game_shield vs 09 H063 (generic gfp of safety) are distinct; grid_wavefront_planner's Trap milestone reuses 06 E093's closed-set fact; ros2_keep_last_queue vs 04 H025 are distinct.
- features_checked: re-ran 11 drafter probes at the learner limit of 10M (the draft had run most at 5M). All matched. Added reviewer probes r1-r4 with exact evidence, covering the nat-negation and inline-exists trigger traps.
- Modeling rules: geometry and planner rules updated for the deterministic RRT model and the Dafny 23 collision boundary; trap list extended with `-(step as int)`, `vs[k+1] + 1 == vs[k]` and named-predicate triggers; draft IDs replaced by slugs.

</details>
