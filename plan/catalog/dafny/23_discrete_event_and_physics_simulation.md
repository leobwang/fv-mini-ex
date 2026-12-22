# Dafny 23 · Discrete-event and physics simulation

Catalog section for `dafny/medium|hard/23_discrete_event_and_physics_simulation/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (pilot: E143, E144, E145, M275. Learner on M275: `./check` passed on the first run, no hints. All checkpoints run and all 22 guide experiments matched the text. The solver already knows Dafny, so this is weak evidence about beginners.)

- **Event queue: copy verbatim from M275, one-line comments included.** `datatype Event = Event(time: int, id: int)`, `ghost predicate Sorted(q: seq<Event>)` (pairwise, by index), `ghost predicate NonDecreasing(t: seq<int>)`, `Insert(q, e)` (stable, `<=` goes behind), `InsertAll(q, xs)` (`decreases |xs|`), the given and proved `InsertOK` / `InsertAllOK` (sortedness plus a multiset equation), and `ghost predicate Causal(h: Event -> seq<Event>)`. For `seq<int>` times (M276, H155, H156) use `NonDecreasing`; keep `Sorted` for events.
- **Simulator shape.** State datatype + total step function + fuel fold: `datatype Sim = Sim(queue: seq<Event>, log: seq<int>)`, `Step(s, h): Sim` (no change on an empty queue), `Run(s, h, fuel: nat): Sim`, front-recursive with `decreases fuel`. The log is part of the state. These names are for the event loop only: M277 and H157 use `Sim(step, …)` for an input-log fold, and H156 uses `Step` for the action datatype. Never mix the two meanings in one file.
- **Clocked state (E145).** `St(now, …)`, `ghost predicate Inv(s: St)`, a ghost view (`Pending`) for the specs, and one function `Tick(s: St): St` with the ensures on it. State "nothing is lost" pointwise (`forall t: Timer :: t in … <==> …`), never as a set equality, and always include it: without it a `Tick` that empties the wheel passes.
- **Invariant tiers.** Medium: freeze `Inv`, as E145 does. M275 is the deliberate exception, because generalizing `Monotone` is its lesson. Hard: `Inv` is a hole, and the SKELETON gives the conjuncts' roles, never their formulas. The pilot did not exercise the `NextStep(s, s', st)` relation or an `Inv` hole; the first hard writer must measure them.
- **Physics and boxes.** Integer ticks or ms, frozen `const NAME: int := v` with its unit in a comment. Copy `Box(minx, maxx, miny, maxy)`, `ghost predicate WF(b)` and compiled `Contains(b, x, y)` from E144. Its method is `Overlaps`; the frozen predicate in M286 and H161 is `Overlap`, defined by the four `<=` comparisons.
- **No crash, loss or leakage model in this topic.** The adversary is a function parameter (`h`, `step`, `f`) under a frozen ghost predicate, or an explicit input log. When a hypothesis matters, a second lemma shows it is needed by a concrete `exists` witness (`AcausalBreaks`; later `Tight`, `TooSmallCells`).
- **Files.** The usual four. Core Dafny only: no imports, no Std, and no module in `problem.dfy` or `solution.dfy`; the guide is `module <ID>Guide`. Order: header `// ID | Title | time | tags [Rnn]`, GOAL, GUIDE, SPEC region with the definitions, then per target a SKELETON, its own SPEC region and the body, then HINTS H1–H3. With a single SPEC region (E143, E144) the SKELETON comes first. Helper lemmas and a learner-found invariant go outside the SPEC regions; the solution names them `Inv` and `RunOK`.
- **GOAL.** Define each domain word at first use (clock, causal, stable, accumulator, backlog), and say what happens at the boundary: ties, touching boxes, an empty queue, the clamped case.
- **SKELETON.** `/* SKELETON · <Name>`, numbered steps in words with entry tags right-aligned, and "nothing to write" said openly where automation closes a goal. Then `Checkpoints.`: remove one piece, quote the exact message, the error count and the related location. End with "Try a checkpoint on a copy: tools/check-file <copy>." Back every checkpoint with a real run.
- **Guide objects.** No events, queues, clocks, boxes or timers. Used so far:
  - E143: egg cartons, volume dial, kitchen scale.
  - E144: hall seats `Seat`, opening hours `Open`, a meeting.
  - E145: `Game`, rubbish bins `Street`.
  - M275: `Grows(f)`, coin payer `Pay`/`PayStep`/`PayRun`, `Iter`, work list `Work(todo, done)` with `Visit`/`Explore`.
  - W entries share the exercise's plan but use a different relation: M275's W1 links `done` and `todo` by "not in", the exercise by `<=`.
- **Closes with no step (pilot):** `x / d * d + x % d == x` and `0 <= x % d < d` for a named constant `d`; one residue per window of `W` consecutive integers; all of `Tick`'s ensures with the 8-slot union written out; `(exists …) ==> r`; the link invariant when the log is empty; applying a lambda (`f(0) == -1`).
- **Needs a step (pilot):**
  - A bound on a rearranged sequence: `forall j | 0 <= j < |q'| ensures … { assert q'[j] in multiset(q'); }`, after the multiset lemma call.
  - Induction on fuel: `decreases fuel`, because the default measure puts the state first.
  - An `exists` goal: an assert at a named witness.
  - Two concrete steps: assert the state after step 1, written out.
  - Refuting a `forall i, j` predicate: assert the violation at two indexes. `assert log == [5, 4];` and `assert !NoDup(d);` do not do it.
- **Automatic induction.** In M275 the recursive call can be omitted once `decreases fuel` is there. Say so in the checkpoint, and put `{:induction false}` on guide lemmas whose toggled step is that call, and on spec lemmas Dafny would otherwise prove alone.
- **Traps to repeat where they apply:**
  - Quantify over log indexes, not `t in s.log`: the member form fails at `NonDecreasing`.
  - Type event binders (`forall x: Event ::`), or Dafny reports "type of the receiver is not fully determined".
  - The conclusions alone are not inductive; a conjunct must link the two halves of the state.
  - `(now + 1) % W`, not `now % W + 1`.
  - A failed `ensures` is assumed afterwards and can hide later errors.
- **Learner feedback.** Nothing blocked. (1) SKELETON step 2 plus the "log's indexes" trap nearly give the link conjunct away. In later mediums, a trap must not spell out the shape of the fact the learner has to find. (2) `tools/guide_sync.py` stops with "missing solution.dfy" if the solution was moved away. M275's guide header now says so; copy that sentence into later guides.
- **Built specs that differ from their cards (update the cards):**
  - M275: `Run` returns a `Sim`, not `seq<int>`. `Monotone` starts from `Sim(q, [])`, also ensures the final queue is `Sorted`, and has no `{:induction false}`. The learner's lemma uses an invariant on `Sim`, not a `now` parameter.
  - E143: exactness is `acc + ft < (MAXSTEPS + 1) * DT ==> …`, and an added ensures forces `steps == MAXSTEPS` from that total on.


**Scope:** Dafny topic 23 teaches safety and functional correctness of simulators, in integer discrete time. Three strands: (a) discrete-event simulation: stable event queues, causality of handlers, timing wheels, queueing (Lindley recursion and an event-driven single-server queue), snapshot replay and rollback netcode, and conservative parallel DES (Chandy-Misra-Bryant). (b) Cellular automata: double-buffered and line-buffered Life, translation equivariance of torus Life, falling sand, the HPP lattice gas, and the Abelian sandpile. (c) Integer physics stepping: fixed-timestep accumulator, no-tunneling speed bounds, integer Verlet reversibility, symplectic vs explicit Euler, and broad-phase collision (spatial hash, sweep-and-prune, sweep line). Boundaries: narrow-phase geometry, swept-segment tests, kinematics and motion planning belong to the sibling robotics topic (Dafny 22). Priority-queue data structures as such (heaps) belong to Dafny 02/03, and scheduling and timers inside an OS kernel to Dafny 20. Liveness (deadlock freedom of CMB null messages, eventual stabilization as "eventually") and continuous ODEs belong to Lean. Running time is never a theorem.

**Libraries and features:** Dafny 4.11.0 core language only, with no standard library (the checker runs `dafny verify --resource-limit 10000000 --cores 2` without --standard-libraries, and warnings are errors). Features used: datatypes and datatype update; seq/set/multiset/map; seq and set comprehensions with partial lambdas `i requires 0 <= i < n =>`; array2 and array; function-typed parameters (`h: Event -> seq<Event>`, `step: (State, Input) -> State`, `f: int -> int`); ghost parameters (to keep a log out of executable code); ghost functions and predicates; `opaque` + `reveal`; `{:induction false}`; `{:isolate_assertions}` (accepted by the checker: it is not on the Dafny forbidden list); lemmas with out-parameters (`lemma Split(...) returns (k: int)`); explicit `decreases`, including a ghost potential; `:|`; `/` and `%` by named constants; tuple-valued set comprehensions; `BANNED:` card lines (textual, so they can ban keywords such as `new`).

**Modeling rules** (every problem in this topic states these):

- Time is an integer tick counter. No floats, no reals, no trigonometry. Physics state is int, read as fixed-point where a GOAL names a scale. Every constant is a frozen `const` with a small fixed value: DT := 16, MAXSTEPS := 5, wheel W := 8, snapshot period K := 4, service time S := 5, CMB lookahead LOOK := 2 with 2 LPs, rollback ring of 8 with MAXPRED := 7, sandpile threshold 2 on a path.
- Events are `datatype Event = Event(time: int, id: int)`. A queue is a `seq<Event>` sorted pairwise by time (`forall i, j :: 0 <= i < j < |q| ==> q[i].time <= q[j].time`). Same-time events are FIFO: a stable insert puts the new event after every event with time <= its time. Handlers are function-typed parameters guarded by the frozen ghost predicate Causal(h): every event a handler schedules has time >= the handled event's time.
- Simulators are frozen spec functions (a step function, a fold over an input log, or a state machine with Init/Next), and learners prove properties about them. Learners write executable code only where the spec pins the output exactly (Advance, Insert, Tick, Seek, StepInto/Run, Stabilize returning the toppling log, StepInPlace). Algorithms whose whole point is pruning (sweep-and-prune, the spatial-hash query, the sweep line) are frozen as functions, because a brute-force loop would meet any input/output spec. Where an executable method must use a particular data source (a snapshot instead of a full replay), the other sources are ghost parameters, so the shortcut does not compile. Running time is never claimed.
- State-machine problems (timing wheel, event-driven queue, CMB, rollback) follow BUILD_SPEC 3.7. Medium and easy problems freeze Inv. Hard problems freeze Init, the actions and Safety only, and leave `ghost predicate Inv(...) { true // TODO }` with the obligations as milestones. Next is `exists st: Step :: NextStep(s, s', st)` over a frozen `datatype Step` of named actions (IronFleet style). Never write Next as an existential over several binders that some disjuncts do not mention: the matching `var p, m, t :| ...` crashes Dafny 4.11 (probed: internal error 'undeclared identifier $as#m0#0'). Safety only: null messages, lookahead and fuel are for progress, which is never proved.
- Grids: specs live on ghost `seq<seq<bool>>` with a frozen Rect(g, h, w). Implementations use array2<bool>, with a frozen ghost Grid(a) snapshot. Every GOAL names its boundary: a torus through Wrap(i, n) with offsets of +-1 only (written with if-then-else, never %), or a dead border through Bit(row, j) = 0 outside the row. The cell rule is a frozen pointwise function (NextCell / Rule). Invariants must mention NextCell(g, h, w, r, c), never Life(g)[r][c] (probed: indexing into the comprehension runs out of resource).
- Trigger and resource hygiene (probed): binders whose type is otherwise inferred need explicit types (`forall x: Event :: x in multiset(q) ==> ...`). An existential postcondition with several conjuncts is extracted through a named predicate (SplitAt(q, e, k)) or a lemma that returns the witness; an inline `var k :| <long conjunction>` runs out of resource. Symbolic nonlinear facts (cell size C, spring constant k, Pow) get helper lemmas such as MulLe(c, a, b). One-step polynomial identities are left to Z3, which proves them automatically, so holes sit on inductions, generalizations, witnesses and invariants. Every spec lemma Dafny would prove by automatic induction carries `{:induction false}`. `real` is a keyword: never name a field `real`.
- Physics claims are exact integer identities or invariants: conservation of a count or of momentum, a shadow energy, bit-exact reversibility, bounded orbits, sound and complete broad-phase sets, equivariance under translation. Where a bound is the point (speed vs wall thickness, cell size vs radius), the problem also proves tightness with a concrete counterexample witness.
- Box/AABB conventions are shared with Dafny 22: closed integer intervals, touching counts as overlapping. Dafny 22 dropped its swept-segment-vs-box problem; SweptHits survives only as given proved spec text in 22/rrt_axis_aligned_tree. This topic owns tunneling: no_tunneling_speed_bound is about sampled trajectories and a speed bound, and its Tight lemma (witness [lo - 1, hi + 1]) is the 'endpoint check tunnels' counterexample.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E143 | Fixed-timestep accumulator with a spiral-of-death clamp | easy | 2-3 min |  |
| E144 | An AABB overlap test is exact | easy | 2-3 min |  |
| E145 | A hashed timing wheel fires exactly the due timers and loses none | easy | 2-3 min |  |
| M275 | Causal handlers keep the simulation clock monotone | medium | 15-20 min |  |
| M276 | Replaying a single-server queue log: Lindley's recursion in closed form | medium | 10-15 min |  |
| M277 | Replay seek: restore a periodic snapshot and re-simulate | medium | 10-15 min |  |
| M278 | Double-buffered Life on a torus with ping-pong buffers | medium | 15-20 min |  |
| M279 | Torus Life commutes with translation | medium | 15-20 min |  |
| M280 | A falling-sand gravity tick conserves grains | medium | 12-18 min |  |
| M281 | Sandpile toppling terminates: a concave potential | medium | 15-20 min |  |
| M282 | No tunneling: a speed bound below the wall thickness | medium | 10-15 min |  |
| M283 | Integer position Verlet is bit-exactly time-reversible | medium | 12-18 min |  |
| M284 | Semi-implicit Euler keeps a shadow energy; explicit Euler blows up | medium | 15-20 min |  |
| M285 | Uniform-grid neighbour query is complete when the cell size covers the radius | medium | 15-20 min |  |
| M286 | Sweep-and-prune along x finds every overlapping pair | medium | 12-18 min |  |
| H155 | An event-driven single-server queue simulator agrees with Lindley's recursion | hard | 45-75 min |  |
| H156 | Conservative parallel DES (Chandy-Misra-Bryant) never receives a straggler | hard | 40-75 min |  |
| H157 | Rollback netcode: re-simulating after a misprediction reproduces the authoritative state | hard | 60-120 min |  |
| H158 | In-place Life with two line buffers equals the double-buffered step | hard | 60-120 min |  |
| H159 | The HPP lattice gas conserves mass and momentum exactly | hard | 60-120 min |  |
| H160 | The Abelian sandpile: every stabilization topples the same sites equally often | hard | 45-90 min |  |
| H161 | Sweep-line broad phase over endpoint events is sound and complete | hard | 60-120 min |  |

#### E143 · Fixed-timestep accumulator with a spiral-of-death clamp

`fixed_timestep_accumulator` · easy · 2-3 min

- **Spec:** Frozen `const DT: int := 16` (ms per physics tick) and `const MAXSTEPS: int := 5`. `method Advance(acc: int, ft: int) returns (steps: int, acc2: int) requires 0 <= acc < DT && ft >= 0 ensures 0 <= steps <= MAXSTEPS && 0 <= acc2 < DT ensures steps * DT + acc2 <= acc + ft ensures steps < MAXSTEPS ==> steps * DT + acc2 == acc + ft`. The physics never runs ahead of real time, loses no time unless clamped, and drops the backlog when clamped (the Gaffer-on-Games loop).
- **Constructs:** multiple return values, / and % by a named constant, clamping
- **Notes:** Probed (p20, r4): the 3-line body verifies and the stub `steps := 0; acc2 := acc` fails. In the clamped case the spec leaves acc2 free in [0, DT): keeping total % DT and resetting to 0 both pass, and the GOAL says either is a valid drop-the-backlog policy. Trap for the Traps bullet: acc2 := acc + ft - MAXSTEPS * DT breaks 0 <= acc2 < DT. Introduces the topic's integer-tick convention.

#### E144 · An AABB overlap test is exact

`aabb_overlap_witness` · easy · 2-3 min

- **Spec:** Frozen `datatype Box = Box(minx: int, maxx: int, miny: int, maxy: int)` (closed integer boxes), `ghost predicate WF(b)` (min <= max on both axes), `predicate Contains(b, x, y)`. `method Overlaps(a: Box, b: Box) returns (r: bool) requires WF(a) && WF(b) ensures r <==> exists x, y :: Contains(a, x, y) && Contains(b, x, y)`. The learner writes the 4-comparison separating-axis test and asserts a witness point (the max of the mins) on the true branch.
- **Constructs:** existential postcondition, witness by assert, if-then-else expression
- **Notes:** Probed (p01): without the witness assert the <== direction fails; with it, verified. Prepares the Overlap predicate that the sweep-and-prune medium and the sweep-line hard freeze. Touching boxes count as overlapping (closed intervals); the GOAL says so. Coordinate with Dafny 22: its swept-segment-vs-box problem uses the same max-of-mins witness, so 22 must not also add an AABB-overlap easy (or this one moves there and 23 references it).

#### E145 · A hashed timing wheel fires exactly the due timers and loses none

`timing_wheel_tick` · easy · 2-3 min

- **Spec:** Frozen `const W := 8`, `datatype Timer = Timer(id: int, due: int)`, `datatype St = St(now: int, slots: seq<set<Timer>>, fired: set<Timer>)`, `ghost predicate Inv(s)` (|slots| == W, and every t in slots[k] has t.due % W == k and now < t.due <= now + W), and `Pending(s)` = the union of the 8 slots. The learner writes the body of `function Tick(s: St): St requires Inv(s)` against frozen ensures: `Inv(Tick(s))`, `Tick(s).now == s.now + 1`, `forall t :: t in Tick(s).fired <==> t in Pending(s) && t.due == s.now + 1` (never early, never late), and `forall t :: t in Pending(Tick(s)) <==> t in Pending(s) && t.due != s.now + 1` (no timer is lost).
- **Constructs:** datatype update, seq update s[k := v], constant modulus
- **Notes:** Reviewer fix: without the last ensures, a Tick that empties all 8 slots satisfies the spec (probed r1: TickBad verifies against the draft's three ensures). The pointwise no-loss clause is automatic (r1); the set-equality form `Pending(Tick(s)) == Pending(s) - fired` is not, so use the pointwise form. Once the body is right (advance now, fire slot (now + 1) % W, empty it), every obligation is automatic. Audit probe: with the 8-slot union, the 2-line body verifies against all four ensures with no proof text; with a comprehension Pending, one assert suffices. That contradicts the integration log's 'needs a mod helper lemma, 10-15 min' retier, so the audit moved it back to easy. Models the Varghese-Lauck hashed wheel used by DES kernels and Kafka/Netty timers.

#### M275 · Causal handlers keep the simulation clock monotone

`causal_event_loop` · medium · 15-20 min

- **Spec:** Frozen Event, Sorted, the stable Insert/InsertAll with their proved lemmas (sortedness and multiset), `ghost predicate Causal(h: Event -> seq<Event>)` (forall e: Event, x: Event :: x in h(e) ==> x.time >= e.time), `NonDecreasing(t: seq<int>)`, and the functional simulator `function Run(q, h, fuel: nat): seq<int>`: if fuel == 0 or q == [] then [] else pop the head, emit its time, InsertAll its handler's output into the rest, recurse with fuel - 1. Prove `lemma {:induction false} Monotone(q, h, fuel) requires Sorted(q) && Causal(h) ensures NonDecreasing(Run(q, h, fuel))`. Then prove `lemma AcausalBreaks() ensures exists q: seq<Event>, h: Event -> seq<Event> :: Sorted(q) && !NonDecreasing(Run(q, h, 2))`, a witness of a handler that schedules into the past.
- **Constructs:** discovering a generalized induction (a clock lower bound as an extra parameter), higher-order function parameter, multiset membership to transport a bound, counterexample witness with a lambda
- **Notes:** Reviewer reshape: the draft froze the generalized statement (with the `now` parameter), which handed the learner the lesson. Now the spec lemma has only Sorted and Causal, which is not inductive; the learner must invent `Gen(q, h, fuel, now)` (all q[i].time >= now; ensures NonDecreasing and every emitted time >= now). Probed (r2): the stub fails; Gen plus InsertAllOK, `forall i | 0 <= i < |q'| ensures q'[i].time >= e.time` via multiset membership, and unfolding asserts on Run verify (12 verified). The witness needs explicit unfolding (h(q[0]), q[1..] == [], InsertAll([], ...), Run(..., 1), t[0] == 5 && t[1] == 4): name this in H3. Traps: write `forall x: Event` (an untyped binder gives 'type of the receiver is not fully determined').

#### M276 · Replaying a single-server queue log: Lindley's recursion in closed form

`lindley_departures_closed_form` · medium · 10-15 min

- **Spec:** Frozen `const S := 5` (deterministic service time), `Max`, nondecreasing arrival times `a: seq<int>` from an input log, and the FIFO single-server departure recursion `Dep(a, 0) = a[0] + S`, `Dep(a, k) = Max(a[k], Dep(a, k - 1)) + S`. Prove `lemma {:induction false} ClosedForm(a, k) requires 0 <= k < |a| ensures (forall j :: 0 <= j <= k ==> Dep(a, k) >= a[j] + (k - j + 1) * S) && exists j :: 0 <= j <= k && Dep(a, k) == a[j] + (k - j + 1) * S` (the max-plus closed form: the busy period started at j). Write `method Departures(a) returns (d: seq<int>) ensures |d| == |a| && forall k :: 0 <= k < |a| ==> d[k] == Dep(a, k)` with one running variable.
- **Constructs:** max-plus induction with :| witness extraction, case split on which argument of Max wins, accumulator loop
- **Notes:** Probed (p09): the stub fails both ensures; the induction with `var j0 :| ...` and a split on a[k] >= Dep(a, k - 1) verifies. S is a const, so (k - j + 1) * S stays linear. A D/D/1 queue replayed from an integer arrival log, an 'M/D/1-like' queue with the randomness moved into the log, as the topic rules require. Prepares the event-driven queue hard, which reuses Dep.

#### M277 · Replay seek: restore a periodic snapshot and re-simulate

`replay_seek_from_snapshots` · medium · 10-15 min

- **Spec:** Frozen `const K := 4`, a deterministic `step: (State, Input) -> State` as a parameter (State = Input = int), front-recursive `function Sim(step, s, xs: seq<Input>): State`, and `ghost predicate Recorded(step, s0, log, snaps: map<int, State>)` (for every frame f with 0 <= f <= |log| and f % K == 0, f in snaps and snaps[f] == Sim(step, s0, log[..f])). Write `method Seek(step, ghost s0: State, ghost log: seq<Input>, snaps, tail: seq<Input>, t: int) returns (s: State) requires Recorded(step, s0, log, snaps) && 0 <= t <= |log| && tail == log[t / K * K .. t] ensures s == Sim(step, s0, log[..t])`: restore the snapshot at t / K * K and replay the inputs in tail.
- **Constructs:** fold over an input log, snoc lemma for a front-recursive fold, map lookup with a computed key, ghost parameters that keep the full log out of executable code, loop invariant tying a state to a fold
- **Notes:** Reviewer fix: in the draft, replaying from s0 over the whole log also met the spec, so the snapshot was optional. Now s0 and log are ghost and only the window tail is executable, so the snapshot must be used (r3b: `s := Sim(step, s0, log[..t])` is rejected as ghost use). Probed (r3): snaps[t / K * K] plus a loop with `lemma {:induction false} SimSnoc(step, s, xs, x) ensures Sim(step, s, xs + [x]) == step(Sim(step, s, xs), x)` and `log[..base + i + 1] == log[..base + i] + [tail[i]]` verifies (5 verified). This is the determinism lemma behind replay debuggers and lockstep games, and it prepares the rollback hard, which reuses SimSnoc.

#### M278 · Double-buffered Life on a torus with ping-pong buffers

`double_buffered_life_ping_pong` · medium · 15-20 min

- **Spec:** Frozen torus Life: Wrap (+-1 only), Rule (B3/S23), ghost Rect, At, N8, the pointwise `ghost function NextCell(g, h, w, i, j)`, `Life(g, h, w)` (the seq comprehension of NextCell), `Gen(g, h, w, t)` (t generations), `ghost function Grid(a: array2<bool>)`, and a lemma Ext (pointwise equality implies Grid(a) == g) given with its proof. Write `method StepInto(src, dst: array2<bool>) requires src != dst && same positive dims modifies dst ensures Grid(src) == old(Grid(src)) && forall i, j :: in range ==> dst[i, j] == NextCell(Grid(src), h, w, i, j)`. Then write `method Run(a, b, T: nat) returns (cur) requires a != b && same dims modifies a, b ensures (cur == a || cur == b) && Grid(cur) == Gen(old(Grid(a)), h, w, T)`, which alternates the two buffers.
- **Constructs:** array2 nested loops reading one buffer and writing another, aliasing precondition src != dst, swapping references `cur, nxt := nxt, cur`, ghost iteration Gen
- **Notes:** Probed (p23, re-run): 14 verified. Trap (Traps bullet): inner invariants must use NextCell(g, h, w, r, c); writing Life(g, h, w)[r][c] runs out of resource. Also needed: a reads-array helper Cnt(a, i, j) with `ensures Cnt(a, i, j) == At(Grid(a), ...)`. The naive single-buffer version fails (p02), and the GOAL says why. This is the double buffering that real CA and particle engines use; not a duplicate of M33 transpose, because the lesson is the two-buffer protocol and the generation invariant.

#### M279 · Torus Life commutes with translation

`life_translation_equivariance` · medium · 15-20 min

- **Spec:** Frozen torus Life on ghost seq<seq<bool>>: Wrap (requires -n <= i < 2n, if-then-else), Rect, At, N8, Rule (B3/S23), `Step(g)` (the seq comprehension of Rule(g[i][j], N8(g, i, j)), with `ensures Rect(Step(g), |g|, |g[0]|)`), and the one-row torus shift `Down(g)` (`Down(g)[i] == g[Wrap(i - 1, |g|)]`). Prove `lemma {:induction false} Equivariant(g) requires |g| > 0 && |g[0]| > 0 && Rect(g, |g|, |g[0]|) ensures Rect(Down(g), |g|, |g[0]|) && Step(Down(g)) == Down(Step(g))`: the update rule has no preferred position, which is why a glider is the same glider wherever it is.
- **Constructs:** per-neighbour transport lemma (Wrap(Wrap(i + d) - 1) == Wrap(Wrap(i - 1) + d)), lifting to the 8-neighbour count, nested forall statements for seq-of-seq extensionality, {:isolate_assertions} as the fix for an out-of-resource extensionality proof
- **Notes:** Restored by the reviewer: the draft dropped it only because the checker's acceptance of {:isolate_assertions} was unconfirmed. It is accepted (not on the Dafny forbidden list in tools/check.py; topic 01 probe). Re-ran p12b: WrapShift, AtDown, N8Down plus the nested-forall extensionality proof under {:isolate_assertions} verify (145 verified in 3 s); the empty-body stub fails; every formulation without isolation is out of resource at 10M (draft p12). GOAL clause: 'if the final step is out of resource, isolate the assertions'; Traps bullet for it. The domain lesson (a symmetry of the simulator) is distinct from the ping-pong medium (buffer protocol); the resource technique itself is taught in topic 01, so the hints may point there.

#### M280 · A falling-sand gravity tick conserves grains

`falling_sand_conserves_grains` · medium · 12-18 min

- **Spec:** Frozen `B(b) = if b then 1 else 0`, back-recursive `Count(s: seq<bool>)`, the synchronous one-column gravity rule `NewCell(c, i)` (index 0 is the floor; a grain stays iff it is on the floor or the cell below is full; an empty cell fills iff the cell above has a grain), `Fall(c)` (the comprehension of NewCell), and `FallGrid(g: seq<seq<bool>>)` (Fall applied to every column) with `Total(g)` (the sum of the column counts). Prove `lemma {:induction false} ColumnConserves(c) ensures Count(Fall(c)) == Count(c)` and `lemma {:induction false} GridConserves(g) ensures Total(FallGrid(g)) == Total(g)`.
- **Constructs:** prefix induction with a boundary carry term, slice extensionality, lifting a per-column fact to a sum over columns
- **Notes:** Probed (p18): the stub fails. Solution path: `Count(Fall(c)[..k]) == Count(c[..k]) + (if 0 < k < |c| && !c[k-1] && c[k] then 1 else 0)` (the grain about to cross the prefix boundary), by induction on k, plus `assert s[..k][..k-1] == s[..k-1]`. The H3 hint gives the carry term. This teaches a different conservation mechanism from the HPP hard (local pairing vs permutation of channels). Dead floor and dead ceiling are named in the GOAL; diagonal sliding is out of scope and the GOAL says so.

#### M281 · Sandpile toppling terminates: a concave potential

`sandpile_toppling_terminates` · medium · 15-20 min

- **Spec:** Frozen sandpile on the path 0..n-1 with sinks beyond both ends (threshold 2): `Topple(h, v)` (h[v] -= 2, each in-range neighbour += 1), back-recursive `Run(h, A)` over a toppling log, `Legal(h, A)`, `Stable`, `NonNeg`, the weight W(n, i) = (i + 1) * (n - i), `Phi(h)` = the sum of W(n, i) * h[i], and lemma PhiUpd (point update of Phi) given with its proof. Write `method Stabilize(h0) returns (h, A: seq<int>) requires NonNeg(h0) ensures Stable(h) && NonNeg(h) && Legal(h0, A) && Run(h0, A) == h && 2 * |A| <= Phi(h0)`. The learner supplies the loop's `decreases` clause and proves TopplePhi (each toppling lowers Phi by exactly 2) and PhiNonNeg.
- **Constructs:** ghost potential in a decreases clause, assign-such-that `var v :| ...`, weighted-sum update lemma, sink boundary via W(-1) = W(n) = 0
- **Notes:** Probed (p07): 12 verified. The second difference W(i-1) + W(i+1) - 2W(i) == -2 is SMT-automatic, so the work is the three PhiUpd calls with boundary cases, the nonnegativity induction and the loop invariants (Legal and Run grow with the log). Returning A rules out a non-toppling 'stabilizer'. The decreases clause lives in the method body (a loop), so no spec split is needed. Prepares the Abelian-sandpile hard (same Topple, Run and Legal).

#### M282 · No tunneling: a speed bound below the wall thickness

`no_tunneling_speed_bound` · medium · 10-15 min

- **Spec:** Frozen `predicate SpeedOK(xs: seq<int>, vmax)` (consecutive sampled positions differ by at most vmax). Prove `lemma {:induction false} Detect(xs, vmax, lo, hi) requires lo <= hi && 1 <= vmax <= hi - lo + 1 && SpeedOK(xs, vmax) && |xs| >= 1 && xs[0] < lo && xs[|xs| - 1] > hi ensures exists i :: 0 <= i < |xs| && lo <= xs[i] <= hi`: a discrete-time overlap check against the wall slab [lo, hi] cannot be skipped over. Then prove `lemma Tight(lo, hi) requires lo <= hi ensures exists xs: seq<int> :: |xs| >= 1 && SpeedOK(xs, hi - lo + 2) && xs[0] < lo && xs[|xs| - 1] > hi && forall i :: 0 <= i < |xs| ==> !(lo <= xs[i] <= hi)`, showing the bound is tight.
- **Constructs:** discrete intermediate-value induction on xs[1..], existential witness lifting by index shift, sequence-literal counterexample
- **Notes:** Probed (p22): the stub fails and the solution verifies (6 verified); the tightness witness is [lo - 1, hi + 1]. Safety core of discrete collision detection: why engines clamp speed to the thinnest collider (or use CCD). Distinct from Dafny 22's swept-segment test (exact geometry of one segment vs one box): here the object is only sampled and the lesson is the speed bound. Replaces a 1-D elastic-particle ordering problem (see open questions).

#### M283 · Integer position Verlet is bit-exactly time-reversible

`verlet_bit_reversible` · medium · 12-18 min

- **Spec:** Frozen `datatype S = S(prev: int, cur: int)`, `Fwd(f: int -> int, s) = S(s.cur, 2 * s.cur - s.prev + f(s.cur))` (position Verlet with an arbitrary integer force field f, in fixed point), `Flip(s) = S(s.cur, s.prev)`, and back-recursive `Run(f, s, n)`. Prove `lemma {:induction false} Reversible(f, s, n) ensures Run(f, Flip(Run(f, s, n)), n) == Flip(s)`. Then, for the frozen velocity form with integer drag `Damp(PV(x, v)) = PV(x + v', v')` with v' = v - v / 4, prove `lemma DampNotReversible() ensures exists a, b :: a != b && Damp(a) == Damp(b)` (integer drag destroys information, so no exact reverse exists).
- **Constructs:** a commuting lemma (Run(f, Fwd(f, s), n) == Run(f, s, n + 1)), induction through a time flip, function-typed parameter, non-injectivity witness
- **Notes:** Probed (p14, p20): the stub fails; the proof is OneStep (Fwd(f, Flip(Fwd(f, s))) == Flip(s), automatic) plus RunFront by induction; the witness is PV(0, 3), PV(0, 4). The Levesque-Verlet bit-reversible MD idea, and why integer engines can rewind exactly. Differs from the replay medium (determinism of a fold) and from Lean's leapfrog reversibility (over R).

#### M284 · Semi-implicit Euler keeps a shadow energy; explicit Euler blows up

`symplectic_vs_explicit_euler` · medium · 15-20 min

- **Spec:** Frozen `datatype PV = PV(x: int, v: int)`, a unit-mass integer spring with stiffness k and dt = 1: `Sym(k, s)` (v' = v - k*x, then x' = x + v'), `Exp(k, s)` (x' = x + v, v' = v - k*x), the n-step SymN and ExpN, `Q(k, x, v) = k*x*x - k*x*v + v*v` (the shadow energy), `E(k, s) = k*x*x + v*v` and `Pow`. Prove: `lemma {:induction false} ShadowConserved(k, s, n) ensures Q(k, SymN(k, s, n).x, SymN(k, s, n).v) == Q(k, s.x, s.v)`; `lemma Bounded(s, n) ensures (var t := SymN(1, s, n); t.x*t.x + t.v*t.v <= 2 * Q(1, s.x, s.v))` (the orbit stays in a fixed ellipse); and `lemma {:induction false} ExplicitGrows(k, s, n) ensures E(k, ExpN(k, s, n)) == Pow(1 + k, n) * E(k, s)`.
- **Constructs:** n-step induction over an integrator, completing the square as an explicit assert, calc with reassociation of a nonlinear product
- **Notes:** Probed (p03, p20): the one-step identities are SMT-automatic, so the holes are the inductions, PosDef (out of resource until `assert 2*Q - (x*x + v*v) == (x - v)*(x - v)`) and Grow (out of resource until a calc with MulAssoc). It is the reason games and MD use semi-implicit Euler, stated as an exact invariant plus an exact drift factor. Lean M122 covers the real-valued energy bound; this is the integer, bit-exact version. An N-mass chain is not included (see open questions).

#### M285 · Uniform-grid neighbour query is complete when the cell size covers the radius

`spatial_hash_neighbor_query` · medium · 15-20 min

- **Spec:** Frozen `datatype P = P(x: int, y: int)`, `CellOf(v, C) = v / C`, `InRadius(p, q, r)` (squared Euclidean distance <= r * r, via a named Sq), `ghost predicate GridOK(pos, grid: map<(int, int), set<int>>, C)` (i in grid[c] iff 0 <= i < |pos| and c is particle i's cell), `Complete(pos, grid, C)` (every particle's cell is a key), and the algorithm `Query(pos, grid, C, r, q)` = the set of i in the union of the 9 buckets around q's cell with InRadius. Prove `lemma QueryExact(...) requires 0 < C && 0 <= r <= C && GridOK && Complete ensures forall i :: i in Query(...) <==> 0 <= i < |pos| && InRadius(pos[i], q, r)`. Then prove `lemma TooSmallCells() ensures exists pos: seq<P>, grid: map<(int, int), set<int>>, C: int, r: int, q: P, i: int :: 0 < C < r && 0 <= i < |pos| && GridOK(pos, grid, C) && Complete(pos, grid, C) && InRadius(pos[i], q, r) && i !in Query(pos, grid, C, r, q)` (an instance where a neighbour is missed).
- **Constructs:** Euclidean division facts with a symbolic divisor, a nonlinear monotonicity helper lemma, set comprehension over map buckets, counterexample instance
- **Notes:** The query is frozen: a brute-force query would satisfy any input/output spec. Probed (p03, p05 re-run): `-C <= x - q <= C ==> -1 <= x/C - q/C <= 1` runs out of resource empty, and so does `dx*dx <= r*r ==> -r <= dx <= r`. Both verify with `lemma MulLe(c, a, b) requires c > 0 && a <= b ensures c * a <= c * b` and `x == C * (x / C) + x % C`, and the 9-cell query then verifies (10 verified). Soundness is mostly automatic. Give the MulLe statement in H2.

#### M286 · Sweep-and-prune along x finds every overlapping pair

`sorted_sweep_and_prune` · medium · 12-18 min

- **Spec:** Frozen Box, WF and Overlap (closed intervals on both axes), `AllPairs(bs) = set i, j | 0 <= i < j < |bs| && Overlap(bs[i], bs[j]) :: (i, j)`, `SortedMin(bs)` (pairwise by minx), and the frozen pruned sweep `SweepFrom(bs, i, j)` (stop at the first j with bs[j].minx > bs[i].maxx; otherwise test Overlap and continue) with `SAP(bs)` = the union over i of SweepFrom(bs, i, i + 1). Prove `lemma SAPExact(bs) requires SortedMin(bs) && forall i :: 0 <= i < |bs| ==> WF(bs[i]) ensures SAP(bs) == AllPairs(bs)`.
- **Constructs:** pruning lemma from sortedness (everything past the break is separated on x), recursion over a pair index, set-of-tuples extensionality
- **Notes:** Freezing the sweep is what rules out a brute-force double loop. Probed (p01): a loop version of this sweep with set invariants verifies after one assert (`forall b :: j <= b < |bs| ==> !Overlap(bs[i], bs[b])`). The functional version needs the same pruning fact as a lemma, by induction on j, plus a per-i lemma `SweepFrom(bs, i, j) == set b | j <= b < |bs| && Overlap(bs[i], bs[b]) :: (i, b)`. The functional form is not probed end to end; the pilot should confirm 12-18 min. One axis, already sorted; the sweep-line hard adds endpoint events, an active set and unsorted input.

#### H155 · An event-driven single-server queue simulator agrees with Lindley's recursion

`event_driven_queue_matches_lindley` · hard · 45-75 min

- **Spec:** Frozen `const S := 5`, Dep (Lindley) and `Deps(a, k)` (the first k departures), nondecreasing nonnegative arrivals a, `datatype St = St(clock: int, next: nat, done: nat, busy: bool, free: int, log: seq<int>)`, Init, and two guarded events processed earliest-first: `Arrive` (enabled if next < |a| and the server is idle or a[next] < free; clock := a[next]; an idle server starts service until clock + S), and `Depart` (enabled if busy and no arrival is strictly earlier, i.e. next == |a| or free <= a[next]; clock := free; log the departure; start the next waiting job at free + S or go idle). Safety (frozen): `log == Deps(a, done)`, clock never decreases across a step, and when next == |a| && !busy, log == Deps(a, |a|). `Inv` is a hole.
- **Constructs:** discrete-event state machine with an earliest-event-first guard, inductive invariant discovery, relating a simulator to a recursive analytic model
- **Milestones:**
  1. lemma InitInv(a) requires Sorted(a) && nonneg ensures Inv(a, Init())
  2. lemma ArriveInv(a, s) requires Sorted(a) && Inv(a, s) && CanArrive(a, s) ensures Inv(a, Arrive(a, s)) && Arrive(a, s).clock >= s.clock
  3. lemma DepartInv(a, s) requires Sorted(a) && Inv(a, s) && CanDepart(a, s) ensures Inv(a, Depart(a, s)) && Depart(a, s).clock >= s.clock
  4. lemma InvSafe(a, s) requires Inv(a, s) ensures s.log == Deps(a, s.done) && (s.next == |a| && !s.busy ==> s.log == Deps(a, |a|))
- **Notes:** Solution path (one line): find the 8-conjunct invariant, after which every obligation verifies with an empty body (p21 re-run: 13 verified). Conjunct roles for the SKELETON: counters ordered; busy iff a job is waiting or in service; the log is the Lindley prefix; free time = Lindley departure of the job in service; every arrived job arrived no later than the clock; the clock is no later than the next arrival; an idle server's last departure is no later than the clock; the clock is nonnegative. Ties go to departure first, and the GOAL says so. Builds on the Lindley medium; its DES discipline comes from the causal-loop medium. Low end of hard: the difficulty is invariant discovery.

#### H156 · Conservative parallel DES (Chandy-Misra-Bryant) never receives a straggler

`conservative_pdes_no_straggler` · hard · 40-75 min

- **Spec:** Frozen: 2 logical processes (`type Pid = p: int | 0 <= p < 2`, Other(p) = 1 - p), `const LOOK := 2` (lookahead), `datatype Msg = Msg(ts: int, isReal: bool)` (real events and null messages), `datatype LP = LP(lvt: int, inClock: int, lastSent: int, pending: set<int>, trace: seq<int>)`, `datatype St = St(lp: seq<LP>, ch: seq<seq<Msg>>)` (ch[p] is the FIFO channel into p from Other(p)), Init (all clocks 0, initial pending events >= 0, empty channels and traces), and `Next(s, s') = exists st: Step :: NextStep(s, s', st)` over `datatype Step = SendStep(p, m) | RecvStep(p) | ProcessStep(p, t) | ScheduleStep(p, t)`. Send(p, m): m.ts >= lvt + LOOK and m.ts >= lastSent; lastSent := m.ts; append m to ch[Other(p)]. Recv(p): ch[p] nonempty; pop the head m; inClock := m.ts; a real message adds m.ts to pending. Process(p, t): t in pending, t is the minimum of pending, and t <= inClock (the CMB safe-time rule); lvt := t, pending := pending - {t}, trace := trace + [t]. Schedule(p, t): t >= lvt; pending := pending + {t}. Safety (frozen): for both LPs, NonDecreasing(trace) and every message in ch[p] has ts >= lp[p].lvt. Inv is a hole.
- **Constructs:** multi-component state machine with FIFO channels as seqs, invariant across sender and receiver state, safe-time reasoning, Step datatype for Next
- **Milestones:**
  1. lemma InitInv(s) requires Init(s) ensures Inv(s)
  2. lemma SendInv / RecvInv / ProcessInv / ScheduleInv(s, s', ...) requires Inv(s) && <action>(s, s', ...) ensures Inv(s'), then NextInv by `var st: Step :| NextStep(s, s', st)` and a match
  3. lemma InvSafe(s) requires Inv(s) ensures Safety(s)
- **Notes:** Reviewer probed it end to end at obligation level (r9): with the right Inv all 4 action lemmas, InitInv, InvSafe and NextInv verify with empty bodies (19 verified); Inv = WF makes InvSafe fail, so the stub fails. Solution path (one line): per LP, Inv = lvt <= inClock; pending >= lvt; trace entries <= lvt and trace sorted; channel sorted; every channel entry between the receiver's inClock and the sender's lastSent; AND the receiver's inClock <= the sender's lastSent. The draft's list missed that last conjunct, and without it Send is not preserved (r9c: 4 errors), so the SKELETON must name its role ('what the receiver has seen never exceeds what the sender has sent'). Retiered to 40-75 min because the obligations are automatic once Inv is found. Use the Step datatype: a multi-binder `var p, m, t :|` crashes Dafny 4.11 (r8a). Never name a field `real` (keyword). Safety does not use LOOK; the GOAL says lookahead and null messages exist for progress (Lean). Distinct from the causal-loop medium (causality distributed across channels) and from Dafny 11 Chandy-Lamport (a snapshot protocol, not a simulator).

#### H157 · Rollback netcode: re-simulating after a misprediction reproduces the authoritative state

`rollback_netcode_resimulation` · hard · 60-120 min

- **Spec:** Frozen: a deterministic `step: (int, int, int) -> int` (state, local input, remote input) as a parameter, `Sim(step, s0, ls, rs)` (fold over paired inputs), `const RING := 8`, `const MAXPRED := 7`, `Pred(R)` (repeat the last confirmed remote input, or 0), and `datatype Peer = Peer(f: nat, c: nat, L: seq<int>, R: seq<int>, P: seq<int>, ring: seq<int>, cur: int)`. L holds the local inputs (|L| == f), R the confirmed remote inputs (|R| == c), and P the predicted remote inputs used for frames c..f-1. The ring of 8 snapshots holds the state after k frames in slot k % 8. Advance(li) requires f - c < MAXPRED: step with Pred(R), record the prediction and the snapshot. Confirm(ri) requires c < f. On a hit (ri == P[0]) it only advances c. On a miss it restores ring[c % 8] and re-simulates frames c..f-1 with L and the new predictions through the frozen recursive `Resim`, rewriting the ring and cur. Safety (frozen): ring[c % 8] == Sim(step, s0, L[..c], R), and c == f ==> cur == Sim(step, s0, L, R). Inv is a hole.
- **Constructs:** fold over paired input logs, ring buffer indexed by frame % 8 within a bounded window, a recursive re-simulation function with a correctness lemma, state-machine invariant over predicted vs confirmed inputs
- **Milestones:**
  1. lemma SimSnoc(step, s, ls, rs, l, r) requires |ls| == |rs| ensures Sim(step, s, ls + [l], rs + [r]) == step(Sim(step, s, ls, rs), l, r)
  2. lemma ResimOK(...): Resim from the confirmed snapshot over L[c..f] and the new predictions returns Sim(step, s0, L, R' + P') and leaves slot k % 8 equal to the partial Sim, for c <= k <= f
  3. lemma AdvanceInv(step, s0, p, li) requires Inv(p) && p.f - p.c < MAXPRED ensures Inv(Advance(p, li))
  4. lemma ConfirmInv(step, s0, p, ri) requires Inv(p) && p.c < p.f ensures Inv(Confirm(p, ri)) (hit and miss branches)
  5. lemma InvSafe(p) requires Inv(p) ensures Safety(p)
- **Notes:** Solution path (one line): Inv = lengths agree; f - c <= MAXPRED; cur == Sim(s0, L, R + P); and for c <= k <= f, ring[k % 8] == Sim(s0, L[..k], (R + P)[..k]); a hit leaves R + P unchanged, a miss uses ResimOK. Slots k % 8 are distinct within the window (constant modulus, handled by Z3 as in p15/p16/r1); Advance overwrites slot (f + 1) % 8, which belonged to frame f - 7 < c. Builds on the replay medium's snoc lemma (p19, r3). Models the GGPO save/load/advance loop. Not probed end to end; fallback if the ring indexing hits resource limits: map<int, int> snapshots keyed by frame.

#### H158 · In-place Life with two line buffers equals the double-buffered step

`life_in_place_line_buffers` · hard · 60-120 min

- **Spec:** Frozen dead-border Life: Bit (0 outside the row), Rule (B3/S23), ghost GRow(g, i, w) (all-false outside the grid), an `opaque` pointwise cell rule, the `ghost function NextCell(g, i, j)` and `ghost function Grid(a: array2<bool>)`. `method StepInPlace(a: array2<bool>, up: array<bool>, mid: array<bool>) requires a.Length0 > 0 && a.Length1 > 0 && up.Length == mid.Length == a.Length1 && up != mid modifies a, up, mid ensures forall i, j :: 0 <= i < a.Length0 && 0 <= j < a.Length1 ==> a[i, j] == NextCell(old(Grid(a)), i, j)`. GOAL: update a in place, using only up (old row i-1) and mid (old row i) as scratch, as embedded CA and image kernels do. `BANNED: new`.
- **Constructs:** in-place array2 update with frame reasoning (rows below i are untouched), line-buffer invariants, opaque cell rule to control resource use, 8-neighbour count from mixed sources (buffers and live rows)
- **Milestones:**
  1. method Count(up, mid, a, i, j) returns (n) ensures n == N8 of old(Grid(a)) at (i, j), given up == old row i-1, mid == old row i, and row i+1 of a still old (border cases included)
  2. inner-loop invariant: after copying row i into mid, cells < j of row i are new, cells >= j and rows > i are old, and mid == old row i
  3. outer-loop invariant: rows < i hold NextCell, rows >= i are old, and up == GRow(old grid, i - 1)
- **Notes:** Probed (p10 re-run): an in-place solution verifies (9 verified) only with the opaque cell function and one explicit `assert forall c :: ... Cell(prev, cur, down, c) == Want(g, i, c, W)` before the inner loop; otherwise out of resource, so the trap goes into Traps. `BANNED: new` is enforceable: the checker's BANNED match is textual and language-agnostic (tools/check.py banned_hits), which settles the draft's open question. Residual gap: a learner can still copy the grid into a seq<seq<bool>> value without allocating; the result is correct, so the spec cannot reject it, and the adversarial review flags it. Solution path (one line): the line-buffer loop with the three milestone invariants. Distinct from the ping-pong medium: reads and writes alias, and the buffers carry the overwritten rows.

#### H159 · The HPP lattice gas conserves mass and momentum exactly

`hpp_lattice_gas_conservation` · hard · 60-120 min

- **Spec:** Frozen: `datatype Cell = Cell(n: bool, e: bool, s: bool, w: bool)` (velocity channels), `Collide(c)` (exactly the head-on pairs N+S and E+W swap; everything else is unchanged), Wrap (+-1), Rect, the torus streaming `Stream(g)` (new[i][j] = Cell(g[Wrap(i+1)][j].n, g[i][Wrap(j-1)].e, g[Wrap(i-1)][j].s, g[i][Wrap(j+1)].w)), `Step(g) = Stream(CollideAll(g))`, the back-recursive double sum `Total(g, q: Cell -> int)` and the quantities Mass, Px = #e - #w, Py = #n - #s. Prove `lemma Conserve(g, h, w) requires Rect(g, h, w) ensures Total(Step(g), Mass) == Total(g, Mass) && Total(Step(g), Px) == Total(g, Px) && Total(Step(g), Py) == Total(g, Py)`.
- **Constructs:** double sums over a 2-D torus, cyclic-shift invariance of a sum, congruence of sums under a per-cell invariant, linearity of Total, function-typed quantity parameter
- **Milestones:**
  1. lemma CellLaws(c) ensures Mass(Collide(c)) == Mass(c) && Px(Collide(c)) == Px(c) && Py(Collide(c)) == Py(c)
  2. lemma TotalCongruent(g, q): if q(Collide(c)) == q(c) for every cell then Total(CollideAll(g), q) == Total(g, q)
  3. lemma ShiftSum(s) requires |s| > 0 ensures Sum(seq(|s|, j requires 0 <= j < |s| => s[Wrap(j - 1, |s|)])) == Sum(s), and the j + 1 form
  4. lemma StreamChannels(g): for each channel, Total(Stream(g), channel) == Total(g, channel) (row shift of the row sums for n/s, shift inside each row for e/w)
  5. lemma Linear(g): Total of Mass/Px/Py equals the matching combination of channel totals
- **Notes:** Probed (p13 re-run): CellLaws is automatic and a wrong rotating rule fails Px. Reviewer probe r10: the Wrap-indexed shift-sum milestone verifies via SumConcat and one sequence-equality assert per direction (6 verified), so the milestone is stated in that form. Solution path (one line): channel totals are each preserved by streaming (a cyclic shift) and collision preserves per-cell quantities, combined by linearity. The 2-D assembly (Total over rows of row sums, linearity) is not probed; expect `{:induction false}` lemmas and named per-channel functions (Bn, Be, ...) for triggers. A genuine lattice-gas automaton (Hardy-Pomeau-de Pazzis), distinct from falling sand (local pairing) and Life.

#### H160 · The Abelian sandpile: every stabilization topples the same sites equally often

`abelian_sandpile_least_action` · hard · 45-90 min

- **Spec:** Frozen (shared with the termination medium): Topple, back-recursive Run(h, A), Legal(h, A), Stable(h), InRange(n, A), and the back-recursive `Count(A, v): nat` (how often site v toppled). Prove `lemma Abelian(h, A, B) requires InRange(|h|, A) && InRange(|h|, B) && Legal(h, A) && Legal(h, B) && Stable(Run(h, A)) && Stable(Run(h, B)) ensures Run(h, A) == Run(h, B) && forall v :: Count(A, v) == Count(B, v)` (the strong Abelian property on a path with sinks at both ends, threshold 2).
- **Constructs:** closed form of a fold (configuration depends only on toppling counts), least-action induction over a legal log, contradiction with stability, prefix legality
- **Milestones:**
  1. lemma {:induction false} ClosedForm(h, A) requires InRange(|h|, A) ensures forall v :: 0 <= v < |h| ==> Run(h, A)[v] == h[v] + Count(A, v - 1) + Count(A, v + 1) - 2 * Count(A, v)
  2. lemma PrefixLegal(h, A, m) requires Legal(h, A) && 0 <= m <= |A| ensures Legal(h, A[..m])
  3. lemma {:induction false} LeastAction(h, A, B) requires InRange(|h|, A) && InRange(|h|, B) && Legal(h, A) && Stable(Run(h, B)) ensures forall v :: Count(A, v) <= Count(B, v)
- **Notes:** Probed (p06 re-run): the full solution verifies, 15 verified, about 60 lines; the Abelian stub is out of resource, so it fails. Solution path (one line): ClosedForm by snoc induction, then LeastAction (if v topples next in A while Count(A', v) == Count(B, v), the closed form gives Run(h, B)[v] >= Run(h, A')[v] >= 2, contradicting stability), applied both ways, then ClosedForm. Uses least action instead of the local-confluence route: shorter in Dafny, and needs no termination measure (that is the medium). Trap: Count must be nat, or the base case fails.

#### H161 · Sweep-line broad phase over endpoint events is sound and complete

`sweep_line_broad_phase` · hard · 60-120 min

- **Spec:** Frozen: Box, WF, Overlap and AllPairs from the easy and medium, `Norm(a, b)` (the pair as (min, max)), `YOverlap`, `datatype Ev = Ev(x: int, start: bool, id: int)`, the event order `Before(e1, e2)` (smaller x first; at equal x a start precedes an end, so touching boxes overlap), `SortedEv(ev)` (pairwise !Before(ev[j], ev[i]) for i < j), `ghost predicate EventsOf(bs, ev, sIdx, eIdx)` (ev holds exactly one start event at minx and one end event at maxx per box, at positions sIdx[i] and eIdx[i], and nothing else), and the frozen sweep fold `Sweep(bs, ev)` over a state (active: set<int>, out: set<(int, int)>). A start event reports `set a | a in active && YOverlap(bs[a], bs[id]) :: Norm(a, id)` and adds id; an end event removes id. Prove `lemma SweepExact(bs, ev, sIdx, eIdx) requires (forall i :: 0 <= i < |bs| ==> WF(bs[i])) && SortedEv(ev) && EventsOf(bs, ev, sIdx, eIdx) ensures Sweep(bs, ev).out == AllPairs(bs)` for unsorted input boxes.
- **Constructs:** position reasoning in a sorted event permutation, active-set invariant of a sweep fold, interval-interleaving characterization of overlap, tuple normalization
- **Milestones:**
  1. lemma StartBeforeEnd: WF(bs[i]) ==> sIdx[i] < eIdx[i] (from SortedEv and the tie rule)
  2. lemma XOverlapIffInterleave: for i != j with sIdx[i] < sIdx[j], (bs[j].minx <= bs[i].maxx) <==> sIdx[j] < eIdx[i]
  3. lemma ActiveInv: after the first k events, active == {i | sIdx[i] < k <= eIdx[i]}
  4. lemma OutInv: after the first k events, out == the set of Norm(i, j) with i != j, Overlap(bs[i], bs[j]) and max(sIdx[i], sIdx[j]) < k
- **Notes:** The sweep is frozen so that a brute-force double loop cannot satisfy the spec. Solution path (one line): a start and an end event are never tied under Before, so sorted order decides every start/end comparison strictly; that gives the interleaving lemma, then the two fold invariants by induction on k. Probed parts: tuple set comprehensions over named functions and the sorted-sweep pruning (p01). The fold itself is not probed. Name Norm and YOverlap as functions so the comprehension has a trigger (the topic 19 rule). Distinct from the sorted SAP medium: events, an active set, and unsorted boxes.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Timing wheel easy: the draft spec admits dropping every pending timer; the pointwise no-loss clause is automatic | yes | review/r1_wheel.dfy: `TickBad` that returns `St(s.now + 1, [{}, {}, {}, {}, {}, {}, {}, {}], s.slots[k])` satisfies all three draft ensures (Inv, now, fired) with an empty proof. The added ensures `forall t :: t in Pending(Tick(s)) <==> t in Pending(s) && t.due != s.now + 1` verifies with an empty body for the correct Tick, as do Inv and fired; a Schedule action also verifies empty. 11 verified. |
| Causal loop reshaped: spec lemma without the clock parameter; the learner finds the generalization | yes | review/r2_causal.dfy: `lemma {:induction false} Monotone(q, h, fuel) requires Sorted(q) && Causal(h) ensures NonDecreasing(Run(q, h, fuel))` with an empty body fails. A helper Gen(q, h, fuel, now) (all q[i].time >= now, ensures every trace entry >= now) plus InsertAllOK, a multiset-membership forall, and 3 unfolding asserts verifies. The AcausalBreaks witness `h := (e: Event) => [Event(e.time - 1, 0)]`, q := [Event(5, 1)] needs explicit unfolding asserts (h(q[0]), q[1..] == [], InsertAll([], ...), Run(..., 1)) and `t[0] == 5 && t[1] == 4`. 12 verified, 1 error (the stub). |
| Stable insert with an existential decomposition postcondition | yes | Not probed by the draft (p08 only proved sortedness and the multiset). review/r4_easy.dfy: the inline proof with `var k :\| 0 <= k <= \|q[1..]\| && ... ` is 'Verification out of resource (InsertSpec)'. review/r5_insert.dfy: a named `predicate SplitAt(q, e, k)`, `lemma {:induction false} Split(q, e) returns (k: int) ensures SplitAt(q, e, k)` with a calc using `[q[0]] + q[1..][..k1] == q[..k]` and `q[1..][k1..] == q[k..]`, and sortedness from the position formula, verify: 7 verified. |
| Replay seek with ghost s0 and log forces the snapshot | yes | review/r3_replay.dfy: `method Seek(step, ghost s0, ghost log, snaps: map<int, State>, tail: seq<Input>, t) requires Recorded(...) && 0 <= t <= \|log\| && tail == log[t / K * K .. t] ensures s == Sim(step, s0, log[..t])`, solved by s := snaps[t / K * K] plus a loop with SimSnoc and the slice fact: 5 verified (base in snaps follows automatically with const K). review/r3b_cheat.dfy: `s := Sim(step, s0, log[..t])` is rejected: 'ghost variables such as s0 are allowed only in specification contexts'. |
| CMB end to end at obligation level, with the corrected invariant | yes | review/r9_cmbstep.dfy: 2 LPs, seq channels, Send/Recv/Process/Schedule, Next over `datatype Step`; with Inv per LP = lvt <= inClock, pending >= lvt, trace <= lvt, trace sorted, channel sorted, inClock <= every channel entry <= sender.lastSent, AND inClock <= sender.lastSent, all four action lemmas, InitInv, InvSafe and NextInv verify with empty bodies (19 verified). review/r9c_draftinv.dfy: the draft's Inv without the last conjunct fails Send (4 errors). review/r9b_trueinv.dfy: Inv = WF makes only InvSafe fail, so the stub fails. |
| Multi-binder such-that over a disjunction of actions | **no** | review/r8a.dfy: `var p: Pid, m: Msg, t: int :\| Send(s, s', p, m) \|\| Recv(s, s', p) \|\| Process(s, s', p, t) \|\| Schedule(s, s', p, t);` gives 'Internal error occurred during verification: Boogie program had 3 resolution errors: undeclared identifier: $as#m0#0 ... $as#t0#0' in Dafny 4.11 (also with Pid = int and with primes renamed). A small 2-binder repro (r7c.dfy) does not crash, so the trigger is binders absent from some disjuncts in a larger context. Workaround (r9): `datatype Step` + `var st: Step :\| NextStep(s, s', st)`. |
| `real` as a datatype field name | **no** | review/r6_cmb.dfy: `datatype Msg = Msg(ts: int, real: bool)` gives 'invalid formal-parameter name in datatype constructor' (real is a type keyword). Use isReal. |
| HPP streaming: sum invariance of a Wrap-indexed row shift | yes | review/r10_hpp.dfy: with back-recursive Sum and {:induction false} SumConcat, `Sum(seq(\|s\|, j requires 0 <= j < \|s\| => s[Wrap(j - 1, \|s\|)])) == Sum(s)` (assert r == [s[w-1]] + s[..w-1]) and the j + 1 form (assert r == s[1..] + [s[0]]) verify: 6 verified. The 2-D assembly is still unprobed. |
| {:isolate_assertions} accepted by the checker; torus Life translation equivariance | yes | tools/check.py Dafny forbidden list (lines 87-92) is assume, expect, {:axiom}, {:extern}, {:verify false}, {:only}/{:focus}: isolate_assertions is not on it, and plan/catalog/dafny/01 records it as accepted with no warning. Re-ran p12b.dfy: `lemma {:isolate_assertions} Equivariant(g) ensures Step(Down(g)) == Down(Step(g))` with WrapShift/AtDown/N8Down: 145 verified, 1 error (StubEquivariant, empty body), 3 s. |
| BANNED can ban a keyword in Dafny | yes | tools/check.py banned_hits: language-agnostic word-boundary regex over the source with spec regions blanked and comments stripped, so `BANNED: new` rejects `new` anywhere in learner code (plan/catalog/dafny/01 also notes 'BANNED is textual'). |
| Fixed-timestep accumulator easy | yes | review/r4_easy.dfy: `steps := total / DT; acc2 := total % DT; if steps > MAXSTEPS { steps := MAXSTEPS; }` verifies against all 4 ensures. A variant that sets acc2 := 0 when clamped also verifies (both are legitimate 'drop the backlog' policies; the spec leaves acc2 free only in the clamped case). Draft p20 stub `steps := 0; acc2 := acc` fails (re-run: 11 verified, 1 error). |
| Tuple-valued set comprehension as the brute-force pair spec | yes | Draft p01_aabb.dfy: `ghost function AllPairs(bs: seq<Box>): set<(int, int)> { set i, j \| 0 <= i < j < \|bs\| && Overlap(bs[i], bs[j]) :: (i, j) }` has no trigger warning; a sorted sweep loop with an early break verifies with 2 invariants and one assert. |
| Existential witness for the AABB overlap easy | yes | Draft p01_aabb.dfy: OverlapTest with the max-of-mins witness assert verifies; without it the postcondition fails. Same witness pattern as Dafny 22's SweptCorrect. |
| Ping-pong double buffering with two array2 references | yes | Re-ran p23_pp.dfy: 14 verified. Invariants over Life(g, h, w)[r][c] are out of resource (draft); pointwise NextCell works. |
| Nonlinear facts for the spatial hash (symbolic cell size C) | yes | Draft p03: CellNear empty is out of resource. Re-ran p05_hash2.dfy with MulLe and the 9-cell query: 10 verified. |
| One-step integrator identities and explicit-Euler growth | yes | Draft p03/p20: the one-step Q and E identities verify with empty bodies; PosDef needs the completed-square assert; Grow needs a calc with MulAssoc. Re-ran p20_misc.dfy: 11 verified, 1 error (AdvanceStub, intended). |
| Integer position-Verlet reversibility for arbitrary f: int -> int | yes | Draft p14_verlet.dfy: stub fails; OneStep plus RunFront verifies (5 verified). Damp non-injectivity witness PV(0, 3), PV(0, 4) (3 - 3/4 == 4 - 4/4 == 3). |
| Abelian sandpile least-action proof on a path with sinks | yes | Re-ran p06_sandpile.dfy: 15 verified, AbelianStub 'Verification out of resource' (so the stub fails). |
| Sandpile termination: concave potential as a decreases clause | yes | Draft p07_sandterm.dfy: W(n, i) = (i + 1) * (n - i), PhiUpd, TopplePhi and a Stabilize loop with `decreases Phi(h)`: 12 verified. |
| Event-driven single-server queue matches Lindley | yes | Re-ran p21_queue.dfy: with the 8-conjunct Inv, StepA and StepD verify with empty bodies: 13 verified. |
| In-place Life with line buffers | yes | Re-ran p10_linebuf.dfy: 9 verified, with an opaque Cell function and one explicit forall assert before the inner loop; transparent Cell is out of resource (draft). |
| Lindley closed form, falling sand, no-tunneling, replay snoc | yes | Draft p09 (4 verified, stub fails both ensures), p18 (6 verified with the carry-term prefix lemma), p22 (6 verified, tightness witness [lo - 1, hi + 1]), p19 (5 verified with SimSnoc). |
| HPP per-cell collision laws | yes | Re-ran p13_hpp.dfy: CellLaws automatic; the wrong rotating rule fails Px (5 verified, 1 error, intended). |
| Hashed timing wheel obligations automatic (why it is an easy) | yes | Draft p15/p16 and review/r1_wheel.dfy: Inv preservation, firing and the pointwise no-loss clause are automatic once Tick is right, even for a two-level wheel. |
| Time Warp GVT lower bound (problem dropped as too automatic) | yes | Draft p17_gvt.dfy: LB(g, s) && Inv(s) && Next(s, s') ==> LB(g, s') verifies with an empty body over 3 LPs. The feature works; the problem was dropped because it is not a medium. |

**Open questions for the topic pilot:**

- Time Warp (optimistic PDES): 'GVT never decreases / a rollback never goes below GVT' is SMT-automatic with a lower-bound formulation (p17), so it was dropped. Options: an easy, a Lean problem over traces, or a hard with anti-messages and fossil collection (the anti-message cancellation invariant may be substantial enough).
- The N-mass spring chain with symplectic Euler was not included. The single-oscillator medium covers the shadow energy, and the chain's invariant needs quadratic forms over sums. Consider it for Lean 07, or as a Dafny hard with N := 3 fixed.
- The 1-D multi-particle elastic system was replaced by the no-tunneling medium. Equal-mass 1-D elastic collisions are velocity swaps (momentum and energy conservation become permutation-of-sums facts), and unequal masses need rationals. If Dafny 22 wants particle ordering, a hard could prove 'free motion plus relabeling by sorting equals velocity exchange'.
- Coordinate with Dafny 22 (whose probes include a swept-segment-vs-box test with a 'tunnels' counterexample and the same max-of-mins witness): agree on one Box datatype and closed-interval convention, and decide which topic hosts the AABB-overlap easy, so it is not built twice.
- The Dafny 4.11 crash on a multi-binder such-that (`var p: Pid, m: Msg, t: int :| A(p, m) || B(p) || ...` gives an internal Boogie error 'undeclared identifier $as#m0#0') should go into BUILD_SPEC 14's Dafny pin facts, and other state-machine topics (11, 12, 18, 20) should check that none of their frozen Next predicates or solutions rely on that shape.
- HPP (2-D assembly), rollback and the sweep-line fold are still unprobed end to end. The topic pilot should build them first, to confirm the 30 min-2 h estimate at the 10M resource limit. The functional SAP medium should also be piloted, since only its loop form was probed.
- The ping-pong medium and the translation-equivariance medium both use torus Life; their frozen Wrap definitions differ (+-1 domain vs -n <= i < 2n). Pick one Wrap for the topic before building either.

<details><summary>Reviewer's changes to the draft</summary>

- timing_wheel_tick: added the frozen ensures `forall t :: t in Pending(Tick(s)) <==> t in Pending(s) && t.due != s.now + 1`. Without it, a Tick that empties every slot met the spec (probed r1: TickBad verifies). The pointwise clause is automatic, so the problem stays an easy.
- causal_event_loop: the frozen lemma no longer takes the `now` parameter (that parameter was the generalization the problem was meant to teach). The learner must invent the clock-lower-bound helper. Probed r2: the stub fails and the solution verifies. Typed the existential binders in AcausalBreaks and noted the unfolding asserts the witness needs.
- stable_event_queue_insert: the draft's decomposition spec had never been probed. An inline `:|` proof runs out of resource (r4). A named SplitAt predicate plus a witness-returning lemma and a calc verifies (r5). Raised the time to 15-20 min and moved the resource trap into the notes.
- replay_seek_from_snapshots: s0 and log are now ghost parameters, and only `tail == log[t / K * K .. t]` is executable. This forces the snapshot path, since replaying from s0 no longer compiles (r3b), and the solution still verifies (r3).
- conservative_pdes_no_straggler: corrected the solution-path invariant by adding `receiver.inClock <= sender.lastSent`. Without it the draft's Inv is not inductive: Send fails (r9c). Probed end to end at obligation level (r9: 19 verified, empty bodies). Froze Next over a `datatype Step`, because a multi-binder `:|` crashes Dafny 4.11 (r8a). Renamed the field `real` (a keyword) to `isReal` and `L` to `LOOK`. Spelled out lastSent, the pending update and Pid. Retiered to 40-75 min.
- Added medium life_translation_equivariance. The draft dropped it only because it was unsure whether the checker accepts {:isolate_assertions}. The checker does accept it (it is not on the forbidden list), and p12b re-verified: 145 verified, stub fails.
- life_in_place_line_buffers: settled the BANNED open question (BANNED is textual and language-agnostic in tools/check.py, so `BANNED: new` works). Made the opaque cell rule part of the frozen spec and wrote out the range in the ensures.
- hpp_lattice_gas_conservation: replaced the slice-rotation milestone with the Wrap-indexed shift-sum form that streaming actually needs, and probed it (r10: 6 verified).
- no_tunneling_speed_bound: wrote out the Tight lemma's existential completely (typed binder, |xs| >= 1, no sample in [lo, hi]). Noted how it differs from Dafny 22's swept-segment tunneling problem.
- spatial_hash_neighbor_query: wrote out GridOK and the TooSmallCells existential completely.
- sorted_sweep_and_prune: flagged that only the loop form was probed. Added the per-i SweepFrom characterization lemma to the solution path.
- rollback_netcode_resimulation: added |ls| == |rs| to the SimSnoc milestone and explained why Advance overwriting slot (f + 1) % 8 is safe.
- sandpile_toppling_terminates: the decreases clause is on a loop in the body, so no spec split is needed. Removed the conditional remark.
- fixed_timestep_accumulator: recorded that clamping to acc2 := 0 also passes (r4) and that this is an accepted policy, so the GOAL says either is valid.
- Modeling rules: added the Step-datatype rule for Next, the ghost-parameter rule for forcing a data source, the witness-extraction resource rule, the `real` keyword trap, and the Box convention shared with Dafny 22.
- features_checked: added reviewer probes r1-r10 (wheel loophole, causal reshape, insert decomposition, ghost replay, CMB end to end, the such-that crash, the `real` keyword, HPP shift sums, isolate_assertions and BANNED acceptance, accumulator variant). Re-ran p06, p10, p13, p20, p21, p23, p05 and p12b and confirmed their counts. Re-labeled the GVT row ok: true, because the feature works and only the problem was dropped.
- open_questions: removed the two answered questions (BANNED keywords, isolate_assertions). Added the Dafny 22 coordination, the such-that crash pin fact, which hards are still unprobed, and the shared Wrap definition.

</details>
