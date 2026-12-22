# Verus 23 · Simulation engine kernels

Catalog section for `verus/medium|hard/23_simulation_engine_kernels/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E149, E150, E151, E152, M275. The learner solved M275 on the first `./check`, with no hints, in about 10-15 min by its own estimate. That is weak evidence about difficulty. The checkpoints it tried behaved as documented.)

- **Shape:** an exec struct, a spec step on unbounded `int`s, and a fold over the inputs. M275's names: `struct Particle { x: i32, v: i32 }`, `struct State { x: int, v: int }`, methods `wf(self)` and `state(self) -> State`, free spec fns `clamp(x, lo, hi)`, `next(s: State, a: int) -> State` and `run(s, acc: Seq<i32>)` (recursion on `drop_last()`/`last()`). Exec fns are `step` and `simulate`. Reuse `State`/`state()`/`next`/`run`/`step`/`simulate` for later integrators and replays, unless the catalog freezes another signature.
- **Contracts:** `requires old(p).wf()` plus input ranges; `ensures final(p).state() == next(old(p).state(), …)` (or `run(…, acc@)`), then `final(p).wf()`. Always write `old(..)`/`final(..)`. The exact clause is separate from `wf`, so a do-nothing body fails.
- **Copy verbatim from the frozen regions (built files win over older catalog names):**
  - E149: `xs`, `stream(seed: u32, k: nat)` (M280).
  - E150: `DT`, `MAX_FRAME`, `Clock { acc, steps, consumed: Ghost<int> }`, `clamped`, `wf(&self)` (M276).
  - E152: `Aabb` (`Clone, Copy`; fields in the order `min_x, min_y, max_x, max_y`), free fns `wf(b)`, `contains`, `overlaps` (M281, H153).
  - E151: `W`, `Ev { t, id }`, `Wheel`. M284/H160 use a different `Ev { t, seq, kind }`; say so in the GOAL.
- **Names:** `wf` is a method on state structs, but a free fn for `Aabb`. Constants are `UPPER_SNAKE` (`V_MAX`, not the catalog's `VMAX`), with Q16.16 values in hex and the real unit in a comment. No namespaces: everything sits at top level in one `verus! { … } // verus!`. Only a cost-counter problem adds a frozen `mod`.
- **Environment model:** no channel, crash or leakage model. The environment is the input sequence (`acc: &Vec<i32>`, `frame_ns`, a seed), universally quantified within ranges set in `requires`. What the model leaves out (time beyond the clamp, events a lap ahead) goes in the GOAL.
- **Layout:** `// ID | Title | time | constructs`, GOAL, GUIDE, `use vstd::prelude::*;` (the only import so far), code, then HINTS H1-H3 (H3 is nearly the solution). Mediums and hards go in `verus/<tier>/23_simulation_engine_kernels/`. `ANNOTATION_EFFECTS.md` is `../../` from easy folders and `../../../` from medium/hard.
- **GOAL:** name the real algorithm, the units, the number format and the boundary rule. State that spec `/` rounds down (`-1 / 16 == -1`) when it matters, and give a worked numeric example for a medium step fn.
- **Stubs:** `0 // TODO`, `false // TODO`, `Vec::new() // TODO`, a bare `// TODO` for a unit fn, and an empty body for a lemma. Each must fail.
- **SKELETON:** one `/* SKELETON · fn */` per learner fn, above its spec region. Numbered steps in words, with right-aligned entry tags (`R1`, `W2`). Say when no assert is needed.
- **Checkpoints:** `Without <step>: "<exact message>" on <clause>`, or `With <wrong form>: …`, run on a copy with `tools/check-file <copy>`. Include wrong versions that compile (stop at the wall, unchanged sign, wrong slot, `<` for `<=`) and name the ✘ part when it tells them apart.
- **Guide objects already used (never the exercise's):** Gray code `gray`/`gray_iter`, `halve` (E149); speed limiter `allowed`, coins, `Odometer` with `ok()` (E150); a `rack` of trays, modulo 8 (E151); `seat`, `is_open`, a meeting (E152); heating `Pad` with `ok`/`after`/`temp` (M275). The guide's predicate is `ok()`, never `wf()`.
- **Keep W entries one idea short of the exercise.** The learner found `simulate` "close to a transcription of W2"; only `step` (two chained shifts, two walls) needed thought. Later W entries must leave out the exercise's key step, loop invariant or witness.
- **Measured, signed shift:** `assert((a >> 4) == a / 16) by (bit_vector);` with a plain literal closes for `i32`; `(x >> 16) == x / 65536` closes for `i64`. Without it you get an overflow error on the `+` that uses the shift, and a failed postcondition. Exec `/ 16` gives only the failed postcondition.
- **Measured, `bit_vector` limits:** a struct field inside gives "unsupported for bit-vector: expression conversion … Field"; copy it to a local first. It does not see the lemma's `requires`; use `by (bit_vector) requires A`. It unfolds `xs` but not the recursive `stream` ("exceeded maximum recursion depth").
- **Measured, PRNG:** exec `^ << >>` match the spec with no proof. A loop with `invariant x == stream(s, i as nat)` and body `x = next(x)` also closes with no proof.
- **Measured, prefix loops:** use `for i in 0..acc.len()`. Restate the entries' range, `p.wf()` and `p.state() == run(old(p).state(), acc@.take(i as int))`. The body needs `assert(acc@.take(i + 1).drop_last() =~= acc@.take(i as int));` and the exit needs `assert(acc@.take(acc.len() as int) =~= acc@);`. `old(p)` is the entry to the fn. A bare `i` in `take` is E0308.
- **Measured, no proof needed:** `/` and `%` by a constant, the one-lap window modulo `W`, frames of untouched inner Vecs, and the reflection bound from `wf`. A ghost field needs its own update: `proof { self.consumed@ = …; }`.
- **Measured, nested Vecs:** `self.slots[s].push(e)` and `std::mem::swap(&mut tmp, &mut self.slots[s])` work. `mem::take` and `mem::replace` are unsupported, and moving out by index is E0507. Exec indices need `as usize`.
- **Measured, `exists`:** assert the named predicate at the witness (`contains(a, x, y) && contains(b, x, y)`) under `if r`. The raw comparisons verify but do not trigger the `exists`. Exec code cannot call a `spec fn`: write its comparisons out.
- **Reading trees:** in the cheatsheet, explain `mut_ref_current(old(p))` = `old(p)`, `mut_ref_future(old(p))` = `final(p)`, `tmp%` names, and constants printed as calls (`DT()`).
- **Learner feedback:** nothing was misleading or missing. `tools/guide_sync.py` stops at "missing solution.rs" in a learner setup, although the guide header recommends it. There, check the guide with `tools/check-file <guide.rs>`. The learner did not run the guide's experiment rows, so writers must run `guide_sync.py` themselves.


**Scope:** Verus topic 23 teaches verified exec kernels from the inner loop of a deterministic simulation engine. It covers bounded fixed-point integration over any number of steps, fixed-timestep clocks with render interpolation, periodic boundaries with the minimum image, bit-reversible Verlet, collision impulses that cannot create energy, flux-form diffusion that conserves mass exactly, deterministic PRNG streams and unbiased draws, broad-phase collision (brute force, and sweep-and-prune with a cost bound), uniform-grid spatial hashing (counting-sort buckets, complete neighbour queries), cellular automata (double-buffered Life, Abelian sandpile), particle pools culled by swap-remove, rollback-netcode snapshots and resimulation, and discrete-event queues with FIFO ties. It does not cover robot kinematics, planning, ray casts or occupancy grids (topic 22), generic sorting and searching (03), binary heaps (06), the Briggs-Torczon sparse set (04 H026), generational arenas (07 H042), Q15/arithmetic-shift basics (02 M023, 11 M139, E37) or real atomics (08). It reuses their techniques only where the simulation statement needs them.

**Libraries and features:** vstd::prelude (Vec, Seq, Set, Map, Multiset, Ghost<T> fields, Seq::to_set, Seq::no_duplicates, Seq::filter (opaque: reveal(Seq::filter)), to_multiset with `broadcast use vstd::seq_lib::group_to_multiset_ensures`); by (bit_vector) for u32 xorshift facts, wrapping_add/wrapping_sub identities and the signed `>>` vs floor-division bridge; by (nonlinear_arith); vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_mod_pos_bound, lemma_div_pos_is_pos, lemma_mod_sub_multiples_vanish, lemma_mod_multiples_basic}; vstd::arithmetic::mul::lemma_mul_is_commutative; Vec::swap_remove / remove / insert / set / push / pop specs; `vec![0u8; n]`; std::mem::swap on `&mut v[i]` (IndexMut on a nested Vec); Clone of Vec<T: Copy>; Map::new(Set, closure) (not Map::new(pred, closure)); `mod` with private fields, a private cost counter and pub closed spec observers; i64/i128 widening; int-valued ghost `decreases` measures.

**Modeling rules** (every problem in this topic states these):

- Discrete time only. A frame or step is an integer counter, and wall-clock time is u64 nanoseconds. No floats and no trigonometry anywhere.
- Fixed point is Q16.16 in i32 (the GOAL names the format), with products widened to i64 or i128. Spec arithmetic is over int with floor division `/`. Exec `/` and `%` on signed ints truncate toward zero, and exec `>>` on signed ints is arithmetic (floor). The spec never uses `>>` on int (spec_shr does not exist for int). A problem that shifts in exec states the shift as `/ 2^k` in the spec and bridges it with a one-line by (bit_vector) fact. The Q-format multiply on its own is not a problem here, because 02 M023, 11 M139 and E37 cover it.
- Every kernel's ensures pins the exact result. That means equality with a frozen spec fn, an exact insertion position, or a two-sided <==> characterisation plus no_duplicates. An invariant alone (in bounds, wf, sorted) is never the whole spec, so all-zero, empty or 'do nothing' outputs fail.
- Value and size bounds sit in requires (|x| <= ARENA, n <= 4096, w*h <= 2^20, total grains <= 2^31, now + W < 2^64), so overflow is a proof obligation and not undefined behaviour. Where wraparound is part of the model (bit-reversible Verlet, xorshift), the spec uses wrapping_* ops explicitly.
- Grids are flat row-major Vecs with index r*w + c. The boundary condition is frozen and named in the GOAL: dead cells outside the grid for Life, a sink outside the grid for the sandpile, periodic (ring) for flux diffusion, and clamped cell coordinates for the spatial hash. The spatial-hash cell of a point is (y / CELL) * GW + x / CELL, with u32 coordinates in [0, GW*CELL) x [0, GH*CELL).
- Geometry is 2-D over integers. An AABB is a frozen struct { min_x, min_y, max_x, max_y: i32 } with min <= max, and overlap uses closed intervals on both axes (touching counts). Distances are compared squared, in i64.
- Determinism means exec == frozen spec fn of (seed or initial state, input sequence). The PRNG is xorshift32 with shifts (13, 17, 5), frozen as a spec fn, and `stream(seed, k)` is its k-fold iterate.
- Event keys are (t: u64, seq: u64), compared lexicographically, and the queue assigns seq from a monotone counter. The queue's schedule ensures the exact insertion position (after every pending event with the same t in pop order), so FIFO for equal times is part of the frozen spec and not a separate lemma. New events are scheduled at t >= now, and handlers schedule children at t + delay with delay >= 1.
- Safety and functional correctness only. Termination is proved only where Verus needs it for an exec loop (the sandpile's potential). Loops that could run unboundedly take an explicit budget or max_tries and report which way they stopped. 'Eventually' properties are out of scope.
- When the lesson is the algorithm's cost (sweep-and-prune, the grid neighbour query), the data AND the cost counter sit as private fields of a struct in a frozen `mod`. Probes are pub `&mut self` methods that bump the private counter, which is observed through a `pub closed spec fn cost(&self) -> nat`. The ensures bounds cost' - cost by a frozen spec count. Never pass the counter as a separate `&mut u64`, because the learner could pass a local dummy counter and probe for free. The whole mod, bodies included, sits inside a spec region, as in the existing M18, so the increments are frozen.
- Fixed small instances first: W = 64 wheel slots, rollback window C = 8, MAXID = 1024 particle ids, sandpile n <= 16, Life w, h <= 1024, ring diffusion n <= 4096. General sizes appear only as bounded requires.
- Conservation laws are stated over exact integers: momentum (pairwise forces), grains plus sink (sandpile) and total mass (flux-form diffusion). The GOAL notes that the naive rounded form loses the law. Probe r05: the floor-rounded Laplacian form loses mass on [1, 0, 0].

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E149 | xorshift32: exec step equals the spec | easy | 2-3 min |  |
| E150 | Fixed timestep: how many physics steps this frame | easy | 2-3 min |  |
| E151 | Calendar queue: tick pops exactly the due events | easy | 2-3 min |  |
| E152 | AABB overlap needs a witness | easy | 2-3 min |  |
| M275 | Bounded particle: no overflow over any number of steps | medium | 10-15 min |  |
| M276 | Render interpolation between two physics states | medium | 10-15 min |  |
| M277 | Periodic box: wrap and minimum image | medium | 15-20 min |  |
| M278 | Bit-reversible Verlet integration | medium | 15-20 min |  |
| M279 | Collision impulse never creates energy | medium | 15-20 min |  |
| M280 | Unbiased bounded draw by rejection | medium | 15-20 min |  |
| M281 | All overlapping pairs, brute force | medium | 15-20 min |  |
| M282 | Game of Life step into a second buffer | medium | 15-20 min |  |
| M283 | Flux-form diffusion conserves mass exactly | medium | 15-20 min |  |
| M284 | Event queue: equal times pop in scheduling order | medium | 15-20 min |  |
| H153 | Sweep and prune: exactly the overlapping pairs, output-sensitive | hard | 1-2 h |  |
| H154 | Spatial hash by counting sort: every particle in exactly one bucket | hard | 1-2 h |  |
| H155 | Grid neighbour query is sound and complete | hard | 1-2 h |  |
| H156 | Particle pool: age and cull by swap-remove without skipping | hard | 45-90 min |  |
| H157 | Pairwise forces sum to zero: momentum is conserved exactly | hard | 45-90 min |  |
| H158 | Abelian sandpile: stabilization conserves grains and terminates | hard | 1-2 h |  |
| H159 | Rollback netcode: a late input gives the state as if it had been known | hard | 1-2 h |  |
| H160 | Discrete-event loop: causality, FIFO ties, nothing lost | hard | 1-2 h |  |
| H165 | Abelian sandpile: every stabilization topples the same cells equally often | hard | 1-2 h |  |

#### E149 · xorshift32: exec step equals the spec

`xorshift32_step` · easy · 2-3 min

- **Spec:** Frozen `spec fn xs(x: u32) -> u32` (x ^= x << 13; x ^= x >> 17; x ^= x << 5) and `spec fn stream(seed: u32, k: nat) -> u32` (k-fold iterate of xs). Implement `fn next(x: u32) -> (r: u32) ensures r == xs(x)` and prove `proof fn nonzero_stays_nonzero(x: u32) requires x != 0 ensures xs(x) != 0`. The GOAL explains that a replayable simulation needs the exec PRNG to equal a spec function of the seed, and that a zero state would stay zero forever.
- **Constructs:** u32 shift/xor ops agree in exec and spec, by (bit_vector)
- **Notes:** Reviewer probe r01: the exec body verifies with no proof, and the lemma is ONE bit_vector assert over the inlined xs (fast). The empty proof body fails. stream is introduced here for the rejection-draw medium. The stubs `0 // TODO` and an empty proof body fail.

#### E150 · Fixed timestep: how many physics steps this frame

`fixed_timestep_accumulator` · easy · 2-3 min

- **Spec:** Frozen DT = 16_666_667 ns, MAX_FRAME = 250_000_000 ns and `struct Clock { acc: u64, steps: u64, consumed: Ghost<int> }` with frozen wf (acc < DT, consumed == steps*DT + acc, steps < 2^40). Implement `fn advance(&mut self, frame_ns: u64) -> (n: u64)`: it requires wf and steps + MAX_FRAME / DT + 1 < 2^40; it ensures wf, consumed' == consumed + min(frame_ns, MAX_FRAME), steps' == steps + n and n <= MAX_FRAME / DT + 1. The GOAL explains the fixed-timestep loop (Fiedler, 'Fix your timestep') and that the clamp is the spiral-of-death guard.
- **Constructs:** u64 / and % by a constant, ghost field update, clamp
- **Notes:** Draft probe p06: the body (clamp, add, n = acc / DT, acc %= DT, ghost update) verifies with no proof, so this is an easy, split out of the interpolation medium. The exact consumed/steps equalities rule out returning 0. The stub returns `0 // TODO` and fails.

#### E151 · Calendar queue: tick pops exactly the due events

`timing_wheel_tick` · easy · 2-3 min

- **Spec:** Frozen `W: u64 = 64`, Copy `struct Ev { t: u64, id: u32 }`, `struct Wheel { slots: Vec<Vec<Ev>>, now: u64 }` and `spec fn wf` (slots.len() == W, now < u64::MAX - W, and every event in slot s has t % W == s and now <= t < now + W). Implement `fn schedule(&mut self, e: Ev)` (requires wf and now <= e.t < now + W; ensures wf, slot e.t % W gets e pushed, other slots and now unchanged) and `fn tick(&mut self) -> (due: Vec<Ev>)` (requires wf and now + 1 < u64::MAX - W; ensures wf, now' == now + 1, due@ == old slots[now % W]@, slot now % W becomes empty, and every due event has t == old now).
- **Constructs:** IndexMut on a nested Vec (`self.slots[s].push(e)`), std::mem::swap(&mut tmp, &mut self.slots[s]) to take a slot
- **Notes:** Draft probe p11 verified with no proof, which is why this is an easy. The lesson is the Verus-supported way to move a Vec out of a Vec: std::mem::replace and slice swap are unsupported, and mem::swap on &mut w[s] works (r03). The GOAL calls it the bucket array of a calendar queue (Brown 1988) and explains why a W-wide horizon makes slot now % W hold exactly the events due now. The stub `Vec::new() // TODO` fails. The overflow-list (hierarchical) version stays out (draft p18: more than 20 min).

#### E152 · AABB overlap needs a witness

`aabb_overlap_witness` · easy · 2-3 min, moved here from topic 22

- **Spec:** Frozen `struct Aabb { min_x, min_y, max_x, max_y: i32 }`, `wf(b)` (min <= max on both axes), `contains(b, x, y)` over int (closed box) and the closed-form `spec fn overlaps(a, b)` (a.min_x <= b.max_x && b.min_x <= a.max_x && a.min_y <= b.max_y && b.min_y <= a.max_y), which the broad-phase problems reuse. Implement `fn overlap(a: Aabb, b: Aabb) -> (r: bool)` with requires wf(a), wf(b) and ensures `r <==> exists|x: int, y: int| contains(a, x, y) && contains(b, x, y)`.
- **Constructs:** exists in an ensures, supplying a witness (max of the mins) in a proof block
- **Notes:** Probe p13 (re-run): the four-comparison body alone fails the postcondition, and the witness assert fixes it. Comparisons only, so there is no overflow. Models the broad phase of FCL / Box2D b2TestOverlap. Aabb is reused by the RRT hard, which needs the 'no overlap ==> no common point' direction.

#### M275 · Bounded particle: no overflow over any number of steps

`bounded_particle_integrator` · medium · 10-15 min

- **Spec:** Frozen Q16.16 constants ARENA = 1000*2^16, VMAX = 64*2^16, AMAX = 8*2^16 and dt = 1/16; `struct P { x: i32, v: i32 }`; `spec fn wf(p)` (|x| <= ARENA, |v| <= VMAX); and `spec fn spec_step(p, a)`: semi-implicit Euler v1 = clamp(v + a/16, -VMAX, VMAX), x1 = x + v1/16, then mirror reflection at the walls (x1 > ARENA gives x' = 2*ARENA - x1, v' = -v1; x1 < -ARENA gives x' = -2*ARENA - x1, v' = -v1), with spec division as floor. Also frozen `spec fn run(p, acc: Seq<i32>)` (recursion on drop_last). Implement `fn step(p: &mut P, a: i32)` (requires wf and |a| <= AMAX; ensures *final(p) == spec_step(*old(p), a) and wf) and `fn simulate(p: &mut P, acc: &Vec<i32>)` (requires wf and every |acc[i]| <= AMAX; ensures *final(p) == run(*old(p), acc@) and wf).
- **Constructs:** exec >> 4 bridged to spec /16 by bit_vector, overflow proof from a preserved invariant, reflection bound (VMAX/16 <= 2*ARENA), loop invariant state == run(p0, acc@.take(i))
- **Notes:** Probes p12/p12c and r02: `p.v + (a >> 4)` reports overflow until `assert((a >> 4u32) == a / 16) by (bit_vector)` is used. Exec `/ 16` would truncate and fail the floor spec. Write the reflection as `(-ARENA - x1) - ARENA` to keep the intermediates in range. The exact equality rules out zeroing the particle. Because run recurses on drop_last, the loop invariant needs only `acc@.take(i+1).drop_last() =~= acc@.take(i)`.

#### M276 · Render interpolation between two physics states

`render_interpolation` · medium · 10-15 min

- **Spec:** Using the frozen Clock and wf from the accumulator warm-up, implement `fn alpha(&self) -> (al: u32)` (requires wf; ensures al as int == (acc as int * 65536) / DT and al < 65536) and `fn lerp(a: i32, b: i32, al: u32) -> (r: i32)` (requires al <= 65536; ensures r as int == a + ((b - a) * al) / 65536 with spec floor division, and min(a, b) <= r <= max(a, b)). The GOAL explains why the drawn state is interpolated between the last two physics states by the leftover fraction acc / DT (Q16.16).
- **Constructs:** nonlinear_arith bounds on a product, i64 widening, arithmetic >> bridged by bit_vector, sign case split for betweenness
- **Notes:** Draft probe p13: both functions need nonlinear_arith. lerp needs the >> 16 bridge (or floor-correct division) and a d >= 0 / d < 0 split for betweenness. acc * 2^16 < 2^41 fits u64, and (b - a) * al fits i64. The exact ensures rules out returning a or b. The accumulator itself moved to the easy fixed_timestep_accumulator, because p06 showed it needs no proof.

#### M277 · Periodic box: wrap and minimum image

`periodic_minimum_image` · medium · 15-20 min

- **Spec:** `fn wrap(x: i64, l: i64) -> (r: i64)` requires 1 <= l <= 2^32 and |x| <= 2^48; it ensures 0 <= r < l and r == x % l (spec Euclidean %). `fn min_image(dx: i64, l: i64) -> (d: i64)` requires l even, 2 <= l <= 2^32 and |dx| <= 2^48; it ensures -(l/2) < d <= l/2, `exists|k: int| d == #[trigger] (dx + k * l)`, and `forall|k: int| abs(d as int) <= #[trigger] abs(dx + k * l)`. The GOAL defines periodic boundary conditions and the minimum-image convention of molecular dynamics.
- **Constructs:** exec % on signed ints is a truncating remainder vs spec Euclidean %, vstd div_mod lemmas, existential witness with a trigger, per-k nonlinear optimality argument
- **Notes:** Draft probe p19: the naive `x % l` fails the Euclidean ensures. p19c: min_image's optimality verifies with lemma_fundamental_div_mod, the witness k0 = -q or -q-1, and, for k != k0, `abs(d + j*l) >= l - abs(d)` by nonlinear_arith. The forall clause is the real content: without it, any representative in range would also pass.

#### M278 · Bit-reversible Verlet integration

`verlet_bit_reversible` · medium · 15-20 min

- **Spec:** Lattice positions are u32 with wraparound. Frozen `spec fn force(x: u32) -> u32` (a spring toward 0: 0u32.wrapping_sub(((x as i32) >> 3) as u32)), `spec fn vstep(prev: u32, cur: u32) -> u32` = cur + cur - prev + force(cur) with wrapping ops, and `spec fn run(prev, cur, k: nat) -> (u32, u32)` (k steps, each mapping (p, c) to (c, vstep(p, c))). Implement `fn simulate(p: u32, c: u32, n: u64) -> (r: (u32, u32)) ensures r == run(p, c, n as nat)` and prove `proof fn verlet_reversible(p: u32, c: u32, k: nat) ensures ({ let (a, b) = run(p, c, k); run(b, a, k) == (c, p) })`: running k steps forward and then k steps from the swapped pair returns exactly to the start. The GOAL cites Levesque-Verlet bit-reversible molecular dynamics.
- **Constructs:** wrapping_add/wrapping_sub in spec, one-step reversibility by bit_vector, induction from the far end (a run-snoc lemma), explicit unfolding in the base case
- **Notes:** Draft probe p07b verified with lemma_rev1 (vstep(vstep(p, c), c) == p by bit_vector), lemma_run_last (run(p, c, k+1) is one step after run(p, c, k)) and the main induction. The GOAL notes that reversibility holds for ANY force that depends only on the current position, so the force formula is fixed only to keep the model concrete. Trap: lemma_run_last's base case needs an explicit `assert(run(.., 0) == ..)`. An empty proof body fails.

#### M279 · Collision impulse never creates energy

`collision_impulse_no_energy_gain` · medium · 15-20 min

- **Spec:** Two bodies on a line with integer masses 1 <= m1, m2 <= 2^16, momenta |p1|, |p2| <= 2^31 (i64) and restitution e = en/ed with 1 <= ed <= 2^16 and 0 <= en <= ed. Frozen spec: closing d = m2*p1 - m1*p2; impulse J = 0 if d <= 0, else ((ed + en) * d) / (ed * (m1 + m2)) (floor); ke2(p1, p2) = p1^2*m2 + p2^2*m1 (= 2*KE*m1*m2). `fn resolve(p1, p2, m1, m2, en, ed) -> (r: (i64, i64))` ensures r == (p1 - J, p2 + J) and ke2(r.0, r.1) <= ke2(p1, p2).
- **Constructs:** i128 intermediates with nonlinear bounds before each multiply, floor-division facts (lemma_fundamental_div_mod, lemma_mod_pos_bound, lemma_div_pos_is_pos), splitting a degree-3 identity into small nonlinear steps
- **Notes:** Draft probe p08c verified. Trap: proving ke2(p1 - J, p2 + J) - ke2(p1, p2) == J*((m1+m2)*J - 2d) in one nonlinear_arith call exceeds rlimit 10, so split it into the two squared expansions plus regrouping. Key fact: (m1+m2)*J <= (1+e)*d <= 2d. Momentum conservation is by construction, and J is pinned exactly, so J = 0 fails. The GOAL defines the impulse in words.

#### M280 · Unbiased bounded draw by rejection

`rejection_draw_below` · medium · 15-20 min

- **Spec:** Frozen xs/stream from the xorshift warm-up and `spec fn threshold(n) = 2^32 % n`, with `struct Rng { state: u32 }`. Implement `fn draw_below(&mut self, n: u32, max_tries: u32) -> (r: Option<u32>)` (requires n >= 1; s0 = old state). Some(x) ensures there is k < max_tries such that stream(s0, j+1) < threshold(n) for all j < k, stream(s0, k+1) >= threshold(n), x == stream(s0, k+1) % n and state' == stream(s0, k+1). None ensures every draw j < max_tries was rejected and state' == stream(s0, max_tries). Also prove `proof fn accept_zone_whole_cycles(n: u32) requires 1 <= n ensures (2^32 - threshold(n)) % n == 0`, i.e. every residue has the same number of accepted raw values.
- **Constructs:** Lemire's threshold trick (0u32.wrapping_sub(n) % n), vstd div_mod lemmas, existential witness for the accepting index, bounded retry loop instead of an unbounded rejection loop
- **Notes:** Draft probe p16: `(0u32.wrapping_sub(n)) % n == 2^32 % n` via lemma_mod_sub_multiples_vanish, and the divisibility lemma via lemma_fundamental_div_mod + lemma_mod_multiples_basic + lemma_mul_is_commutative. Uniformity itself is probabilistic and stays out; the whole-cycles lemma is its exact combinatorial core. max_tries keeps the loop terminating, so the spec is safety only. Returning None always fails, because None pins state' and requires every draw to have been rejected.

#### M281 · All overlapping pairs, brute force

`brute_force_broad_phase` · medium · 15-20 min

- **Spec:** Using the frozen Aabb/overlaps, `fn all_pairs(b: &Vec<Aabb>) -> (out: Vec<(usize, usize)>)` requires b.len() <= 4096 and every box valid (min <= max). It ensures `forall|p: (usize, usize)| out@.contains(p) <==> (p.0 < p.1 < b.len() && overlaps(b@[p.0 as int], b@[p.1 as int]))` and `out@.no_duplicates()`.
- **Constructs:** nested loops with a lexicographic coverage invariant (pairs (a, c) with a < i, or a == i and c < j), <==> spec over a Seq of tuples, no_duplicates from strictly increasing pushes
- **Notes:** This fixes the exact broad-phase spec that the sweep-and-prune hard reuses with a cost bound. The no_duplicates trick is an invariant that every pushed pair is lexicographically below (i, j). Both directions of <==> are required, so returning all pairs or none fails.

#### M282 · Game of Life step into a second buffer

`life_double_buffer_step` · medium · 15-20 min

- **Spec:** Frozen `spec fn alive(g: Seq<u8>, w, h, r, c) -> int` (1 if (r, c) is in bounds and g[r*w + c] != 0, else 0: dead boundary), `nbrs` (sum of alive over the 8 neighbours) and `life_cell(g, w, h, r, c) -> u8` (B3/S23: 1 if nbrs == 3, or the cell is alive and nbrs == 2, else 0). `fn step(cur: &Vec<u8>, next: &mut Vec<u8>, w: usize, h: usize)` requires 1 <= w, h <= 1024 and cur.len() == w*h == old(next).len(); it ensures final(next).len() == w*h and `forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==> #[trigger] final(next)@[r*w + c] == life_cell(cur@, w, h, r, c)`.
- **Constructs:** flat row-major indexing with nonlinear bounds, a guarded neighbour read helper, a two-level loop invariant over written cells, index distinctness (r2*w + c2 != r*w + c) with an explicit trigger
- **Notes:** Draft probe p10 verified with a guarded `cell(g, w, h, r, c, dr, dc)` helper and an assert forall for index distinctness. That assert needs `#[trigger] (r2 * w + c2)` and nonlinear_arith for r2 < r ==> r2*w + c2 < r*w. Double buffering is enforced by Rust borrowing (cur shared, next &mut). The GOAL points out that an in-place update would read neighbours that were already updated.

#### M283 · Flux-form diffusion conserves mass exactly

`flux_form_diffusion` · medium · 15-20 min

- **Spec:** A ring of n cells (3 <= n <= 4096, periodic boundary) with values |u[i]| <= 2^28 in i32. Frozen `nx(n, i)` / `pv(n, i)` (next/previous index on the ring without %), `spec fn flux(u, i) = (u[i] - u[nx(i)]) / 4` (floor), `spec fn diffuse(u, i) = u[i] - flux(u, i) + flux(u, pv(i))` and `spec fn total(s, k)` (prefix sum). Implement `fn diffuse_step(u: &Vec<i32>) -> (v: Vec<i32>)` (ensures v.len() == n and v[i] == diffuse(u@, i) for all i) and prove `proof fn mass_conserved(u)` (ensures total(v, n) == total(u, n) for v given by diffuse, stated over spec seqs). The GOAL explains finite-volume flux form: each flux leaves one cell and enters its neighbour, so rounding cannot create or destroy mass, while the rounded Laplacian form u + (u[i-1] - 2u[i] + u[i+1]) / 4 loses mass (it maps [1, 0, 0] to [0, 0, 0]).
- **Constructs:** periodic neighbour index without %, per-entry exec == spec loop, telescoping-sum lemma with a wrap-around term, overflow bounds on the update
- **Notes:** Reviewer probe r05: the conservation statement fails with an empty body. It verifies with one lemma `total_new(u, k) == total(u, k) - fsum(u, k) + flux(u, n-1) + fsum(u, k-1)` by induction on k, with three unfolding asserts. The learner has to find that telescoping shape, which is the lesson. The per-entry exact ensures rules out the identity map (that also conserves mass), and it also rules out the Laplacian form. Bounds: |flux| <= 2^27, so every intermediate fits i32 when |u| <= 2^28.

#### M284 · Event queue: equal times pop in scheduling order

`event_queue_fifo_ties` · medium · 15-20 min

- **Spec:** Frozen Copy `struct Ev { t: u64, seq: u64, kind: u8 }`, `spec fn key_lt(a, b)` (lexicographic on (t, seq)), `spec fn count_gt(s: Seq<Ev>, t) -> nat` (number of events with time > t) and `struct Queue { v: Vec<Ev>, next_seq: u64, now: u64 }` with frozen wf: v pairwise strictly descending by key (so pop() takes the minimum from the end), every seq < next_seq, every t >= now, next_seq < 2^63. Implement `fn schedule(&mut self, t: u64, kind: u8)` (requires wf, t >= now and next_seq + 1 < 2^63; ensures wf, v'@ == v@.insert(count_gt(v@, t) as int, Ev { t, seq: old next_seq, kind }), next_seq' == next_seq + 1, now unchanged) and `fn pop(&mut self) -> (r: Option<Ev>)` (requires wf; None iff v is empty, with nothing changed; Some(e) ensures e == v.last(), v' == v.drop_last(), now' == e.t, wf).
- **Constructs:** binary search for an upper-bound insertion point in a descending Vec, lexicographic keys with a monotone tiebreak counter, Vec::insert/pop, pairwise sortedness preserved by insert
- **Notes:** Reshaped by the reviewer. The draft's fifo lemma is a one-assert consequence of a pairwise wf (probe r04), so FIFO now lives in the frozen insertion position. The new event goes in front (in Vec order) of every pending event with the same t, so it pops after them. A lower-bound binary search (count of t >= new t) puts it on the wrong side of equal-time events and fails the ensures. That mistake is the classic DES tie bug, and it is the lesson. Overlap: 03 has binary search and insert-into-sorted, and 06 has binary heaps; the GOAL says a heap would need the seq tiebreak because it is not stable. The stub fails (r04). The event-loop hard uses this queue.

#### H153 · Sweep and prune: exactly the overlapping pairs, output-sensitive

`sweep_and_prune` · hard · 1-2 h

- **Spec:** Frozen `mod world` with `pub struct Boxes { b: Vec<Aabb>, probes: u64 }` (private fields), `pub closed spec fn view(&self) -> Seq<Aabb>`, `pub closed spec fn cost(&self) -> nat`, a free `len(&self)`, and pub probes `x_reaches(&mut self, i, j) -> bool` (b[j].min_x <= b[i].max_x) and `y_overlap(&mut self, i, j) -> bool`. Each probe adds exactly 1 to cost and keeps view. Also frozen `spec fn xcount(s)` = number of pairs a < c whose x-intervals overlap. `fn sap(bs: &mut Boxes) -> (out: Vec<(usize, usize)>)` requires the view sorted by min_x, every box valid, len <= 4096 and cost < 2^40. It ensures view unchanged, the same exact <==> pair spec and no_duplicates as the brute-force medium, and `final(bs).cost() <= old(bs).cost() + 2 * xcount(view) + view.len()`.
- **Constructs:** sweep with an early break justified by sortedness, instrumented cost counter behind module privacy, per-row count of a contiguous x-run, a recursive spec count related to a loop counter, lexicographic no_duplicates
- **Milestones:**
  1. proof fn lemma_stop_is_final(s, i, j): s sorted by min_x, i < j and s[j].min_x > s[i].max_x imply that no k >= j x-overlaps i
  2. spec fn row_x(s, i) := number of j > i with x-overlap, and a proof that the x-overlapping partners of row i are exactly the run i+1 .. i+row_x(s, i)
  3. proof fn lemma_xcount_rows(s, m): xcount restricted to rows < m equals the sum of row_x over those rows
  4. loop invariant: out holds exactly the overlapping pairs (a, c) with a < i, or a == i and c < j, and cost - cost0 <= 2 * (sum of row_x over rows < i) + i + 2 * (j - i - 1)
- **Notes:** Reviewer fix: the draft passed the counter as `cnt: &mut u64`, so a learner could pass a local dummy counter and run brute force for free. The counter is now a private field bumped by `&mut self` probes (probe r07: verifies, and outside access gives E0616); the mod with bodies sits in the spec region as in M18. Solution path: for i in 0..n, for j from i+1 while x_reaches(i, j), test y_overlap and push. That is at most 2 probes per x-overlapping pair plus one failed break test per row. Brute force needs about n^2 probes and fails the bound. Sorting is out of scope (03); the GOAL says engines keep the order across frames by insertion sort.

#### H154 · Spatial hash by counting sort: every particle in exactly one bucket

`counting_sort_buckets` · hard · 1-2 h

- **Spec:** Frozen CELL, GW, GH (NC = GW*GH), `spec fn cell_of(p: (u32, u32)) -> int` = (p.1 / CELL) * GW + p.0 / CELL, `spec fn count_below(ps, c)` (number of points with cell < c) and `spec fn members(ps, c) -> Seq<usize>` (increasing indices i < n with cell_of(ps[i]) == c, defined by recursion on n). `fn build_grid(ps: &Vec<(u32, u32)>) -> (g: (Vec<usize>, Vec<usize>))` returns (starts, order). It requires every point in the world and ps.len() <= 2^20, and ensures the frozen `grid_ok(ps@, starts@, order@)`: starts.len() == NC + 1, starts[c] == count_below(ps@, c) for all c <= NC, order.len() == n, and order[starts[c] .. starts[c+1]] == members(ps@, c) for every c < NC, and every point lies in the world (ps[i].0 < GW*CELL and ps[i].1 < GH*CELL for all i < n), so H155's wf inherits it. Also prove the frozen `proof fn exactly_one_bucket(ps, starts, order) requires grid_ok(..) ensures order.no_duplicates() && forall|i| 0 <= i < n ==> order.contains(i)`.
- **Constructs:** 2-D to flat cell index with a nonlinear bound, histogram + exclusive scan with a counting identity, scatter with a cursor array, per-bucket filled-prefix invariant, recursive members spec, permutation as no_duplicates + coverage
- **Milestones:**
  1. fn cell(p) -> usize with ensures == cell_of(p) < NC, plus fn bucket_starts(ps) -> Vec<usize> with starts[c] == count_below(ps, c), via the lemma count_below(ps, c+1) == count_below(ps, c) + |members(ps, c)|
  2. proof fn lemma_members_snoc: members over the first i+1 points == members over the first i, with i pushed if cell_of(ps[i]) == c
  3. scatter loop invariant: cursor[c] == starts[c] + |members of the first i points in c| and order[starts[c] .. cursor[c]] equals those members, for every c
  4. proof fn exactly_one_bucket from grid_ok: slices are disjoint because starts is monotone, entries in different slices have different cells, and i lies in slice cell_of(ps[i])
- **Notes:** Absorbs the draft's grid_bucket_offsets medium as milestone 1, because standalone it was too close to 10 M124 (byte histogram) plus 03 M037 (prefix sums). Solution path: count, scan, copy starts into cursor, then for i in 0..n write order[cursor[cell(i)]] = i and increment. The spec pins (starts, order) uniquely (stable in i), so any wrong scatter fails. If members is written with Seq::filter instead of recursion, it needs reveal(Seq::filter) (probe r06). Relies on vec![0usize; n] and Vec::set (draft p05c).

#### H155 · Grid neighbour query is sound and complete

`grid_neighbor_query` · hard · 1-2 h

- **Spec:** Frozen `mod world`: `pub struct World { pos: Vec<(u32, u32)>, probes: u64, pub starts: Vec<usize>, pub order: Vec<usize> }`, with positions and the counter private. It has a closed `wf(&self)` that includes grid_ok(pos, starts, order) from the counting-sort hard and order@.no_duplicates(), a free accessor `cell_xy(&self, i) -> (usize, usize)` (i's cell coordinates), and `within(&mut self, i, j, r: u32) -> bool` (dx^2 + dy^2 <= r^2 in i64), which adds 1 to cost(). `fn neighbors(w: &mut World, i: usize, r: u32) -> (out: Vec<usize>)` requires wf, i < n, r <= CELL and cost < 2^40. It ensures wf, view unchanged, `forall|j: usize| out@.contains(j) <==> (j < n && j != i && dist2(i, j) <= r*r)`, out@.no_duplicates(), and cost' - cost <= the frozen `nbhd_size(w, i)` = total size of the buckets in the clamped 3x3 block of cells around i's cell.
- **Constructs:** floor-division neighbourhood lemma, clamped 3x3 cell iteration, bucket-range scan with a visited-cells invariant, no_duplicates from bucket disjointness, instrumented cost bound behind module privacy
- **Milestones:**
  1. proof fn lemma_cell_adjacent(a: u32, b: u32): |a - b| <= CELL ==> |a / CELL - b / CELL| <= 1 (via lemma_fundamental_div_mod)
  2. proof fn lemma_in_own_bucket(w, j): wf && j < n ==> j occurs in order[starts[cell_of(j)] .. starts[cell_of(j)+1]], and in no other bucket
  3. spec fn visited(w, i, m): the first m cells of the clamped 3x3 block, and the invariant that out is exactly the in-range j != i within r whose cell is in visited(w, i, m)
  4. cost invariant: cost - cost0 <= the summed sizes of the visited buckets plus the scanned prefix of the current one
- **Notes:** Reviewer fix: the counter is private and probed through &mut self (see sweep_and_prune), and order@.no_duplicates() is part of the frozen wf, so this problem does not depend on solving exactly_one_bucket. The mod needs no constructor (or one that requires grid_ok). Solution path: get (cx, cy), loop over the clamped dy, dx in -1..=1, scan each bucket range of order, skip i, call within and push the hits. Completeness follows from lemma_cell_adjacent, and a linear scan over all n particles breaks the cost bound.

#### H156 · Particle pool: age and cull by swap-remove without skipping

`particle_pool_cull` · hard · 45-90 min

- **Spec:** Frozen MAXID = 1024 and `struct Pool { ids: Vec<u32>, ttl: Vec<u32>, slot: Vec<usize> }` with frozen wf (slot.len() == MAXID, ids.len() == ttl.len() <= MAXID, and for every i < ids.len(): ids[i] < MAXID and slot[ids[i]] == i), `spec fn live(p, id)` := id < MAXID && slot[id] < ids.len() && ids[slot[id]] == id, and `spec fn val(p, id)` := ttl[slot[id]]. Implement `fn age_and_cull(p: &mut Pool)`: it requires wf; it ensures wf, `forall|id| live'(id) <==> (live(id) && val(id) > 1)` and `forall|id| live'(id) ==> val'(id) == val(id) - 1`. Particles whose time-to-live reaches 0 are removed in place by swap-remove (moving the last particle into the hole and fixing its slot), and survivors are aged by 1. The GOAL explains dense particle arrays for cache-friendly iteration and the classic bug of advancing the index past the particle that was just swapped in.
- **Constructs:** swap_remove on parallel Vecs inside a loop over the same Vec, index-map (handle) fix-up, liveness via slot check instead of exists, a loop invariant split into processed and unprocessed regions, a loop whose index does not always advance (decreases len - i)
- **Milestones:**
  1. proof fn lemma_ids_distinct(p): wf ==> ids@.no_duplicates()
  2. fn remove_at(p: &mut Pool, i: usize): requires wf and i < len; ensures wf, live' <==> live && id != ids[i], live values kept, every index k != i keeps its (id, ttl), and the old last element lands at i
  3. loop invariant: wf; for every id, live_now(id) ==> live_old(id), with val_now == val_old - 1 when slot_now[id] < i and val_now == val_old otherwise; live_old(id) && !live_now(id) ==> val_old(id) <= 1; live_old(id) && val_old(id) > 1 ==> live_now(id); i <= len
  4. decreases (ids.len() - i) (each iteration either removes or advances)
- **Notes:** Reshaped by the reviewer. The draft's insert/remove sparse set duplicated 04 H026 (Briggs-Torczon sparse set: same sparse[dense[i]] == i invariant and swap-with-last remove). The new content is culling during iteration, a real particle-system kernel. Probe r08: milestone 2 (remove_at with slot-based liveness) verifies with a 2-line assert forall, and wf is preserved automatically. Solution path: i = 0; while i < len { if ttl[i] <= 1 { remove_at(i) } else { ttl[i] -= 1; i += 1 } }. The exact ensures rule out clearing the pool and not aging. Slot-based liveness avoids exists/choose and Map extensionality (Map::new(pred, ..) fails at this pin, r03).

#### H157 · Pairwise forces sum to zero: momentum is conserved exactly

`pairwise_forces_momentum` · hard · 45-90 min

- **Spec:** Frozen R = 4096, `spec fn pf(a: int, b: int) -> int` (force on a from b: b - a if |b - a| <= R, else 0), `spec fn force_on(x: Seq<i32>, i) -> int` = sum over j != i, j < n, of pf(x[i], x[j]), and `spec fn total(s: Seq<i64>) -> int`. `fn forces(x: &Vec<i32>) -> (f: Vec<i64>)` requires 2 <= x.len() <= 256 and |x[k]| <= 2^20; it ensures f.len() == n and f[i] == force_on(x@, i) for all i. Prove `proof fn newton3(x: Seq<i32>) ensures sum over i < n of force_on(x, i) == 0`. `fn kick(v: &mut Vec<i64>, f: &Vec<i64>)` (requires same lengths, |v[i]| <= 2^40, |f[i]| <= 2^21) ensures v'[i] == v[i] + f[i]. `fn step(x: &Vec<i32>, v: &mut Vec<i64>)` requires 2 <= x.len() <= 256, |x[k]| <= 2^20, v.len() == x.len() and |v[i]| <= 2^40; it ensures v'.len() == v.len(), v'[i] == v[i] + force_on(x@, i) for all i and total(v') == total(v) (equal masses, so momentum is unchanged).
- **Constructs:** recursive double-sum specs, antisymmetry lemma, prefix induction that peels the last row and column of the pair matrix, sum-update lemma for kick, overflow bounds |f| <= 255*R
- **Milestones:**
  1. proof fn lemma_antisym(a, b): pf(a, b) == -pf(b, a)
  2. spec fn tot(x, m) := sum over i < m of sum over j < m, j != i, of pf(x[i], x[j]), and proof fn lemma_tot_step(x, m): tot(x, m+1) == tot(x, m) + sum over j < m of (pf(x[m], x[j]) + pf(x[j], x[m]))
  3. proof fn lemma_tot_zero(x, m): tot(x, m) == 0 by induction with lemma_antisym, then relate tot(x, n) to the sum of force_on
  4. proof fn lemma_total_kick(v, f): total(v + f) == total(v) + total(f)
- **Notes:** Solution path: a naive double loop computes f[i] directly against the per-entry spec, and newton3 is the double-sum exchange through tot. The idiomatic i < j pair loop (f[i] += pf, f[j] -= pf) is an optional stretch, because the spec does not force it. The per-entry ensures pins f, so all zeros (which also sums to 0) fails. The GOAL states Newton's third law in code: antisymmetric pair forces give exact momentum conservation in integers, which floats only approximate. Time lowered to 45-90 min: the exec part is about 15 min.

#### H158 · Abelian sandpile: stabilization conserves grains and terminates

`sandpile_stabilize` · hard · 1-2 h

- **Spec:** Frozen n with 2 <= n <= 16, a grid Vec<u32> of length n*n (row-major) and a sink outside the grid. `spec fn topple(g: Seq<int>, n, k)` subtracts 4 at k and adds 1 to each in-grid 4-neighbour; `spec fn lost(n, k)` = number of off-grid neighbours of k; `spec fn legal(g, n, tr: Seq<int>)` holds when every toppled cell has >= 4 grains at its turn; `spec fn apply(g, n, tr)` folds topple over tr. `fn stabilize(grid: &mut Vec<u32>, n: usize) -> (r: (u64, Ghost<Seq<int>>))` requires len == n*n and sum(grid) <= 2^31. With (sink, tr) = r, it ensures legal(old, n, tr), final grid == apply(old, n, tr) as ints, every final cell < 4, sink == sum of lost(n, k) over tr, and sum(final) + sink == sum(old).
- **Constructs:** int-valued ghost potential as the loop decreases, weighted-sum update lemma, nonlinear discrete-Laplacian identity, ghost trace of legal moves, overflow bound cell <= total grains
- **Milestones:**
  1. proof fn lemma_laplacian(n, r, c): with f(r) = (r+1)(n-r) and w = f(r)f(c), the sum of w over the 4 neighbours minus 4w(r, c) == -2(f(r) + f(c)) < 0, and w == 0 on the sink ring
  2. proof fn lemma_phi_update(g, n, j, v): phi(g.update(j, v)) == phi(g) + (v - g[j]) * w(j), where phi(g) = sum of g[k] * w(k)
  3. proof fn lemma_topple_conserves(g, n, k): sum(topple(g, n, k)) + lost(n, k) == sum(g)
  4. proof fn lemma_cell_le_sum(g, k): all entries >= 0 ==> g[k] <= sum(g)
- **Notes:** Solution path: an outer loop with `decreases phi(grid) + (if done {0} else {1})` scans for a cell >= 4, topples it (u32 updates are safe by lemma_cell_le_sum), adds lost to sink and appends k to the ghost trace, and stops when a full scan finds none. Each topple lowers phi by 2(f(r) + f(c)) >= 4n. Draft probes p09 (lemmas, 0.45 s) and p21b (an int ghost decreases) cover the risky parts. The legal-trace clause rules out 'zero the grid and dump everything in the sink'. The Abelian property (order independence) is out of scope; it is a Lean candidate.

#### H159 · Rollback netcode: a late input gives the state as if it had been known

`rollback_resimulate` · hard · 1-2 h

- **Spec:** Frozen Copy `struct World { x: i32, v: i32 }`, `spec fn step(w, inp: u8)` (a reduced 1-D game: input 0/1/2 is none/left/right thrust, with clamped velocity and saturated position) with a verified exec step_exec, `spec fn run(w0, ins: Seq<u8>)` (recursion on drop_last) and window C = 8. The frozen `struct Session { snaps: Vec<World>, ins: Vec<u8>, frame: u64, cur: World, w0: Ghost<World>, hist: Ghost<Seq<u8>> }` holds only C-sized buffers, so no exec copy of the full input history exists. wf is a learner hole, and `new(w0)` must establish it. `fn advance(&mut self, inp: u8)` (requires wf, inp <= 2, frame < 2^60) ensures wf, hist' == hist.push(inp) and cur' == run(w0, hist'). `fn correct(&mut self, f: u64, inp: u8)` requires wf, f < frame, frame - f <= C and inp <= 2; it ensures wf, frame unchanged, hist' == hist.update(f, inp) and cur' == run(w0, hist').
- **Constructs:** learner-designed window invariant over two rings (snapshots and inputs), prefix-agreement lemma for run under a Seq update, resimulation loop re-saving snapshots, ghost history update
- **Milestones:**
  1. proof fn lemma_run_snoc(w0, s, a): run(w0, s.push(a)) == step(run(w0, s), a)
  2. proof fn lemma_prefix_unchanged(w0, s, f, a, g): g <= f ==> run(w0, s.update(f, a).take(g)) == run(w0, s.take(g))
  3. spec fn wf: snaps.len() == ins.len() == C, hist.len() == frame, cur == run(w0, hist), and for max(0, frame - C) <= g < frame: snaps[g % C] == run(w0, hist.take(g)) and ins[g % C] == hist[g]
  4. resimulation loop invariant: for f <= g < k the snapshots hold run(w0, hist'.take(g)), and the running state == run(w0, hist'.take(k))
  5. fn restore(&self, k: u64) -> (w: World): requires wf and k < min(frame, C); ensures w == run(w0, hist.take(frame - 1 - k)) (absorbed from the removed snapshot ring; it does not truncate hist, because truncation breaks the full-window wf)
- **Notes:** Solution path: in correct, load snaps[f % C] (still valid by lemma_prefix_unchanged), write ins[f % C] = inp, then for g = f..frame-1 store the pre-state into snaps[g % C], step with step_exec, and finish with cur. Trap: storing the post-state of frame-1 at frame % C would overwrite the oldest needed snapshot (frame - C). Bounded memory is what makes this rollback: recomputing from w0 is impossible because hist is ghost. Feasibility check by the reviewer: unlike the draft's snapshot ring, correct never shrinks the window, so a full-window wf is maintainable. The exact ensures rules out ignoring the correction.

#### H160 · Discrete-event loop: causality, FIFO ties, nothing lost

`event_loop_causality` · hard · 1-2 h

- **Spec:** Uses the event-queue medium's frozen Queue/Ev/key_lt/count_gt, with schedule and pop given as verified code (their contracts frozen, bodies after END SPEC). Frozen `spec fn child(e) -> Option<(u64, u8)>` (if e.kind > 0, a child of kind e.kind - 1 at delay e.kind, else none) and `spec fn children(log: Seq<Ev>, seq0: u64) -> Seq<Ev>` (children in processing order, with consecutive seqs from seq0). `struct Sim { q: Queue, log: Vec<Ev> }` has a learner wf. `fn run_until(&mut self, t_end: u64, budget: u64) -> (done: bool)` requires wf, t_end <= 2^62 and next_seq + budget < 2^63. With new = the appended suffix of log, it ensures: wf; new.len() <= budget; !done ==> new.len() == budget; done ==> every pending event has t > t_end; every new event has t <= t_end; log' is pairwise strictly increasing in key_lt; and new.to_multiset() + pending'.to_multiset() == pending.to_multiset() + children(new, old next_seq).to_multiset().
- **Constructs:** loop invariant linking a log, a queue view and a ghost children sequence, key monotonicity (child key > parent key because delay >= 1), multiset accounting across pop and schedule, snoc lemma for a recursive spec, budgeted loop instead of a liveness claim
- **Milestones:**
  1. proof fn lemma_child_later(e, s): child(e) == Some((d, k)) and s > e.seq ==> key_lt(e, Ev { t: e.t + d, seq: s, kind: k })
  2. proof fn lemma_children_snoc(log, e, s0): children(log.push(e), s0) == children(log, s0) + (the child of e with seq s0 + |children(log, s0)|, if any)
  3. wf / loop invariant: every pending key is above the last logged key, q.now == last logged t, every pending seq < next_seq, and next_seq == old next_seq + |children(new, old next_seq)|
  4. proof that logging the popped minimum keeps log strictly increasing (pop returns v.last(), the wf ordering, and pending-above-log)
- **Notes:** Solution path: loop while new.len() < budget; if the queue is empty or its last (minimum) event has t > t_end, return true; otherwise pop, log and schedule its child. Causality is that the log is sorted and children come later; FIFO ties come from the queue's exact insertion position. The budget keeps this a safety spec. The conservation clause rules out dropping events, and the !done clause rules out doing nothing. Overflow: t <= t_end <= 2^62 and delay <= 255. Decision on the draft's open question: the queue is given verified, so this hard does not repeat the medium.

#### H165 · Abelian sandpile: every stabilization topples the same cells equally often

`abelian_sandpile_least_action` · hard · 1-2 h

- **Spec:** Frozen, copied verbatim from H158: `on(n, r, c)`, `give(g, n, r, c)`, `topple(g, n, k)` (threshold 4 on an n x n row-major grid; grains given across the edge go to the sink), `apply(g, n, tr)`, `legal(g, n, tr)` (every cell of tr is in 0..n*n and had >= 4 grains at its turn) and `stable(g)`. New: `spec fn count(tr: Seq<int>, k: int) -> nat`, the number of times cell k occurs in tr (peels `tr.last()`). One hole: `proof fn abelian(g: Seq<int>, n: int, tr1: Seq<int>, tr2: Seq<int>)` requires `1 <= n`, `g.len() == n * n`, `legal(g, n, tr1)`, `legal(g, n, tr2)`, `stable(apply(g, n, tr1))` and `stable(apply(g, n, tr2))`; ensures `apply(g, n, tr1) == apply(g, n, tr2)` and `forall|k: int| count(tr1, k) == count(tr2, k)`.
- **Constructs:** induction over a trace, closed form of a replay in terms of counts, least-action argument by contradiction at the last toppling, 2-D neighbours in a flat index (div/mod facts from nonlinear_arith), pointwise-to-Seq equality, using one lemma in both directions [R66]
- **Milestones:**
  1. proof fn lemma_legal_in_range(g, n, tr): legal(g, n, tr) ==> every entry of tr is in 0..n*n
  2. proof fn lemma_give(g, n, r, c, k): for 0 < n, g.len() == n*n and 0 <= k < n*n, give(g, n, r, c) keeps the length, and its cell k is g[k] plus 1 exactly when r == k / n and c == k % n (on or off the table, one statement)
  3. proof fn lemma_closed_form(g, n, tr): for 1 <= n, g.len() == n*n and tr in range, apply(g, n, tr).len() == n*n and, for every 0 <= k < n*n, apply(g, n, tr)[k] == g[k] - 4 * count(tr, k) + inflow(n, tr, k), where inflow is the sum of the counts of k's on-table neighbours
  4. proof fn lemma_least_action(g, n, a, b): for 1 <= n and g.len() == n*n, legal(g, n, a), b in range and stable(apply(g, n, b)) ==> forall|k: int| count(a, k) <= count(b, k)
- **Notes:** The other half of H158, whose GOAL leaves order independence out; H158 keeps termination and grain conservation. No exec code: the grid is Seq<int>. legal already contains the range check, so the shared row's hypothesis that every entry is in 0..n*n is implied and not repeated. No sign, size or total bound on g is needed, and n is any int >= 1 (H158 fixes 2 <= n <= 16 for its exec loop). Existence of a stabilizing trace is H158, not this problem, and GOAL says so. GIVEN outside the spec, proved: H158's index facts lemma_split (k == (k / n) * n + k % n with row and column on the table) and lemma_flat (range and div/mod of r * n + c; H158's extra clauses about the rows above and below are not needed here), plus the definitions `in_range(n, tr)` and `inflow(n, tr, k)`, where an off-table neighbour counts 0. H158's solution also has a lemma_give, about the potential and the total: a different statement. It differs from Dafny 23/abelian_sandpile_least_action (a path of n sites, threshold 2, neighbours v - 1 and v + 1) in the 2-D grid: the four gives must be composed, and the closed form needs the flat-index lemmas.
  - Probed: a full solution verifies at rlimit 10 and at the strict 5 (13 verified, about 140 lines outside the frozen part, the given items included). With all milestones proved, an empty `abelian` body still fails on both ensures; each milestone also fails with an empty body.
  - Structure measured: besides lemma_give, the solution has a companion lemma, at_step, that says how one neighbour's count changes when the last toppling is added. In lemma_least_action, naming the comparison inflow(n, p, v) <= inflow(n, b, v) is optional: the proof verifies without it.
  - Checkpoints measured: in lemma_closed_form, without any one of the four lemma_give calls or the four at_step calls at cell k, "assertion failed" on the `assert forall`; without the induction call, "assertion failed" and "precondition not satisfied". In lemma_least_action, without lemma_legal_in_range for the prefix, "precondition not satisfied" at lemma_closed_form; without lemma_closed_form for the prefix or for b, "assertion failed".
  - Solution path: lemma_legal_in_range (5 min); lemma_give and the count companion from lemma_split/lemma_flat (20 min); lemma_closed_form, calling both once per neighbour at an arbitrary cell k inside an `assert forall` (25-35 min; separate calls at the toppled cell are not needed, measured); lemma_least_action: with p = a.drop_last() and v = a.last(), if count(p, v) == count(b, v) then v has no more grains after p than after b, but p leaves >= 4 and b leaves < 4 (20 min); abelian uses it in both directions, then compares the closed forms cell by cell (10 min).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| xorshift32 spec fn on u32 with <<, >>, ^ matches the exec body | yes | Reviewer re-probe r01_xs.rs: `spec fn xs(x: u32) -> u32 { let a = x ^ (x << 13u32); let b = a ^ (a >> 17u32); b ^ (b << 5u32) }` and the exec `next` verify with no proof |
| bit_vector: a nonzero xorshift32 state stays nonzero, in ONE assert | yes | r01_xs.rs: `assert(x != 0 ==> ({ let a = x ^ (x << 13u32); let b = a ^ (a >> 17u32); b ^ (b << 5u32) }) != 0) by (bit_vector);` verifies quickly. The empty body fails ('postcondition not satisfied'), so the easy's lemma is a real one-liner. The draft's three-assert version is not needed. |
| arithmetic `>>` on i64/i32 equals floor division (bit_vector bridge); exec `/` truncates | yes | r02_shr.rs: `assert((p >> 16u64) == p / 65536) by (bit_vector);` for i64 and `assert((a >> 4u32) == a / 16) by (bit_vector);` for i32 verify. `fn ... { p / 65536 }` against the floor ensures fails, and `{ p >> 16u64 }` without the bridge also fails (4 verified, 2 errors, as expected). |
| `>>` on int in spec code | **no** | Draft p12_integ.rs: `error[E0599]: no method named spec_shr found for struct vstd::prelude::int`. Specs use `/ 16` (floor) instead. |
| i32 x i32 product widened to i64 needs a nonlinear bound | yes | Draft p03/p04: without the bound, `possible arithmetic underflow/overflow`; `by (nonlinear_arith) requires ...` fixes it |
| nonlinear_arith on a degree-3 kinetic-energy identity in one shot | **no** | Draft p08_impulse.rs: rlimit exceeded at --rlimit 10. Five small by (nonlinear_arith) steps verify (p08c, 14 verified). |
| collision impulse with i128 intermediates: momentum exact, 2*KE*m1*m2 non-increasing | yes | Draft p08c_impulse.rs: 14 verified, 0 errors |
| wrapping_add/wrapping_sub in spec fns, and one-step Verlet reversibility by bit_vector | yes | Draft p07b_verlet.rs: 7 verified. The base case of run_last needs an explicit unfolding assert. |
| Vec::swap_remove spec | yes | Reviewer re-probe r03_vec.rs: `v.swap_remove(i)` ensures r == old[i] and final == (if i == len-1 { old.drop_last() } else { old.update(i, old.last()).drop_last() }) verifies with no proof |
| std::mem::swap(&mut tmp, &mut w[s]) on Vec<Vec<_>> (IndexMut) | yes | r03_vec.rs take_slot: `std::mem::swap(&mut tmp, &mut w[s]); tmp` with ensures r@ == old w[s]@, w[s]@ empty and other slots unchanged verifies (2 verified, 0 errors) |
| slice/Vec `swap`, std::mem::replace | **no** | Draft p05_vec.rs: `core::slice::impl&%0::swap is not supported`, `core::mem::replace is not supported` |
| Map::new(pred, fn) vs Map::new(Set, fn) | **no** | Reviewer re-probe r03_vec.rs: `Map::new(\|id: u32\| d.contains(id), \|id: u32\| ...)` gives `error[E0308]: mismatched types` (map.rs:67). Replacing the first argument with `d.to_set()` compiles and verifies. So Map::new takes a finite Set at this pin. |
| Seq::filter is opaque; reveal(Seq::filter) gives the push/drop_last unfolding | yes | Reviewer probe r06_filter.rs: `s.push(x).filter(p) == if p(x) { s.filter(p).push(x) } else { s.filter(p) }` verifies with `reveal(Seq::filter); assert(s.push(x).drop_last() =~= s);` and fails without the reveal. Relevant for counting_sort_buckets' members spec. |
| private data and private cost counter in a mod, probed through &mut self | yes | Reviewer probe r07_cost.rs: `mod world { pub struct Boxes { b: Vec<Aabb>, probes: u64 } impl Boxes { pub closed spec fn view/cost; pub fn x_reaches(&mut self, i, j) ensures final(self).cost() == old(self).cost() + 1, r == ... } }` and an outside client verify (4 verified). Outside access `bs.b[0]` gives `error[E0616]: field b of struct world::Boxes is private`. The draft's `cnt: &mut u64` parameter is unsound as a cost measure, because the caller can pass a local dummy counter. |
| module with bodies inside a frozen spec region | yes | Existing verus/medium/M18_closed_module.rs puts a whole `mod parity { ... }`, bodies included, between BEGIN SPEC and END SPEC, so freeze hashing covers the probe increments |
| event-queue FIFO lemma is near-trivial given a pairwise-sorted wf | yes | Reviewer probe r04_evq.rs: `proof fn fifo` with pairwise wf fails with an empty body only because the trigger key_lt(v[j], v[i]) is not mentioned. One `assert(key_lt(v[j], v[i]))` closes it, so it is not medium content and is replaced by an exact-insertion-position ensures. The stub of schedule with ensures `v' == v.insert(count_gt(v, e.t), e)` fails as required. |
| flux-form ring diffusion conserves the total exactly | yes | Reviewer probe r05_flux.rs: spec total_new(u, n) == total(u, n) with flux(u, i) = (u[i] - u[nx(i)]) / 4 fails with an empty body. It verifies with one telescoping lemma `total_new(u, k) == total(u, k) - fsum(u, k) + flux(u, n-1) + fsum(u, k-1)` (decreases k, three unfolding asserts): 5 verified, 0 errors |
| particle pool swap-remove with slot-based liveness (no exists, no Map) | yes | Reviewer probe r08_pool.rs: remove_at(p, i) with frozen wf (slot[ids[i]] == i), live(id) := slot[id] < len && ids[slot[id]] == id, two swap_removes plus `p.slot.set(moved, i)`, and ensures live' <==> live && id != ids[i], values kept and positions described: 2 verified with a 2-line assert forall |
| sparse-set Map view by extensionality (draft p15c) | yes | Draft p15c_sparse.rs verified. It is no longer needed: the reshaped pool uses slot-based liveness (r08). |
| multiset accounting: log.push(v.pop()) keeps log + pending | yes | Draft p17_ms.rs with `broadcast use vstd::seq_lib::group_to_multiset_ensures;` verified |
| vstd div_mod lemmas for the rejection threshold (2^32 - n) % n == 2^32 % n | yes | Draft p16_reject.rs: 2 verified |
| periodic minimum image: forall k, \|d\| <= \|dx + k*l\| | yes | Draft p19c_pbc.rs verified. The existential needs an explicit #[trigger]. |
| Game of Life double-buffer step on a flat Vec<u8> | yes | Draft p10_life.rs: 7 verified |
| sandpile potential lemmas and an int ghost decreases | yes | Draft p09_sand.rs (10 verified) and p21b_dec.rs (5 verified) |
| tier check: fixed-timestep accumulator advance with a frozen wf | yes | Draft p06_acc.rs: the exec body verifies with no proof. So it is now an easy warm-up and is no longer folded into the interpolation medium. |
| tier check: timing-wheel schedule/tick with a frozen wf | yes | Draft p11_wheel.rs verified with no proof, so it is an easy |
| tier check: snapshot ring as drafted (struct {buf, len, hist}, restore truncates) | **no** | Reviewer analysis: after 8 saves, restore(3) truncates hist to len-3, and then restore(7) (allowed, since 7 < C and 7 < hist.len()) must return hist[len-11]. That frame was overwritten in buf and is not recoverable, and new() must establish wf, so no learner wf can make the frozen spec hold. Fixed by adding a frozen `depth: u64` field (number of restorable frames) with restore requiring k < depth. |
| bounded integrator: no overflow without the shift bridge | yes | Draft p12b/p12c: overflow until `assert((a >> 4u32) == a / 16) by (bit_vector)`, confirmed by r02 |

**Open questions for the topic pilot:**

- particle_pool_cull makes 8 hards (target about 7). If the topic must shrink, the weakest hard is pairwise_forces_momentum (its exec part is easy and its core is a double-sum exchange), or the cull could be cut to a medium with a frozen loop invariant. That would weaken the lesson, so I recommend keeping 8.
- Easy count is 3 (aabb, xorshift, accumulator) and medium count is 11, including the retiered wheel (target about 12). I recommend not padding. If a 12th medium is wanted, a candidate is 'integer spring-mass with symplectic Euler: a discrete energy-like quantity stays bounded', but Lean 07 M122 covers that idea, so it would need care.
- Coordinate with Verus topic 22 (robotics) so the AABB, grid ray-cast and occupancy-grid problems are not duplicated. This topic keeps AABBs only for the collision broad phase.
- A hierarchical timing wheel (overflow-list migration) stays out: draft probe p18 needed 8+ invariant clauses. Add it later as a hard only if the topic loses one.
- The Abelian property of the sandpile (the stable result does not depend on toppling order) is a Lean candidate. Which Lean topic should own it (20 control, or a new simulation topic)?
- event_queue_fifo_ties uses a sorted Vec (O(n) insert) for clarity, and its GOAL points to 06 for heaps. Confirm that this framing is acceptable next to 03's insert-into-sorted (M048).

<details><summary>Reviewer's changes to the draft</summary>

- Dropped q16_multiply_floor (easy): its lesson (exec / truncates, >> plus a bit_vector bridge is floor) duplicates E37, 11 M139 and 02 M023, and it is arithmetic, not simulation. The bridge still appears in the integrator and interpolation mediums.
- Added fixed_timestep_accumulator (easy): draft probe p06 showed advance verifies with no proof, so it is a warm-up and is no longer hidden inside a medium.
- Renamed and reshaped fixed_timestep_interpolation to render_interpolation (medium): alpha + lerp only, reusing the warm-up's frozen Clock.
- Fixed an infeasible spec in snapshot_ring_restore: after restore truncates the history, a later restore(k < C) can ask for an overwritten frame, and no learner wf can make that hold. Added a frozen depth field with restorable() bounds on save/restore.
- Fixed a soundness hole in sweep_and_prune and grid_neighbor_query: a `cnt: &mut u64` parameter can be replaced by a local dummy counter, so the cost bound was unenforceable. The counter is now a private field bumped by &mut self probes (probe r07); the modeling rule is updated.
- Reshaped event_queue_fifo_ties: the fifo lemma follows from the pairwise wf with one assert (probe r04). FIFO is now the frozen exact insertion position v.insert(count_gt(v, t), e), so a lower-bound search fails. The fifo lemma is removed.
- Replaced sparse_set_swap_remove (medium) with particle_pool_cull (hard): the draft duplicated 04 H026 (Briggs-Torczon sparse set). The new problem culls during iteration with swap-remove, using slot-based liveness. Its key helper is probed (r08).
- Folded grid_bucket_offsets into counting_sort_buckets as milestone 1 (too close to 10 M124 + 03 M037 as a standalone medium). That answers the draft's open question.
- Added flux_form_diffusion (medium): the ring finite-volume update conserves mass exactly, while the rounded Laplacian form loses it. Probe r05: the empty proof fails and a telescoping lemma proves it.
- counting_sort_buckets: replaced the to_multiset permutation corollary with a frozen exactly_one_bucket lemma (no_duplicates + coverage). Pinned starts[c] == count_below. Noted that Seq::filter is opaque (r06) and recommended a recursive members spec.
- grid_neighbor_query: put order@.no_duplicates() into the frozen World wf so the problem does not depend on the counting-sort hard.
- event_loop_causality: adapted to the reshaped queue, added a seq-overflow requires, and decided that the queue is given as verified code.
- pairwise_forces_momentum: time lowered to 45-90 min, added n >= 2 and explicit kick bounds, and made step's ensures exact (v' == v + forces).
- timing_wheel_tick: added now + W overflow requires and the calendar-queue framing. xorshift32_step: the nonzero lemma is one bit_vector assert (re-probed r01).
- rollback_resimulate: spelled out wf's lengths and window, and added the overwrite trap (do not store the post-state at frame % C).
- features_checked: re-verified xorshift, the signed shift bridge, Map::new forms, swap_remove and nested mem::swap. Added probes for Seq::filter opacity, the private counter, the M18 freeze precedent, the trivial fifo lemma, flux conservation, the pool helper and the snapshot-ring infeasibility. Scratch files are in /private/tmp/claude-501/-Users-psixyzt-code-learn-fv-mini-ex/ddbeac06-29d7-4ce7-87d4-522fbd965e93/scratchpad/catalog_robotics/verus_23/ (r01_xs.rs through r08_pool.rs).

</details>
