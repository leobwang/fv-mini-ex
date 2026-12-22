# Verus 22 · Robot control software

Catalog section for `verus/medium|hard/22_robot_control_software/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E145, E146, E147, M262. Learner on M262: solved, first `./check` passed, no hints; 30 verifier runs in all, 29 of them experiments on scratch copies; about 15 min, a guess.)

- **Frozen names: copy verbatim, visibility included.**
  - Heading (E145; M271): `#[derive(Clone, Copy)] pub enum Heading { E, N, W, S }`, `pub open spec fn dir(h: Heading) -> (int, int)`, `pub open spec fn rot_ccw(v: (int, int)) -> (int, int) { (-v.1, v.0) }`. x is east, y is north. A right turn is `rot_ccw(dir(r)) == dir(h)`; do not add a clockwise function.
  - Geometry (E147; M272, M273, H149, H150): `#[derive(Clone, Copy)] struct Pt { x: i32, y: i32 }`, `spec fn in_range(p: Pt)` (both coordinates within `±0x3FFF_FFFF`), `spec fn cross(o, a, b: Pt) -> int`, `enum Orient { Ccw, Cw, Collinear }`. Geometry problems carry `// BANNED: i128` in the header.
  - All other items are private (no `pub`), as in E147 and M262.
- **Trace shape (M262; reuse in M263, M264, M271).** Time is discrete and index `k` is control step `k`. The input is `&Vec<…>`. The environment model is one named frozen predicate over `Seq`s (`encoder_trace(samples, tl, tr)`): lengths first, then one `forall|k: int|` triggered on the exec reading (`#[trigger] samples[k]`), with neighbour facts guarded by `k >= 1 ==>`. Outputs are pinned by exact equalities to small spec fns (`travel(t) = t.last() - t[0]`).
- **Wrapping counters.** The reading is `c == t % 0x1_0000`, the true count is a `Ghost(t): Ghost<int>` or `Ghost<Seq<int>>` parameter, and the window is strict on both sides (`-0x8000 < tc - tp < 0x8000`). Write moduli and limits as hex literals. E146's `tick_delta` returns `i32`, M262's helper `i64`: state the type each time.
- **Struct state, shields and queues (not piloted).** Follow the Modeling rules: struct + step + `Inv`/`wf`, frozen for mediums, learner-written with frozen obligations for hards. `&mut self` contracts use `old(self)`/`final(self)`. There is no channel, crash or leakage model; the environment is a universally quantified input.
- **`tdiv` (not piloted; M264 is the first to freeze it).** Use `spec fn tdiv(a: int, b: int) -> int { if a >= 0 { a / b } else { -((-a) / b) } }`. Checked for this block: exec i64 `a / b` equals it with no proof, for a literal divisor and for a variable `b > 0`.
- **Layout.** Header `// ID | Title | time | constructs`; GOAL (real system, subset modeled, what was added or left out, units, sign convention, a small numeric example where signs matter); the 3-line GUIDE; `use vstd::prelude::*;` (add `vstd::arithmetic::div_mod` lemmas only where needed); `verus! {`; per function a `/* SKELETON · fn */`, `// BEGIN SPEC … // END SPEC` and a stub that fails (`0`, `(0, 0)`, `Heading::E`, each with `// TODO`); `} // verus!`; HINTS H1–H3. Top level, no module. Learner helpers go directly under `verus! {`, above the SKELETON, outside BEGIN/END SPEC. Mediums link `../../../ANNOTATION_EFFECTS.md`, easies `../../`.
- **SKELETON.** Numbered steps with right-aligned entry IDs. Describe a helper in words, without its signature. Give invariants as a shape (`left == …`, `… <= left <= …`) plus what they say, never the full right-hand side. Say outright where nothing needs proving.
- **Checkpoints.** Each one names the wrong variant, the exact Verus message and the clause or line it points to, plus the `✘` tree line where useful. Mediums end with "(Try a checkpoint on a copy of this file: tools/check-file <copy>.)".
- **Learner's one confusion: checkpoints that depend on statement order.** Verus lists only the first failures of a loop ("not all errors may have been reported"). Without the model invariant, M262 shows different error pairs for "call, add, call, add" and "call, call, add, add". Test every loop checkpoint with both orders. If they differ, print both (M262 now does) or fix the order in the step. Keep the `--multiple-errors` row in "Reading the verifier output".
- **Do not give the solution away.** The learner said M262's entries plus SKELETON give the solution "almost line by line". In later mediums, leave at least one combination or invariant that neither Part W nor the SKELETON spells out.
- **Guide placeholders.** Use the guide's own objects at another width or in another setting, never the problem's names. Already used: `Gear`/`push`, `Axis`/`unit`/`swap`, `Phase`/`next`, `Corner`/`at`/`mirror` (E145); 8-bit readings and a sensor temperature byte (E146); `Motion`, `Side`/`dot`, power = force * speed (E147); `meter(c, t)`, an up-only 8-bit meter, and `r3_halve` (M262). Pick new ones, and do not use names a later problem freezes (`Pose`, `Cmd`, `In`, `Pi`, `Lim`, `KeepLast`, `Tf`, `Tree`).
- **Measured: closes with no proof step.**
  - Unfolding `dir`/`rot_ccw`, and a `match` per variant.
  - `wrapping_sub` gives `(tc - tp) % 2^w`; with the window, a branch at `2^(w-1)` gives the exact signed step.
  - A telescoping invariant `acc == t[i - 1] - t[0]` with `for i in 1..n`, and bounds of the form literal `* i`.
  - The sum or difference of two products, once each product is bounded.
  - Catalog probes: little-endian u16 decoding, SE(2) composition and associativity.
- **Measured: needs help.**
  - A product of two variables needs its own `assert(-K < a * b < K) by (nonlinear_arith) requires <both ends of both factors>;`. Upper bounds alone fail, and so does one assert over the whole `ux * vy - uy * vx`.
  - A ghost total needs an explicit two-sided bound, because `int` counts give no range.
  - Loops need the length bound and the model predicate restated.
  - Catalog probes: stage 2-D identities (one-shot `nonlinear_arith` ran over 2 min; `integer_ring` is unavailable), and give a disjunctive predicate one named spec fn as trigger.
- **Recurring traps.**
  - `m as i16` of `m >= 0x8000` has an unknown value: branch and subtract in a wider signed type.
  - `m - 0x1_0000` on `u16` is "integer literal out of range"; in `u32` it underflows. Widen to a signed type before subtracting, and to i64 before multiplying.
  - `tl[i]` with a `usize` is E0308: write `tl[i as int]`, also inside `Ghost(…)`.
  - Exec `h == Heading::E` is E0369 (no `PartialEq`) and `h is E` is spec only: use `match`. A `_` arm hides a missing variant.
  - `^` is XOR.
  - Parenthesise casts before `<`: `(a as int) < …`.
- **Tree notation to explain in the cheatsheet.** `old(x)` is the parameter as passed, `clip(i64, e)` is a cast, `tmp%` is an unnamed value, and hex literals print in decimal (`65536` is `0x1_0000`). Pairs split into `.0` and `.1`; a `✔` on `.1` under a `✘` on `.0` proves nothing about `.1`.


**Scope:** Verus topic 22 is verified exec code for the safety-critical parts of a robot software stack. It covers fixed-point control (PI saturation, slew, anti-windup, joint limits), e-stop latches over input traces, odometry from wrapping counters, bounds-checked LD06 LiDAR parsing into a LaserScan subset, ROS 2 KEEP_LAST queues with lost-message accounting, tf2 transform-tree lookup, integer geometry (orientation, segment intersection, geofences, voxel and costmap indexing, Bresenham, integral images), safety of what planners output (RRT trees, multi-robot reservations), and runtime-assurance shields that simulate braking forward. It stops at these boundaries: robot-in-the-loop simulation stays here (grid robot executor, shields), while generic physics and simulator infrastructure (integrators, fixed-timestep accumulators, event queues, cellular automata, rollback rings) belongs to Verus 23. Continuous ODEs go to Lean 28 and PID/Lyapunov theory to Lean 20, generic CRC and marshalling to Verus 10, the generic ring buffer to Verus 04 H022, and atomics to Verus 08.

**Libraries and features:** vstd::prelude (Vec, slices &[u8], Seq, Option, Ghost<T> fields and parameters, exists/choose, assert forall, nested Vec<Vec<u32>> views). Also `by (nonlinear_arith)`, always staged with an explicit `requires`, and vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_fundamental_div_mod_converse}. Exec features: wrapping_sub on u16/u32, i32 -> i64 widening, exec signed `/` (truncating) matched to a frozen tdiv. Not used: `by (integer_ring)` (not built at the pin), state_machine!/tokenized_state_machine!, type_invariant on structs mutated through &mut, and `>>` on signed values.

**Modeling rules** (every problem in this topic states these):

- Time is discrete. One control period or simulator step is one tick, counted by an integer tick or millisecond counter. Continuous ODEs are Lean only.
- Integers and fixed point only, never floats. Positions are in mm (i32/i64), velocities in mm/tick, and gains are Q16.16 in i64. Controller gains are runtime parameters (struct fields with frozen bounds), not constants: with constant gains every product is linear and a transliterated body verifies with no proof (reviewer probe r01).
- Rescaling uses Rust's truncating `/`, specified by a frozen tdiv(a, b). Never use `>>` on signed values: Verus gives it no automatic arithmetic value (p01), and bridging it needs a by (bit_vector) bracket (r05 for a >= 0, topic 11 M139 for negatives), which is off-lesson here. Where the domain needs floor (voxel keys), the spec says floor and the learner fixes the truncation.
- No trigonometry. Headings are a 4-valued enum rotating by rot_ccw(v) = (-v.1, v.0). Rigid transforms (tf2) are SE(2) over Z with quarter-turn rotations. Turning direction is the sign of a cross product. Odometry reports distance and heading change in encoder-tick units.
- Geometry is over Z, 2-D only, with every coordinate satisfying |c| <= 2^30 - 1. Then a coordinate difference fits in i32 and every cross product fits in i64, so i128 is BANNED in the geometry problems. Points on segments are scaled rational tuples (den > 0, 0 <= t <= den, den*X == (den - t)*P + t*Q) inside exists/forall, never reals.
- Wrapping hardware counters (u16 encoders, u32 ms stamps) hold the true value mod 2^w. The true values are Ghost<int> or Ghost<Seq<int>> parameters, with a frozen window precondition (|true delta| < 2^(w-1)).
- Real standards are reduced to a NAMED subset that the GOAL prints and the spec freezes. LD06: a 47-byte LE packet, header 0x54 0x2C, 12 points, CRC8 present but not checked (Verus 10 owns CRC). sensor_msgs/LaserScan: 360 bins of 1 degree, 0xFFFF = no return. ROS 2 history QoS: KEEP_LAST(depth) plus the MESSAGE_LOST total count only. tf2: a static tree, no timestamps or interpolation. OctoMap: integer milli-log-odds with clamping. Open-RMF/CBS: vertex and swap conflicts over a fixed horizon only.
- The environment is an untrusted input, quantified universally: per-tick input Vecs, ghost true times, any leader acceleration in a frozen range. Planner outputs are untrusted too (RRT near index and sample, shield proposals, proposed robot plans), so specs cover every sampling or proposal sequence.
- Safety only: 'always' and 'never' facts over finite traces, invariants, conservation ledgers and frame properties. Each function is pinned by an exact ensures (equality with a frozen spec fn or an iff), so 'always 0', 'always brake', 'always reject' and 'never move' all fail.
- Sampling planners (RRT) prove only that what they output is safe. They never prove probabilistic completeness or optimality.
- State machines are hand-written: struct + step + a frozen Inv for mediums. For hards (BUILD_SPEC 3.7), Inv/wf is learner-written (`true // TODO`) and the obligations Init ==> Inv, Inv && Next ==> Inv' and Inv ==> Safety are FROZEN proof fns, not optional milestones. Otherwise Inv := false or Inv := true would make the problem vacuous.
- A disjunctive predicate that appears in a quantifier (conflict = vertex || swap) is one named spec fn used as the trigger. Triggering on one disjunct fails (r07b vs r07c).
- Every file has a comment naming the real system it models (ROS 2 package/QoS, tf2, PX4 module, vendor protocol, CLRS/OctoMap/costmap_2d/Open-RMF routine).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E145 | Turning in 90-degree steps | easy | 1-2 min |  |
| E146 | Signed tick delta of a wrapping encoder | easy | 2-3 min |  |
| E147 | Orientation test in i64 without overflow | easy | 2-3 min |  |
| M262 | Differential-drive odometry from wrapping encoders | medium | 10-15 min |  |
| M263 | Emergency-stop latch over an input trace | medium | 15-20 min |  |
| M264 | Fixed-point PI controller over a trace: saturation, slew and anti-windup | medium | 15-20 min |  |
| M265 | Joint position, velocity and acceleration limiter | medium | 15-20 min |  |
| M266 | Braking-distance shield for a static obstacle | medium | 15-20 min |  |
| M267 | LD06 LiDAR packet into LaserScan bins | medium | 15-20 min |  |
| M268 | ROS 2 KEEP_LAST(depth) queue with a lost-message count | medium | 15-20 min |  |
| M269 | World point to voxel index with floor semantics | medium | 15-20 min |  |
| M270 | Bresenham raytrace picks the nearest cells | medium | 15-20 min |  |
| M271 | Grid robot executes motion primitives without entering an obstacle | medium | 10-15 min |  |
| M272 | Ray-casting polygon geofence | medium | 15-20 min |  |
| M273 | Convex geofence: checking waypoints suffices | medium | 15-20 min |  |
| M274 | Multi-robot reservation table: no vertex or swap conflicts | medium | 15-20 min |  |
| H147 | tf2 lookup in a static transform tree | hard | 45-90 min |  |
| H148 | Integral image: O(1) costmap footprint check | hard | 1-2 h |  |
| H149 | RRT tree: every returned path is collision-free | hard | 45-90 min |  |
| H150 | Exact segment intersection, collinear cases included | hard | 1-2 h |  |
| H151 | OctoMap-style log-odds raytrace update, all octants | hard | 1-2 h |  |
| H152 | Car-following shield that simulates both vehicles forward (RSS-style) | hard | 1-2 h |  |

#### E145 · Turning in 90-degree steps

`grid_heading_turn` · easy · 1-2 min

- **Spec:** Frozen `enum Heading { E, N, W, S }`, `spec fn dir(h) -> (int, int)` (the unit vector) and `spec fn rot_ccw(v) = (-v.1, v.0)`. Implement `fn turn_left(h: Heading) -> (r: Heading)` with ensures `dir(r) == rot_ccw(dir(h))`, and `fn turn_right(h) -> (r)` with ensures `rot_ccw(dir(r)) == dir(h)`.
- **Constructs:** exec match returning an enum, tuple-valued spec fns
- **Notes:** Probe p13: the match body verifies with no proof, so this is an easy. It introduces the no-trigonometry heading model that the grid robot executor reuses. The stub `Heading::E // TODO` fails.

#### E146 · Signed tick delta of a wrapping encoder

`encoder_tick_delta` · easy · 2-3 min

- **Spec:** Model a 16-bit quadrature counter (STM32 TIM encoder mode). Implement `fn tick_delta(prev: u16, cur: u16, Ghost(tp): Ghost<int>, Ghost(tc): Ghost<int>) -> (d: i32)` with requires `prev == tp % 65536`, `cur == tc % 65536`, `-32768 < tc - tp < 32768` and ensures `d == tc - tp`.
- **Constructs:** wrapping_sub on u16, true counts as Ghost<int> parameters
- **Notes:** Probe p01: `let d = cur.wrapping_sub(prev); if d < 0x8000 { d as i32 } else { d as i32 - 0x10000 }` verifies with no proof. The naive `cur as i32 - prev as i32` fails across the wrap. Boundary: Verus 02 E083 (time_after) and Verus 14 E120 (serial compare) return an ordering bool, while this returns the signed delta that the odometry medium accumulates.

#### E147 · Orientation test in i64 without overflow

`orientation_without_overflow` · easy · 2-3 min

- **Spec:** Frozen `struct Pt { x: i32, y: i32 }`, `in_range(p)` (|x|, |y| <= 2^30 - 1), `spec fn cross(o, a, b) = (a.x-o.x)*(b.y-o.y) - (a.y-o.y)*(b.x-o.x)` over int and `enum Orient { Ccw, Cw, Collinear }`. Implement `fn orient(o: Pt, a: Pt, b: Pt) -> (r: Orient)` with requires in_range of all three and ensures `r is Ccw <==> cross(o, a, b) > 0` and `r is Cw <==> cross(o, a, b) < 0`, computing in i64.
- **Constructs:** i32 -> i64 widening, a by (nonlinear_arith) product bound with requires (applied twice)
- **Notes:** RETIERED from medium. Probe p05 (re-run): the naive body gives 'possible arithmetic underflow/overflow' at the subtraction of products, and two staged nonlinear_arith bounds (each product strictly inside +-2^62) fix it. That is one construct applied twice, the same shape as the existing easy E16. BANNED: i128. Trap: at full i32 range an i64 product difference can overflow, which is why the range is 2^30 - 1. This is the primitive (CGAL orientation_2, Box2D b2Cross) that the geofence, segment and convex-fence problems use.

#### M262 · Differential-drive odometry from wrapping encoders

`wheel_odometry_wrapping_encoders` · medium · 10-15 min

- **Spec:** Model a ros2_controllers diff_drive_controller subset in ticks only (no trigonometry). Input: `samples: &Vec<(u16, u16)>` with 1 <= n <= 2^16, and Ghost true counts tl, tr: Seq<int> (length n) with samples[k].0 == tl[k] % 65536, samples[k].1 == tr[k] % 65536, and |tl[k+1] - tl[k]|, |tr[k+1] - tr[k]| < 2^15. `fn integrate(...) -> (r: (i64, i64))` ensures r.0 == (tl[n-1] - tl[0]) + (tr[n-1] - tr[0]) (twice the arc length in ticks) and r.1 == (tr[n-1] - tr[0]) - (tl[n-1] - tl[0]) (heading change in ticks).
- **Constructs:** telescoping-sum loop invariant over ghost sequences, per-step wrapping delta (as in encoder_tick_delta), i64 accumulator bound stated in the invariant
- **Notes:** n <= 2^16 keeps each wheel's |sum| < 2^31, so the learner states |acc| <= k * 2^15 in the invariant. Trap: subtracting the first raw sample from the last is wrong once the counter has wrapped, and that is the lesson. Real: diff_drive_controller update_from_position with 16-bit timer encoders.

#### M263 · Emergency-stop latch over an input trace

`estop_latch_trace` · medium · 15-20 min

- **Spec:** Frozen `struct In { pressed: bool, reset: bool, cmd: i32 }`, `valid_reset(i) = i.reset && !i.pressed && i.cmd == 0` (ISO 13850: a reset must not itself restart motion), and `tripped_since_reset(s, j)` = exists i <= j with s[i].pressed and no valid reset at any k in (i, j]. Implement `fn run(ins: &Vec<In>) -> (out: Vec<i32>)` with ensures out.len() == ins.len() and, for every j, `out[j] == if tripped_since_reset(ins@, j) { 0 } else { ins[j].cmd }`.
- **Constructs:** exec latch state related to a declarative exists/forall trace spec, choose to extract the trip index, loop invariant `latched <==> tripped_since_reset(ins@, j - 1)`
- **Notes:** Probe p14 (re-run): verifies with a roughly 25-line proof block, using choose in three cases (pressed, valid reset, neither). The exact equality rules out 'always 0'. Models a PX4 kill switch / category-0 stop in a ROS 2 base driver.

#### M264 · Fixed-point PI controller over a trace: saturation, slew and anti-windup

`pi_controller_trace` · medium · 15-20 min

- **Spec:** Model PX4 RateControl in Q16.16 with runtime gains. Frozen: constants I_MAX, U_MAX <= 2^30, SLEW > 0; `q_mul(k, e) = tdiv(k*e, 65536)`; `struct Pi { kp: i64, ki: i64, integ: i64, u_prev: i32 }` with wf 0 <= kp, ki <= 2^20, |integ| <= I_MAX, |u_prev| <= U_MAX; spec step: raw = q_mul(kp, err) + integ, u = clamp(raw, max(-U_MAX, u_prev - SLEW), min(U_MAX, u_prev + SLEW)), integ' = integ if (raw > u && err > 0) || (raw < u && err < 0), else clamp(integ + q_mul(ki, err), -I_MAX, I_MAX); and the recursive state spec st(p0, errs, k) after k steps. Implement `fn step(&mut self, err: i32) -> (u: i32)` (exact, keeps wf and the gains) and `fn run(&mut self, errs: &Vec<i32>) -> (out: Vec<i32>)` with ensures out[k] == st(old(self), errs@, k + 1).u_prev for every k, final(self) == st(old(self), errs@, n), and the trace corollaries |out[k]| <= U_MAX and |out[k] - out[k-1]| <= SLEW (with out[-1] = old u_prev).
- **Constructs:** struct wf with &mut self, nonlinear bounds for runtime-gain products, truncating division matched to tdiv, recursive state spec tied to a loop invariant
- **Notes:** RESHAPED. Reviewer probe r01: with constant gains a transliterated step verifies with NO proof (6 verified), so the draft was an easy in disguise. r02/r03: with runtime gains the products give overflow errors, and two staged nonlinear_arith bounds fix them (8 verified). The trace loop absorbs the dropped capstone's one new idea, a spec defined recursively through the previous state. Trap: the slew interval is non-empty only because |u_prev| <= U_MAX, so the learner must use wf. Anti-windup is conditional integration, as with PX4's saturation flags. Boundary: Lean 20 owns saturated-PID theory; this problem is overflow-free fixed-point code.

#### M265 · Joint position, velocity and acceleration limiter

`joint_limit_filter` · medium · 15-20 min

- **Spec:** Model a ros2_control joint_limits subset over n <= 64 joints, with one control period = 1 tick and all values i32 in +-2^28. Per joint there are frozen lo <= hi, vmax >= 0, amax >= 0, and requires pos in [lo, hi] and |vel| <= vmax. The feasible set is [lo, hi] ∩ [pos - vmax, pos + vmax] ∩ [pos + vel - amax, pos + vel + amax], written [fl, fh]. `fn limit(target, pos, vel: &Vec<i32>, lims: &Vec<Lim>) -> (r: Option<Vec<i32>>)` (all of length n) ensures r is None iff some joint's feasible set is empty, and otherwise r[i] == clamp(target[i], fl[i], fh[i]) for every i.
- **Constructs:** Vec loop with a per-index forall invariant, exists witness for the infeasible joint, three-way interval intersection, Option<Vec>
- **Notes:** All-or-nothing: a partially limited multi-joint command is never emitted. Infeasibility happens when a joint at speed is next to its position limit, which is when the caller must stop. Trap: pos + vel + amax overflows without the 2^28 bounds. Boundary with E36 (interval intersection): this is a vector loop with a None-witness and exact per-joint output.

#### M266 · Braking-distance shield for a static obstacle

`braking_distance_shield` · medium · 15-20 min

- **Spec:** Simplex-style runtime assurance for a 1-D cart (Nav2 collision_monitor 'approach' reduced to 1-D). Frozen: next_v(v, a) = clamp(v + a, 0, VMAX), x' = x + next_v (semi-implicit Euler), VMAX = 1000, AMAX = 3, OBS = 10^9; stop_dist(v), the recursive distance travelled while braking at -AMAX to rest; and Inv(x, v) = 0 <= v <= VMAX && 0 <= x && x + stop_dist(v) < OBS. `fn shield(x: i64, v: i64, a_prop: i64) -> (a: i64)` requires Inv(x, v) and |a_prop| <= AMAX, and ensures |a| <= AMAX, Inv after applying a, and a == a_prop whenever applying a_prop keeps Inv. Also `proof fn inv_safe`: Inv(x, v) ==> x < OBS.
- **Constructs:** exec forward simulation of the braking trajectory (a loop computing stop_dist), recursive spec unrolling in a loop invariant, nonlinear bound stop_dist(v) <= v*v for overflow
- **Notes:** Probe p09 (re-run): 12 verified, with invariant `acc + stop_dist(w) == stop_dist(v)`. The fallback brake keeps Inv after one unfolding (automatic). The exactness clause rules out 'always brake'. The car-following hard generalizes this to a moving leader with a learner-written Inv.

#### M267 · LD06 LiDAR packet into LaserScan bins

`ld06_packet_to_laserscan` · medium · 15-20 min

- **Spec:** Model an LDROBOT LD06 subset, 47 bytes little-endian: [0] = 0x54, [1] = 0x2C, [2..4) speed, [4..6) start angle (0.01 deg), 12 x (u16 distance mm, u8 intensity) at [6..42), [42..44) end angle, [44..46) timestamp, [46] CRC8 (not checked). Frozen `point_angle(start, end, i) = (start + span*i/11) % 36000` with span = (end - start + 36000) % 36000. `fn add_packet(b: &[u8], scan: &mut Vec<u16>) -> (ok: bool)` requires scan.len() == 360 and ensures: ok iff b.len() >= 47, both header bytes match, and start, end < 36000. When ok, each bin k == min(old[k], the distances of the points with distance > 0 and point_angle / 100 == k), as a frozen recursive bin_min over the 12 points. When not ok, scan is unchanged.
- **Constructs:** LE u16 decoding from a slice, seam-wrapping modular angle, in-place Vec::set fold against a per-bin spec, frame property for untouched bins
- **Notes:** Probe p12 (re-run): LE decode verifies with no proof. The seam formula needs one nonlinear bound, and the naive `end - start` fails. The LaserScan subset has angle_min 0, increment 1 deg, 360 ranges, and 0xFFFF for no return (the caller initializes to it). Distance 0 is LD06's 'invalid' and is skipped. Real: ldlidar_stl_ros2. Verus 10 owns CRC (open question).

#### M268 · ROS 2 KEEP_LAST(depth) queue with a lost-message count

`keep_last_lost_count_queue` · medium · 15-20 min

- **Spec:** Model ROS 2 history QoS KEEP_LAST plus the RMW MESSAGE_LOST total count (rclcpp intra-process RingBufferImplementation). `struct KeepLast { buf: Vec<u64>, head: usize, len: usize, lost: u64, hist: Ghost<Seq<u64>>, next: Ghost<int>, taken: Ghost<int> }`, depth = buf.len() in [1, 1024]. The frozen wf: the view (len slots from head, with wraparound) == hist.subrange(next, |hist|), |hist| - depth <= next <= |hist|, 0 <= taken <= next, lost == next - taken, and |hist| < 2^62. `publish(&mut self, m)` (requires wf and |hist| + 1 < 2^62) overwrites the oldest message when full and ensures hist' == hist.push(m), next' == max(next, |hist'| - depth), taken' == taken. `take(&mut self) -> (r: Option<(u64, u64)>)` ensures r is None iff the view is empty, and otherwise r == Some((hist[next], next - taken)) with next' == next + 1 and taken' == taken + 1.
- **Constructs:** struct with Ghost fields as a delivery ledger, wrap-around indices without %, Seq::new view, =~= against a subrange of the ghost history, a counter tied to ghost indices
- **Notes:** RESHAPED to add the lost counter. As drafted it was the same 'ring keeps the last C of a ghost history' lesson as Verus 04 H022 and the rollback ring in Verus 23. Now the drop-oldest branch must count the drop, and the safety reading is conservation: delivered + lost + queued == published. A message is never delivered twice or out of order, and never older than the last depth. Probe p11 (re-run): publish verifies with a per-branch assert forall, while a single =~= did not.

#### M269 · World point to voxel index with floor semantics

`world_point_to_voxel_index` · medium · 15-20 min

- **Spec:** Frozen voxel map: origin o and point p are i32 triples in mm with |coord| <= 2^30 - 1, resolution res > 0 (i32), and dims NX, NY, NZ in [1, 512]. `key_of(p) = ((p.x - o.x) / res, ...)` uses floor (Euclidean) division over int, and `flat(k) = k.x + NX*(k.y + NY*k.z)`. Implement `fn voxel_index(...) -> (r: Option<usize>)` with ensures r == Some(flat(key_of(p))) iff every key component is in [0, N), and None otherwise. Also implement `fn voxel_key(i: usize) -> (k)` with requires i < NX*NY*NZ and ensures k in range and flat(k) == i.
- **Constructs:** exec signed `/` truncation vs spec floor, vstd lemma_fundamental_div_mod(_converse), 3-D linearization with nonlinear bounds, decoding by div/mod by NX and NX*NY
- **Notes:** FIXED: the draft allowed |coord| <= 2^30, so p.x - o.x could reach 2^31 and overflow i32, contradicting its own trap note. Now 2^30 - 1, as in the geometry rule. Models voxblox getGridIndexFromPoint / OctoMap coordToKey, which use floor; with truncation the point at -0.5*res lands in voxel 0, a classic bug. Probes p01-p03. Boundary: Verus E37 (signed floor division) is the warm-up and Verus 04 M057 (row-major) is 2-D unsigned; the new parts are 3-D, the signed floor inside a key, and the decode direction.

#### M270 · Bresenham raytrace picks the nearest cells

`bresenham_first_octant` · medium · 15-20 min

- **Spec:** Model costmap_2d raytraceLine / OctoMap computeRayKeys reduced to the first octant. Implement `fn bresenham(dx: u32, dy: u32) -> (ys: Vec<u32>)` with requires 0 < dx <= 2^16, dy <= dx, and ensures ys.len() == dx + 1 and, for every i, `-dx < 2*(dy*i - dx*ys[i]) <= dx` (the lattice cell nearest the ideal line, ties rounded down). It also ensures ys[i+1] - ys[i] is 0 or 1 (8-connected) and ys[dx] == dy.
- **Constructs:** loop invariant on an incremental error term, staged nonlinear association/distribution facts, i64 error variable
- **Notes:** Probe p08 (re-run): 12 verified, with invariant `d == 2*dy*(i+1) - 2*dx*y - dx`. Trap: Z3 treats `2*dy*(i0+1)` and `2*(dy*i0)` as unrelated nonlinear terms, so the learner needs explicit nonlinear_arith steps. The nearest-cell clause pins ys uniquely, which rules out 'all zeros'. The log-odds hard generalizes this to all octants.

#### M271 · Grid robot executes motion primitives without entering an obstacle

`grid_robot_motion_executor` · medium · 10-15 min

- **Spec:** Model a Stage/MiniGrid-style grid robot reduced to Forward/Left/Right. Grid `g: &Vec<u8>` has W x H cells (W, H in [1, 1024], g.len() == W*H; 0 = free, nonzero = occupied). A Pose is (x: usize, y: usize, h: Heading), with dir/rot_ccw as in grid_heading_turn. `fn execute(g, W, H, start, cmds: &Vec<Cmd>) -> (trace: Vec<Pose>)` requires start on a free in-map cell and ensures: trace.len() == cmds.len() + 1; trace[0] == start; trace[k+1] == step(trace[k], cmds[k]) for the frozen int-level step (Forward moves one cell along dir unless the target is off-map or occupied, in which case the pose is unchanged; Left/Right rotate); and every pose in the trace is on a free in-map cell.
- **Constructs:** usize underflow at x = 0 heading West, flat index y*W + x with a nonlinear bound, simulation loop invariant over the output trace
- **Notes:** Renamed from gridworld_simulator_step. Kept in 22 because the robot's own motion guard is the subject, while Verus 23 owns generic simulators. The frozen step is over int, so the exec code must not compute x - 1 on usize at the left edge. 'Always free' is the safety invariant, and the exact step equality rules out 'never move'.

#### M272 · Ray-casting polygon geofence

`raycast_geofence` · medium · 15-20 min

- **Spec:** Model PX4 Geofence::insidePolygon (the pnpoly crossing test) over integer points. `poly: &Vec<Pt>` has 3 <= n <= 256 in_range vertices, and edge k runs from poly[k] to poly[(k+1) % n]. Frozen `crosses(a, b, p)` = ((a.y > p.y) != (b.y > p.y)) && p.x is left of the edge's x-intercept, written without division: (p.x - a.x)*(b.y - a.y) < (b.x - a.x)*(p.y - a.y) when b.y > a.y, and the inequality reversed when b.y < a.y. `fn inside(poly, p) -> (r: bool)` ensures r == (the frozen recursive count of crossing edges is odd).
- **Constructs:** recursive count spec over edges, sign-dependent cross-multiplication, i64 product bounds, parity loop invariant, (k+1) % n wrap
- **Notes:** The boundary convention is the rule itself: half-open in y, so a vertex on the ray counts once, and boundary points are classified by the rule (the GOAL says so). Traps: computing the intercept by division loses exactness, and the inequality must flip when b.y < a.y. Products are below 2^62 under the 2^30 - 1 range. For a non-convex fence, waypoints inside does NOT imply the leg is inside; the convex-fence medium (M273) is the contrast.

#### M273 · Convex geofence: checking waypoints suffices

`convex_geofence_mission_check` · medium · 15-20 min

- **Spec:** Model PX4 MissionFeasibilityChecker for a convex inclusion fence. poly has 3 <= n <= 64 in_range vertices, with a frozen requires that it is strictly convex and CCW (every consecutive triple has cross > 0). Frozen inside(poly, X, den) for a scaled rational point: for every edge k, (b.x - a.x)*(X.y - den*a.y) - (b.y - a.y)*(X.x - den*a.x) >= 0 with a = poly[k], b = poly[(k+1) % n] (the boundary counts as inside). `fn mission_ok(poly, wps: &Vec<Pt>) -> (r: bool)` (wps in_range) ensures r <==> every waypoint is inside (den = 1), and also r ==> every rational point of every leg is inside, where a leg point is den > 0, 0 <= t <= den, X == (den - t)*wps[j] + t*wps[j+1].
- **Constructs:** quantified ensures over rational points, affine-in-the-point cross identity, nested loops (legs x edges), triggers on a forall with three bound variables
- **Milestones:**
  1. proof fn lemma_cross_affine: the scaled edge cross of X equals (den - t)*cross(a, b, P) + t*cross(a, b, Q) (staged as in probe p06b)
  2. proof fn lemma_nonneg_combination: both terms >= 0 with 0 <= t <= den ==> the scaled cross of X is >= 0
  3. fn inside_lattice(poly, p) -> (r: bool) ensures r <==> all edge crosses >= 0 (i64, using the orientation bounds)
  4. proof fn lemma_leg_inside: both endpoints inside ==> every leg point inside
- **Notes:** Probe p06b (re-run): the staged affine identity and the sign step verify (7 verified). Convexity is what makes 'intersection of half-planes' mean the polygon; the proof does not use it, and the GOAL says so. It contrasts with raycast_geofence, where checking waypoints is unsound for a non-convex fence. Solution path: two loops plus the two lemmas, about 45-75 min.

#### M274 · Multi-robot reservation table: no vertex or swap conflicts

`multi_robot_reservation_table` · medium · 15-20 min

- **Spec:** Model the Open-RMF traffic-schedule / CBS conflict check over a fixed horizon H = 64 ticks. A plan is a Vec<u32> of exactly H flat cell ids (plan[t] = the cell at tick t; waiting repeats a cell). Frozen bad(p, q, t) := p[t] == q[t] (vertex conflict) || (t + 1 < H && p[t] == q[t+1] && p[t+1] == q[t]) (swap conflict), and conflict(p, q) := exists t < H with bad(p, q, t). `struct Schedule { plans: Vec<Vec<u32>> }` has a frozen wf (medium, so frozen per the topic's state-machine rule and BUILD_SPEC §3.7): every plan has length H, and !conflict(plans[i], plans[j]) for every i < j. Frozen exec contracts: `new()` ensures wf and no plans; `try_reserve(&mut self, p: Vec<u32>) -> (ok: bool)` requires wf and plans.len() < 1024, and ensures wf, ok <==> (p.len() == H && forall j < old len: !conflict(p, plans[j])), plans' == plans.push(p) when ok and unchanged otherwise. A frozen proof fn `no_collisions(s)` (learner proves it) states: s.wf() ==> for all i != j and t < H, plans[i][t] != plans[j][t] and no swap between ticks t and t + 1.
- **Constructs:** learner-written pairwise invariant over a Vec of Vecs, nested search loops with exact exists/forall result, conflict symmetry via choose, push-preserves-pairwise reasoning
- **Milestones:**
  1. fn conflict_exec(p: &Vec<u32>, q: &Vec<u32>) -> (r: bool) ensures r == conflict(p@, q@)
  2. proof fn lemma_conflict_sym: conflict(p, q) == conflict(q, p)
  3. wf: every plan has length H and every pair i < j is conflict-free; try_reserve preserves it (index cases on plans.push(p))
- **Notes:** NEW (replaces base_controller_capstone). Reviewer probe r07c: conflict_exec and the symmetry lemma verify (3 verified) with the disjunction as one named spec fn trigger. r07b shows that triggering on one disjunct fails, so the GOAL and Traps say so. A wf of 'false' fails new, and a wf of 'true' fails no_collisions. Real: Open-RMF rmf_traffic Schedule, and the CBS vertex/edge conflict definitions (Sharon et al. 2015). Out of scope: grid adjacency of plans, following conflicts, variable horizons, parking after the horizon. Solution path: two nested loops plus three short lemmas, about 60-90 lines.

#### H147 · tf2 lookup in a static transform tree

`tf2_static_lookup` · hard · 45-90 min

- **Spec:** Model tf2 BufferCore::lookupTransform on a static 2-D frame tree (no timestamps, quarter-turn rotations). Frozen spec-level SE(2): T2 { r: int in 0..4, tx, ty: int } with rot, apply(T, p) = rot(T.r, p) + t, compose, inv and ident, and exec `struct Tf { r: u8, tx: i64, ty: i64 }` with a view. `struct Tree { tf: Vec<Tf>, parent: Vec<usize> }` has a frozen wf: n <= 64, parent[0] == 0, parent[i] < i for i > 0, every r < 4 and |tx|, |ty| <= 2^20. to_root(i) is recursive (decreases i), mapping frame i to frame 0. Implement `fn lookup(&self, target: usize, source: usize) -> (t: Tf)` with requires wf and indices < n, and ensures t@ == compose(inv(to_root(target)), to_root(source)); then prove the frozen corollary `apply(t@, p) == apply(inv(to_root(target)), apply(to_root(source), p))` for every point p.
- **Constructs:** recursive transform spec over a parent array, leaf-to-root walk with invariant to_root(src) == compose(to_root(cur), acc), translation-bound invariant for i64 overflow, exec inverse and composition
- **Milestones:**
  1. fn inv_exec(t: &Tf) -> (r: Tf) ensures r@ == inv(t@), under a requires on |tx|, |ty|
  2. fn compose_exec(a: &Tf, b: &Tf) -> (r: Tf) ensures r@ == compose(a@, b@), under |tx|, |ty| <= 64 * 2^20
  3. loop invariant of the walk: to_root(source) == compose(to_root(cur), acc) and |acc.tx|, |acc.ty| <= steps * 2^20
  4. proof fn lemma_cancel: compose(inv(compose(r, p)), compose(r, q)) == compose(inv(p), q) (needed only for the common-ancestor walk)
- **Notes:** NEW, retiered medium -> hard (verus.md change log). Reviewer probes r04/r06 (and audit probe b_tf.rs: both inverse laws and cancellation) verify with EMPTY bodies, so the hard part is the exec code and its bounds, which the milestones carry. The work is finding the walk invariant, the bound |acc.t| <= steps * 2^20 and the exec inverse. The learner may walk both frames to the root or to the common ancestor; the structural ensures accepts either because the representation is canonical. Shares the parent-index walk with the RRT hard, but the lesson here is transform composition.

#### H148 · Integral image: O(1) costmap footprint check

`integral_image_footprint_check` · hard · 1-2 h

- **Spec:** Model a costmap_2d footprint check with an OpenCV-style integral image over a u8 grid g of w x h <= 4096 x 4096 (row-major). Frozen specs: pre(g, w, x, y), the sum of cells with cx < x and cy < y; and rect(g, w, x0, y0, x1, y1), defined directly as a double recursive sum over the rectangle (not via pre). Implement `fn build(g, w, h) -> (s: Vec<u32>)` with ensures s.len() == (w+1)*(h+1) and s[y*(w+1) + x] == pre(g, w, x, y) for all x <= w, y <= h; `fn rect_sum(s, ...) -> (r: u32)` using four reads, with r == rect(...) for x0 <= x1 <= w, y0 <= y1 <= h; and `fn footprint_free(...) -> (b: bool)` with b <==> every cell in the rectangle is 0 (FREE_SPACE).
- **Constructs:** 2-D recursive sum specs, induction lemmas, double-loop build invariant, u32 no-overflow/no-underflow argument, O(1) query
- **Milestones:**
  1. proof fn lemma_recurrence: pre(x+1, y+1) == pre(x, y+1) + pre(x+1, y) - pre(x, y) + cell(x, y)
  2. proof fn lemma_pre_bound: 0 <= pre(g, w, x, y) <= 255*x*y, so every entry fits in u32 (255*2^24 < 2^32)
  3. proof fn lemma_inclusion_exclusion: rect == (pre(x1,y1) - pre(x0,y1)) - (pre(x1,y0) - pre(x0,y0)), with both brackets non-negative and the first >= the second
  4. proof fn lemma_zero_sum: a sum of non-negative cells is 0 iff every cell is 0
- **Notes:** Probe p07 (re-run): the recurrence lemma follows from two calls of a column-sum induction lemma, and the flat-index bound needs nonlinear_arith. Trap: 255*4096*4096 = 4,278,190,080 is just under 2^32, and the evaluation order (A - B) - (C - D) keeps the u32 query from underflowing. Boundary: M15/M037 prefix sums are 1-D. Solution path: a build loop with a rows-done/row-prefix invariant, the four lemmas (about 60 lines) and a four-read query, about 1-1.5 h.

#### H149 · RRT tree: every returned path is collision-free

`rrt_tree_safe_paths` · hard · 45-90 min

- **Spec:** Safety of what an RRT outputs, with no completeness or optimality claim. `struct Tree { nodes: Vec<Pt>, parent: Vec<usize>, obs: Vec<Aabb> }` over in_range points and wf boxes. Frozen edge_ok(a, b, obs) := |b - a|_inf <= STEP and the bounding box of segment ab overlaps no obstacle box (AABB as in aabb_overlap_witness). Frozen exec contracts: `new(root, obs)` requires root in no obstacle and gives the single-node tree; `extend(&mut self, near: usize, q: Pt) -> (added: bool)` has added <==> near < len && edge_ok(nodes[near], q, obs), with nodes' == nodes.push(q) when added and the tree unchanged otherwise; `path_to(&self, i) -> (p: Vec<Pt>)` requires i < len and ensures p[0] == nodes[0], p.last() == nodes[i], and edge_ok for every consecutive pair. A frozen statement `proof fn edge_ok_is_collision_free` (the learner proves it): edge_ok(a, b, obs) ==> every rational point of segment ab lies outside every obstacle box. The wf predicate is learner-written (`true // TODO`), and every exec fn requires and ensures it.
- **Constructs:** learner-written data-structure invariant, parent-index walk with decreases, building and reversing a path Vec, rational-point containment lemma
- **Milestones:**
  1. proof fn lemma_point_in_bbox: den*X == (den - t)*A + t*B with 0 <= t <= den, den > 0 ==> X lies in the bounding box of A and B (scaled by den)
  2. wf: parent.len() == nodes.len() >= 1, parent[0] == 0, parent[k] < k and edge_ok(nodes[parent[k]], nodes[k], obs) for k > 0; new and extend establish and preserve it
  3. path_to: walk parents with decreases on the index, then reverse, keeping 'consecutive pairs are tree edges'
- **Notes:** FIXED: the draft passed obs to extend, but wf's edge_ok needs a fixed obstacle set, so obs is now a Tree field set by new, and new requires the root to be free. The sampler and nearest-neighbour search are untrusted inputs (any near, any q), so the spec covers every sampling sequence. A wf of 'true' fails path_to, and a wf of 'false' fails new. The bounding-box check is conservative on purpose, and the lemma turns it into geometric safety. Solution path: about 70 lines, 45-75 min.

#### H150 · Exact segment intersection, collinear cases included

`segment_intersection_exact` · hard · 1-2 h

- **Spec:** Model CLRS SEGMENTS-INTERSECT as the wall-collision test of a 2-D robot simulator (Stage/Flatland walls), with in_range points and arithmetic in i64. The frozen geometric spec is_common(p1, p2, p3, p4, den, t, s) := den > 0, 0 <= t <= den, 0 <= s <= den and den*p1 + t*(p2 - p1) == den*p3 + s*(p4 - p3) on both coordinates, and common_point(p1, p2, p3, p4) := exists den, t, s with #[trigger] is_common(...) (a common rational point, defined without orientations; the inline arithmetic exists has no inferable trigger at the pin). Implement `fn segments_intersect(p1, p2, p3, p4: Pt) -> (r: bool)` with ensures r <==> common_point(p1, p2, p3, p4), including collinear overlaps and zero-length segments.
- **Constructs:** existential spec with scaled rational witnesses, staged nonlinear_arith identities, orientation-sign case analysis, soundness and completeness directions
- **Milestones:**
  1. proof fn lemma_cramer: for a proper crossing (each segment strictly straddles the other's line), den = |cross(d1, d2)| with the matching t, s is a common-point witness (staged as in probe p10)
  2. proof fn lemma_on_segment_witness: collinear and inside the bounding box implies common_point (den = the nonzero |dx| or |dy|, or den = 1 for a zero-length segment)
  3. proof fn lemma_common_implies_straddle: common_point ==> orient(p3,p4,p1) and orient(p3,p4,p2) are not both strictly on the same side, and symmetrically (affine identity as in the convex-fence hard)
  4. proof fn lemma_collinear_overlap: all four points collinear and common_point ==> some endpoint lies on the other segment
- **Notes:** Probe p10 (re-run): the Cramer identity verifies with explicit requires. A one-shot nonlinear_arith over the full 2-D identity did not finish (p04), and integer_ring is unavailable, so the guide must stage every identity. Trap: the product of two orientations overflows i64 (each is up to about 2^63), so compare signs instead. Solution path: the 15-line CLRS exec using orient, then about 120 lines of lemmas, at the upper end of the band. Fallback if the pilot measures over 2 h: requires p1 != p2 && p3 != p4.

#### H151 · OctoMap-style log-odds raytrace update, all octants

`logodds_raytrace_update` · hard · 1-2 h

- **Spec:** Integer log-odds update of a 2-D occupancy grid from one LiDAR beam. `l: &mut Vec<i16>` has w x h <= 1024 x 1024 cells, with frozen L_MIN = -2000, L_MAX = 3500, HIT = 850, MISS = -400 (milli-log-odds, OctoMap clamping thresholds). Frozen ray(s, e): with dx = e.x - s.x, dy = e.y - s.y and sx, sy the signs, if |dx| >= |dy| the cells are (s.x + sx*i, s.y + sy*m_i) for 0 <= i < |dx|, where m_i is the unique integer with -|dx| < 2(|dy|*i - |dx|*m_i) <= |dx| (the first-octant rule on absolute values, ties toward s). The y-major case is symmetric, and the ray is empty when s == e. `fn integrate_beam(l, w, h, s, e)` requires s, e in the map and every cell in [L_MIN, L_MAX], and ensures: every cell of ray(s, e) becomes clamp(old + MISS), cell e becomes clamp(old + HIT), every other cell is unchanged, and all cells stay in [L_MIN, L_MAX].
- **Constructs:** octant reduction (axis swap, step signs), Bresenham invariant with signed steps, Vec::set frame reasoning, distinctness of ray cells, saturating i16 updates
- **Milestones:**
  1. proof fn lemma_octant_reduction: the first-octant error-term facts on (|dx|, |dy|) transfer to the signed, possibly swapped cell coordinates
  2. loop invariant: after k steps the updated cells are exactly ray(s, e).take(k), and the error term matches the medium's
  3. proof fn lemma_ray_distinct: the major coordinate strictly changes, so ray cells are pairwise distinct and none equals e
  4. proof fn lemma_ray_in_map: ray cells lie in the bounding box of s and e, hence in the map
- **Notes:** FIXED: the draft's 'nearest-cell formula along the major axis with ties toward the start' was not precise enough to freeze; the ray is now defined by the explicit characterization above, which pins every cell. Real: OctoMap insertRay / costmap_2d ObstacleLayer raytrace with clearing. Out of scope: max-range beams (no hit) and 3-D. Solution path: one loop with sx, sy and the error term, flat-index sets and the four milestones, about 80-120 lines.

#### H152 · Car-following shield that simulates both vehicles forward (RSS-style)

`car_following_shield_forward_sim` · hard · 1-2 h

- **Spec:** A discretized Mobileye RSS longitudinal shield. State S = { xf, vf, xl, vl: i64 } (follower and leader), and both vehicles move by v' = clamp(v + a, 0, VMAX), x' = x + v'. Constants: VMAX = 100, AF = 2 (|af| <= AF), BF = 2, BL = 3, AL = 2, K = 100. Frozen brake_f(x, v, k) / brake_l(x, v, k) give the position after k steps braking at -BF / -BL. Frozen check(s, a) := forall k <= K, brake_f(follower next under a, k) < brake_l(xl + max(vl - BL, 0), max(vl - BL, 0), k). Next(s, s') means the follower applied an af with |af| <= AF and check(s, af), and the leader any acceleration in [-BL, AL]. Init(s) := vf == vl == 0 && xf < xl, and Safety := xf < xl. Implement `fn check_exec(s, a) -> (b: bool)` with b == check(s, a), and `fn shield(s, af_prop) -> (af: i64)` with requires Inv(s), |af_prop| <= AF and |xf|, |xl| <= 2^40, and ensures |af| <= AF, check(s, af), and check(s, af_prop) ==> af == af_prop. Inv is learner-written (`true // TODO`), and the frozen obligations init_inv (Init ==> Inv), step_inv (Inv && Next ==> Inv') and inv_safe (Inv ==> Safety) are proof fns the learner must prove.
- **Constructs:** learner-discovered quantified invariant over simulated trajectories, monotonicity and shift lemmas on recursive specs, exec lockstep simulation loop, nondeterministic environment input
- **Milestones:**
  1. proof fn lemma_stopped_after_K: brake trajectories are constant for k >= K, so checking k <= K covers k = K + 1
  2. proof fn lemma_leader_monotone: x' >= x and v' >= v ==> brake_l(x', v', k) >= brake_l(x, v, k)
  3. proof fn lemma_shift: brake_f from the braked next state at k equals brake_f from the current state at k + 1 (same for brake_l)
  4. proof fn lemma_fallback_passes: Inv(s) ==> check(s, -BF), which is what makes shield total
  5. loop invariant for check_exec: after k steps the two simulated positions equal brake_f(.., k) and brake_l(.., k) (needs a 'last step' unfolding lemma)
- **Notes:** FIXED: the draft listed Init ==> Inv, preservation and Inv ==> Safety as optional milestones over a learner-written Inv, which leaves the problem vacuous. They are now frozen obligations, and shield ensures check(s, af). CORRECTED a modeling claim: the draft said comparing only stop points is unsound and that the guide gives a counterexample. A reviewer brute force (python, v <= 100) found that with BF = 2 <= BL = 3 the gap of the two braking trajectories never has an interior minimum (0 cases), so 'next gap > 0 and stop gap > 0' would also be sound. With BF = 3 > BL = 2 there are 1457 cases with an interior minimum. The all-k check stays frozen because it does not depend on that argument, and the guide must not claim a counterexample. Solution path: Inv(s) := forall k <= K, brake_f(xf, vf, k) < brake_l(xl, vl, k), plus velocity bounds. step_inv uses monotonicity, and fallback_passes uses shift plus stopped_after_K. Models Nav2 collision_monitor 'approach' / ACC runtime assurance.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| exec signed `/` truncates toward zero; spec `/` in ensures is Euclidean (reviewer re-ran p01, p02) | yes | p01_arith.rs: div_probe `ensures r == a / b { a / b }` fails with 'postcondition not satisfied' (line 7). p02_div.rs: tdiv_probe `ensures r as int == tdiv(a as int, 65536) { a / 65536 }` verifies. floor_div (q - 1 when m < 0, no lemmas) and floor_div_naive both fail their floor brackets (lines 17 and 26): 1 verified, 2 errors. |
| `>>` on signed i64 has an automatic arithmetic value | **no** | p01_arith.rs (re-run): `fn shr_probe(a: i64) -> (r: i64) ensures r as int == (a as int) / 65536 { a >> 16 }` gives 'postcondition not satisfied'. Correction to the draft's 'value unknown': reviewer r05_shift_wd.rs `proof fn shr_nonneg(a: i64) requires a >= 0 ensures (a >> 16u64) == a / 65536 { assert(a >= 0 ==> (a >> 16u64) == a / 65536) by (bit_vector); }` verifies. So the value can be bridged by bit_vector but is not automatic. The topic uses `/` with tdiv. |
| floor division for negative coordinates via vstd div_mod lemmas | yes | p03_floor.rs (draft): `use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_fundamental_div_mod_converse};` with `if a >= 0 { a / res } else { -((-a - 1) / res) - 1 }` plus one staged nonlinear_arith: 5 verified, 0 errors. |
| wrapping_sub on u16 with Ghost<int> true counts (encoder delta) | yes | p01_arith.rs enc_delta (draft): requires prev == tp % 65536, cur == tc % 65536, -32768 < tc - tp < 32768; body `let d = cur.wrapping_sub(prev); if d < 0x8000 { d as i32 } else { d as i32 - 0x10000 }` verifies with no proof. |
| REVIEWER: u32 wrapping elapsed time for the watchdog, and the naive comparison | yes | r05_shift_wd.rs: `fn elapsed(now: u32, stamp: u32, Ghost(tn): Ghost<int>, Ghost(ts): Ghost<int>) -> (e: u32) requires now as int == tn % 0x1_0000_0000, stamp as int == ts % 0x1_0000_0000, 0 <= tn - ts < 0x8000_0000 ensures e as int == tn - ts { now.wrapping_sub(stamp) }` verifies with NO proof. `now > stamp + timeout` gives 'possible arithmetic underflow/overflow'. The core is automatic, so the watchdog medium's content is the per-channel first-match loop. |
| i64 orientation needs staged nonlinear_arith product bounds at \|c\| <= 2^30 - 1 (reviewer re-ran) | yes | p05_orient_only.rs re-run: orient with two `assert(ax * by_ < 0x4000_0000_0000_0000 && ...) by (nonlinear_arith) requires -0x8000_0000 < ax < 0x8000_0000, ...;` verifies. orient_naive gives 'possible arithmetic underflow/overflow': 4 verified, 1 error. One construct, two applications: retiered to easy. |
| REVIEWER tier probe: fixed-point PI step with CONSTANT gains | yes | r01_pi_const.rs: const KP = 98304, KI = 6554 and a transliterated body (`KP * (err as i64) / 65536 + self.integ`, clamp to the slew/saturation interval, conditional integration). The exact ensures (out, integ_next, wf, \|u\| <= U_MAX, \|u - u_prev\| <= SLEW) give '6 verified, 0 errors' with NO proof. As drafted, the medium was trivial. |
| REVIEWER tier probe: PI step with RUNTIME gains (struct fields kp, ki <= 2^20) | yes | r02_pi_var.rs: the same body with self.kp/self.ki gives 'possible arithmetic underflow/overflow' at `self.kp * (err as i64)` and `self.ki * (err as i64)`. r03_pi_var_fixed.rs adds two `assert(-0x10_0000 * 0x8000_0000 <= self.kp * (err as int) <= 0x10_0000 * 0x8000_0000) by (nonlinear_arith) requires 0 <= self.kp <= 0x10_0000, -0x8000_0000 <= err < 0x8000_0000;` and gets '8 verified, 0 errors'. The medium is reshaped to runtime gains plus a trace loop. |
| one-shot nonlinear_arith over a 2-D affine cross identity; staged version | yes | Draft p04_orient.rs: a single 10-variable nonlinear_arith ran more than 2 minutes and was stopped (not re-run). Reviewer re-ran p06b.rs, the staged identity `den*(dx*uy - dy*ux) == dx*(den*uy) - dy*(den*ux)` then expansion then sign step: 7 verified, 0 errors. |
| by (integer_ring) | **no** | p06a.rs (draft): `error: Please cargo build with --features singular to use integer_ring attribute`. |
| Cramer witness identity for segment intersection (staged nonlinear_arith; reviewer re-ran) | yes | p10_cramer.rs re-run: `assert(t * d1x - s * d2x == c * wx) by (nonlinear_arith) requires c == d1x*d2y - d1y*d2x, t == wx*d2y - wy*d2x, s == wx*d1y - wy*d1x;` plus the y version: 3 verified, 0 errors. |
| 2-D prefix-sum spec, SAT recurrence lemma and flat index bound (reviewer re-ran) | yes | p07_sat.rs re-run: lemma_recurrence `pre(x+1,y+1) == pre(x,y+1) + pre(x+1,y) - pre(x,y) + cell(x,y)` and `assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;`: 8 verified, 0 errors. |
| Bresenham first-octant error-term invariant (reviewer re-ran) | yes | p08_bres.rs re-run: invariant `d == 2 * dy * (i + 1) - 2 * dx * y - dx` with explicit association facts `assert(2 * dy * (i0 + 1) == 2 * (dy * i0) + 2 * dy) by (nonlinear_arith);`: 12 verified, 0 errors. |
| recursive stop_dist spec + exec braking loop + shield exactness (reviewer re-ran) | yes | p09_shield.rs re-run: stop_dist via `decreases v when v >= 0`, loop invariant `acc + stop_dist(w) == stop_dist(v)`, shield ensures Inv after a and `inv(after a_prop) ==> a == a_prop`: 12 verified, 0 errors. |
| struct with Ghost<Seq<u64>> history, wrap-around index without %, Seq::new view (KEEP_LAST publish; reviewer re-ran) | yes | p11_keeplast.rs re-run: wf `self.view() =~= self.hist@.subrange(len_hist - self.len, len_hist)` with `wrap(k, d) = if k < d { k } else { k - d }`, publish with per-branch assert forall: 1 verified, 0 errors. |
| little-endian u16 from a slice without bit_vector; seam-wrapping angle interpolation (reviewer re-ran) | yes | p12_ld06.rs re-run: 4 verified, 1 error. The error is the deliberately naive `end - start` angle variant. `b[i] as u16 + (b[i + 1] as u16) * 256` and `((start as u32 + sp * i / 11) % 36000) as u16` with sp = (end + 36000 - start) % 36000 both verify. |
| exists-witness for AABB overlap; exec match on a heading enum (reviewer re-ran) | yes | p13_easy.rs re-run: 2 verified, 1 error. overlap_nowitness fails with 'postcondition not satisfied'. overlap with `assert(contains(a, x, y) && contains(b, x, y));` on the max-of-mins witness verifies, and turn_left `match h {...}` with ensures `dir(r) == rot_ccw(dir(h))` verifies with no proof. |
| e-stop latch over a Vec trace against an exists/forall spec with choose (reviewer re-ran) | yes | p14_estop.rs re-run: `tripped_since_reset(s, j) = exists\|i\| 0 <= i <= j && #[trigger] s[i].pressed && forall\|k\| i < k <= j ==> !valid_reset(#[trigger] s[k])`, invariant `latched <==> (j > 0 && tripped_since_reset(ins@, j - 1))`: 3 verified, 0 errors. |
| REVIEWER: SE(2) quarter-turn transforms for tf2 (composition law, associativity) | yes | r04_tf2.rs: `spec fn rot(r, x, y)` (4 cases), `compose(a, b) = Tf { r: ((a.r + b.r) % 4) as u8, tx: (q.0 + a.tx) as i32, ... }`. `proof fn lemma_compose_apply ... ensures apply(compose(a, b), x, y) == apply(a, apply(b, x, y).0, apply(b, x, y).1) {}` and `lemma_assoc ... ensures compose(compose(a, b), c) == compose(a, compose(b, c)) {}` both verify with EMPTY bodies: 2 verified. The group algebra is automatic, so tf2 is a medium, not a hard. |
| REVIEWER: recursive to_root over a parent array (decreases with guard) and the leaf-to-root walk step | yes | r06_tf2_tree.rs: `spec fn to_root(tf: Seq<T2>, par: Seq<usize>, i: int) -> T2 decreases i { if 0 < i < tf.len() && i < par.len() && par[i] < i { compose(to_root(tf, par, par[i] as int), tf[i]) } else { ident() } }`. walk_step `to_root(src) == compose(to_root(cur), acc) ==> to_root(src) == compose(to_root(par[cur]), compose(tf[cur], acc))` verifies with an empty body: 3 verified, 0 errors. |
| REVIEWER: multi-robot conflict check over Vec<u32> plans; trigger on a disjunctive predicate | yes | r07b_mapf.rs: with `exists\|t\| 0 <= t < h && (#[trigger] vertex_c(p, q, t) \|\| (t + 1 < h && edge_c(p, q, t)))`, the search loop fails ('invariant not satisfied at end of loop body', 'postcondition not satisfied') even with explicit asserts. r07c_mapf.rs puts the disjunction in one `spec fn bad(p, q, h, t)` used as the trigger: conflict_exec plus a choose-based symmetry lemma verify, 3 verified, 0 errors. Nested `plans[j][0]` with ensures `c == plans@[j as int]@[0]` also verifies. |
| assume rejected under --no-cheating | yes | p11_keeplast.rs draft: `error: assume/admit not allowed with --no-cheating`. |
| parser quirk: `x as int < (expr)` in ensures/assert | **no** | p02_div.rs/p03_floor.rs (draft): `ensures r as int * res as int <= a as int < (r as int + 1) * ...` gives `error: expected ','`. Writing `(a as int) < ...` fixes it, so cards and guides must parenthesise casts before `<`. |

**Open questions for the topic pilot:**

- Topic 22 is not in BUILD_SPEC section 2's Verus topic table (21 topics) or in plan/catalog/verus.md. It must be added there, with IDs appended after the current totals, and the README/verus.md totals updated. As revised: 3 easy, 13 medium, 6 hard.
- Boundary with Verus 23 (simulation, settled). Verus 23 has the fixed-timestep accumulator, the reflecting integrator (its bounded-particle medium) and the rollback ring, so fixed_timestep_accumulator and billiard_matches_analytic were dropped here and KEEP_LAST was reshaped. Verus 23 has no closed-form check of a reflecting particle: the Verus 23 pilot may add billiard_matches_analytic (fold(x0 + n*v0) mod 2W) as a milestone of the bounded-particle medium.
- imu_frame_resync was dropped as a near-duplicate (a first-match search like Verus M02 plus topic-14-style bounds checks; LD06 already covers sensor packets). Restore it if the pilot wants a second vendor protocol; its WitMotion subset and traps are recorded in the draft.
- base_controller_capstone was dropped: it composed three mediums with no new construct beyond a feedback-recursive spec, which now lives in pi_controller_trace. It was replaced by multi_robot_reservation_table. Keep the capstone only if the pilot wants an integration exercise.
- tf2_static_lookup and rrt_tree_safe_paths both walk a parent array with parent[i] < i. The lessons differ (transform composition vs learner-written wf and path safety), but the pilot should check that the walk does not feel repeated. A fallback for tf2 is to require the common-ancestor walk via depths.
- segment_intersection_exact may exceed 2 h because of the collinear completeness direction. Fallback: requires p1 != p2 && p3 != p4, or move lemma_collinear_overlap into the stub as given.
- Cross-topic overlap with Verus 02 E083 and Verus 14 E120 (wraparound comparison): encoder_tick_delta returns a signed delta, and heartbeat_watchdog_wrapping does per-channel elapsed time against timeouts with a minimal index. The pilots of 02/14/22 should confirm.
- Verus 10 owns CRC, so LD06's CRC8 byte is present but not checked. Should the pilot add CRC8 as a given, already-verified function?
- There is no `by (integer_ring)` at the pin (Singular not built). Every geometry problem relies on staged nonlinear_arith, and guides must show the staging (probe p04).

<details><summary>Reviewer's changes to the draft</summary>

- Retiered orientation_without_overflow from medium to easy. It is one construct (a staged nonlinear_arith bound) applied twice, the same shape as existing E16 (probe p05 re-run).
- Reshaped pi_step_antiwindup_slew into pi_controller_trace. Reviewer probe r01: with constant gains a transliterated body verifies with NO proof. Gains are now runtime struct fields, which forces the nonlinear bounds (r02/r03), and a trace loop against a recursive state spec was added so the medium is honest.
- Dropped fixed_timestep_accumulator (it duplicates Verus 23's accumulator) and billiard_matches_analytic (generic physics owned by Verus 23 next to its reflecting integrator). Rewrote the scope to state the 22/23 boundary.
- Dropped imu_frame_resync as a near-duplicate of Verus M02 linear search plus topic 14 bounds checks; LD06 already covers sensor packets.
- Dropped base_controller_capstone (composition of three mediums with no new construct). Added the hard multi_robot_reservation_table (Open-RMF/CBS vertex and swap conflicts, learner-written pairwise wf), probed in r07c.
- Added the medium tf2_static_lookup (ROS 2 tf2 transform tree in SE(2) over Z with quarter turns). Probes r04/r06 show the group laws are automatic, hence medium.
- Reshaped keep_last_history_queue into keep_last_lost_count_queue. It adds the RMW MESSAGE_LOST counter as a ghost delivery ledger (delivered + lost + queued == published), so it no longer repeats Verus 04 H022 or Verus 23's rollback ring.
- Fixed world_point_to_voxel_index: |coord| <= 2^30 let p.x - o.x reach 2^31 and overflow i32, contradicting its own trap note. Now |coord| <= 2^30 - 1, matching the geometry rule.
- Fixed rrt_tree_safe_paths: the obstacles are now a Tree field set by new (wf's edge_ok needs a fixed obstacle set), new requires the root to be free, and the frozen collision-free lemma is stated as learner-proved.
- Fixed car_following_shield_forward_sim: Init ==> Inv, preservation and Inv ==> Safety are now frozen obligations, not optional milestones (otherwise Inv := false/true is vacuous). shield now ensures check(s, af), and a fallback_passes milestone was added. Removed the false claim that stop-point comparison has a counterexample: a brute force shows the braking-gap trajectory is unimodal for BF <= BL.
- Made logodds_raytrace_update's ray(s, e) precise, as an explicit characterization of each cell on absolute values with ties toward s, so it can be frozen.
- Renamed gridworld_simulator_step to grid_robot_motion_executor, framed as the robot's own motion guard (Stage/MiniGrid), and fixed the h (height) vs h (heading) name clash.
- Re-ran draft probes p01, p02, p05, p06b, p07, p08, p09, p10, p11, p12, p13 and p14 at the pin; results match the recorded evidence. Corrected the shift claim: `>>` on i64 is not automatic, but can be bridged by bit_vector (r05). Added reviewer evidence that the watchdog's wrapping elapsed time is automatic (r05), so that medium was retimed to 8-12 min.
- Added modeling rules: runtime gains, and a disjunctive conflict predicate as one named trigger spec fn (r07b fails, r07c verifies). Reordered entries into teaching order (wrapping counters, then the latch, controllers, shields, parsing and queues, indexing and transforms, raytracing, grid motion, geofence; hards from integral image to car-following).

</details>
