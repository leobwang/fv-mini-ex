# Dafny 19 · GPU kernels (modeled)

Catalog section for `dafny/medium|hard/19_gpu_kernels/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (pilot: E132, E133, E134, M223. Learner on M223: solved in 4 verifier runs, no hints, about 8-12 min, nothing misleading. Three checkpoints were confirmed and three were not tested.)

- **Frozen race model. Copy the M223 text byte for byte:** the comment `// The race model (a GPUVerify subset): ...`, `datatype Access = Access(tid: int, addr: int, write: bool)`, `predicate Conflict(a: Access, b: Access)` (non-ghost), and `ghost predicate RaceFree(ph: set<Access>)`. E133 is the one exception: it has a non-ghost `predicate RaceFree` and no comment line. Either align E133 when the topic closes, or record it as the only exception. Never write E133's form again.
- **Constants and indices. Use these exact names:** `const BLOCK: int := 128` (E132 has `nat`: do not copy that) and `const WARP: int := 32`. E133 has an untyped `WARP := 32`, and it uses 32 lanes, not the 16 on the card. `function Gid(b: int, t: int): int { b * BLOCK + t }` and `function Grid(n: int): int { (n + BLOCK - 1) / BLOCK }` come from E134; reuse them verbatim. Thread `t`, second thread `u`, block `b`, stride `s`. Use `tid` only in a `seq(BLOCK, tid requires 0 <= tid < BLOCK => ...)` phase lambda that mirrors CUDA. Never name anything `by`.
- **Phase shapes.** An access set is `<Name>Step(...)`: a union of one comprehension per (access kind, address function), e.g. `TailStep8()` and `InterleavedStep(s)`. Every address is a named function such as `Wr/Rd` or `Base/Other`. A synchronous phase is a function `seq<int> -> seq<int>` built as one seq comprehension, e.g. `RedStep(sh, s)` with `requires |sh| == BLOCK && 0 <= s && 2 * s <= BLOCK`. M224+ must reuse RedStep's signature, not the card's general `|sh|`. Inactive threads keep `sh[tid]`. Each GOAL states the synchronous-semantics caveat in one sentence.
- **Nonlinear addresses are `opaque function`s** whenever the stride is symbolic (M223 `Base(s,t) = 2*s*t`, `Other(s,t) = 2*s*t + s`). Measured effect: the stub then gives a clean postcondition error, not "out of resource", and the learner gets a reveal point. The GOAL says which functions are opaque.
- **Kernel-source comment.** Put it inside BEGIN SPEC, right above the spec function. Map each CUDA line to `-> Name` (M223 style). Write Harris kernels as "kernel #N" (E132 says "kernel 3", M223 "#2", E133 "kernel 6": normalize to `#N`).
- **Card deviations to record in the catalog.** E133 has WARP = 32. E132 requires `|sh| == BLOCK`. M223 has three comprehension parts (it adds the read of its own Base), the guard `Other(s,t) < BLOCK` (tightened from Harris's, with a comment for s = 3), and opaque Base/Other.
- **File layout.** Top level, no module. Header `// ID | Title | time | tags`, then GOAL, then the GUIDE three-liner. Then `/* SKELETON · <Name> ... */` just above the code it guides. In M223 that falls between two BEGIN/END SPEC regions: the frozen definitions, then the target lemma. Stubs: a lemma gets `{}`, a function a wrong value with `// TODO` (`sh // TODO`). Learners' helper lemmas go outside the spec regions. The solution has one `// WHY:` comment. HINTS H1-H3 come last; H3 gives the key line verbatim.
- **SKELETON phrasing.** Numbered steps with the entry IDs right-aligned. Name each "no step" direction explicitly; E134's `==>` direction and M223's case split are both "by itself (R4)". Then a `Checkpoints` paragraph ("try each on a copy of this file with `tools/check-file <copy>`") that quotes each exact message and its related location. The writer must re-run every checkpoint. The learner did not test these M223 claims: the stub error, step 1 without the reveal, and the factoring assert without the reveal.
- **Guide placeholders.** No guide uses Access/Conflict/RaceFree/BLOCK/WARP/Gid/Base/Other/Wr/Rd. The race-model stand-in is M223's `Op(who, cell, store)`, `Clash`, `Clean` with N = 90 workers and opaque `Lo/Hi`; reuse it in later race guides. The other objects so far:
  - E132: generic `R1_Double` and `R2_ShiftUp` phases on a `seq<int>`.
  - E133: the `Sq/Squares` set, and the parking lot `Car(owner, spot)`, `Home/Guest`, `Clash/NoClash`.
  - E134: the clock `HOUR = 60`, `Mins(h,m)`, `Day()`, `Twice/Evens`.
  New guides pick fresh everyday objects of the same shape.
- **Measured automation (no step needed):**
  - Membership in a comprehension hands over the bound variable (`x.cell == Lo(k, x.who)` is known).
  - For RaceFree over a union of 3 comprehensions, the verifier splits every pair and part combination itself once the address facts are lifted.
  - `/` and `%` by a constant: the range, the recombination and the bound on `i / BLOCK` all come for free.
  - The ceil-div `Grid(n)` bound comes for free.
  - A seq comprehension with a partial lambda gives its length and per-element ensures for free.
  - Injectivity of `2*s*t` after `reveal` needs no further step.
- **Measured failures. Design holes on these, and do not make them the trap:**
  - A witness for membership needs the term in its named-function form: `Access(0, 8, false)` fails, `Access(0, Rd(0), false)` passes. Likewise `Gid(i/BLOCK, i%BLOCK) == i`; the bare bounds on the pair do not help.
  - `2*s*t != 2*s*u + s` runs out of resource without the factoring assert `Other(s,u) - Base(s,t) == s * (2*(u - t) + 1)`.
  - `reveal Base(), Other();` alone in the race lemma runs out of resource.
  - One helper call covers one pair. Facts about all pairs need `forall t, u | P ensures Q { L(s,t,u); }`.
  - Trigger hygiene: no inline arithmetic in comprehension terms, and no `S == set i | ...`. State it member by member with `<==>`.
  - A probe can pass because of a later line, since the whole body is one verification condition. Probe values whose witness is never named.
- **Learner feedback to carry forward.** When the guide's arithmetic analog differs in shape from the problem (`k*(3*(t-u))` against `s*(2*(u-t)+1)`), the SKELETON states the factor in words ("s times an odd number"). That was enough, so keep this level and do not give the full assert. Tasks the cheatsheet leaves open, like "which fact covers the read of its own Base", are fine as one-line exercises. The checker's resource limits are 5M strict and 10M learner. M223's solution verifies at the strict limit.


**Scope:** Dafny topic 19 teaches verification of GPU kernels as modeled programs. Threads are index tuples. A kernel is a sequence of barrier phases, and a phase is a set of per-thread shared/global accesses. The topic covers race freedom and barrier divergence; reductions (tree, warp shuffle, last-block with threadfence); scans (Hillis-Steele, Blelloch) and scan-based stream compaction; index coverage (guarded launch, grid-stride, Triton grouped tile ordering with a ragged epilogue, a tiled transpose of symbolic size); the tiled K-loop and the tiled GEMM over int; atomics under any interleaving; and cp.async/mbarrier pipelines and decoupled look-back as state machines, safety only. Boundaries: memory-hierarchy cost (coalescing, caches, DRAM) belongs to Dafny 17. Bank conflicts, swizzles, fragment layouts, masked-load arithmetic and accumulator overflow belong to Verus 19. Liveness and floating-point effects (online softmax, reordered float sums) belong to Lean 23. The existing sequential problems M13 prefix sums, M33 matrix transpose, M37 filter and E15 histogram stay sequential; this topic is about the parallel shape (phases, scatters, interleavings), not those algorithms.

**Libraries and features:** Dafny 4.11.0 core language only, with no standard libraries: the checker runs `dafny verify --resource-limit N --cores 2` without `--standard-libraries`, and warnings count as errors. Features used: datatypes, including ones with function-typed fields; set/seq/multiset comprehensions (with named address functions as the terms, for triggers); ghost functions and predicates; lambdas and arrow types; `opaque` + `reveal`; `bv8` with `^` and `as` conversions; `{:induction false}`; explicit `decreases` (including `decreases k` on level-indexed recursion); datatype update `s.(f := v)`; `:|`.

**Modeling rules** (every problem in this topic states these):

- Fixed sizes come first, as `const` in the frozen spec: BLOCK := 128 threads per block, WARP := 32 lanes, and per-problem TILE/STAGES/GRID constants. General sizes appear only where an entry says so (M8 transpose, M10 compaction, M9 tiled dot, H1, H3, H4, H7 take sizes as parameters). 1-D global id: Gid(b, t) = b * BLOCK + t with 0 <= t < BLOCK. 2-D threads are (bx, bY, tx, ty). `by` is a Dafny keyword (it parses as `assert ... by`), so never name a variable `by`.
- Race model (a GPUVerify subset), frozen byte-identically in every file that uses it: `datatype Access = Access(tid: int, addr: int, write: bool)`. Conflict(a, b) := a.tid != b.tid && a.addr == b.addr && (a.write || b.write). RaceFree(ph: set<Access>) := forall a, b :: a in ph && b in ph ==> !Conflict(a, b). A phase is the set of all accesses its active threads make between two barriers. Shared and global memory are separate Access sets. Atomics are never Accesses; they are modeled separately (next rule).
- Trigger hygiene (probed; warnings are errors): in every frozen set comprehension, every argument of the term that mentions a bound variable is either the bare variable or a NAMED function of it: `Access(t, Rd(t), false)` with `function Rd(t: int): int { t + 8 }`, and `Access(Tid(tx, ty), A1(tx, ty), true)`. Inline arithmetic such as `Access(t, t + 8, false)` or `Access(ty * 32 + tx, ...)` gives `Could not find a trigger`. Also never write `x == set i | 0 <= i < n`. State membership as `forall i :: i in X <==> ...` instead.
- Interleavings are explicit. Atomic RMWs (atomicAdd, atomicInc) and cross-block events run in an arbitrary order given as `order: seq<int>`. IsPerm(order, n) := |order| == n, every entry in [0, n), entries pairwise distinct, and `forall t :: 0 <= t < n ==> t in order` (stated explicitly, so that no pigeonhole argument is needed). Theorems quantify over every such order.
- Phase semantics are synchronous: every thread reads pre-phase memory, and all writes land together. A frozen step function `seq(n, i requires 0 <= i < n => ...)` expresses this, and H1 proves in general that race freedom justifies it. Each problem states this in its GOAL. Memory is `seq<int>`. Matrices are `seq<seq<int>>` with their dimensions in the requires, or row-major flat seqs where the flattening is the point (M8).
- The kernel shape is frozen as spec functions (a recursive Run/Kernel over phases or loop iterations, a state machine Next), so a learner cannot meet the postcondition with a different sequential algorithm. Learners prove lemmas about the frozen kernel functions. They write code only where an entry says so (E1 phase step, M7 inverse tile map).
- Values are mathematical `int`: no floats, and overflow is not modeled (overflow is Verus 19's subject). Every equality theorem is exact over int.
- CUDA subset, named in each GOAL, and nothing else: __syncthreads (block barrier), __syncwarp, __shfl_down_sync with a full mask (all 32 lanes active; a source lane >= 32 returns the caller's own value), atomicAdd/atomicInc (indivisible RMW; ticket k goes to the k-th atomic), __threadfence (in M12's frozen visibility rule only), cp.async with commit/wait_group (in-order completion), and mbarrier arrive/try_wait.parity (phase-parity waits).
- Pipelines, barriers and look-back are state machines: a frozen datatype, Init, Next as a disjunction of named actions with well-formedness guards, and Safe. Time is integer counters (tiles issued/landed/consumed, completed barrier phases). In-flight copies are explicit state. Safety only: nothing claims progress, and a spin is a stuttering step. Medium problems give the inductive invariant in words on the card; hard problems make the learner find it.
- Each problem file carries a comment naming the CUDA/CUB/CUTLASS/Triton kernel it models, and each spec function names the kernel source line it models (e.g. Harris reduction #2/#3, CUDA samples transposeNoBankConflicts and threadFenceReduction, CUB decoupled look-back, CUTLASS PipelineTmaAsync, Triton matmul tutorial).
- Tier honesty: Z3 discharges linear index algebra with constant divisors automatically (probed: fixed-size transpose race freedom, injectivity and value; 2-D ragged-tile uniqueness and guards; split-K ceil boundaries). Such facts are never holes. Holes must sit on witnesses, inductions, nonlinear (symbolic-size) algebra, or invariants. Before freezing, the builder runs every spec lemma with an empty body and confirms that it fails.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E132 | One synchronous shared-memory phase | easy | 1-2 min |  |
| E133 | Find the race in a warp-synchronous tail | easy | 2-3 min |  |
| E134 | A guarded launch covers exactly 0..N | easy | 2-3 min |  |
| M223 | Interleaved-addressing reduction step is race-free | medium | 12-18 min |  |
| M224 | Bitonic compare-exchange partners via xor | medium | 15-20 min |  |
| M225 | Barrier divergence: misplaced and early-exit __syncthreads | medium | 10-15 min |  |
| M226 | Shared-memory tree reduction equals the sum | medium | 15-20 min |  |
| M227 | Hillis-Steele inclusive scan | medium | 15-20 min |  |
| M228 | Scan-based stream compaction scatters without races | medium | 12-18 min |  |
| M229 | Grid-stride loop processes every element exactly once | medium | 10-15 min |  |
| M230 | Triton grouped tile ordering covers a ragged output once | medium | 10-15 min |  |
| M231 | Tiled shared-memory transpose for any multiple-of-32 size | medium | 15-20 min |  |
| M232 | Tiled K-loop with zero-padded tail equals the naive dot product | medium | 15-20 min |  |
| M233 | Double-buffered cp.async pipeline never reads a buffer being overwritten | medium | 12-18 min |  |
| M234 | Last-block-done reduction needs a threadfence | medium | 10-15 min |  |
| M235 | Warp-shuffle reduction: lane 0 holds the sum | medium | 40-75 min |  |
| H130 | Race-free phases are order-independent (GPUVerify reduction) | hard | 60-120 min |  |
| H131 | Blelloch work-efficient exclusive scan | hard | 30-60 min |  |
| H132 | atomicAdd histogram equals the sequential histogram in any order | hard | 45-75 min |  |
| H133 | Shared-memory tiled GEMM kernel equals naive GEMM | hard | 60-120 min |  |
| H134 | mbarrier parity waits in a 4-stage async-copy pipeline | hard | 60-120 min |  |
| H135 | Decoupled look-back single-pass scan | hard | 45-90 min |  |

#### E132 · One synchronous shared-memory phase

`synchronous_phase_step` · easy · 1-2 min

- **Spec:** Frozen: `function RedStep(sh: seq<int>, s: int): seq<int> requires 0 <= s && 2 * s <= |sh|`, the barrier phase `if (tid < s) sh[tid] += sh[tid + s]; __syncthreads();` under synchronous semantics (every thread reads pre-phase memory). Its body is the hole. Ensures: `|RedStep(sh, s)| == |sh|` and `forall i :: 0 <= i < |sh| ==> RedStep(sh, s)[i] == (if i < s then sh[i] + sh[i + s] else sh[i])`. The learner writes a seq comprehension with a partial lambda.
- **Constructs:** seq comprehension with `i requires 0 <= i < n =>` (partial lambda); the topic's synchronous phase semantics
- **Notes:** Introduces the step-function model that M4, M5 and H2 freeze. The GOAL explains that synchronous semantics are only valid when the phase is race-free (E2 shows a racy one, and H1 proves the general fact). The stub body is `sh // TODO`, which fails the ensures. Not a duplicate of E35 (plain seq comprehension): the lesson is the partial lambda plus the phase semantics.

#### E133 · Find the race in a warp-synchronous tail

`find_the_race` · easy · 2-3 min

- **Spec:** Frozen: the topic's Access/Conflict/RaceFree definitions, `function Wr(t: int): int { t }`, `function Rd(t: int): int { t + 8 }`, and `TailStep8() = (set t | 0 <= t < 16 :: Access(t, Wr(t), true)) + (set t | 0 <= t < 16 :: Access(t, Rd(t), false))`. This is one step of a legacy reduction tail that relies on implicit warp synchrony without __syncwarp. Prove `lemma Racy() ensures !RaceFree(TailStep8())` by exhibiting two conflicting accesses.
- **Constructs:** existential witness for a negated forall, membership in a set comprehension, datatype values
- **Notes:** Models the pre-Volta `if (tid < 32) { sdata[tid] += sdata[tid + 8]; ... }` idiom, which is racy under independent thread scheduling. Probed (r8_e2.dfy): the empty body fails, and two asserts (`Access(0, Rd(0), false)` and `Access(8, Wr(8), true)` are in the set) verify. Named Wr/Rd are REQUIRED: the inline `Access(t, t + 8, false)` gives a trigger warning, which counts as an error.

#### E134 · A guarded launch covers exactly 0..N

`guarded_launch_coverage` · easy · 2-3 min

- **Spec:** Frozen: BLOCK := 128, `Gid(b, t) = b * BLOCK + t`, `Grid(n) = (n + BLOCK - 1) / BLOCK` (ceil-div grid size), and `Covered(n) = set b, t | 0 <= b < Grid(n) && 0 <= t < BLOCK && Gid(b, t) < n :: Gid(b, t)`, the indices written by `if (i < n) out[i] = ...`. Prove `lemma Cover(n: int) requires n >= 0 ensures forall i :: i in Covered(n) <==> 0 <= i < n`.
- **Constructs:** forall statement with a witness (b, t) = (i / BLOCK, i % BLOCK) for set-comprehension membership
- **Notes:** Introduces Gid, which M6 and M7 reuse. Do NOT state `Covered(n) == set i | 0 <= i < n` (trigger warning, probed). The membership form verifies with a 3-line forall statement, and the empty body fails (draft probe p3_cover.dfy).

#### M223 · Interleaved-addressing reduction step is race-free

`interleaved_reduction_race_free` · medium · 12-18 min

- **Spec:** Frozen: Access/Conflict/RaceFree, named address functions `Base(s, t) = 2 * s * t` and `Other(s, t) = 2 * s * t + s`, and `InterleavedStep(s: int): set<Access>` (requires s >= 1). Each active thread t (0 <= t < BLOCK, Other(s, t) < BLOCK) writes Base(s, t) and reads Base(s, t) and Other(s, t). Prove `lemma InterleavedRaceFree(s: int) requires s >= 1 ensures RaceFree(InterleavedStep(s))` for every stride s >= 1, not only powers of two.
- **Constructs:** forall statement over pairs of set elements, case split on comprehension parts, nonlinear helper lemmas (2st == 2su ==> t == u; 2st != 2su + s)
- **Notes:** Models Harris's CUDA reduction kernel #2 (`int index = 2 * s * tid; if (index < blockDim.x) sdata[index] += sdata[index + s];`). Probed (draft): the empty body is OUT OF RESOURCE, and a ~25-line solution with two nonlinear helpers verifies at 5M. Trap: Z3 does not derive 2*s*t == 2*s*u ==> t == u by itself. The card names the four address-pair cases. The builder must re-probe once Base/Other are named functions (trigger hygiene).

#### M224 · Bitonic compare-exchange partners via xor

`bitonic_partner_race_free` · medium · 15-20 min

- **Spec:** Frozen: `predicate ValidJ(j: bv8)` (j in {1, 2, 4, ..., 64}), `opaque function Partner(i: int, j: bv8): int requires 0 <= i < 128 { ((i as bv8) ^ j) as int }`, and `CEPhase(j) = (set i | 0 <= i < 128 && Partner(i, j) > i :: Access(i, i, true)) + (set i | 0 <= i < 128 && Partner(i, j) > i :: Access(i, Partner(i, j), true))`. Prove (a) RaceFree(CEPhase(j)) for every ValidJ(j), and (b) every address 0 <= a < 128 is written by some active thread.
- **Constructs:** bv8 xor and `as` conversions, opaque/reveal, an involution lemma Partner(Partner(i, j), j) == i with 0 <= Partner(i, j) < 128, case analysis on two writes per thread
- **Notes:** Models the CUDA samples bitonicSortShared inner step `unsigned ixj = tid ^ j; if (ixj > tid) compare-exchange(s[tid], s[ixj])`. Probed: the bv8 facts `(x ^ j) ^ j == x` and `(i as bv8) as int == i` verify with empty bodies (reviewer r5), but the combined int-level involution was out of resource unless split (draft p12). A non-opaque Partner makes the race lemma run out of resource, so Partner is `opaque` in the frozen spec and the card shows `reveal Partner();` (reveal is not a forbidden construct, DESIGN §5). In (b), a is written by thread a if Partner(a, j) > a, else by thread Partner(a, j). Sortedness of the network is out of scope (a fixed 8-element network is trivial for SMT). Differs from the existing M30 bit tricks: the bv algebra serves a race argument.

#### M225 · Barrier divergence: misplaced and early-exit __syncthreads

`barrier_divergence` · medium · 10-15 min

- **Spec:** Frozen: barrier traces (the sequence of barrier ids a thread reaches) for `for (s = 64; s > 0; s >>= 1)`. GoodTrace(t, s) puts __syncthreads after `if (t < s) {...}`. BadTrace(t, s) puts it inside the `if`. EarlyExit(b, t, n) = if Gid(b, t) >= n then [] else GoodTrace(t, 64) (models `if (i >= n) return;` before the loop). `ghost predicate NonDivergent(tr: int -> seq<int>)` := forall t, u in [0, BLOCK): tr(t) == tr(u). All trace lemmas are `{:induction false}`. Prove (a) NonDivergent(t => GoodTrace(t, 64)); (b) !NonDivergent(t => BadTrace(t, 64)); (c) for b >= 0, NonDivergent(t => EarlyExit(b, t, n)) <==> (n <= b * BLOCK || (b + 1) * BLOCK <= n), i.e. the early return diverges exactly in the partial last block.
- **Constructs:** {:induction false} induction on the halving stride, lambdas as predicate arguments, divergence witnesses, a two-direction iff with a case split on the partial block
- **Notes:** Models GPUVerify's barrier-divergence check (__syncthreads in a thread-dependent branch is undefined behaviour) and the real early-return bug. Probed: (a) and (b) are 1-line inductions plus `var tr := t => BadTrace(t, 64); assert tr(0)[0] == 64; assert tr(127) == [];` (draft). For (c), the empty body fails, and `var tr := t => EarlyExit(b, t, n); if b * BLOCK < n < (b + 1) * BLOCK { assert tr(0) != tr(BLOCK - 1); }` verifies (reviewer r6b). Replaces the draft's blockIdx-uniform variant, which had an undefined k and duplicated (a).

#### M226 · Shared-memory tree reduction equals the sum

`tree_reduction_sum` · medium · 15-20 min

- **Spec:** Frozen: `Sum(s: seq<int>)`, the barrier phase `RedStep(sh, s)` (sequential addressing, as in E1), and the kernel `Run(sh, s)`, which applies RedStep at strides s, s/2, ..., 1 (`decreases s`, Run(sh, 0) == sh). Prove `lemma KernelSum(input: seq<int>) requires |input| == BLOCK ensures Run(input, BLOCK / 2)[0] == Sum(input)`.
- **Constructs:** sum split lemma Sum(a) == Sum(a[..k]) + Sum(a[k..]), pairwise-sum lemma, a generalized induction (Sum(Run(sh, s)[..1]) == Sum(sh[..2s]) for s in {1, 2, ..., 64}), seq slicing extensionality
- **Notes:** Models Harris's reduction kernel #3. Probed (draft): the solution verifies at 5M, and the stub fails. Trap: a recursive Pow2 predicate does not unroll to Pow2(64), so state the strides as `s in {64, 32, 16, 8, 4, 2, 1}`. Key invariant: the total of the live prefix sh[..2s] is preserved. Differs from H2: the total-sum invariant works here and fails for the shuffle.

#### M227 · Hillis-Steele inclusive scan

`hillis_steele_scan` · medium · 15-20 min

- **Spec:** Frozen: `SumR(a, lo, hi)` (the sum of a[lo..hi)), the double-buffered phase `HSStep(x, d)` (out[t] = x[t] + (t >= d ? x[t - d] : 0)), and `Scan(input) = Run(input, 1)`, applying d = 1, 2, 4, ..., 64. Prove that for |input| == BLOCK, `forall t :: 0 <= t < BLOCK ==> Scan(input)[t] == SumR(input, 0, t + 1)`.
- **Constructs:** doubling-offset induction, range-split lemma SumR(lo, hi) == SumR(lo, mid) + SumR(mid, hi), the invariant x[t] == SumR(input, max(0, t - d + 1), t + 1), forall statement inside the step
- **Notes:** Models the naive scan of GPU Gems 3 ch. 39 with ping-pong buffers. Double buffering is what makes synchronous semantics valid (the GOAL says so). Probed (draft): the solution verifies at 5M, and the stub fails. Not a duplicate of the existing M13 prefix sums: there the loop is sequential, and here the lesson is the doubling-window invariant. H2 is the hard problem with a per-lane invariant.

#### M228 · Scan-based stream compaction scatters without races

`stream_compaction_scatter` · medium · 12-18 min

- **Spec:** Frozen: back-recursive `Count(f: seq<bool>): nat`, `Filter(x, f)` (the order-preserving sequential filter, |x| == |f|), and the scatter position `Pos(f, l) = Count(f[..l])` (the exclusive scan of the flags). In the scatter phase, thread l with f[l] writes out[Pos(f, l)] := x[l]. All spec lemmas are `{:induction false}`. Prove, for every length: (a) for flagged l < l2, Pos(f, l) < Pos(f, l2), so scatter writes are pairwise distinct and the phase is race-free; (b) |Filter(x, f)| == Count(f), and for every flagged l, Pos(f, l) < Count(f) and Filter(x, f)[Pos(f, l)] == x[l], so the scatter produces exactly the filtered sequence.
- **Constructs:** monotonicity of a prefix count by induction on the gap, induction relating a recursive filter to the scan positions, slice-of-slice extensionality (f[..j][..i] == f[..i])
- **Notes:** Models scan-then-scatter stream compaction (CUB DeviceSelect::Flagged, GPU Gems 3 ch. 39.3.1). New lesson: a scatter phase is race-free because the exclusive scan is strictly increasing on flagged lanes. Probed (reviewer r10): a ~20-line solution (PosMono, LenF, ScatterInjective, ScatterCorrect) verifies at 10M, and the empty bodies fail. Unlike the existing M37 (a sequential two-pass filter), nothing here is a loop: the positions come from a scan, and the claim is about parallel writes.

#### M229 · Grid-stride loop processes every element exactly once

`grid_stride_exactly_once` · medium · 10-15 min

- **Spec:** Frozen: GRID := 4, G := GRID * BLOCK (512 threads), `Iters(i, N): multiset<int>` (the indices thread g's loop `for (i = g; i < N; i += G)` touches, started at i = g), and `AllWrites(g, N)` (the multiset union over threads 0..g-1). Prove that for N >= 0 and every x, `AllWrites(G, N)[x] == (if 0 <= x < N then 1 else 0)`: each element is processed exactly once, and nothing out of range is touched.
- **Constructs:** multiset-valued recursive functions, multiset counts ms[x], two generalized inductions (per-thread count, per-prefix-of-threads count) with constant-modulus arithmetic
- **Notes:** Models the grid-stride loop idiom. Probed (draft): with constant G, IterCount (`Iters(i, N)[x] == (if i <= x < N && x % G == i % G then 1 else 0)`) and AllCount verify with 1-line bodies, and the main stub fails. The substance is finding the two generalizations. A symbolic G needs DivModUnique (probed) and stays out of scope.

#### M230 · Triton grouped tile ordering covers a ragged output once

`grouped_tile_order_ragged` · medium · 10-15 min

- **Spec:** Frozen: 16 x 16 output tiles of C with M = 150 rows and N = 100 columns, so PM = 10 tile rows and PN = 7 tile columns (ragged in both directions), GM := 4 (GROUP_SIZE_M, last group ragged with 2 rows), and the Triton mapping pid -> (PidM(pid), PidN(pid)) with group_id = pid / (GM * PN), first = group_id * GM, gsize = min(PM - first, GM), PidM = first + (pid % (GM * PN)) % gsize, PidN = (pid % (GM * PN)) / gsize. Thread (pid, ty, tx) writes C[PidM * 16 + ty][PidN * 16 + tx] iff that is < (M, N). (a) Implement `method TileToPid(m: int, n: int) returns (pid: int)` with `requires 0 <= m < PM && 0 <= n < PN` and `ensures 0 <= pid < PM * PN && PidM(pid) == m && PidN(pid) == n`. (b) Prove that every (r, c) with r < M, c < N has a writer.
- **Constructs:** writing the inverse of an index swizzle (/, %, min with a ragged last group), method postconditions over frozen functions, an existential witness composed from TileToPid and r / 16, r % 16
- **Notes:** Models the Triton matmul tutorial's L2-friendly `GROUP_SIZE_M` program ordering plus the guarded epilogue `if (row < M && col < N)`. Probed (reviewer r2): range and injectivity of (PidM, PidN) verify with EMPTY bodies, so they are given as frozen facts, not holes. The surjectivity stub fails and closes with the inverse `pid = g*GM*PN + n*gs + m % GM` (r2b). The ragged-epilogue uniqueness and guard are automatic, and coverage is a 1-line witness (r1/r1b), which is why the draft's standalone ragged_2d_tiling medium was folded in here. The substance is deriving the inverse for the ragged last group. The stub of TileToPid returns `0 // TODO`.

#### M231 · Tiled shared-memory transpose for any multiple-of-32 size

`tiled_transpose_symbolic` · medium · 15-20 min

- **Spec:** Frozen: TILE 32, padded tile row pitch 33, input `inp: seq<seq<int>>` with R = 32 * GR rows and C = 32 * GC columns (GR, GC >= 1, symbolic), blocks (bx < GC, bY < GR), threads (tx, ty < 32). Phase 1 writes tile slot ty * 33 + tx := inp[bY * 32 + ty][bx * 32 + tx]. After the barrier, phase 2 thread (bx, bY, tx, ty) reads slot tx * 33 + ty, so it writes the value inp[bY * 32 + tx][bx * 32 + ty] to the flat output index OutIdx(R, bx, bY, tx, ty) = (bx * 32 + ty) * R + bY * 32 + tx of the C x R row-major result. Prove (a) 0 <= OutIdx < C * R; (b) OutIdx is injective over all (bx, bY, tx, ty); (c) for every r < C and c < R some thread writes index r * R + c, and the value it writes is inp[c][r].
- **Constructs:** nonlinear index algebra with a symbolic row length (a * R + b == a2 * R + b2 with 0 <= b, b2 < R ==> a == a2 && b == b2), distributivity and monotonicity helper lemmas, a div/mod witness for coverage
- **Notes:** Models CUDA samples transposeNoBankConflicts (`tile[TILE_DIM][TILE_DIM + 1]`, the block-index swap in the output offset and the tx/ty swap in the shared read), simplified to 32 x 32 threads per block. Probed (reviewer): at a FIXED size (64 x 96), tile race freedom, injectivity and the value lemma all verify with empty bodies (r3), so the draft's fixed instance would be a 1-line problem. With symbolic sizes, the empty Uniq/InRange are out of resource and Cover fails (r4). A solution with RowCol + Distr + MulMono + the witness (r / 32, c / 32, c % 32, r % 32) verifies at 10M (r4d). Tile race freedom (constant pitch 33) is automatic and is omitted (M1 and H5 teach races). Not a duplicate of the existing M33 (array2 nested loops): the lesson is tile/block index algebra.

#### M232 · Tiled K-loop with zero-padded tail equals the naive dot product

`tiled_dot_zero_padding` · medium · 15-20 min

- **Spec:** Frozen: TILE := 16, `Dot(a, b, k)` (the naive sum of a[i] * b[i] over i < k), the masked load `LoadTile(a, t)` (element k is a[t * TILE + k] if in range, else 0), `TileDot(x, y, TILE)`, and the kernel `Kernel(a, b)`, which accumulates TileDot(LoadTile(a, t), LoadTile(b, t), TILE) over t < ceil(|a| / TILE). Prove `Kernel(a, b) == Dot(a, b, |a|)` for every |a| == |b| (any K, not only multiples of 16).
- **Constructs:** generalized induction over tiles with a clamped bound min(t * TILE, K), an inner induction over k within a tile, masked (zero-padded) loads
- **Notes:** Models one thread's K-loop in the Triton matmul tutorial (`tl.load(..., mask=offs_k < K - k * BLOCK_SIZE_K, other=0)`) over int. Probed (draft): TileStep and the loop verify at 5M. The card's GOAL notes that split-K is the same partition argument over splits (see changes), and H5 lifts this lemma to shared tiles.

#### M233 · Double-buffered cp.async pipeline never reads a buffer being overwritten

`double_buffer_cp_async` · medium · 12-18 min

- **Spec:** Frozen state machine with STAGES := 2: `datatype S = S(issued: int, landed: int, consumed: int, content: seq<int>)` with |content| == 2. Issue (allowed iff issued < consumed + STAGES) starts copying tile `issued` into buffer issued % 2. Land (allowed iff landed < issued) completes copies in order, setting content[landed % 2] := landed. Consume (allowed iff consumed < landed) increments consumed. Safe(s): whenever consumed < landed, content[consumed % 2] == consumed, and no in-flight tile k (landed <= k < issued) has k % 2 == consumed % 2 while consumed < landed. The learner writes the body of the frozen `ghost predicate Inv(s: S)` and proves InitInv, NextInv and InvSafe. Second part: with BuggyIssue (guard issued < consumed + 3), prove `lemma BuggyUnsafe() ensures exists s0, s1, s2, s3, s4 :: Init(s0) && BuggyNext(s0, s1) && ... && !Safe(s4)`, or an equivalent trace-based statement.
- **Constructs:** state-machine datatype with update syntax, writing an inductive invariant (counter bounds + forall k in [consumed, landed): content[k % 2] == k), an explicit counterexample trace
- **Notes:** Models cp.async double buffering (`cp.async.commit_group` / `cp.async.wait_group 1`). The card gives the invariant in words. Tier caveat (probed, draft): once Inv is written, all three lemmas verify with EMPTY bodies, so the substance is writing Inv plus the buggy-guard trace. Keep both parts. The stub Inv is `false` so that InitInv fails. The builder probes that the BuggyUnsafe stub fails and that a 5-state witness (Init, Issue, Issue, Land, Issue, which reaches tile 2 in flight into buffer 0 while tile 0 is unconsumed) closes it. Differs from H6: in-order completion and counters only, no parity.

#### M234 · Last-block-done reduction needs a threadfence

`last_block_fence_reduction` · medium · 10-15 min

- **Spec:** Frozen: G >= 1 blocks, partial: seq<int> with |partial| == G, stale: seq<int> (the pre-kernel global contents), IsPerm(order, G), and `Ticket(order, b)` = the index k with order[k] == b (atomicInc returns k to the k-th caller). Last := order[G - 1]. Frozen visibility rule (deliberately NOT the PTX model): with fence == true, block c's partial is visible to block d iff c == d or Ticket(c) < Ticket(d); with fence == false, only c == d is guaranteed, and other reads may return stale[c]. ReadSum(view) = sum over c < G of (if view(c) then partial[c] else stale[c]). Prove (a) for every b < G, Ticket(order, b) == G - 1 <==> b == Last (exactly one block runs the final sum); (b) with fence, the guaranteed view of Last is all-true, so its ReadSum equals Sum(partial); (c) without fence, there exist G, partial, stale, order and a view allowed by the rule for which ReadSum != Sum(partial).
- **Constructs:** IsPerm orders, index uniqueness via distinctness, every non-last block's ticket < G - 1, pointwise-equal sums, a counterexample witness
- **Notes:** Models CUDA samples threadFenceReduction (`__threadfence(); ticket = atomicInc(&retirementCount, gridDim.x); isLastBlockDone = (ticket == gridDim.x - 1);`). The GOAL states that the visibility rule is a frozen toy abstraction, so it does not overlap Lean 23's PTX litmus problems. The last block reads partials in index order, so no permutation-invariance lemma is needed. Ticket is defined recursively (an index search) or with `:|` in a ghost function, with uniqueness proved from distinctness.

#### M235 · Warp-shuffle reduction: lane 0 holds the sum

`warp_shuffle_reduction` · medium · 40-75 min

- **Spec:** Frozen: WARP := 32, `ShflDown(v, off, l)` (v[l + off] if l + off < 32, else the lane's own v[l], as __shfl_down_sync with a full mask), `Step(v, off)` = seq(32, l => v[l] + ShflDown(v, off, l)), and `WarpReduce(v) = Step(Step(Step(Step(Step(v, 16), 8), 4), 2), 1)`. Prove `lemma WarpSum(v: seq<int>) requires |v| == WARP ensures WarpReduce(v)[0] == Sum(v)`. Lanes other than 0 are deliberately unconstrained, since they hold partial or double-counted values.
- **Constructs:** strided-sum spec function SS(a, l, off, c) with a nonlinear precondition, even/odd split lemma for strided sums, a per-lane invariant valid only for lanes l < off, reindexing induction
- **Milestones:**
  1. Define SS(a, l, off, c) = a[l] + a[l + off] + ... (c terms) and prove SS(a, l, off, 2c) == SS(a, l, 2 * off, c) + SS(a, l + off, 2 * off, c)
  2. Step lemma: if forall l < 2 * off :: v[l] == SS(in, l, 2 * off, 16 / off), then forall l < off :: Step(v, off)[l] == SS(in, l, off, 32 / off)
  3. SS(in, 0, 1, 32) == Sum(in), and v == in satisfies the hypothesis for off = 16 (SS(in, l, 32, 1) == in[l])
- **Notes:** Models CUDA's warpReduceSum (`for (offset = 16; offset > 0; offset /= 2) val += __shfl_down_sync(0xffffffff, val, offset);`). It differs from M4: the total-sum invariant fails because upper lanes double-count, so a per-lane strided invariant is needed. Probed (draft): SS (with `(c == 0 || l + (c - 1) * off < |a|)`, parentheses required) is well-formed, and the stub fails. A brute-force path (expanding all 32 terms and unfolding Sum by hand) also exists and takes roughly 30-45 min, which is still within the hard band, so the hints steer to the strided invariant. Solution path: the split lemma by induction on c, then five instantiations of the step milestone.

#### H130 · Race-free phases are order-independent (GPUVerify reduction)

`race_free_phase_reduction` · hard · 60-120 min

- **Spec:** Frozen generic phase `datatype Phase = Phase(n: nat, W: int -> int, R: int -> set<int>, F: (int, seq<int>) -> int)`: thread t writes address W(t) with value F(t, mem), where F reads only R(t). `ghost predicate WellFormed(p, size)`: for t < n, 0 <= W(t) < size, R(t) is inside [0, size), and F(t, m1) == F(t, m2) whenever |m1| == |m2| == size and the two agree on R(t). RaceFree(p) := for t != u in [0, n), W(t) != W(u) and W(t) !in R(u). RunSeq(p, m, order) runs threads one at a time in `order` (ensures |result| == |m|). `ghost function RunSync(p, m)` gives synchronous semantics: at address a, if some t < n has W(t) == a then (var t :| ...; F(t, m)) else m[a]. Prove: WellFormed(p, |m|) && RaceFree(p) && IsPerm(order, p.n) ==> RunSeq(p, m, order) == RunSync(p, m). Corollary: any two orders give the same memory.
- **Constructs:** datatypes with function-typed fields, ghost predicates quantifying over seq<int>, let-such-that (:|) reasoning, induction on order prefixes with a closed-form invariant, frame reasoning
- **Milestones:**
  1. Frame: RunSeq(p, m, o)[a] == m[a] whenever no thread in o writes a
  2. Closed form: for k <= |order| and a with no writer in order[..k], RunSeq(p, m, order[..k])[a] == m[a]; and for every j < k, RunSeq(p, m, order[..k])[W(order[j])] == F(order[j], m)
  3. Agreement: since order[k] is not among order[..k], RaceFree gives that RunSeq(p, m, order[..k]) agrees with m on R(order[k]), hence F(order[k], current) == F(order[k], m)
  4. Final: at k == n, the writer found through IsPerm is the unique one chosen by RunSync's :|
- **Notes:** This is the topic's foundational lemma (GPUVerify's race-free => deterministic) and justifies every synchronous step function. A thread may read its own write address. Probed (draft): the datatype, lambdas, ghost predicate and :| resolve, and a non-ghost predicate is rejected. The closed-form milestone is stated in two halves so that it never refers to an unbound witness (the draft's version did). Solution path: induction on k proving the closed form, using RaceFree to keep R(order[k]) untouched, then unique-writer matching for the :| choice.

#### H131 · Blelloch work-efficient exclusive scan

`blelloch_scan` · hard · 30-60 min

- **Spec:** Frozen: `Pow(k: nat): nat` (2^k), `Contract(a)[i] = a[2i] + a[2i + 1]` (one up-sweep level, requires |a| even), `Expand(a, s)` with [2i] = s[i] and [2i + 1] = s[i] + a[2i] (one down-sweep level, requires |a| == 2|s|), and `Scan(a: seq<int>, k: nat) requires |a| == Pow(k) ensures |Scan(a, k)| == |a| decreases k`, with Scan(a, 0) = [0] and Scan(a, k) = Expand(a, Scan(Contract(a), k - 1)). Back-recursive Sum. Prove `lemma {:induction false} ScanOK(a, k) requires |a| == Pow(k) ensures forall i :: 0 <= i < |a| ==> Scan(a, k)[i] == Sum(a[..i])` (exclusive prefix sum).
- **Constructs:** recursion indexed by tree level, a reindexing sum lemma Sum(a[..2i]) == Sum(Contract(a)[..i]), induction on k, even/odd position case split
- **Milestones:**
  1. Sum(a[..2 * i + 2]) == Sum(a[..2 * i]) + a[2 * i] + a[2 * i + 1] (two-step snoc)
  2. Sum(a[..2 * i]) == Sum(Contract(a)[..i]) for 0 <= i <= |a| / 2
  3. Inductive step: if Scan(Contract(a), k - 1) is the exclusive scan of Contract(a), then Expand(a, ·) of it is the exclusive scan of a (even and odd positions)
- **Notes:** Models GPU Gems 3 ch. 39 (Blelloch) in its level-by-level contract/scan/expand form. The frozen comment maps level d to the in-place stride-2^d up-sweep `a[i] += a[i - d]` and the down-sweep swap-add. Probed (reviewer r5): with the level parameter k and `decreases k`, Scan is well-formed. Without `decreases k`, it is a termination error, and the draft's Pow2(|a|)-only form would need a lemma inside the frozen function. The ScanOK stub fails. This is at the low end of hard. The in-place mod-by-stride version remains an open question. A fixed n = 8 instance is not acceptable (SMT closes it). Solution path: the reindexing lemma by induction on i, then induction on k.

#### H132 · atomicAdd histogram equals the sequential histogram in any order

`atomic_histogram_any_order` · hard · 45-75 min

- **Spec:** Frozen: NBINS := 16, pre-binned input x with 0 <= x[i] < NBINS, and `Apply(h, x, order)`, which executes `atomicAdd(&hist[x[t]], 1)` for t = order[0], order[1], ... (each RMW indivisible). `Count(x, b)` is the number of i with x[i] == b (recursive over x). Prove that for every IsPerm(order, |x|) and every bin b < NBINS, `Apply(seq(NBINS, _ => 0), x, order)[b] == Count(x, b)`.
- **Constructs:** set-comprehension cardinality, distinctness of order, union of a disjoint singleton, set equality from a permutation, relating a recursive count to a cardinality
- **Milestones:**
  1. ApplyCount: for distinct in-range order, Apply(h, x, order)[b] == h[b] + |set t | t in order && x[t] == b|
  2. Count(x, b) == |set t | 0 <= t < |x| && x[t] == b|
  3. For IsPerm(order, |x|): (set t | t in order && x[t] == b) == (set t | 0 <= t < |x| && x[t] == b)
- **Notes:** Models the global-memory CUDA histogram (`atomicAdd(&histo[bin], 1)`). Atomics are outside the race model, and the property is commutativity under every interleaving. Probed (draft): milestone 1 verifies by induction with `assert (set u | u in order && x[u] == b) == S + {t};`, the identity-order corollary verifies, and the stub fails. Milestone 2 is unprobed: induction on |x| with a set split, using back-recursive Count. Not a duplicate of the existing E15 (map increment).

#### H133 · Shared-memory tiled GEMM kernel equals naive GEMM

`tiled_gemm_kernel` · hard · 60-120 min

- **Spec:** Frozen: TILE := 16 (a block of 16 x 16 threads), A: M x K and B: K x N as seq<seq<int>>, block (bx, bY), thread (tx, ty), row = bY * 16 + ty, col = bx * 16 + tx, and named address functions `SA(tx, ty) = ty * 16 + tx` and `SB(tx, ty) = ty * 16 + tx`. K-iteration t has two phases. Load(t): the thread writes As[SA(tx, ty)] := A[row][t * 16 + tx] and Bs[SB(tx, ty)] := B[t * 16 + ty][col], zero-padded outside the matrices. Compute(t): the thread reads As[RA(ty, k)] and Bs[RB(k, tx)] for k < 16 and adds their products to acc. Accesses are tagged with the array (As/Bs) in the address, e.g. As at addr, Bs at 256 + addr. Prove: (a) RaceFree(LoadAcc()) and RaceFree(ComputeAcc()); (b) !RaceFree(ComputeAcc() + LoadAcc()), so without the trailing __syncthreads iteration t+1's load races with iteration t's compute; (c) for row < M and col < N, the frozen accumulator after ceil(K / 16) iterations, computed from the synchronous tile contents, equals the naive sum of A[row][k] * B[k][col] over k < K.
- **Constructs:** Access sets over two shared arrays, a race witness, reading other threads' shared writes after a barrier, masked loads, tile-sum induction (M14's lemma lifted to shared tiles), constant-tile index algebra
- **Milestones:**
  1. Tile contents after Load(t): As[ty * 16 + k] == (masked) A[row][t * 16 + k] and Bs[k * 16 + tx] == (masked) B[t * 16 + k][col]
  2. Per-iteration contribution equals the naive sum over k in [t * 16, min(K, (t + 1) * 16))
  3. Race witness: thread (tx, ty) = (0, 0) reading As[1] in Compute conflicts with thread (1, 0) writing As[1] in the next Load
  4. K-loop induction: acc after t iterations == naive sum over k < min(K, t * 16)
- **Notes:** Models the CUDA Programming Guide shared-memory MatMul (two __syncthreads per K-tile) with Triton-style masked loads, over int. It is the only problem that teaches why the second barrier exists (a WAR race across iterations). Race freedom of the constant 16 x 16 tile in (a) is likely automatic (the fixed-size transpose analogue was, r3), so the builder probes (a) empty and drops it from the holes if it passes, keeping (b) and (c). Every comprehension term uses named address functions (trigger hygiene). If 256 threads are too heavy at the 5M solution limit, fall back to an 8 x 16 tile. Solution path: per-element tile-contents lemma (constant divisors, linear), the M14-style clamped induction, and an explicit witness for (b).

#### H134 · mbarrier parity waits in a 4-stage async-copy pipeline

`mbarrier_parity_pipeline` · hard · 60-120 min

- **Spec:** Frozen state machine with STAGES := 4. Tile k uses stage b = k % 4 in round r = k / 4. State: producer counter kp, consumer counter kc, consumer flag `reading`, and per stage fullPhase[b] and emptyPhase[b] (completed barrier phases), inFlight[b], and ghost content[b]. Actions: Issue (producer issues tile kp only if emptyPhase[kp % 4] % 2 == (kp / 4) % 2, i.e. try_wait.parity on the empty barrier; sets inFlight; kp++). Land(b) (any in-flight stage; sets content[b] to its tile, clears inFlight, fullPhase[b]++). Consume (consumer waits fullPhase[kc % 4] % 2 == (kc / 4 + 1) % 2; sets reading). Release (clears reading, emptyPhase[kc % 4]++, kc++). Safe: when reading, content[kc % 4] == kc and !inFlight[kc % 4]; when the consumer's wait succeeds, the same holds; and Issue never targets stage kc % 4 while reading. The learner finds the inductive invariant and proves Init ==> Inv, Inv && Next ==> Inv', and Inv ==> Safe.
- **Constructs:** learner-designed inductive invariant over per-stage phase counters, parity-versus-count reasoning, counting tiles per residue class (constant divisors), state-machine datatype with seq updates
- **Milestones:**
  1. Counter bounds: 0 <= kc <= kp <= kc + 4
  2. Per-stage closed forms: emptyPhase[b] == number of k < kc with k % 4 == b, and fullPhase[b] == number of landed tiles with k % 4 == b, where inFlight[b] means the newest issued tile of stage b has not landed
  3. Parity soundness: under the invariant, emptyPhase[kp % 4] is in {kp / 4 - 1, kp / 4} and fullPhase[kc % 4] is in {kc / 4, kc / 4 + 1}, so each parity test is equivalent to the exact count test
  4. Inductive step for Issue, Land, Consume and Release
- **Notes:** Models CUTLASS PipelineTmaAsync / PipelineAsync with `mbarrier.try_wait.parity` (full/empty barrier pairs; the producer effectively starts with a flipped phase), restricted to one producer, one consumer, one arrival per phase, and no transaction bytes. Reviewer check of the convention: at Init all counters are 0, so the first round's Issue passes (0 % 2 == 0) and Consume blocks until Land (needs fullPhase odd). The lesson is that parity-only waits are sound only because the producer is at most STAGES tiles ahead. The builder adds a small test lemma that runs the first few steps before freezing. All divisors are constants, so the arithmetic stays linear. Solution path: write Inv as exact per-stage counts plus bounds, prove the parity-equivalence lemma, then case-split Next.

#### H135 · Decoupled look-back single-pass scan

`decoupled_lookback_scan` · hard · 45-90 min

- **Spec:** Frozen: G >= 1 blocks with aggregates agg: seq<int>, `datatype Status = Invalid | Aggregate(v: int) | Prefix(v: int)`, and `datatype PC = Idle | Looking(j: int, acc: int) | Done`. State: status: seq<Status> and pc: seq<PC>, both of length G, initially all Invalid and Idle. Actions, each guarded for well-formedness: Start(b) with pc[b] == Idle. If b == 0, this sets status[0] := Prefix(agg[0]) and pc[0] := Done. Otherwise it sets status[b] := Aggregate(agg[b]) and pc[b] := Looking(b - 1, 0). Look(b) with pc[b] == Looking(j, acc) and 0 <= j < G reads the CURRENT status[j]. On Invalid it stutters (spin). On Aggregate(v) it sets pc[b] := Looking(j - 1, acc + v). On Prefix(v) it sets status[b] := Prefix(acc + v + agg[b]) and pc[b] := Done. Safe(s): forall j < G, status[j] == Prefix(v) ==> v == Sum(agg[..j + 1]). The learner finds an inductive invariant and proves Init ==> Inv, Inv && Next ==> Inv', and Inv ==> Safe.
- **Constructs:** interleaved per-block program counters, a learner-designed system invariant (per-status consistency + per-block look-back accumulator), datatype match in predicates, suffix-sum algebra, monotone status upgrades
- **Milestones:**
  1. SumSnoc: Sum(agg[..j + 1]) == Sum(agg[..j]) + agg[j]
  2. Per-status consistency: Aggregate(v) at j ==> v == agg[j]; Prefix(v) at j ==> v == Sum(agg[..j + 1]); status[0] is never Aggregate
  3. Look-back invariant: pc[b] == Looking(j, acc) ==> 0 <= j < b && acc == Sum(agg[..b]) - Sum(agg[..j + 1]) && status[b] == Aggregate(agg[b])
  4. Each action preserves the conjunction, and Look(b) hitting Prefix(v) at j publishes Sum(agg[..b + 1])
- **Notes:** Models CUB's DeviceScan single-pass decoupled look-back (Merrill & Garland 2016), restricted to X/A/P status flags and a one-predecessor-at-a-time look-back (no warp-wide window). Reshaped from the draft, whose LookBack method with a read oracle was ~15 lines (probed) and whose system part was trivial, because PublishPrefix took a correct excl as a parameter. Here reads happen inside Look steps interleaved with every other block's publishes, so the invariant is the real work. Safety only: Look on Invalid is a stutter, and nothing claims termination. The guard 0 <= j < G is in Next, and the invariant shows j never drops below 0, because block 0 never publishes Aggregate. Solution path: write Inv from the three milestone predicates, then case-split Next over Start/Look and the matched status.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Access datatype + set<Access> comprehensions + pairwise RaceFree predicate; nonlinear stride race-freedom proof (draft claim) | yes | Draft p1_access.dfy: InterleavedStep as a union of `set t \| 0 <= t < BLOCK && 2*s*t + s < BLOCK :: Access(...)`. The empty body is out of resource at 10M, and the solution verifies at 5M. Reviewer r7_trig.dfy: `set t \| 0 <= t < BLOCK && 2 * s * t + s < BLOCK :: Access(t, 2 * s * t, true)` gave no trigger warning. Still, use named address functions per the trigger-hygiene rule. |
| Trigger warnings on comprehensions with inline arithmetic in the term (reviewer re-check; contradicts the draft's E2 evidence) | **no** | r7_trig.dfy: `set t \| 0 <= t < 16 :: Access(t, t + 8, false)` -> `Warning: Could not find a trigger for this quantifier`. The same happens for `set tx, ty \| ... :: Access(ty * 32 + tx, tx, true)` and for `set i \| 0 <= i < BLOCK`. Fix (r8_e2.dfy): `function Rd(t: int): int { t + 8 }` and `Access(t, Rd(t), false)` produce no warning. r5_misc.dfy: `Access(Tid(tx, ty), A1(tx, ty), true)` produces no warning. |
| E2 race witness with named address functions | yes | r8_e2.dfy: with TailStep8 = (set t \| 0 <= t < 16 :: Access(t, Wr(t), true)) + (set t \| 0 <= t < 16 :: Access(t, Rd(t), false)), the empty `Racy` fails (postcondition). `assert Access(0, Rd(0), false) in TailStep8(); assert Access(8, Wr(8), true) in TailStep8();` verifies, with 0 warnings. |
| Two-variable set comprehension `set b, t \| ... :: Gid(b, t)` plus witness via / and % (E3) | yes | Draft p3_cover.dfy verifies, and the empty stub fails. The term is a named function, which is consistent with r7/r8 (no warning). |
| seq comprehension with a partial lambda as a phase step | yes | Draft p4_tree.dfy / p10_hs.dfy: `seq(\|sh\|, i requires 0 <= i < \|sh\| => if i < s then sh[i] + sh[i + s] else sh[i])`. The tree and Hillis-Steele solutions verify at 5M, and the stubs fail. Reviewer r5_misc.dfy: `seq(\|a\| / 2, i requires 0 <= i < \|a\| / 2 => a[2 * i] + a[2 * i + 1])` is well-formed. |
| Recursive predicate on constants (Pow2(64)) as a loop invariant | **no** | Draft p4_tree.dfy: `invariant s >= 1 ==> Pow2(s)` -> `loop invariant could not be proved on entry`. Use `s in {64, 32, 16, 8, 4, 2, 1, 0}` or a level counter. |
| bv8 xor and conversions (reviewer re-check) | yes | r5_misc.dfy: `lemma XorInv(x: bv8, j: bv8) ensures (x ^ j) ^ j == x { }` and `lemma Conv(i: int) requires 0 <= i < 128 ensures (i as bv8) as int == i { }` both verify with empty bodies at 10M. The draft notes that the combined int-level involution was out of resource and passed only once split. |
| `opaque function` keyword with a precondition (reviewer re-check) | yes | r5_misc.dfy: `opaque function Partner(i: int, j: bv8): int requires 0 <= i < 128 { ((i as bv8) ^ j) as int }` resolves and verifies. The draft p5_xor.dfy: with a non-opaque Partner the race lemma is out of resource, and with the opaque one it verifies at 5M. |
| Blelloch Scan as level-indexed recursion (reviewer probe) | yes | r5_misc.dfy: `function Pow(k: nat): nat`, `function Scan(a: seq<int>, k: nat): seq<int> requires \|a\| == Pow(k) ensures \|Scan(a, k)\| == \|a\| decreases k { if k == 0 then [0] else Expand(a, Scan(Contract(a), k - 1)) }` is well-formed. Without `decreases k`: `Error: cannot prove termination`. The stub `ScanOK` ({:induction false}, empty body) fails with a postcondition error. |
| Fixed-size padded transpose facts are automatic (reviewer probe; tier killer for the draft's M10) | yes | r3_tr.dfy, with R=64, C=96, T=32, pad 33: `lemma A1() ensures RaceFree(Phase1()) { }`, A2, the 8-variable output-index injectivity B, and the tile-value lemma Cval all verify with EMPTY bodies (6 verified, 0 errors). |
| Symbolic-size transpose index algebra needs nonlinear helpers (reviewer probe) | yes | r4_trsym.dfy, with OutIdx(R, bx, bY, tx, ty) = (bx * 32 + ty) * R + bY * 32 + tx and R = GR * 32: empty Uniq -> `Verification out of resource`, Cover -> postcondition error, and InRange -> out of resource. r4d.dfy solution (RowCol via `Distr(a, b, c) ensures (a - b) * c == a * c - b * c`, MulMono, and the witness (r/32, c/32, c%32, r%32)): `4 verified, 0 errors` at 10M. |
| 2-D ragged tiling facts (reviewer probe; tier killer for the draft's M7) | yes | r1_ragged.dfy: uniqueness and guard lemmas verify with empty bodies. Coverage fails empty, but it closes with ONE line, `assert Writes(M, N, c / 16, r / 16, c % 16, r % 16, r, c);` (r1b.dfy, 4 verified). Also `by` as a parameter name -> parse error `invalid UnaryExpression`. |
| Triton grouped (GROUP_M) program ordering with a ragged last group (reviewer probe) | yes | r2_group.dfy, with PM=10, PN=7, GM=4 and GroupSize = Min(PM - (pid / (GM*PN)) * GM, GM): InRange and Inj verify with empty bodies. The surjectivity stub fails. Witness `g := m / GM; gs := Min(PM - g * GM, GM); pid := g * GM * PN + n * gs + m % GM` verifies (r2b.dfy, 9 verified). |
| Split-K ceil boundaries (reviewer probe; contradicts the draft's 'nonlinear trap') | yes | r9_splitk.dfy: `lemma LoEnd(K, S) requires K >= 0 && S >= 1 ensures Lo(K, S, S) == K { }` with Lo = Min(K, s * ((K + S - 1) / S)), and LoMono, both verify with EMPTY bodies. Split-K is therefore not a separate medium (see changes). |
| Stream compaction scatter: prefix-count positions injective + equals Filter (reviewer probe) | yes | r10_compact.dfy: back-recursive Count/Filter and Pos(f, l) = Count(f[..l]); the {:induction false} lemmas ScatterInjective, PosMono, ScatterCorrect and LenF verify in ~20 lines at 10M (11 verified). r10s.dfy: the empty bodies of ScatterInjective and ScatterCorrect fail. |
| Early-exit barrier divergence iff a partial block (reviewer probe) | yes | r6_div.dfy: `ghost predicate NonDivergent(tr: int -> seq<int>)` and `lemma EarlyExitDiv(b, n) requires b >= 0 ensures NonDivergent(t => EarlyExit(b, t, n)) <==> (n <= b * BLOCK \|\| (b + 1) * BLOCK <= n) { }` -> postcondition error. r6b.dfy: `var tr := t => EarlyExit(b, t, n); if b * BLOCK < n < (b + 1) * BLOCK { assert tr(0) != tr(BLOCK - 1); }` verifies. |
| Ghost predicate quantifying over seq<int>; datatype with function-typed fields; `:\|` in a ghost function | yes | Draft p7_generic.dfy: the non-ghost version gives `quantifiers in non-ghost contexts must be compilable`, while `ghost predicate WellFormed` and `ghost function RunSync` with `var t :\| 0 <= t < p.n && p.W(t) == a; p.F(t, m)` verify. `datatype Phase = Phase(n: nat, W: int -> int, R: int -> set<int>, F: (int, seq<int>) -> int)` resolves. RunSeq needs `ensures \|RunSeq(...)\| == \|m\|`. |
| Cardinality of a set comprehension (atomic histogram) | yes | Draft p8_hist.dfy: ApplyCount `ensures Apply(h, x, order)[b] == h[b] + \|set t \| t in order && x[t] == b\|` verifies by induction with `assert (set u \| u in order && x[u] == b) == S + {t};`. The stub fails at 5M. |
| `decreases *` loop with a function-typed read oracle and a Status datatype | yes | Draft p9_lookback.dfy: method LookBack ... decreases * with invariant `acc == Sum(agg[..b]) - Sum(agg[..j+1])` verifies (6 verified). The revised H7 uses the same invariant inside a state machine instead. |
| Modular arithmetic with a symbolic divisor vs constant divisor | yes | Draft p16_gs.dfy: `(i + G) % G == i % G` with a symbolic G is out of resource at 5M, while p17_mod.dfy (DivModUnique) verifies. With `const G := 512`, the facts are automatic (p18/p20). |
| multiset-valued recursive functions and counts (grid-stride) | yes | Draft p20_gs_ms.dfy: Iters(i, N) = multiset{i} + Iters(i + G, N), and IterCount/AllCount/Main verify with 1-line bodies at 5M. The main stub fails. |
| Masked tile load with zero padding and a tiled dot-product loop | yes | Draft p11_dot.dfy: LoadTile via seq comprehension, the TileStep lemma by induction on k, and TiledDot verify at 5M (8 verified). |
| State-machine datatype with update syntax and invariant lemmas (double buffer) | yes | Draft p19_pipe.dfy: `s.(landed := s.landed + 1, content := s.content[s.landed % STAGES := s.landed])`. With Inv written, InitInv/NextInv/InvSafe verify with EMPTY bodies, so M11's substance is writing Inv plus the counterexample trace. |
| Warp-shuffle model and strided sum with a nonlinear precondition | yes | Draft p15_shfl.dfy: ShflDown/Step/WarpReduce and SS(a, l, off, c) with `(c == 0 \|\| l + (c as int - 1) * off < \|a\|)` are well-formed. The stub `WarpReduce(v)[0] == Sum(v)` fails. Mixing && and \|\| unparenthesized gives `Ambiguous use of && and \|\|`. |

**Open questions for the topic pilot:**

- Shared definitions: every file restates the same frozen Access/Conflict/RaceFree/IsPerm/Sum text, since there are no cross-file imports. Should the topic pilot (suggested: M1 interleaved_reduction_race_free) fix that text byte-for-byte, so the reviewer can diff it across problems?
- Split-K was dropped as a standalone medium: Lo(S) == K and monotonicity of the split boundaries verify with empty bodies (r9), and what remains is M14's partition induction. If split-K must appear, the honest version is atomicAdd of the split partials in an arbitrary order (permutation-invariance of an int sum), which is 25-40 min and needs a remove-one-element induction. Should it be added as an 8th hard?
- Blelloch (H3) is frozen in its level-indexed contract/scan/expand form, at the low end of hard. Should the in-place strided shared-memory version (mod-by-stride invariants with symbolic strides) be added later as a separate hard problem, with DivModUnique-style milestones?
- M15 double buffer: once Inv is written, the three invariant lemmas verify with empty bodies (probed), so the medium rests on writing Inv plus the buggy-guard trace. Is that enough, or should STAGES become symbolic (nonlinear mod)?
- H5 tiled GEMM: part (a) race freedom of the constant 16 x 16 tile is likely automatic (by analogy with r3). Should the builder drop it from the holes if the empty-body probe passes, leaving (b) and (c)?
- M16 uses a frozen toy visibility rule for __threadfence rather than the PTX memory model. Confirm this does not overlap Lean 23's PTX litmus problems.
- M2 bitonic relies on `opaque function Partner` in a spec region. Confirm that the checker's freeze hashing accepts it and that `reveal Partner();` in learner code passes the forbidden-construct scan (it is not in DESIGN §5's list).
- M11 grouped ordering: the learner writes code (TileToPid) against frozen functions, and its range/injectivity facts are automatic and given. Is a code-writing medium acceptable in a topic that is otherwise lemma-only?

<details><summary>Reviewer's changes to the draft</summary>

- Replaced the easy global_thread_id (Decompose g into b, t) with synchronous_phase_step. Decompose duplicated existing E22 (divmod with multiple returns) and was arithmetic in disguise. The new E1 introduces the synchronous phase-step model (seq comprehension with a partial lambda) that M4/M5/H2 freeze. Gid moved into E3's GOAL.
- E2 find_the_race: the frozen term `Access(t, t + 8, false)` produces a trigger warning (r7_trig.dfy), and warnings are errors. The draft's evidence that it 'works' is wrong under the checker. Fixed by freezing named address functions Wr/Rd (r8_e2.dfy: no warning, stub fails, 2-line witness), which also removes the membership trap. This settles the draft's open question on naming.
- Added a modeling rule on trigger hygiene (named address functions in every frozen comprehension term; probed). Also added a rule noting that `by` is a keyword and cannot be a variable name (r1 parse error); the draft used `by` throughout.
- Added a tier-honesty modeling rule: linear index algebra with constant divisors is automatic, so such facts are never holes.
- M3 barrier_divergence: replaced the UniformTrace(b, t, s) part, which had an undefined k and duplicated part (a), with the early-return divergence iff (diverges exactly in the partial last block). It is a real bug pattern, and was probed: stub fails, 2-line solution (r6/r6b).
- Dropped medium ragged_2d_tiling: the probe (r1/r1b) shows uniqueness and guard are automatic and coverage is a ONE-line witness, which is easy-tier and a near-duplicate of E3. Its ragged epilogue is folded into the new medium grouped_tile_order_ragged (Triton GROUP_SIZE_M ordering with a ragged last group). There the learner writes the inverse map; range and injectivity are automatic (r2) and given; the surjectivity stub fails and closes with the inverse (r2b).
- Reshaped padded_tiled_transpose into tiled_transpose_symbolic: at the draft's fixed 64 x 96 size, race freedom, injectivity and the value lemma ALL verify with empty bodies (r3), so the medium was nearly free. With symbolic multiple-of-32 sizes, the lemmas are out of resource or fail empty (r4), and a solution path with RowCol/Distr/MulMono verifies (r4d). Tile race freedom dropped (automatic).
- Dropped medium split_k_reduction: the claimed nonlinear trap does not exist (Lo(S) == K and Lo monotonicity verify with EMPTY bodies, r9), and what remains duplicates M14's partition induction. Recorded as an open question with an atomic-order variant.
- Added medium stream_compaction_scatter (scan-based compaction: a scatter is race-free because exclusive-scan positions are strictly increasing on flagged lanes, and it produces exactly Filter). It teaches a new lesson (parallel scatter correctness), keeps the medium count at 12, and is probed: ~20-line solution verifies, stubs fail (r10/r10s).
- H3 blelloch_scan: froze Scan with a level parameter k (|a| == Pow(k)) and `decreases k`. The draft's Pow2(|a|) form needs a lemma inside the frozen function, and without `decreases k` there is a termination error (r5 probe). Retimed to 30-60 min, the honest low end of hard.
- H7 decoupled_lookback_scan: reshaped into a system state machine with per-block PCs whose Look steps read the current status, interleaved with other blocks. In the draft, PublishPrefix took a correct excl as a parameter, which made the system invariant trivial, and the probed LookBack method was only ~15 lines.
- H1 race_free_phase_reduction: rewrote the closed-form milestone, which referred to an unbound witness j inside an if-then-else, as two well-formed halves.
- H2 warp_shuffle_reduction: retimed to 40-75 min and noted that a 30-45 min brute-force expansion path exists, still within the hard band.
- H5 tiled_gemm_kernel: named the shared address functions, tagged the two arrays in the address space, and flagged that the constant-tile race freedom (a) is likely automatic. The builder probes it and drops it from the holes if so. The reference to the K-loop problem is updated to its new position (M14).
- M12/last_block_fence_reduction (now M16): made the visibility rule, Ticket, stale values and the three claims precise enough to freeze. The draft's 'visibility choice' was undefined. Retimed to 10-15 min.
- M11 double buffer (now M15): made the guards and the counterexample statement explicit, and required probing that the BuggyUnsafe stub fails.
- Reordered the mediums in teaching order: races/divergence, reductions, scans and compaction, coverage, transpose, K-loop, pipeline, memory-visibility. Re-verified the riskiest feature claims (bv8, opaque, triggers, Blelloch well-formedness) and corrected the features_checked entries.

</details>
