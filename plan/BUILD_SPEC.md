# Build spec: the v3 problem set

Written 2026-12-02. To be carried out by Claude Code on another machine (expected: the Linux
workstation), over many sessions. This file is the plan for the whole set; `DESIGN.md` stays the
contract for a single problem.

The v3 set:
- grows Dafny and Verus from 100 problems each to Lean's scale;
- moves every Dafny and Verus problem into the folder-and-guide format of the pilots;
- adds topics 11–28 to Lean, and topics 22–23 (robotics and simulation) to Dafny and Verus.

| File | What it is |
|---|---|
| `plan/BUILD_SPEC.md` | this file: decisions, phases, procedures, definition of done, subagent prompts (Appendix A) |
| `plan/catalog/README.md` | the catalog's totals and how it was made |
| `plan/catalog/<lang>.md` | per language: totals, the old → new ID table (Dafny/Verus), the easy tour (Dafny/Verus) or the topic-07 additions (Lean), the topic index, integration changes, and the change log |
| `plan/catalog/<lang>/<NN_topic>.md` | one file per topic: scope, modeling rules, every entry, features checked at the pin, open questions; the topic pilot adds the topic conventions at the top |
| `plan/catalog/shared.md` | the shared problems R21–R69 and where each sits in each language |
| `plan/PROGRESS.md` | created by you in Phase 0: the running log a new session resumes from (§15) |
| `plan/migrate-dafny.json`, `plan/migrate-verus.json` | written and committed in Phase 1 (§6) |

**The pilots** are the Dafny and Verus problems already in the folder format. They are named by
role because Phase 1 moves them:

| Pilot | Path before Phase 1 | Path after Phase 1 |
|---|---|---|
| Dafny pilot (prefix sums) | `dafny/medium/M13_prefix_sums/` | `dafny/medium/02_arrays_search_sort_partition/M020_prefix_sums/` (old ID `M13` in `plan/migrate-dafny.json`) |
| Verus pilot (prefix sums) | `verus/medium/M15_prefix_sums/` | `verus/medium/03_vec_and_slice_algorithms/M037_prefix_sums/` (old ID `M15` in `plan/migrate-verus.json`) |
| Lean format example | `lean/medium/08_quantum_computing/M126_hadamard_gate/` | unchanged (no existing Lean ID ever changes) |

## 0. How to use this spec

- **Read in this order:**
  1. this file;
  2. `DESIGN.md`, especially §4–§5 (anatomy, frozen specs), §9 (quality bar), §11 (tier honesty,
     domain realism) and §12–§13 (folder and guide format);
  3. the two pilots and the Lean format example, all four files of each;
  4. `dafny/ANNOTATION_EFFECTS.md`, `verus/ANNOTATION_EFFECTS.md` and `lean/TACTIC_STATES.md`;
  5. `plan/PROGRESS.md` once it exists;
  6. the catalog file of the topic you are working on (`plan/catalog/<lang>/<NN_topic>.md`).
- **Which document wins:**
  - This file wins over `DESIGN.md` on layout, IDs, counts, topics and workflow. It replaces:
    - DESIGN §2's Dafny/Verus counts and §3's single-file layout;
    - §10's single-file workflow;
    - §4's card and every "say so on the card" instruction in §5. The reference card (`REFERENCE`
      and `NOTE:`) is gone in all three languages, and DESIGN §12/§13 say where its content goes.
    - "The E01 files are the canonical examples" (DESIGN §4): the pilots and the Lean format example are.
  - `DESIGN.md` wins on everything else about a single problem's quality and format.
  - §11 lists every `DESIGN.md` section to update, and when.
- **The catalog is a plan, not a contract.**
  - **Drop** an entry that turns out infeasible at the pinned versions, trivial for the verifier, or
    a duplicate. §15 has the drop checklist.
  - **Reshape** an entry when the reshaped version teaches the same thing.
  - **Add** an entry only when it teaches something the others don't. Never pad to reach a count.
  - Record every drop, reshape and addition in the `## Change log` of `plan/catalog/<lang>.md`
    (date, entry, change, reason).
- **Stop and ask the user** before you:
  - change the topic list or a topic's scope;
  - change a toolchain pin or a resource limit;
  - change the spec region or the `BANNED:`/`AXIOMS:` line of an existing problem (the one
    anticipated case is Dafny E04, §6 step 3);
  - touch the user's branch `leobwang-1026`;
  - force-push, rewrite published history, or delete a branch.

  Otherwise proceed without asking. Collect non-urgent questions in `PROGRESS.md` and ask them
  together at the end of a phase.
- **Never report a check you did not run.** A problem is done only when every command in §12 has
  printed its pass line on this machine.
  - `./check …` prints `PASS  <path>` (or `TODO`/`FAIL`).
  - `guide_sync.py` prints `OK <folder>: N steps, M probes` for Dafny/Verus and `OK <folder>` for
    Lean, with exit status 0.

## 1. Starting state

| Language | Problems | Format |
|---|---|---|
| Lean | 434 (E001–E127, M001–M192, H001–H115) in topics 01–10 | every problem is a folder with guide and cheatsheet (DESIGN §12) |
| Dafny | 100 (E01–E45, M01–M45, H01–H10) | 99 single files with a REFERENCE card plus a `solutions/` tree; the pilot M13 is a folder |
| Verus | 100 (E01–E45, M01–M45, H01–H10) | as Dafny; the pilot M15 is a folder |

- **Already multi-language:** `tools/check.py`, `tools/check-file`, `tools/guide_sync.py` (Lean
  proof states; Dafny/Verus experiments, with every step required to be necessary).
- **Branches:**
  - `main` is the base for all v3 work.
  - `leobwang-1026` is the user's personal branch. It holds the user's own solutions in some stub
    files (Dafny E01–E08, Verus E01–E02, Lean E034, E035, M001, M051, M126).
    - Never commit to it, and never merge it into `main`.
    - Never copy its stub bodies into `main`: a solved stub fails `./check --stubs`.
    - The user carries their solutions across the Phase 1 renames themselves, using
      `plan/migrate-*.json` (§6 step 8).
- **Precondition:** `main` contains the pilot commit (guide_sync's Dafny/Verus support, both
  `ANNOTATION_EFFECTS.md`, the two pilot folders, `plan/`). Check:
  ```
  python3 tools/guide_sync.py dafny M13   # -> OK dafny/medium/M13_prefix_sums: 8 steps, 7 probes
  python3 tools/guide_sync.py verus M15   # -> OK verus/medium/M15_prefix_sums: 12 steps, 5 probes
  ```
  If either fails or the folders are missing, stop and tell the user.

## 2. Targets and topics

The counts are targets, not caps (as in DESIGN §11). The catalog has the exact entries, and
`plan/catalog/README.md` its totals.

| Language | Easy | Medium | Hard | Topics |
|---|---|---|---|---|
| Lean | 127 existing + 66 new = 193 | 192 + 217 = 409 | 115 + 120 = 235 | 28 |
| Dafny | 145 (45 old tour + 30 new tour + 70 topic warm-ups) | 286 (45 existing) | 161 (10 existing) | 23 |
| Verus | 152 (45 old tour + 31 new tour + 76 topic warm-ups) | 284 (45 existing) | 160 (10 existing) | 23 |

Totals after v3: Lean 837, Dafny 592 and Verus 596 problems; the build adds 403, 492 and 496.

### Lean topics (01–10 exist; 11–28 new)

| # | Folder | Scope |
|---|---|---|
| 01–10 | existing | unchanged, except two additions to 07: area preservation of the symplectic maps, and leapfrog reversibility. M122 already covers the symplectic-Euler energy bound |
| 11 | `11_formal_languages_and_compilers` | regex → NFA, DFA minimization, pumping lemma, CYK, constant propagation / DCE, register allocation |
| 12 | `12_computer_architecture_and_memory_models` | bitvector adders and multipliers, ISA semantics, Burch–Dill pipeline flushing, reorder buffer, TSO/SC, DRF-SC |
| 13 | `13_distributed_systems` | quorums, Lamport/vector clocks, CRDTs, Chandy–Lamport, Paxos agreement, linearizability, liveness over traces |
| 14 | `14_networks` | alternating-bit protocol, distance-vector, loop-free routing, NetKAT fragment, network calculus, M/M/1 |
| 15 | `15_databases` | relational algebra (sets and bags), rewrites, three-valued `NULL`, Datalog, CQ containment, FDs, BCNF, serializability, strict 2PL |
| 16 | `16_security` | noninterference type system, bytecode-verifier soundness, policy lattice, one-time pad, Diffie–Hellman |
| 17 | `17_ml_theory_and_llm_math` | stable softmax / LSE, dual-number autodiff, MLP backprop, IBP soundness, quantization error, causal masking |
| 18 | `18_quantitative_finance` | put–call parity, binomial model, finite FTAP, Kelly, mean–variance |
| 19 | `19_randomized_algorithms_and_economics` | Fisher–Yates, reservoir sampling, count-min, Gale–Shapley, second-price auction, Huffman, LZ77 |
| 20 | `20_control_and_real_time` | discrete Lyapunov stability, EDF, rate-monotonic, saturated PID, round-robin bounds |
| 21 | `21_memory_hierarchy` | Belady, LRU competitiveness, cache-oblivious bounds, roofline, bandwidth-bound decode, tiling, SECDED, consistent hashing |
| 22 | `22_interconnects_and_collectives` | Dally–Seitz deadlock freedom, ring all-reduce correctness and optimality, tensor-parallel identities, 1F1B |
| 23 | `23_gpu_kernels` | tiled/split-K GEMM, online softmax, FlashAttention, Welford, masking, CuTe and GF(2) layouts, race-freedom reduction, PTX litmus |
| 24 | `24_trading_and_market_microstructure` | Roll, Glosten–Milgrom, Kyle, Avellaneda–Stoikov ansatz, arbitrage cycles, auction uncross, PnL identities, no look-ahead |
| 25 | `25_os_theory` | process isolation as noninterference, capability revocation, RCU over traces, priority inheritance, two-stage translation, lost wakeup |
| 26 | `26_robotics_geometry_and_estimation` | SO(3)/SE(3), unit quaternions, pinhole camera and epipolar constraint, 2R arm kinematics and IK, unicycle odometry, a simulated LiDAR beam; scalar, Joseph-form and information-form Kalman, log-odds occupancy, Markov localization and the Bayes filter, ICP/Kabsch, the RANSAC trial count |
| 27 | `27_robot_planning_and_learning_theory` | Bellman contractions, policy improvement, value and policy iteration, expected TD(0), the simulation lemma and sim-to-real, Monte-Carlo rollouts, UCB1, scalar LQR via Riccati, control barrier functions, a braking shield, interval reachability, behavior trees, STRIPS, A* as Dijkstra on reduced costs, BFS completeness, RRT output safety |
| 28 | `28_simulation_contact_and_dynamics` | impulse collisions and restitution, swept collision vs tunnelling, contact LCPs and projected Gauss–Seidel, Coulomb friction, Gauss's least constraint, Baumgarte, position-based dynamics, the parallel axis theorem, torque-free rigid bodies, the separating axis test, fixed-timestep accumulator, next-event vs fixed-tick simulation, rollback netcode |

### Dafny topics

The catalog's old → new table is authoritative for where each existing problem goes.

| # | Folder | Scope (main existing problems absorbed) |
|---|---|---|
| 01 | `01_specs_lemmas_proof_engineering` | termination measures, triggers, opaque/reveal, lemma libraries (M14–M20, M28, M32) |
| 02 | `02_arrays_search_sort_partition` | sorts, searches, partitions, array heaps (M01–M05, M10, M11, M13, M33, M36–M39, M45, H01–H03, H06, H09) |
| 03 | `03_functional_data_structures` | functional heaps, balanced trees, tries (M21–M23, M34, H05) |
| 04 | `04_objects_and_dynamic_frames` | classes, `Valid()`/`Repr`, linked structures (M24–M27, H04) |
| 05 | `05_number_theory_and_arithmetic` | Euclid, CRT, bignums (M06–M09, M29, M30, M43) |
| 06 | `06_graphs_and_dynamic_programming` | BFS, Dijkstra, union-find, DP tables (M44, H08, H10) |
| 07 | `07_strings_parsing_encodings` | KMP, UTF-8, base64, parser round trips, LZ77 (M12, M35, M40, M42) |
| 08 | `08_languages_compilers_automata` | type checkers, compilers, regex derivatives, CYK (H07) |
| 09 | `09_refinement_modules_coinduction` | abstract modules and `refines`, codatatypes, co-lemmas (M31, M41) |
| 10 | `10_computer_architecture` | ISA interpreter, cache refinement, MSI/MESI, pipeline refinement |
| 11 | `11_distributed_protocols` | IronFleet-style state machines: lock server, leader election, 2PC, chain replication, Paxos-lite, Raft-lite, CRDTs |
| 12 | `12_network_protocols` | alternating bit, Go-Back-N, selective repeat, TCP state machine, distance-vector safety |
| 13 | `13_storage_engines_and_indexes` | hash index, B+-tree, LSM, buffer pool, Bloom filter, joins, aggregation |
| 14 | `14_transactions_and_recovery` | precedence graphs, strict 2PL, SI and write skew, MVCC, WAL redo/undo, idempotent recovery |
| 15 | `15_security_and_sandboxing` | path canonicalization, Landlock-style rules, rollback log, bytecode VM with a verifier |
| 16 | `16_trading_systems_and_ledgers` | matching engine and order types, auctions, order state machine, risk gates, ERC-20, escrow, a market-making capstone |
| 17 | `17_memory_hierarchy` | LRU, CLOCK, write-back refinement, TLB shootdown, DRAM timing, refresh, FR-FCFS |
| 18 | `18_rdma_and_collectives` | queue-pair state machine, RC Go-Back-N, completion order, credits, CAS lock, persistent flush, ring all-reduce, 1F1B |
| 19 | `19_gpu_kernels` | modeled thread grids: race and barrier freedom, reductions, scans, transpose, async-copy pipeline |
| 20 | `20_processes_and_scheduling` | process table and lifecycle, schedulers, wait queues, IPC, pipes, capabilities, context switch |
| 21 | `21_file_systems` | tree invariants, path resolution, bitmap consistency, journaling, crash-safe rename |
| 22 | `22_robot_planning_and_supervisory_control` | grid path checking, C-space inflation, admissible heuristics, MAPF conflicts and reservations, STRIPS validator, RRT edge safety, shields and safety games, simplex monitor, watchdog, interval reachability, ReLU policy bounds, clamped log-odds, voxel downsampling, ROS 2 KEEP_LAST queue, timestamp pairing, integer trapezoidal profile |
| 23 | `23_discrete_event_and_physics_simulation` | event queues and causal handlers, timing wheel, Lindley queue replay, snapshot replay and rollback netcode, Chandy–Misra–Bryant, Life (double-buffered, line-buffered, torus equivariance), falling sand, HPP lattice gas, Abelian sandpile, fixed-timestep accumulator, no-tunneling bound, integer Verlet reversibility, semi-implicit Euler, broad phase (grid, sweep-and-prune, sweep line) |

### Verus topics

| # | Folder | Scope (main existing problems absorbed) |
|---|---|---|
| 01 | `01_specs_and_proof_engineering` | broadcast groups, triggers, spinoff_prover, fuel, opaque specs (M17–M21, M23, M25, M31, M32, M37) |
| 02 | `02_machine_arithmetic_and_overflow` | checked/wrapping arithmetic, 128-bit multiply, Montgomery/Barrett (M01, M08–M11, M24, M34, M35, M39) |
| 03 | `03_vec_and_slice_algorithms` | sorts, searches and sieves on `Vec`/slices (M02–M07, M12–M15, M28, M29, M33, M36, M38, M42, M44, M45, H01–H03, H07, H09) |
| 04 | `04_structs_view_type_invariants` | `View`, `type_invariant`, well-formed structs (M16, M30, H04) |
| 05 | `05_traits_generics_closures_iterators` | trait specs, closure contracts, ghost iterator state (M26, M41) |
| 06 | `06_heap_data_structures` | `Box` lists and trees, `PPtr` lists, hash maps, binary heap (M27, H05, H06) |
| 07 | `07_ghost_and_tracked_resources` | `Ghost`/`Tracked`, permissions, `PCell`, ghost maps, arenas (M22) |
| 08 | `08_concurrency` | atomics with invariants, locks, ticket lock, SPSC ring, reference counts, Treiber stack (only with the vstd features §14 confirms) |
| 09 | `09_graphs_and_dynamic_programming` | BFS, knapsack, Dijkstra, union-find, edit distance (H10) |
| 10 | `10_bits_bytes_encodings` | LEB128, marshalling round trips, CRC/Adler, bitmaps (M40, M43, H08) |
| 11 | `11_hardware_arithmetic_and_isa_models` | adders, multiplier, divider, RISC interpreter |
| 12 | `12_kernel_memory_management` | page-table walk and refinement, W^X, huge pages, frame/buddy/slab allocators, refcounts |
| 13 | `13_storage_engines` | slotted pages, B+-tree, LSM, buffer pool, torn-write-safe commit record |
| 14 | `14_packet_processing_and_networking` | IPv4 parsing and checksum, packet filters, sliding windows, TLV parsing |
| 15 | `15_security_sandboxing_crypto_arithmetic` | path canonicalization, constant-time compare, 2^255−19 limb arithmetic, policy checker |
| 16 | `16_ml_llm_systems` | paged KV-cache block table, BPE round trip, int8 quantization, top-k, batching |
| 17 | `17_memory_hierarchy` | cache address split, HBM interleaving, LRU, SECDED, DRAM timing counters |
| 18 | `18_rdma_and_interconnects` | rkey bounds, PSN arithmetic, credits, seqlock RDMA read, KV-cache offload |
| 19 | `19_gpu_kernels` | index coverage, masked loads, accumulator overflow, bank conflicts and swizzles, fragment layouts |
| 20 | `20_trading_systems` | ITCH-style parser, A/B arbitration, seqlock top of book, risk gate, throttle, fixed-point ticks |
| 21 | `21_kernel_services` | user-pointer validation, fd tables, virtqueue, IOMMU, ELF loading, hypervisor isolation |
| 22 | `22_robot_control_software` | fixed-point PI control (saturation, slew, anti-windup), joint limits, e-stop latch, wrapping-encoder odometry, LD06 LiDAR parsing, ROS 2 KEEP_LAST with a lost count, tf2 lookup, integer geometry (orientation, segment intersection, geofences, voxel indexing, Bresenham, integral image), RRT tree safety, multi-robot reservations, braking and car-following shields, an OctoMap-style raytrace |
| 23 | `23_simulation_engine_kernels` | bounded fixed-point integration, fixed timestep and render interpolation, periodic boxes, bit-reversible Verlet, collision impulses, flux-form diffusion, xorshift and unbiased draws, brute-force and sweep-and-prune broad phase, spatial hashing, Life, Abelian sandpile, swap-remove particle pools, pairwise-force momentum, rollback netcode, calendar and event queues |

## 3. Decisions this spec fixes

1. **Dafny and Verus adopt the Lean v2 shape:**
   - IDs have three digits (`E001`, `M041`) and are dense in teaching order.
   - Easy folders sit flat in `<lang>/easy/`. Medium and hard folders sit in
     `<lang>/<tier>/<NN_topic>/<ID>_<name>/`.
   - Every problem is a folder in the DESIGN §13 format: `problem`, `solution`, `guide`,
     `cheatsheet.md`.
   - Single files and the `<lang>/solutions/` trees are gone at the end of Phase 1.
2. **IDs:**
   - **Build every new problem at its planned final ID from the catalog.** The catalog assigns
     those IDs by these rules:
     - **Easy:**
       - Dafny/Verus: the tour comes first. E001–E045 are the old E01–E45 in the same order; the
         tour additions follow. Then each topic's warm-ups, in topic order.
       - Lean: new warm-ups are appended from E128 in topic order 11–28.
     - **Medium and hard:** numbered contiguously topic by topic, in catalog order.
       - Dafny/Verus: renumbered from scratch, so absorbed problems get new IDs.
       - Lean: new topics are appended after M192 and H115.
   - **Gaps are allowed while building.** Building topics out of order, or dropping entries, leaves
     gaps. Phase 3 and Phase 4 each end with one densify pass (§8, §9) that closes them.
   - **Densify passes renumber only problems built in v3.** No ID that existed before v3 changes
     after Phase 1, and no existing Lean ID ever changes. That keeps M126 (the format example and
     the user's work in progress) fixed.
   - **Topic 07 exception:** Lean topic 07's two additions keep IDs appended after the last new
     medium, and are an accepted exception to "contiguous by topic".
   - **Shared-row NEW problems** (`NEW:` cells in `catalog/shared.md`) have no catalog ID. Add
     each to its topic file when it is built. Dafny/Verus NEWs join their topic and the Phase 3
     densify. Lean NEWs take the next free ID of their tier (after M409 for mediums, after H235 for
     hards) and, like topic 07's additions, are excluded from densify passes.
   - **No ID in a spec region.** Never write a problem ID inside a BEGIN/END SPEC region of a new
     problem: renumbering would change the frozen text.
3. **Safety in Dafny and Verus, liveness only in Lean.**
   - Dafny/Verus protocol, OS and hardware problems prove invariants, refinement and "never"
     properties.
   - "Eventually" properties are Lean problems over traces, in topics 13, 14, 20, 25 and 28 only
     (28: the speculative-contact ball comes to rest; the discrete-event run reaches every fixed tick).
4. **No floats in equality theorems.**
   - State equivalences over ℤ, ℚ, ℝ or fixed-point integers. Prices are integer ticks and
     quantities integer lots.
   - The one exception is the Lean 23 trap problem, which shows a reordered float sum differs on a
     concrete rounding model.
5. **Everything physical is a model.**
   - Hardware, devices, NICs, DRAM, GPUs and networks are spec-level state machines or index
     functions.
   - Real standards (JEDEC, InfiniBand, CUDA/PTX, ITCH, virtio) are reduced to a **named subset**
     that the GOAL states and the frozen spec encodes, e.g. "timing parameters tRP, tRCD, tFAW
     only; one RC queue pair".
   - Triton and CUDA kernels are re-expressed in the tool, with a comment naming the kernel line
     each spec function models.
6. **Fixed small instances first:**
   - 3 nodes, 4-bit words, fan-out 3, warp 32, block 128, 512-entry radix.
   - The general version is a hard problem or a milestone.
   - Time is an integer cycle counter.
   - Crash and channel models (loss, duplication, reordering) are explicit and frozen in the spec.
7. **Invariants, by tier:**
   - **Medium protocol problems:** the inductive invariant `Inv` is a frozen spec predicate. The
     learner proves the three obligations `Init ⇒ Inv`, `Inv ∧ Next ⇒ Inv'` and `Inv ⇒ Safety`.
   - **Hard protocol problems:** only `Init`, `Next` and `Safety` are frozen. `Inv` is declared
     outside the spec with a hole (`true // TODO` in Dafny/Verus, `sorry` in Lean). The milestones
     are the three obligations over that `Inv`. The SKELETON names the roles of `Inv`'s conjuncts,
     never their formulas.
8. **Shared problems grow from R01–R20 to R69** (`catalog/shared.md`). Tag each with `[Rnn]` in
   its header in every language.
9. **The guide format is unchanged:**
   - Lean uses proof states (DESIGN §12).
   - Dafny and Verus use experiments (DESIGN §13): every `// ◀` step necessary, every probe
     recorded, every row checked by `guide_sync.py`.
   - There is no `REFERENCE` card and no `NOTE:` line in any migrated or new problem.
     - A NOTE's content becomes a Traps bullet in `cheatsheet.md`.
     - An explanation that DESIGN §5 put "on the card" (`{:induction false}`, `{:trigger}`) goes
       into one GOAL clause and a Traps bullet.
   - The same header, GUIDE block, SKELETONs and HINTS appear in `problem.<ext>` and
     `solution.<ext>`; only the bodies differ. guide_sync checks both.
10. **`{:induction false}` (Dafny).**
    - A spec lemma that Dafny proves by automatic induction carries `{:induction false}` (DESIGN
      §5), so the stub fails.
    - So does a guide lemma whose step is a recursive call, or guide_sync reports the step as not
      needed.
    - Add a `{:induction false}` row to `dafny/ANNOTATION_EFFECTS.md` in Phase 1.

## 4. Machine setup

1. **Prerequisites that `tools/setup.sh` does not install:**
   - elan (`curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`);
   - rustup (https://rustup.rs);
   - `curl`, `unzip`, `git`, and python3 ≥ 3.8.

   Open a new shell after installing them.
2. **Clone:**
   ```
   git clone git@github.com:leobwang/fv-mini-ex.git ~/code/learn/fv-mini-ex
   cd ~/code/learn/fv-mini-ex && git checkout main
   ```
3. **Install the toolchains** with `tools/setup.sh`, then confirm with `tools/setup.sh --check`.
   - It installs Dafny 4.11.0, Verus 0.2026.09.27.3cf1832 and Rust 1.98.1 (via rustup).
   - It installs Mathlib via `lake exe cache get`. elan fetches the Lean toolchain named in
     `lean/lean-toolchain`.
   - It builds the physlib modules the exercises import (10–20 minutes the first time).
   - It supports Linux x86-64.
   - New Lean problems that import further physlib modules need `cd lean && lake build <Module>`
     once. Only modules with an `.olean` under `lean/.lake/packages/physlib/.lake/build/lib/lean/`
     count as available (DESIGN §11).
4. **Editor paths:** `.vscode/settings.json` assumes the repo is at `~/code/learn/fv-mini-ex`. Never
   commit a machine-specific path.
5. **Baseline.** Run the full suite once, and record every line that is not a pass in
   `plan/PROGRESS.md` as the baseline:
   ```
   ./check --solutions          # every solution in every language
   ./check --stubs              # every stub: type-checks, frozen spec intact, not already passing
   python3 tools/guide_sync.py  # every guide folder (Lean's 434 and the two pilots)
   ```
   - **On macOS arm64 (2026-12-02):** everything passed except Dafny E04 (leap year), whose
     solution runs out of resources at the strict limit (`TODO`, `Verification out of resource
     (LeapPeriodic)`).
   - `VERSIONS.md` records that all solutions passed on Linux x86-64 on 2026-10-24, so E04 may pass
     on the workstation.
   - If anything other than E04 fails, stop and report it before changing code.
6. **Parallelism:**
   - `./check` defaults to `-j 4`, with 2 solver cores per job.
   - On a 16-core machine `-j 8` is fine for Dafny/Verus. Keep Lean at `-j 4`, since each
     Mathlib-importing job holds several GB.
   - Never change the resource limits in `tools/check.py`: solutions pass at Dafny 5M and Verus
     rlimit 5.

## 5. Phase 0: tooling and bookkeeping

DESIGN §3 says agents don't edit `tools/check.py`. This spec lifts that rule for exactly the changes
below:
- keep the checker stdlib-only Python 3;
- keep every existing command's behaviour on Lean;
- pass the regression check at the end of this section after each change.

- **T1 · `tools/renumber.py <lang> MAPPING.json [--apply]`.** It generalizes
  `tools/lean_renumber.py`. Keep `lean_renumber.py` as a wrapper calling `renumber.py lean`.
  - **Mapping:** `{"OLD_ID": "tier/topic_folder/NEW_ID"}`, with topic `""` for easy.
  - **Moves:**
    - A problem folder moves as a whole.
    - A single-file problem (`<lang>/<tier>/OLD_name.ext` plus
      `<lang>/solutions/<tier>/OLD_name.ext`) becomes the folder
      `<lang>/<tier>/<topic>/NEW_name/` with `problem.ext` and `solution.ext`.
    - Use `git mv` so history follows. The mapping is applied simultaneously (an old ID may equal
      another problem's new ID), so rename through temporary names.
  - **Token rewrite:**
    - Use the regex `(?<![A-Za-z0-9_])OLD(?![0-9])`, as in `lean_renumber.py`. It must not match
      `E01` inside `E010`, and it must rewrite `E01_name`, `M13Guide` and `E01` before punctuation.
    - Scope: `<lang>/**/*.{ext,md}`, `specs.json` keys and `SYLLABUS.md`. Skip any path containing
      `.lake` or `.toolchain`.
    - **Never rewrite inside BEGIN/END SPEC regions.** Print each skipped hit instead. Known hits:
      Verus E07 mentions E16 and Verus E18 mentions E10, both in comments. They stay stale; list
      them in `PROGRESS.md`.
  - **Paths:**
    - Rewrite repo-relative paths of moved problems (`dafny/medium/M13_prefix_sums/guide.dfy` →
      the new path) in every file.
    - Fix the depth of relative links in `cheatsheet.md`: `../../ANNOTATION_EFFECTS.md` at easy
      depth, `../../../` at topic depth.
  - **Outside `<lang>/`:** print every old-ID hit in `DESIGN.md`, `README.md`, `plan/` and `tools/`
    for manual fixing in the same commit.
  - **Safety:**
    - Refuse `--apply` unless `git status --porcelain` is empty.
    - Without `--apply`, print the plan and change nothing.
    - If something goes wrong, `git checkout -- . && git clean -fd <lang>/` restores the tree.
- **T2 · per-ID freeze.** `./check --freeze <lang> IDs` merges into `specs.json` under a lock.
  Confirm this works for Dafny and Verus.
- **T3 · after Phase 1 is done for both languages:**
  - Replace the single-file loop in `problems()` with a check that exits with an error if any
    `<lang>/[solutions/]<tier>/**/[EMH]<digits>_*.<ext>` file sits outside a problem folder, or if
    `<lang>/solutions/` exists.
  - Make `problems()` also error on a folder matching `[EMH]\d{4,}_`, since four-digit IDs are
    unsupported.
  - Remove the flat-file branch of `tools/check-file`, and the `**/solutions` entry in
    `.vscode/settings.json`.
  - Update the docstrings.
- **T4 · `./check --index`** already groups by `(tier, topic)`. Confirm that the Dafny/Verus INDEX
  files get topic headings after the move.
- **T5 · `python3 tools/guide_sync.py --folder PATH`:** check one folder anywhere, e.g. a scratch
  copy. It is needed for the negative tests and for learner and reviewer worktrees.
- **T6 · guide_sync additions:**
  - reject a `NOTE:` line in problem/solution;
  - Lean: require a SKELETON before a spec `def` whose body is a hole (DESIGN §12);
  - Lean: run `check.forbidden_hits` on the guide (`axiom`, `native_decide`, …), and reject
    `set_option maxHeartbeats`/`maxRecDepth` in problem, solution and guide;
  - require the guide's `module`/`namespace` to be `<ID>Guide`;
  - check that every relative link in `cheatsheet.md` resolves.
- **T7 · optional: `tools/new_problem.py <lang> <tier> <topic> <ID> <name>`.** Create the folder
  with the four files. They hold the pilot's header layout, the GUIDE block, the guide's HOW TO
  USE header and the cheatsheet's section headings, with no content.
- **B1 · `plan/PROGRESS.md`:** create it with the sections in §15 and the baseline (§4.5).
- **B2 · SYLLABUS format:**
  - Dafny/Verus `SYLLABUS.md` get one row per problem: ID, title, new constructs, Rnn, Status.
  - `lean/SYLLABUS.md` keeps its route text and gets a new per-problem table for topics 11–28.
  - Status values: `-` planned, `S` stub+solution written, `G` guide and cheatsheet written, `OK`
    everything in §12 passes.
  - Fill the rows from the catalog as planned (`-`).

**Regression check, after any tooling change.** There must be no new failure compared with the
baseline in `PROGRESS.md`:
```
./check --solutions lean E001 M126 H001 && ./check --solutions dafny && ./check --solutions verus
python3 tools/guide_sync.py lean          # all OK
python3 tools/guide_sync.py dafny <converted IDs> && python3 tools/guide_sync.py verus <converted IDs>
```
During Phase 1, unconverted folders report `missing guide.<ext>`. That is expected, and is not a
regression.

**Negative tests, after any change to `guide_sync.py`:**
- Make each mutation in a throwaway `git worktree` copy of a pilot folder, and check it with
  `--folder`. Each must be reported:
  - a wrong error kind;
  - a missing error;
  - a wrong clause;
  - a wrong probe result;
  - a wrong ✘ line;
  - an unneeded step;
  - an undocumented probe;
  - a stray row;
  - a spec line copied into the guide;
  - `assume` in the guide;
  - a guide that doesn't verify;
  - a missing or misnamed SKELETON;
  - a REFERENCE card put back;
  - the T6 additions.
- Remove the worktree afterwards.

## 6. Phase 1: migrate the existing Dafny and Verus problems

Do steps 1–6 for Dafny, then for Verus. Steps 7 and 8 come after both.

1. **Mapping.**
   - Write `plan/migrate-<lang>.json` from the catalog's old → new table.
   - Easy E01–E45 → E001–E045, flat.
   - Each medium/hard problem → its topic folder and new ID. The pilot maps to its catalog slot
     like any other.
2. **Move.**
   - Save a copy of `specs.json`.
   - Run `tools/renumber.py <lang> plan/migrate-<lang>.json` (dry run) and read the plan.
   - Then run it with `--apply`, then `./check --freeze <lang>`. A full freeze is allowed here: no
     spec text changed, because renumber skips spec regions.
   - **Prove that nothing frozen changed:** for every old ID, the `spec` and `banned` lists under
     its new ID must equal the saved ones. Commit only when they do.
   - In the same commit, fix the hits printed outside `<lang>/`:
     - `DESIGN.md` §3/§13 pilot paths and commands;
     - `README.md`;
     - this file's pilot table;
     - tool docstrings and usage examples.
   - Then run full `--stubs`, `--solutions` and `--index`.
   - Commit `<lang>: problem folders, 3-digit IDs, topic folders (moves + renumber)`, including
     `plan/migrate-<lang>.json`.
3. **Dafny only: E004 (was E04).** If its solution fails the baseline, fix it before converting
   anything.
   - Only the `IsLeap` body is outside the spec. Try an equivalent formulation (e.g. nested `if`s,
     or `y % 400 == 0 || (y % 4 == 0 && y % 100 != 0)`) that lets the frozen `{}` proofs pass at 5M.
   - If none does, stop and ask the user to approve moving `LeapPeriodic`'s `{}` body out of the
     spec region. If they approve, make the change in both files, refreeze E004 by ID, and record
     the old and new hash in `PROGRESS.md`.
4. **Cross-references.**
   - Renumbering by topic can make a problem refer to one that now comes later (e.g. old Dafny M32
     in topic 01 says "same shape as M06", and M06 moves to topic 05).
   - List every reference from a problem to a medium/hard ID greater than its own, and fix each in
     its conversion batch: reword it, or make it a "see also".
5. **Convert to the DESIGN §13 format,** in batches of about 10.
   - Each problem gets the GUIDE block, a SKELETON before each spec region with a hole, HINTS
     naming the entries, and a new `guide` and `cheatsheet.md`.
   - Make the same header edits in `solution.<ext>`.
   - **The spec regions stay byte-identical,** so don't refreeze after conversion.
     `./check --stubs` reporting `spec region at line N was modified` means you touched one.
   - Easy problems get a guide and cheatsheet too. Part W is optional, and one or two entries is
     normal.
   - **Which parts of §12 apply to migrated problems:**
     - Items 1–4, 7 and 8 are mandatory.
     - Item 5 (quality bar) and item 6 (tier honesty) can only be fixed by changing specs, so log
       any failure in `PROGRESS.md` instead of fixing it. Ask the user about them in one batched
       question at the end of Phase 1.
   - Commit per batch: `<lang>: guides for E001–E010`.
6. **`ANNOTATION_EFFECTS.md`:** add a row for every annotation the conversion's guides introduce.
   Dafny also gets its `{:induction false}` row now.
7. **Tooling cleanup:** do T3 and update DESIGN §3.
8. **Note for the user's branch.** Add a section to `PROGRESS.md`: which files on `leobwang-1026`
   hold the user's own work and are renamed by `plan/migrate-*.json`, and their new paths. The user
   ports them. Don't touch that branch.

## 7. Phase 2: easy tours (Dafny and Verus)

- **Tour additions:** the `catalog/<lang>.md` "Easy: tour" entries, E046 to about E075.
  - Each introduces exactly one construct that the topics need and E001–E045 lack.
  - Its guide's first R entry is that construct. Add further entries only for constructs the
    solution needs that `ANNOTATION_EFFECTS.md` does not cover.
- **Topic warm-ups:** each topic's warm-ups are built with that topic in Phase 3, at their catalog
  IDs.

## 8. Phase 3: new topics in Dafny and Verus

### Order

Alternate by step: Dafny step k, then Verus step k. Fill the existing topics first, because they
teach the constructs later topics lean on. Then build in order of value to the user's research
(SoundCode, ML/LLM infrastructure, trading).

| Step | Dafny | Verus |
|---|---|---|
| 1 | 01–09 (new entries only) | 01–07, 09, 10 (new entries only) |
| 2 | 15 security and sandboxing | 15 security, sandboxing, crypto arithmetic |
| 3 | 11 distributed protocols | 16 ML/LLM systems |
| 4 | 13 storage engines, 14 transactions and recovery | 12 kernel memory management, 21 kernel services |
| 5 | 16 trading systems and ledgers | 20 trading systems |
| 6 | 10 computer architecture, 12 network protocols | 11 hardware arithmetic, 14 packet processing |
| 7 | 17 memory hierarchy, 18 RDMA and collectives | 17 memory hierarchy, 18 RDMA and interconnects |
| 8 | 19 GPU kernels | 19 GPU kernels, 13 storage engines |
| 9 | 20 processes and scheduling, 21 file systems | 08 concurrency (vstd features re-probed first, §14) |
| 10 | 22 robot planning and supervisory control, 23 discrete-event and physics simulation | 22 robot control software, 23 simulation engine kernels |

### Per-topic procedure

1. **Topic pilot.**
   - Build the topic's warm-ups and its first medium entry end to end, all four files each, and
     pass §12.
   - Then run the learner simulation (Appendix A.3) on the medium entry. Fix what it reports and
     record the result in `PROGRESS.md`.
   - The pilot fixes the topic's conventions: state-machine shape, how the channel or crash model
     is written, the guide's placeholder objects. Write them in a `Topic conventions` block at the
     top of the topic's file `plan/catalog/<lang>/<NN_topic>.md` (where the placeholder comment is), and follow them for the rest of the topic.
2. **Batches.**
   - Build the rest of the topic in batches of 5–8 problems.
   - One writer subagent (Appendix A.1) writes one problem, all four files, inside its own folder.
   - A writer may run `./check --freeze <lang> <its own ID>`: that is a locked per-ID merge. It
     edits no other shared file.
   - The coordinator (you) alone edits `SYLLABUS.md`, `INDEX.md`, the catalog and `PROGRESS.md`,
     and deletes `specs.json` keys.
   - Writers share the main checkout, since each touches only its own folder.
   - Reviewers and learners work in their own worktrees (Appendix A), because they write wrong or
     partial solutions.
3. **Batch gate:**
   - §12 for every problem, rerun by you.
   - An adversarial review (Appendix A.2) per medium/hard problem by a subagent that did not write
     it. Fix or drop what it finds.
4. **Hard problems:**
   - 2–5 milestones (DESIGN §9), named in the SKELETON.
   - The learner simulation runs on every hard problem. More than 40 verifier runs means the
     problem needs more milestones or a narrower spec.
5. **Close the topic:**
   - SYLLABUS rows set to `OK`;
   - `--index`;
   - the whole-track `./check --solutions <lang>` and `./check --stubs <lang>`;
   - the topic file in `plan/catalog/` marked done (a line under its title);
   - commit `<lang> NN <topic>: E…, M…–M…, H…–H…`, then push (§15).
6. **End of Phase 3:** one densify pass per language (§3.2):
   - `renumber.py` over the v3 IDs only;
   - refreeze the renamed IDs by ID (their spec text is unchanged; their module names changed);
   - full §12 batch checks;
   - commit `<lang>: densify IDs after Phase 3`.

## 9. Phase 4: Lean topics 11–28

- **Procedure:** the same as Phase 3, with the Lean format (DESIGN §12):
  - SKELETONs and proof-state cheatsheets checked by `guide_sync.py lean ID`;
  - the DESIGN §11 tier honesty check on every medium/hard spec, in a probe file;
  - an `AXIOMS:` line where a problem must be constructive;
  - header tags `mathlib`/`physlib`;
  - every physlib/QuantumInfo constant a spec mentions shown sorry-free by `#print axioms`.
- **Running in parallel:** Phase 4 touches only `lean/`. It may run in a separate session in
  parallel with Phase 3 once Phase 0 is done. Coordinate through `PROGRESS.md` sections, one per
  phase.
- **Order:** 16 → 17 → 23 → 21 → 22 → 24 → 18 → 13 → 15 → 11 → 12 → 14 → 25 → 19 → 20 → 26 → 27 →
  28, then topic 07's two additions, then the seven shared-row NEWs in topic 02 (`catalog/shared.md`).
- **Checks:** after each topic, check that topic's IDs. Check the whole Lean track at the end of
  Phase 4.
- **Imports:**
  - Mathlib problems import `Mathlib` or the specific Mathlib modules they need. The tree already
    does the latter; update DESIGN §6 to say so.
  - Core-only problems (much of topics 11, 12, 13, 15, 16 and 25) must not import Mathlib.
- **End of Phase 4:** densify the new IDs (E128+, M193+, H116+; topic 07's additions and every Lean shared-row NEW excluded, §3.2), with
  a per-ID refreeze. Lean namespaces change, so the refreeze is required.

## 10. Phase 5: shared problems R21–R69

- **Tags and table:** for each row of `catalog/shared.md`, make sure the problem exists in all
  three languages, tag its header `[Rnn]`, and add the row to DESIGN §7's table.
- **Missing problems:** where `shared.md` says `NEW:` for a language, build that problem in the
  matching topic during that topic's Phase 3/4 work, not as a separate pass.
- **Comparable specs:** the language-neutral spec in `shared.md` must match across languages. Data
  types adapt as DESIGN §7 says.

## 11. Phase 6: documentation

Keep the README counts current after each topic; do the rest as a final sweep.

- **`DESIGN.md`:**
  - **Already updated during the build:** the pilot paths (Phase 1 step 2) and §3 (Phase 1 step 7).
  - **§1:** no reference card; the guide and cheatsheet in all languages.
  - **§2:** the v3 shape for Dafny/Verus.
  - **§4:** card → GUIDE block. The canonical examples are the pilots and M126.
  - **§5:** the `{:induction false}` and `{:trigger}` explanations go in the GOAL and Traps.
  - **§6:** Mathlib imports.
  - **§7:** R01 is E001 in Dafny/Verus. Add R21–R69.
  - **§8:** the per-language checklists extended with the topics' constructs.
  - **§9:** the card bullet becomes guide/cheatsheet accuracy. Add this spec's §12 items 6 and 6a.
  - **§10:** the folder workflow for all languages.
  - **§11:** drop "Dafny and Verus keep §2"; `renumber.py`.
  - **§13:** drop the "still single files" sentence.
  - **New §14:** the topic tables (move §2 of this file there).
- **`README.md`:** the track table, topic tables for all three languages, and the workflow paragraph
  without single-file mentions.
- **`<lang>/REFERENCE.md`:** the cumulative cheat sheet, regrouped by topic and extended. It ends
  with `## Cheatsheet` (DESIGN §10.4).
- **`ANNOTATION_EFFECTS.md` / `TACTIC_STATES.md`:** check that they cover every annotation or
  tactic a guide entry relies on generically.
- **`VERSIONS.md`:** the platform and date on which the full suite last passed.

## 12. Definition of done (every problem)

All of these must pass on this machine, for the problem's ID.

1. **Stub has holes:** `./check <lang> ID` prints `TODO`. The stub type-checks with holes.
2. **Stub is well-formed:** `./check --stubs <lang> ID` prints `PASS`. The header parsed, the frozen
   spec is intact, HINTS are present, and the stub does not already pass.
3. **Solution passes:** `./check --solutions <lang> ID` prints `PASS` at the strict limit (Dafny 5M,
   Verus rlimit 5). Lean: no `set_option maxHeartbeats`/`maxRecDepth` anywhere in the folder.
4. **Guide is in sync:** `python3 tools/guide_sync.py <lang> ID` prints `OK`. It checks:
   - the shape: a SKELETON per hole, naming its declaration;
   - the guide compiles or verifies cleanly;
   - Lean: every listed proof state is reached. Dafny/Verus: every experiment matches its row, and
     every step is necessary;
   - no spoilers, no banned names, no forbidden constructs, plus the T6 checks.

   Also check by hand, since no tool checks these:
   - the cheatsheet sections are in DESIGN §12/§13 order;
   - each SKELETON checkpoint is reproduced by deleting that step from the solution;
   - the guide imports nothing the problem doesn't.
5. **Quality bar (DESIGN §9):**
   - the spec rules out trivial solutions (Appendix A.2 for medium/hard);
   - hints climb from H1 to H3;
   - the header's time lies within the tier band (easy 1–3 min, medium 5–20 min, hard 30 min–2 h);
   - the solution is idiomatic, with only a few `WHY:` comments;
   - hard problems have 2–5 `MILESTONE (optional: change or delete)` helpers outside the spec
     regions, each a hole in the problem and proved in the solution.
6. **Tier honesty:**
   - **Lean:** the DESIGN §11 automation list cannot close the main spec.
   - **Dafny/Verus medium/hard:** replace each hole with the shortest code that type-checks: an
     empty body, or the solution's loop with every invariant and assert removed. It must not
     verify.
   - **Solution size:** the solution (non-blank, non-comment lines outside spec regions,
     milestones included) should be near DESIGN §2's typical band. Far outside it signals a tier
     mismatch for the reviewer to judge, but is not by itself a failure.
6a. **Every spec region fails on its own (DESIGN §4):** fill all other holes from the solution, and
    the file must still give `TODO`. A Dafny spec lemma that passes with `{ }` gets
    `{:induction false}`.
7. **Domain realism:** the statement is about the domain (DESIGN §11), and every symbol is defined
   at first use in the GOAL or the cheatsheet.
8. **Bookkeeping:** the header follows DESIGN §4 (tags, `mathlib`/`physlib`, `[Rnn]`), and the
   SYLLABUS row is at `OK`.

**After every batch:**
- `./check --stubs <lang> <IDs>`;
- `./check --solutions <lang> <IDs>`;
- `python3 tools/guide_sync.py <lang> <IDs>`;
- `./check --index <lang>`.

**Whole track:** Dafny/Verus after every topic. Lean at the end of Phase 4.

## 13. Authoring rules by domain

These add to DESIGN §9 and §11. Each topic pilot turns them into concrete conventions (§8.1).

- **Protocols** (Dafny 11, 12, 18; Lean 13, 14, 22):
  - The state machine is a frozen `datatype`/`structure` plus `Init`, `Next` and the safety
    property.
  - The network is a set or multiset of sent messages. Messages may be lost, duplicated or
    reordered unless the GOAL says otherwise.
  - The invariant rules by tier are in §3.7.
  - Refinement problems give the abstraction function in the spec. The learner proves that each
    step maps to a spec step or a stutter.
- **Storage and recovery** (Dafny 13, 14, 21; Verus 13):
  - The crash model is a frozen function `Crash(s)` that keeps the durable state and drops the
    rest.
  - "Recovers" means `Recover(Crash(s))` equals the abstract state of the committed prefix.
  - Idempotence problems state `Recover(Crash(Recover(…)))`.
- **Hardware and timing** (Dafny 10, 17; Verus 11, 17; Lean 12, 21):
  - Integer cycle counters only.
  - Verus bit-level facts use `by (bit_vector)`, with widths fixed in the spec.
  - Name the JEDEC/ISA subset in the GOAL.
- **GPU kernels** (Dafny 19, Verus 19, Lean 23):
  - A thread is an index tuple (`blockIdx`, `threadIdx`); a kernel is a sequence of barrier
    phases; a phase is a per-thread set of reads and writes.
  - The reduction lemma "a race-free phase is order-independent" (GPUVerify's) has its statement
    in the spec and its proof after `END SPEC`, already verified, in every problem that uses it.
    The learner then runs threads sequentially.
  - Values are over ℤ (ℝ in Lean), never floats.
  - A comment names the CUDA/Triton kernel modeled.
- **Concurrency** (Verus 08; Lean 12, 25):
  - First under one big lock, then fine-grained.
  - Verus problems use only the vstd features recorded as available in §14 and in the topic files under `plan/catalog/verus/`.
  - Never `#[cfg …]`, which the checker forbids.
- **Trading** (Dafny 16, Verus 20, Lean 24):
  - Integer ticks and lots.
  - Fill/cancel races and feed gaps are nondeterministic reorderings in the frozen spec.
  - Profitability is never a theorem. Limits, conservation, priority and the books balancing are.
- **Security** (Dafny 15, Verus 15, Lean 16, 25):
  - Paths are sequences of components, with a frozen canonical form.
  - Constant-time code is specified as a fixed operation trace independent of secret data.
  - Noninterference means two runs agree on public outputs whenever public inputs agree.
- **ML/LLM** (Verus 16, Lean 17, 23): KV-cache block tables are explicit `Vec`s or maps of block
  IDs, with ownership as a ghost map. Quantization uses integer scales, or rationals in Lean.
- **Finance theory** (Lean 18, 24):
  - Finite probability spaces (`PMF` or `Fin n → ℝ` weights).
  - A continuous-time model appears only as "this closed form satisfies the stated
    equation/ansatz", never as existence or uniqueness of a PDE solution.
- **Robotics and simulation** (Dafny 22, 23; Verus 22, 23; Lean 26, 27, 28):
  - Discrete time, as integer ticks or frames. Continuous-time ODE facts appear only in Lean 28
    (the index-reduced pendulum and the torque-free rigid body) and in Lean 26's closed-form
    unicycle arc and 2R-arm velocity kinematics (HasDerivAt along an explicit curve only).
  - No trigonometry in Dafny/Verus: rotations in 90-degree steps, orientation by the sign of a
    cross product, distances as squared integers or Manhattan/L∞ norms, coordinates as fixed-point
    integers.
  - Sampling planners (RRT, PRM): prove the safety of what they output, for an arbitrary sample
    stream and nearest-neighbour choice. Never probabilistic completeness or asymptotic
    optimality.
  - RL and MDPs: exact operators on finite MDPs. A sampled method appears only through its
    expected update (TD(0)), as an exact expectation over a path law (Monte-Carlo rollouts), or
    under a frozen good-event hypothesis on its estimates (UCB1; concentration is out of scope).
  - Middleware and devices (ROS 2 QoS KEEP_LAST, tf2, the LD06 LiDAR packet, PX4-style
    supervisors) are a named subset (§3.5).
  - Determinism is a theorem about a pure step function: replay, rollback netcode and frame-rate
    independence all reduce to it. Simulator randomness is an explicit seed or input log.
  - Boundaries: integrator accuracy and stability stay in Lean 07, Lyapunov/PID/EDF in Lean 20,
    IBP in Lean 17. Lean 26 is geometry and estimation, 27 planning and learning, 28 contact and
    simulation loops. Dafny/Verus 22 is the robot stack and planners; 23 is the simulator.
  - Safety checks in shields and monitors simulate the plant forward over a frozen braking model
    (Dafny 22 simplex monitor, Verus 22 car-following shield, Lean 27 braking shield, shared R68).

## 14. Toolchain facts (verified 2026-12-02 on the pinned versions)

The catalog agents compiled a probe of every library name and language feature their topic relies
on, on macOS arm64 with the same pins. The full list, with the exact import paths that worked, is in
each catalog file under **Features checked**. The summary below is what affects the plan.

**Verus (vstd at 0.2026.09.27):**
- **Available and probed:**
  - `vstd::simple_pptr` (`PPtr`, `PointsTo`); `vstd::cell::pcell` and `vstd::cell::pcell_maybe_uninit`;
    `vstd::raw_ptr::PointsToRaw`.
  - `vstd::resource::map` (`GhostMapAuth`, `GhostPointsTo`, …). `vstd::resource::impls` is private.
  - `Tracked`/`Ghost`, tracked `Map`/`Seq`/`Option` operations, and `vstd::modes::tracked_swap`, which
    is not in the prelude.
  - `vstd::atomic` (`PAtomicU64`, `PermissionU64`), `AtomicInvariant` with
    `open_atomic_invariant!`, and `atomic_with_ghost!`.
  - `vstd::rwlock::RwLock` with `RwLockPredicate`; `vstd::thread::{spawn, JoinHandle}`
    (`h.predicate(v)` in ensures); `std::sync::Arc`.
  - `#[verifier::type_invariant]` with `use_type_invariant`.
  - Closures with `requires`/`ensures` (`call_requires`, `call_ensures`), user iterators via
    `vstd::std_specs::iter::IteratorSpecImpl`, and `for x in it: v.iter()` with `it.index@`.
  - `HashMapWithView`; `std::collections::HashMap` with a view; `u128`; slices
    (`vstd::slice::slice_subrange`, `split_at`, `&mut` slices); `Multiset`; `IMap`/`ISet`; broadcast
    groups.
- **Not usable:**
  - `tokenized_state_machine!` and `state_machine!` fail under `--no-cheating`: the macros expand to
    `external_body`/`assume`. Verus 08 is built on atomics, invariants, locks and ghost resources
    instead.
  - Closures that capture a mutable reference are unsupported.
  - `#[verifier::type_invariant]` on a struct whose methods mutate a field through `&mut`
    (`self.v.push(..)`) gives "cannot show this call will not unwind". Use a `wf()` predicate there.
  - `vstd::seq_lib::lemma_swap_preserves_multiset` does not exist; use
    `broadcast use vstd::seq_lib::group_to_multiset_ensures;`.
- **Arithmetic (found by the robotics and simulation run):**
  - `by (integer_ring)` is unavailable ("cargo build with --features singular"). Use small
    `by (nonlinear_arith)` steps: a degree-3 energy identity in one step exceeds `--rlimit 10`,
    while five steps verify.
  - Exec `>>` on a signed integer has no automatic arithmetic meaning. Bridge it with
    `assert((a >> 16u64) == a / 65536) by (bit_vector)` under `a >= 0`, or a per-sign lemma. Spec
    code has no `>>` on `int`; write `/ 2^k` (floor).
  - Parenthesise casts before `<`: `a as int < (b + 1)` gives "expected ','";
    `(a as int) < (b + 1)` parses.
  - `slice::swap` and `std::mem::replace` are unsupported; use `Vec::set` with a temporary.
    `Map::new` takes a finite `Set` as its first argument (`d.to_set()`), not a predicate.
- **Trap:** a glob import (`use vstd::thread::*;`) lets learner code shadow `spawn` with a fake whose
  spec makes a trivial driver verify. Problems import named items only (`use vstd::thread::{spawn,
  JoinHandle};`), and the adversarial review tries the shadowing attack on every problem with a glob
  import.

**Dafny 4.11:**
- **No standard library under the checker's flags:** `import opened Std.Wrappers` gives "module Std
  does not exist". Problems define their own `Option`, `Result`, and so on.
- **Available:** abstract modules and `refines` (including functor-style abstract imports);
  `codatatype`, corecursion, `greatest predicate`/`greatest lemma`, prefix equality `==#[k]`;
  `iset`/`imap`; `array2`; `bvN` of any width; `label`/`old@L`; `unchanged`; `iterator`.
- **Greatest lemmas** need `{:induction false}` for a stub to fail.
- **Warnings are errors,** so:
  - write `ghost predicate` when a body quantifies without bounds;
  - use set literals when a comprehension has no trigger;
  - drop unnecessary `(==)` on ghost generics.
- **Resource limits:**
  - `bv32` arithmetic and flag lemmas, and nonlinear `%` lemmas with a variable modulus, often run
    out of resources. Use `bv8`/`bv16`, or state the fact over `int` with helper lemmas.
  - Subset-cardinality facts (`A <= B ==> |A| <= |B|`) need a small induction lemma.
  - A greatest predicate whose body mentions a least predicate does not unfold.
- **Trap:** nested `Option` case splits need an explicit `assert`.
- **Found by the robotics and simulation run:**
  - A set comprehension over a datatype (`set y: Cell | InGrid(y, h, w) && Adj4(x, y)`) is
    rejected as possibly infinite. Bound it by an integer range, or build the set explicitly.
  - Negating a `nat` (`-A` with `A: nat`, `vs[k] - 1` over `seq<nat>`) violates the subset type.
    Write `-(A as int)`.
  - An inline `exists` over two arithmetic witnesses has no trigger, which is an error under the
    checker. Name the body as a `ghost predicate` and quantify over that.
  - A multi-binder such-that over a disjunction of actions (`var p, m, t :| A(..) || B(..)`) crashes
    Boogie ("undeclared identifier $as#…"). Split it into one such-that per action.
  - `real` is a keyword, so it cannot be a datatype field name.

**Lean 4.32 + Mathlib:**
- **Missing or renamed names.** Several names that drafts assumed are missing or renamed at the pin.
  Each topic file lists them under Features checked. The common ones:
  - `Finset.range_succ` → `Finset.range_add_one`;
  - `pow_le_pow_left` → `pow_le_pow_left₀`;
  - `PMF.bernoulli` is deprecated, so use `PMF.uniformOfFintype Bool`;
  - `Finset.card_Ico` → `Nat.card_Ico`;
  - `Matrix.dotProduct` → `dotProduct`;
  - `List.take_succ` → `List.take_add_one`.
- **Notation:**
  - `λ` is a keyword, not a variable name.
  - Inner-product notation needs `open scoped InnerProductSpace`.
  - The Kleene star on `Language` needs `open Computability`.
  - Use `.star` rather than `star` in `RegularExpression` patterns.
- **Imports:** narrow PMF imports lack `uniformOfFintype`, so probability problems use
  `import Mathlib`.
- **Not in Mathlib:** Markov chains and queueing. M/M/1 is modeled through frozen balance equations.
- **Instances:** `Fin n` has no `CommRing` instance in general; use `ZMod n`.
- **Found by the robotics and simulation run:**
  - `List.Sorted` does not exist. `List.SortedLE` needs a `Preorder` on the elements, so
    sorted-by-key lists use `List.Pairwise (fun a b => a.1 ≤ b.1)`.
  - `List.Chain'` is deprecated; use `List.IsChain`.
  - Missing names: `Matrix.PosSemidef.add_posDef`, `Matrix.mul_mem_specialOrthogonalGroup`,
    `Quaternion.mul_re`, `Quaternion.star_re`. The topic 26 file has the full list and the
    replacements that worked.
  - Sup-norm bounds over `S → ℝ` are vacuous on an empty state space. MDP statements carry
    `0 ≤ Rmax` (or `[Nonempty S]`), or a bound can be false.
- **Tier honesty bites often:** `grind`, `aesop` or `simp_all` closed several drafted mediums (MSI
  SWMR, Armstrong soundness, a 2-stage pipeline, two-stage translation). The reviewers reshaped them
  or put `BANNED:` lines in the notes. Run the DESIGN §11 check on every Lean spec before writing a
  solution.

A feature that a topic depends on is re-probed before that topic starts: a scratch file using it,
run with the pinned tool on this machine. Record the result in the topic's catalog section.

## 15. Working at this scale with Claude Code

- **`plan/PROGRESS.md`** has sections:
  - Baseline;
  - Phase status (one block per phase, with the topic in progress);
  - IDs by status;
  - Known stale references (e.g. Verus E07/E18 spec comments);
  - Questions for the user;
  - Learner and review results;
  - Notes for the user's branch.

  Update it after every batch.
- **Starting a session:**
  - Read `PROGRESS.md`, then `git log -10`.
  - Run `git fetch && git status`. If `main` is behind, run `git pull --rebase` before any work.
- **Delegate per problem,** using the prompts in Appendix A: one writer, one adversarial reviewer,
  and a learner for pilots and hard problems.
- **Never trust a subagent's "passes".** Rerun §12 yourself before marking a problem `OK` or
  committing.
- **Failure budget:** if a problem still fails §12 after two serious attempts, or its solution
  cannot pass the strict limit, reshape it (smaller instance, an extra milestone, a narrower spec)
  or drop it.
- **Drop checklist:**
  - `git rm -r` the folder;
  - delete its `specs.json` key;
  - remove its SYLLABUS row;
  - grep for its ID and fix references;
  - add a catalog change-log line.
- **Commits and pushes:**
  - One commit per batch or topic, on `main`, naming the language, topic and IDs.
  - End each commit message with the attribution line your environment requires.
  - Push after each topic, and never push a commit whose §12 checks you have not run.
  - If a push is rejected, `git pull --rebase`, rerun the batch's checks, then push. A conflict
    inside a problem folder means stop and ask.
- **Resources:** run Lean checks per topic during the build. Keep `--index` to once per batch.

## 16. The catalog

The catalog files were generated by a catalog run on 2026-12-02:
1. one agent per topic drafted the topic, probing features at the pins;
2. an independent reviewer per topic revised it;
3. a per-language integration pass removed cross-topic duplicates.

A second run the same day, with the same three stages, added the robotics and simulation topics
(Lean 26–28, Dafny and Verus 22–23) and shared rows R61–R68; R69 was added by hand. They are
edited by hand from then on.

- **Order and IDs:**
  - Entries are in teaching order per topic: easy, then medium, then hard.
  - The ID is the planned final ID (§3.2).
  - For Dafny/Verus, `was` gives the old ID of an absorbed problem. The old → new table at the top
    of each file is authoritative for Phase 1.
- **An entry gives:**
  - the title, tier and time;
  - the statement (the frozen spec in words);
  - the constructs;
  - milestones (hard);
  - notes: traps, BANNED candidates, the modeling choice, the solution path for hard problems.
- **Each topic file has:**
  - the scope;
  - the modeling rules;
  - the features checked at the pin;
  - open questions for the topic pilot;
  - the reviewer's changes.
- **Entries are designs, not built problems.** None has a stub or solution yet. If an ID in the
  catalog disagrees with the tree, the tree is right: update the catalog.

## Appendix A. Subagent prompts

Fill in the `<…>` parts. Each prompt is the subagent's whole brief.

**Worktrees for reviewers and learners.** They write wrong or partial solutions, so they never work
in the main checkout:
```
git worktree add ../wt-<ID> HEAD
ln -s "$PWD/.toolchain" ../wt-<ID>/.toolchain
ln -s "$PWD/lean/.lake" ../wt-<ID>/lean/.lake
# learner only: rm ../wt-<ID>/<folder>/solution.<ext>; move HINTS to ../wt-<ID>-hints.txt and delete them from problem.<ext>
# ... afterwards:
git worktree remove --force ../wt-<ID>
```

### A.1 Writer

> You write one problem for the fv-mini-ex repository: `<lang> <ID> <title>`, in
> `<lang>/<tier>/<topic>/<ID>_<slug>/`. Read `DESIGN.md` §4–§5, §9, §11 and §12 (Lean) or §13
> (Dafny/Verus), `plan/BUILD_SPEC.md` §3, §12 and §13, the topic conventions at the top of
> `plan/catalog/<lang>/<NN_topic>.md`, and all four files of `<pilot or M126 path>`. Copy that pilot's
> format exactly.
>
> The catalog entry is: `<entry, verbatim>`. Write `problem.<ext>`, `solution.<ext>`,
> `guide.<ext>` and `cheatsheet.md`. Write the solution first by copying the stub, so the spec
> regions are byte-identical. Measure every SKELETON checkpoint and cheatsheet row on the real
> tools, never guess them.
>
> Then run `./check --freeze <lang> <ID>` and every §12 command for `<ID>`, and fix until all pass.
> Edit nothing outside your folder, except that freeze command. If the entry cannot be made to
> work at the pinned versions after two serious attempts, stop and report why.
>
> Return: the files written, each §12 command's last line, and anything in the entry you changed
> and why.

### A.2 Adversarial reviewer

> You review `<lang> <ID>` at `<path>` in your own worktree `<wt>`. You did not write it; assume it
> has a flaw. Read `DESIGN.md` §9, §11–§13 and `plan/BUILD_SPEC.md` §12.
>
> 1. Write at least two wrong solutions that a weak spec would accept, in your worktree's
>    `problem.<ext>`, and run `./check <lang> <ID>` on each. Examples: return a constant or an empty
>    sequence; skip the hard case; an off-by-one; a sort that returns a sorted sequence of the wrong
>    elements. Each must fail. Report any that passes; it is a spec bug.
> 2. Do the tier-honesty checks (§12 items 6 and 6a).
> 3. Reproduce each SKELETON checkpoint, by removing that step from the solution.
> 4. Read the GOAL, cheatsheet and hints as a learner would: anything false, undefined or
>    misleading?
>
> Return findings with evidence (command and output). Don't fix anything in the main checkout.

### A.3 Learner

> You are a learner who knows only `<lang>`'s basics (Lean: the syntax tour E001–E033; Dafny/Verus:
> methods, contracts, loops with invariants). Solve `<ID>` in your worktree `<wt>`, using only:
> - the folder's `problem.<ext>`, `guide.<ext>` and `cheatsheet.md`;
> - `<lang>`'s `ANNOTATION_EFFECTS.md` or `TACTIC_STATES.md`.
>
> There is no solution file. The hints are in `<wt>-hints.txt`. Open them only when stuck, and say
> when you did and why. Run `./check <lang> <ID>` and the guide experiments as often as you like,
> and count your verifier runs.
>
> Return:
> - solved or not;
> - the verifier-run count;
> - whether you used hints, and which;
> - every checkpoint, cheatsheet row or statement that was wrong or misled you, quoted, with what
>   actually happened;
> - what you were missing.
