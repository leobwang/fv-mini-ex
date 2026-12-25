# fv-mini-ex

2,054 hands-on exercises for writing proofs and verified programs in **Lean 4**, **Dafny** and **Verus**
(a verifier for Rust). You fill the holes in a file, and a checker tells you whether the result is a proof.

| Track | Easy | Medium | Hard | Total | Libraries |
|---|---|---|---|---|---|
| Lean 4 | 193 | 416 | 242 | 851 | core, Mathlib, physlib (a physics library built on Mathlib; its `Physlib` and `QuantumInfo` parts) |
| Dafny | 144 | 293 | 162 | 599 | none: language built-ins only |
| Verus | 151 | 288 | 165 | 604 | `vstd`, the Verus standard library |

| Tier | Typical time | What it asks |
|---|---|---|
| easy | 1–3 min | one new construct or tactic, applied once |
| medium | 5–20 min | a few constructs together: a loop invariant, an induction with a helper lemma, a data-structure invariant |
| hard | 30 min–2 h | a verified algorithm, system model or theorem; almost all have optional milestones (helper lemmas) |

Each problem's first line gives its own time estimate; five Lean problems run a few minutes over their tier's
range. IDs are a tier letter and three digits, such as
`E007`, `M041` or `H010`. Each language has its own numbering.

**Contents:** [Start](#start) · [Setup](#setup) · [Workflow](#workflow) · [Rules](#rules-the-checker-enforces) ·
[Topics](#topics) · [Shared problems](#shared-problems) · [Map](#map)

## Start

Install the prerequisites listed under [Setup](#setup) first. Run every command from the repository root.

```sh
tools/setup.sh        # install the pinned tools
./check dafny E001    # prints TODO and the errors: the first Dafny problem still has a hole
```

Open `dafny/easy/E001_abs/problem.dfy`, fill the body, and run the check again until it prints `PASS`.
For the other tracks, start at `lean/easy/E001_rfl_and_decide/` or `verus/easy/E001_abs/`.
[Workflow](#workflow) explains the files in a problem folder.

### Pick a path

1. **Tour.** Do the easy tour of one language in order. It introduces the syntax step by step.

   | Track | Tour | Notes |
   |---|---|---|
   | Lean | E001–E094 | E001–E033, E046–E062 and E076–E086 use core Lean only, and are enough for topics 01–03. The rest teach Mathlib, which most other topics need. |
   | Dafny | E001–E074 | |
   | Verus | E001–E076 | |

2. **Topic.** Choose one from the [topic tables](#topics). You do not have to do the topics in number order.
3. **Warm-ups.** Do the topic's easy problems first. They introduce its objects and notation.
4. **Mediums, then hards**, in ID order. IDs follow the teaching order inside a topic, except for a few
   problems numbered at the end of their tier. Each topic folder holds all of its problems.

Each track's `SYLLABUS.md` turns this into a plan ([Lean](lean/SYLLABUS.md), [Dafny](dafny/SYLLABUS.md),
[Verus](verus/SYLLABUS.md)): a short route to the first medium, the tour in sessions of at most 25 minutes with a question for
each, and for every topic what to review before you start and where to pause.

To compare the languages, solve one of the [shared problems](#shared-problems) in all three.

## Setup

```sh
tools/setup.sh            # Linux x86-64, or macOS on Apple Silicon or Intel; safe to run again
tools/setup.sh --check    # only report what is installed
```

| Tool | Pinned version |
|---|---|
| Lean | 4.32.0, with Mathlib v4.32.0 and physlib commit `ba2a946` |
| Dafny | 4.11.0 |
| Verus | 0.2026.09.27.3cf1832, with Rust 1.98.1 |

- **You need** `git`, `curl`, `unzip`, `python3` 3.9 or later, [`elan`](https://github.com/leanprover/elan)
  (installs Lean) and [`rustup`](https://rustup.rs) (setup uses it to install Rust 1.98.1 for Verus).
- **One track only?** Setup installs Dafny, then Verus, then Lean. Without `elan` it reports that and stops
  before Lean, with the other two in place. Without `rustup` it only prints a message, and Verus will not run.
- **Dafny and Verus** go into `.toolchain/`. To use another install, set `FV_DAFNY` or `FV_VERUS` to the
  path of its executable.
- **Lean** is the large part: `lean/.lake/` takes about 9 GB, and Lean itself about 3 GB in `~/.elan/`. The
  first run downloads the prebuilt Mathlib cache, then compiles the physlib modules the exercises import
  (10–20 minutes, once).
- [`VERSIONS.md`](VERSIONS.md) lists sources and tested platforms. All 2,054 problems
  passed the full checks (stub, solution and guide) on Linux x86-64 on 2026-12-24. macOS has not been tested yet.

**Editors.** The repository has VS Code settings and tasks, and recommends the Lean and Dafny extensions.

- **Lean:** use the `lean4` extension. Its infoview shows the proof state at the cursor. The Lake
  project is in `lean/`; if Lean does not start from the repository root, open that folder instead (the tasks
  below need the root).
- **Dafny:** the extension verifies as you type. `.vscode/settings.json` points it at the pinned Dafny and
  assumes the repository is at `~/code/learn/fv-mini-ex`; if yours is elsewhere, change `dafny.cliPath`
  to the `.toolchain/dafny/dafny` in your copy. The extension also needs `dotnet` on your `PATH`.
- **Verus:** the "Watch Verus" task checks a file each time it is saved and shows the errors in the editor. It
  is set to start with the folder, and `.rs` files save themselves shortly after you stop typing.
- **Any language:** the build task (Cmd+Shift+B or Ctrl+Shift+B) runs `tools/check-file` on the open file.

## Workflow

Every problem is a folder. Easy folders are in `<lang>/easy/`; medium and hard folders are in a topic folder,
for example `dafny/medium/02_arrays_search_sort_partition/M020_prefix_sums/`.

| File | What it is |
|---|---|
| `problem.lean`, `.dfy`, `.rs` | the file you edit: the goal, a skeleton (the steps of the proof, without the code), the frozen spec (the part you must not change), the holes, and hints at the bottom |
| `cheatsheet.md` | the syntax, tactics and lemmas you need, as entries `R1`, `R2`, … (one construct each) and `W1`, `W2`, … (several combined). The skeleton refers to them. |
| `guide.lean`, `.dfy`, `.rs` | the same entries as small examples you can run, on other objects than the problem's |
| `solution.lean`, `.dfy`, `.rs` | the reference solution |

1. **Read** the `GOAL` and the `SKELETON` in the problem file. Look up the entries it names in `cheatsheet.md`.
2. **Try the guide.**
   - **Lean:** step through `guide.lean` in the infoview. The cheatsheet shows the proof state before and
     after each entry.
   - **Dafny and Verus:** these have no proof state to look at, so the guide is a set of experiments. Comment
     out a line marked `// ◀` and an entry name, such as `// ◀ R1`: the verifier then reports the error that
     this line prevents. Uncomment a `// ? assert …` line to ask whether the verifier knows a fact at that
     point. Run one experiment at a time. Outside an editor, run `tools/check-file <path of the guide>` after
     each change.
3. **Fill the holes.** A hole is `sorry` in Lean, and an empty body or a placeholder such as `0 // TODO` in
   Dafny and Verus. You may add helper lemmas, functions and ghost code (code only the verifier sees) outside
   the frozen spec.
4. **Check** with `./check dafny M020`. If you are stuck, the `HINTS` have three levels: a nudge (H1), the
   strategy (H2) and the key line (H3). They stand close together at the end of the file, so
   `./check --hint 1 dafny M020` is the safe way to read just one.

   Hard problems offer helper lemmas marked `MILESTONE (optional: change or delete)`. In Lean, one you do not use may
   keep its `sorry`: only what the spec theorems depend on counts. In Dafny and Verus everything in the file is
   verified, so finish the helpers you keep and delete the others, together with the declarations that the marker
   names as using them.
5. **Compare** with the solution. To start a problem over, run `git restore <path of the problem file>`.

```sh
./check lean E005 E006         # some problems; E5 and e005 work too
./check E001                   # the problem with this ID in every language
./check dafny                  # a whole track, with a summary
./check                        # everything
./check -v dafny M020          # with the full verifier output
./check --scratch try.dfy      # any .dfy or .rs file, such as a copy of a problem:
                               #   same verifier settings, but no check of the spec or the bans
./check --hint 1 dafny M020    # print only the first hint (then 2, then 3)
./check --solutions dafny M020 # check the reference solution, at the stricter limit

tools/check-file <path>       # check exactly this file: a problem, solution, guide or cheatsheet, or a copy
python3 tools/guide_sync.py -v dafny M020   # run every experiment of a guide and print the results
```

With 1 to 3 problems, `./check` prints the end of the verifier output for each one that does not pass, after
the message and place of every earlier error; `-v` prints all of it. A copy of a problem is reported as `SCRATCH`:
only the verifier ran, not the check of the spec. It runs 4 problems at a time; `-j 1` uses less memory. A whole track is
slow: all of Dafny took about 50 minutes with `-j 1` on a busy machine. Before you start, every problem is TODO.

| Status | Meaning |
|---|---|
| **PASS** | verified, nothing forbidden, spec unchanged |
| **TODO** | holes or verification errors remain. For Lean, the output says how many spec declarations are finished |
| **FAIL** | the file does not compile, the spec changed, or something forbidden is used. In Lean, a proof step with an error counts as not compiling; put `sorry` in the open places to get TODO |

## Rules the checker enforces

**The spec is frozen.** The text between `BEGIN SPEC` and `END SPEC` (signatures, contracts, theorem
statements) must stay as it is, apart from spaces at the end of a line. It must also keep its meaning:

- **Lean:** the checker compares the statement after Lean has elaborated it (resolved names, notation and
  implicit arguments). A `variable`, `open`, instance or notation elsewhere that changes the meaning fails.
- **Dafny and Verus:** the spec must stay live code, not a comment or string, and must not move into another
  module, trait or function. Nothing may be added to a frozen contract below `END SPEC` that weakens it, such as
  `requires`, `|| true` or `decreases *`. Where the exercise is to write a clause there, the goal says so.
- **Verus:** also, no new item may redefine a name the spec uses, and no import may change one. Only `use` lines
  and one `verus! { }` block may stand at the top level. Macros and attributes must be on the checker's list.

**No shortcuts around the proof.** Comments and strings are ignored when the checker looks for these.

| Language | Forbidden |
|---|---|
| Lean | `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `skipKernelTC`, macros on `#` commands. Spec theorems may depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, as `#print axioms` reports them. |
| Dafny | `assume`, `expect`, `include`, `decreases *`, attributes that turn checks off (such as `{:axiom}`, `{:extern}`, `{:verify false}`, `{:only}`). Warnings count as errors, so a lemma without a body does not pass. |
| Verus | `assume(…)`, `admit(…)`, `assume_specification`, `verifier::external*`, `exec_allows_no_decreases_clause`, `#[cfg…]`, `unsafe`. Verus also runs with `--no-cheating`. |

**Some problems forbid more.** A `BANNED:` line in the header lists library lemmas, tactics or keywords that
would make the problem too easy. A name also counts as the last part of a longer one: `BANNED: intro` refuses
`True.intro`. Lean H003 also has an `AXIOMS:` line that allows only `propext` and `Quot.sound`.

**The proof limits are counters, not clock time.** In Dafny and Verus you get twice the limit that the reference
solutions pass at. Two clocks exist as a backstop: Dafny gives up on one group of assertions after 30 seconds, and
`./check` on one file after 30 minutes. Do not wait for that: a Lean search such as `exact?` or `try?` that has run for
a few minutes will rarely help, so stop it (Ctrl+C) and try it on a smaller goal.

| Language | Your limit | Solutions |
|---|---|---|
| Dafny | `--resource-limit` 10,000,000 | 5,000,000 |
| Verus | `--rlimit` 10 | 5 |
| Lean | Lean's default heartbeats (its own step counter) | the same |

## Topics

Warm-ups are easy problems in `<lang>/easy/`. The numbers are problem counts.
The indexes list problems with their titles, times and tags: [Lean](lean/INDEX.md), [Dafny](dafny/INDEX.md),
[Verus](verus/INDEX.md).

### Lean

Topics 01–05 have no warm-ups of their own: the tour prepares you for them. Topics 01–03 need only core Lean.
Topics 04–07 use Mathlib, 08 and 09 use Mathlib and physlib, and 10 uses physlib. In topics 11–28 most
problems import Mathlib; topic 16 is the exception.

| Topic folder | Warm-ups | Medium | Hard | Contents |
|---|---|---|---|---|
| `01_logic_and_types` | tour | 14 | 9 | Inductive predicates, dependent types, type classes, axioms, reflection |
| `02_verified_programs` | tour | 24 | 15 | Accumulators, sorts, searches, heaps, union-find, Hoare triples with `mvcgen` |
| `03_semantics` | tour | 13 | 10 | Evaluators, small-step and big-step semantics, Hoare logic, abstract interpretation, lambda calculus |
| `04_algebra_and_number_theory` | tour | 15 | 10 | Sums, congruences, primes, groups, quadratic residues, Gaussian integers |
| `05_analysis_and_sets` | tour | 13 | 11 | Limits, continuity, countability, compactness, fixed points, the mean value theorem |
| `06_probability_and_statistics` | E095–E103 | 23 | 12 | Bayes, tail bounds, variance, laws of large numbers, conditional expectation, Markov chains |
| `07_numerical_analysis` | E104–E108 | 26 | 14 | Floating point, root finding, quadrature, ODE methods, linear solvers, stability |
| `08_quantum_computing` | E109–E114 | 24 | 13 | Gates, Bell states, teleportation, CHSH, channels, no-cloning, Grover, the Fourier transform |
| `09_condensed_matter` | E115–E121 | 24 | 14 | Boltzmann and Fermi statistics, Ising chains, tight binding, the Hubbard dimer |
| `10_physics_with_PhysLean` | E122–E127 | 19 | 13 | Special relativity, electromagnetism, oscillators, units, anomaly cancellation |
| `11_formal_languages_and_compilers` | E128–E130 | 13 | 8 | Automata, regular expressions, the pumping lemma, CYK, constant propagation, register allocation |
| `12_computer_architecture_and_memory_models` | E131–E134 | 10 | 7 | Adders, pipelines, reorder buffers, cache coherence, sequential consistency and TSO |
| `13_distributed_systems` | E135–E138 | 11 | 6 | Quorums, logical clocks, CRDTs, snapshots, Paxos, linearizability, fairness |
| `14_networks` | E139–E142 | 13 | 6 | Alternating bit, distance vectors, NetKAT, network calculus, M/M/1 queues, AIMD |
| `15_databases` | E143–E147 | 12 | 6 | Relational algebra, `NULL` logic, Datalog, functional dependencies, serializability, two-phase locking |
| `16_security` | E148–E150 | 13 | 7 | Noninterference, bytecode verification, sandbox policies, perfect secrecy, Diffie–Hellman, Schnorr |
| `17_ml_theory_and_llm_math` | E151–E153 | 15 | 7 | Softmax, automatic differentiation, attention, quantization, gradient descent, PAC learning, speculative decoding |
| `18_quantitative_finance` | E154–E156 | 12 | 7 | No-arbitrage pricing, binomial model, Kelly criterion, mean–variance portfolios |
| `19_randomized_algorithms_and_economics` | E157–E160 | 14 | 8 | Shuffling, sampling, sketches, Huffman, LZ77, auctions, stable matching, Nash equilibria |
| `20_control_and_real_time` | E161–E165 | 11 | 7 | Lyapunov stability, integral control, watchdogs, EDF, rate-monotonic, response-time analysis |
| `21_memory_hierarchy` | E166–E169 | 10 | 7 | LRU, Belady, competitive paging, cache-oblivious transpose, roofline, LLM decode bandwidth, SECDED |
| `22_interconnects_and_collectives` | E170–E173 | 12 | 6 | Ring and butterfly all-reduce, tensor and pipeline parallelism, deadlock-free routing, credits, Clos networks |
| `23_gpu_kernels` | E174–E177 | 13 | 7 | Tiled matrix multiply, reductions, FlashAttention, CuTe and Triton layouts, race freedom, PTX message passing |
| `24_trading_and_market_microstructure` | E178–E181 | 11 | 7 | Order books, auctions, Glosten–Milgrom, Kyle, Avellaneda–Stoikov, Roll, optimal execution |
| `25_os_theory` | E182–E183 | 11 | 6 | Page tables, TLB shootdown, capabilities, lost wakeups, RCU, priority inheritance, copy-on-write |
| `26_robotics_geometry_and_estimation` | E184–E186 | 12 | 5 | SE(3), quaternions, cameras, arm kinematics, Kalman and Bayes filters, registration, RANSAC |
| `27_robot_planning_and_learning_theory` | E187–E189 | 13 | 7 | Bellman operators, value and policy iteration, LQR, barrier functions, STRIPS, A*, RRT |
| `28_simulation_contact_and_dynamics` | E190–E193 | 15 | 7 | Impulses, contact and friction, constraint stabilization, rigid bodies, fixed timestep, rollback netcode |
| **Total** | | **416** | **242** | |

### Dafny

| Topic folder | Warm-ups | Medium | Hard | Contents |
|---|---|---|---|---|
| `01_specs_lemmas_proof_engineering` | E075–E077 | 13 | 7 | Termination, `calc`, opaque functions, triggers, lemma design |
| `02_arrays_search_sort_partition` | E078–E080 | 17 | 10 | Searches, sorts, partitions, array heaps |
| `03_functional_data_structures` | E081–E084 | 11 | 7 | Trees, balanced trees, tries, persistent vectors, functional heaps |
| `04_objects_and_dynamic_frames` | E085–E087 | 12 | 7 | Classes, `Valid()` and `Repr`, linked structures, iterators, traits |
| `05_number_theory_and_arithmetic` | E088–E090 | 14 | 7 | Euclid, CRT, primes, exponentiation, Montgomery reduction, bignums |
| `06_graphs_and_dynamic_programming` | E091–E094 | 11 | 8 | Reachability, BFS, Dijkstra, union-find, topological sort, DP tables |
| `07_strings_parsing_encodings` | E095–E097 | 14 | 7 | KMP, UTF-8, base64, LEB128, LZ77, parsers and printers |
| `08_languages_compilers_automata` | E098–E100 | 13 | 7 | Type checkers, compilers, liveness, regular expressions, DFAs, CYK |
| `09_refinement_modules_coinduction` | E101–E103 | 13 | 6 | Modules, `refines`, codatatypes, bisimulation, greatest predicates |
| `10_computer_architecture` | E104–E106 | 11 | 6 | Adders, instruction decoding, pipelines, register renaming, MSI and MESI, TSO |
| `11_distributed_protocols` | E107–E109 | 11 | 9 | Locks, two-phase commit, leader election, chain replication, Raft, Paxos |
| `12_network_protocols` | E110–E111 | 11 | 7 | Alternating bit, Go-Back-N, selective repeat, TCP states, distance vectors, NAPT, DHCP |
| `13_storage_engines_and_indexes` | E112–E114 | 12 | 7 | Slotted pages, hash indexes, B+-trees, LSM trees, buffer pools, joins, aggregation |
| `14_transactions_and_recovery` | E115–E118 | 11 | 7 | Precedence graphs, strict 2PL, MVCC, optimistic control, redo and undo recovery |
| `15_security_and_sandboxing` | E119–E121 | 12 | 6 | Path resolution, Landlock rules, bytecode verification, taint tracking, noninterference |
| `16_trading_systems_and_ledgers` | E122–E124 | 14 | 7 | Matching engines, order types, auctions, feed handlers, risk limits, ERC-20, escrow |
| `17_memory_hierarchy` | E125–E127 | 13 | 9 | LRU, CLOCK, tree-PLRU, write-back hierarchies, TLB shootdown, DRAM timing, ECC |
| `18_rdma_and_collectives` | E128–E130 | 14 | 6 | Queue pairs, reliable delivery, one-sided locks, persistence, all-reduce, pipeline-training schedules, deadlock freedom |
| `19_gpu_kernels` | E131–E133 | 13 | 6 | Reductions, scans, compaction, transpose, tiled matrix multiply, barriers, async-copy pipelines |
| `20_processes_and_scheduling` | E134–E136 | 13 | 7 | Process trees, schedulers, wait queues, futexes, IPC, pipes, capabilities, work stealing |
| `21_file_systems` | E137–E139 | 15 | 7 | Path walk, link counts, bitmaps, extents, journaling, crash-safe rename, fsck |
| `22_robot_planning_and_supervisory_control` | E140–E141 | 12 | 5 | Grid paths, multi-agent plans, STRIPS, RRT, watchdogs, shields, safety games, reachability |
| `23_discrete_event_and_physics_simulation` | E142–E144 | 13 | 7 | Event queues, Life, falling sand, sandpiles, lattice gas, reversible integration, broad phase |
| **Total** | | **293** | **162** | |

### Verus

| Topic folder | Warm-ups | Medium | Hard | Contents |
|---|---|---|---|---|
| `01_specs_and_proof_engineering` | E077–E079 | 14 | 7 | Opaque and closed specs, broadcast lemmas, loop isolation, termination, `rlimit` |
| `02_machine_arithmetic_and_overflow` | E080–E083 | 15 | 6 | Checked arithmetic, wide multiplication, division by constants, Barrett and Montgomery reduction |
| `03_vec_and_slice_algorithms` | E084–E086 | 20 | 9 | Searches, sorts, partitions, two pointers, merging, a sieve |
| `04_structs_view_type_invariants` | E087–E089 | 12 | 6 | `View`, `type_invariant`, stacks, sorted maps, gap buffer, sparse set, interval set |
| `05_traits_generics_closures_iterators` | E090–E092 | 14 | 7 | Trait laws, closure contracts, iterators with ghost state, generic containers |
| `06_heap_data_structures` | E093–E095 | 11 | 8 | `Box` lists and trees, `PPtr` structures, hash tables, binary heap |
| `07_ghost_and_tracked_resources` | E096–E098 | 13 | 7 | `Tracked` permissions, ghost maps, resource algebras, arenas, allocators |
| `08_concurrency` | E099–E102 | 13 | 9 | Atomics with ghost state, locks, barriers, reference counts, SPSC ring, Treiber stack, Paxos |
| `09_graphs_and_dynamic_programming` | E103–E105 | 12 | 7 | BFS, Dijkstra, union-find, topological sort, Floyd–Warshall, knapsack, edit distance |
| `10_bits_bytes_encodings` | E106–E108 | 11 | 7 | Bit fields, bitmaps, LEB128, base64, UTF-8, CRC-32, Adler-32 |
| `11_hardware_arithmetic_and_isa_models` | E109–E111 | 13 | 7 | Adders, multipliers, dividers, RV32I and RV32M steps, an interpreter, a pipeline |
| `12_kernel_memory_management` | E112–E114 | 12 | 7 | Page-table walk and update, W^X, huge pages, frame, buddy and slab allocators, copy-on-write |
| `13_storage_engines` | E115–E118 | 10 | 8 | Slotted pages, secondary indexes, B+-trees, LSM, buffer pool, WAL redo, shadow paging |
| `14_packet_processing_and_networking` | E119–E121 | 12 | 8 | Checksums, TCP options, packet filters, longest-prefix match, NAT, fragmentation, DNS names |
| `15_security_sandboxing_crypto_arithmetic` | E122–E124 | 12 | 6 | Constant-time code, 2^255 − 19 field arithmetic, path resolution, DER, policy checkers |
| `16_ml_llm_systems` | E125–E127 | 13 | 6 | KV-cache blocks, batching, BPE, quantization, sampling, speculative decoding, MoE routing |
| `17_memory_hierarchy` | E128–E131 | 13 | 7 | Address mapping, LRU, write-back caches, coherence, SECDED, DRAM timing and refresh |
| `18_rdma_and_interconnects` | E132–E134 | 12 | 8 | Region bounds, sequence numbers, completion queues, credits, atomics, torn reads, ring all-reduce |
| `19_gpu_kernels` | E135–E138 | 11 | 7 | Index coverage, masked loads, bank conflicts, shuffles, matrix-multiply fragments, async-copy pipeline |
| `20_trading_systems` | E139–E141 | 10 | 6 | ITCH decoding, feed arbitration, seqlock quotes, risk gates, tick rounding, fills, position ledger |
| `21_kernel_services` | E142–E144 | 12 | 7 | User pointers, descriptor tables, virtqueues, IOMMU, ELF loading, interrupts, grant tables |
| `22_robot_control_software` | E145–E147 | 13 | 6 | Odometry, PI control, limiters, LiDAR packets, integer geometry, reservations, braking shields |
| `23_simulation_engine_kernels` | E148–E151 | 10 | 9 | Bounded integration, periodic boxes, reversible Verlet, broad phase, particle pools, event queues |
| **Total** | | **288** | **165** | |

Hardware, networks, devices and markets are models: state machines or functions defined in the problem file.

## Shared problems

69 problems, tagged `[R01]` to `[R69]` in the header, appear in all three languages. (These numbers have nothing
to do with the cheatsheet entries `R1`, `R2`, ….) Each states the same idea with
the language's own types, for example a `List` in Lean, an `array` or `seq` in Dafny and a `Vec` in Verus. The tier can
differ, because the difficulty does: Verus code must also avoid integer overflow, for example.
Where a cell has two IDs, two problems share the idea between them.

| R | Problem | Lean | Dafny | Verus |
|---|---|---|---|---|
| R01 | Absolute value | E012 | E001 | E001 |
| R02 | Max of two | E013 | E002 | E002 |
| R03 | Sum 0..n by a loop or accumulator | M015 | E006 | M014 |
| R04 | Linear search | M022 | M014 | M029 |
| R05 | Max element of non-empty array | M023 | E025 | M031 |
| R06 | Count occurrences | M018 | M016 | M033 |
| R07 | Reverse | M016 | M019 | M035 |
| R08 | Is sorted | M024 | M015 | M032 |
| R09 | Binary search | M025 | M023 | M042 |
| R10 | Fibonacci, iterative | M026 | M054 | M017 |
| R11 | Fast exponentiation | M027 | M056 | M028 |
| R12 | Integer square root | M028 | M055 | M019 |
| R13 | GCD by Euclid | M029 | M061 | M027 |
| R14 | Insertion sort | M020 | H009 | H017 |
| R15 | Merge two sorted sequences | M030 | M028 | M045 |
| R16 | Dedup a sorted sequence | M031 | M027 | M046 |
| R17 | Palindrome check | M032 | M079 | M034 |
| R18 | Prefix sums | M033 | M020 | M037 |
| R19 | Dutch national flag (3-way partition) | H011 | H008 | H016 |
| R20 | Merge sort | H010 | H010 | H018 |
| R21 | Quicksort | H236 | H012 | H019 |
| R22 | Heapsort | H237 | H014 | H161 |
| R23 | Run-length encoding | H013 | M083 | M129 |
| R24 | Maximum segment sum (Kadane) | H018 | H039 | M117 |
| R25 | Edit distance with an optimal script | H238 | H044 | H059 |
| R26 | BFS shortest distances | H239 | H040 | H060 |
| R27 | Dijkstra with a linear minimum scan | H240 | H045 | H062 |
| R28 | Union-find with ranks and path compression | H241 | H041 | H061 |
| R29 | Expression compiler to a stack machine | H019 | H054 | H162 |
| R30 | UTF-8 decoder accepts exactly shortest forms | M411 | M086 | H067 |
| R31 | LEB128 varint codec | M410 | M287 | H066 |
| R32 | BPE merge pass preserves decoding | M413 | M288 | M196 |
| R33 | Ripple-carry adder | M205 | M118 | M132 |
| R34 | Parallel-prefix carry-lookahead adder | H125 | H067 | H071 |
| R35 | Store-to-load forwarding | M214 | M291 | M210 |
| R36 | Write-back cache refines flat memory | M210 | M289 | M207 |
| R37 | Pipelined datapath refines the ISA | H127 | M121 | H077 |
| R38 | SECDED (8,4) memory ECC | M322 | M208 | M212 |
| R39 | LRU has no Belady anomaly | H185 | H162 | H114 |
| R40 | B+-tree search | M412 | M154 | H086 |
| R41 | Bloom filter has no false negatives | M414 | M153 | M163 |
| R42 | Quorum intersection | M215 | M135 | M285 |
| R43 | Two-phase commit is atomic | M221 | M130 | M286 |
| R44 | OR-set: fresh tags make a concurrent add win | M220 | M134 | M287 |
| R45 | Paxos agreement | H134 | H081 | H163 |
| R46 | Token bucket output conforms to its arrival curve | M234 | M144 | H100 |
| R47 | Credit-based flow control never overflows | M333 | M143 | H123 |
| R48 | Dateline virtual channels break the ring's dependency cycle | M332 | M221 | H126 |
| R49 | Ring all-reduce (reduce-scatter then all-gather) | H192 | M222 | H164 |
| R50 | Path resolution inside a root | M257 | M173 | M187 |
| R51 | In-root resolution with symlinks never escapes | H152 | H104 | H103 |
| R52 | Landlock policies only restrict | M255 | E120, M176 | M189 |
| R53 | Noninterference for a security type system | H149 | H108 | H106 |
| R54 | Constant-time byte comparison | M253 | M182 | M180 |
| R55 | Capability derivation never amplifies rights | M362 | M247 | M190 |
| R56 | TLB shootdown keeps translations safe | M360 | H120 | H078 |
| R57 | Copy-on-write fork | H214 | H146 | H084 |
| R58 | Seqlock readers never accept a torn snapshot | M365 | M292 | M288 |
| R59 | Market order consumes the book in price-time priority | M349 | M290 | M248 |
| R60 | FIFO lot accounting balances | H205 | M191 | H139 |
| R61 | Fixed-timestep accumulator | M406 | E142 | E149 |
| R62 | Impulse collision never creates energy | M395 | M293 | M279 |
| R63 | Sweep-and-prune finds exactly the overlapping box pairs | M415 | M286 | H153 |
| R64 | Discrete-event queue: causal handlers keep the simulation clock monotone | M416 | M275 | H160 |
| R65 | Verlet integration is exactly time-reversible | M409 | M283 | M278 |
| R66 | Abelian sandpile: stabilization is order independent | H242 | H160, M281 | H158, H165 |
| R67 | Rollback netcode: replaying a late input gives the authoritative state | H235 | H157 | H159 |
| R68 | Braking-distance shield | M390 | M269 | M266 |
| R69 | RRT output safety: every returned path is collision-free | H229 | H150 | H149 |

## Map

| Path | What it is |
|---|---|
| `<lang>/INDEX.md` | every problem with its time and tags |
| `<lang>/REFERENCE.md` | a cheat sheet for the whole track, ending in a short `Cheatsheet` |
| `<lang>/SYLLABUS.md` | a study plan, and the order in which constructs and topics are introduced |
| [`lean/TACTIC_STATES.md`](lean/TACTIC_STATES.md) | common Lean tactics with the proof state before and after |
| [`dafny/ANNOTATION_EFFECTS.md`](dafny/ANNOTATION_EFFECTS.md), [`verus/ANNOTATION_EFFECTS.md`](verus/ANNOTATION_EFFECTS.md) | what each annotation changes for the verifier, and how to read its errors |
| [`VERSIONS.md`](VERSIONS.md) | pinned versions and tested platforms |
| [`DESIGN.md`](DESIGN.md) | how problems are built, for adding your own |
| `tools/` | setup, the checker, and the tools for guides and new problems |
| `plan/` | the plan, topic catalogs and build log behind the exercises; you do not need it to solve them, and it contains spoilers |
