# Lean syllabus

How the Lean track is laid out and a suggested route through it. Every problem, with its time and tags, is in `INDEX.md`; the APIs each one teaches are in `REFERENCE.md`.

| Tier | IDs | Layout |
|---|---|---|
| easy | E001–E127 | flat in `easy/`: E001–E094 syntax and tactics tour, E095–E127 domain warm-ups |
| medium | M001–M192 | topic folders `medium/01_…`–`medium/10_…`, numbered topic by topic |
| hard | H001–H115 | topic folders `hard/01_…`–`hard/10_…`, numbered topic by topic |

**Where to start.** Do the easy tour in order up to about E033 (core Lean), then E034–E045 and E063–E075 if you will use Mathlib. Before a domain topic (06–10), do its five or six warm-ups. Within a topic, mediums come before hards and are numbered in teaching order; each area below suggests a route.

**Dependencies between topics.** 01–03 need only core Lean. 04–05 need the Mathlib easies. 06 (probability) and 07 (numerics) build on 05 (limits, sups, derivatives). 08 (quantum) needs the matrix and complex-number easies (E072–E074). 09 (condensed matter) uses 06-style sums and expectations and 08-style matrices. 10 (PhysLean) uses 05's calculus.

## Core syntax and tactics (E001–E094)

This area covers E001-E094, the Lean 4 basics needed for everything later. It has four parts: commands and definitions (def/theorem, pattern matching, structures, inductives, instances, coercions, sections, universes, notation, macros); proof tactics and term-mode proofs for the logical connectives and quantifiers; rewriting, simplification and decision procedures (rw, simp, conv, omega, decide, grind); and Mathlib's automation (ring, linarith, nlinarith, linear_combination, norm_num, positivity, gcongr, field_simp, casts, abel/group, fun_prop, fin_cases, interval_cases). E001-E033, E046-E062 and E076-E086 use core Lean only. E034-E045, E063-E075 and E087-E094 need `import Mathlib`, and they bring in math notation the learner should be able to read: ∑/∏ over Finset, `![..]` vectors, `!![..]` matrices, ℂ's re/im/conj/normSq, Set.Icc, ZMod, ∣, and ↑ casts. Nothing comes before this area; it is the entry point. Suggested path: start with computation and logic (E001-E008, then E046-E047 and E057-E058 for term-mode proofs and classical logic). Next, rewriting and automation (E009-E011, E027-E028, E031, E033, E061-E062). Then data and definitions (E012-E013, E016-E019, E029-E030, E032, E052-E056, E059-E060, E078, E081-E083, E086). Then induction and recursion (E014-E015, E024-E026, E048-E050, E079-E080, E084-E085). Then proof structure (E020-E023, E051, E076-E077). Finally the Mathlib block, in this order: E034-E037 and E067-E068 (arithmetic tactics), E038-E041, E065-E066 and E087-E091 (logic and quantifiers), E042-E045, E063-E064, E069-E075 and E092-E094 (domain notation and specialized tactics).

## Logic and types, verified programs, semantics (topics 01–03)

This area covers Lean 4 as a programming language and a logic. **Logic and types** (M001-M014, H001-H009) is about inductive predicates and rule induction, dependent types (`Fin`, subtypes, indexed families, type-level functions, `Σ`, `HEq`, `▸`), and type classes with laws, including a hand-built `Monad` and `LawfulMonad`. It also covers decidability instances, extensionality and the axioms (`funext`, `propext`, `cast`, `#print axioms`), well-founded relations (`Acc`, `Prod.Lex`, `InvImage`, `Subrelation`), quotients, and proof by reflection.

**Verified programs** (M015-M037, H010-H018) covers accumulator invariants, `termination_by`/`decreasing_by`, `fun_induction`, and Std.Do Hoare triples with `mvcgen`. It works with the core `List` library (Perm, Pairwise, Sublist, prefix/infix/suffix, count) and with `Array` swaps, on trees, heaps and queues.

**Semantics** (M038-M050, H019-H028) covers evaluators and compilers, small-step, big-step and fuel semantics for IMP, and Hoare logic with weakest preconditions. It also covers abstract interpretation, and de Bruijn STLC with renaming and substitution, Tait reducibility and Church-Rosser through parallel reduction.

Everything is core Lean 4.32 plus `Std.Tactic.Do`; Mathlib is never needed, and several problems forbid imports. Prerequisites are the easy track: E003-E031 for the core tactics, E026 for `termination_by`, E046-E051 for term-mode and `subst`/`congrArg`, E059 for list indexing, E081 for quotients, E084 for `fun_induction`. A good path:
- M001-M005, then M006-M010.
- M015-M018, then M020-M024 and M017/M025-M031.
- M019, M034, M035, M037.
- M036, then H012.
- M038-M043, then M044/M050, M045, M046-M049.

After that, the hard problems:
- H019-H021 first, then H001, H004-H006, H007, H008, H009.
- H010/H011, H013-H018.
- H022-H025, and last H026-H028.

## Algebra, number theory, analysis and sets (topics 04–05)

This area covers medium and hard topics 04-05 (M051–M078, H029–H049), all built on Mathlib. Algebra and number theory covers Finset sums, products and counting, divisibility, primes and gcd, `Nat.ModEq`/`Int.ModEq` congruences, `ZMod` with `Fact`, groups, homomorphisms and subgroups built as structure instances, polynomials over ℚ/ℂ, and the Gaussian integers. Analysis and sets covers images, preimages and the Cantor/Knaster–Tarski/Schröder–Bernstein constructions, hand-written ε-N and ε-δ proofs, `sSup` completeness arguments, and then Mathlib's own filters, metric spaces, `HasDerivAt` and interval integrals (H045–H049). You need the Mathlib tactic problems E034–E045 (ring, linarith, norm_num, positivity, gcongr, field_simp, push Not, Finset sums, primes, set ext) and the induction patterns from E014, M001 and M003 (structural, generalizing, strong induction). Suggested algebra path: M051 → M052 → M056 (sums), M055 → M057 → M053 (primes, factoring, ZMod by decide), M054 → M059 → M060 → M063 (groups), M058 → M061 → M064 → M065 (congruences, casts), M062 (polynomials); then H029 → H030 → H031 → H032 → H033 → H034 → H035 → H036 → H037 → H038. Suggested analysis path: M069 → M070 → M071 → M077 (sets), M066 → M072 (inequalities), M067 → M068 → M073 → M076 → M078 (ε-N/ε-δ), M074 → M075 (suprema); then H039 → H040, H041 → H042 → H043 → H044 (completeness without topology), H045 → H046 → H047 (filters, metric spaces), H049 → H048 (calculus, integrals).

## Probability and statistics (E095–E103, topic 06)

This area is Mathlib's measure-theoretic probability (`import Mathlib`, `open MeasureTheory ProbabilityTheory`). A random variable is a function `X : Ω → ℝ`, an event is a `MeasurableSet`, and a distribution is a `Measure`. It covers measures of events and `ℝ≥0∞` arithmetic, conditional probability and independence, expectation as an integral (`μ[X]`), variance, the classical inequalities (Markov, Chebyshev, Jensen, Cauchy–Schwarz, Chernoff, Hoeffding), named laws (PMF, Gaussian, binomial, Poisson, geometric, exponential, `HasLaw`), and limit theorems (WLLN, Borel–Cantelli, SLLN, CLT). It ends with conditional expectation, martingales and 2-state Markov chains. No physlib is used. Prerequisites: sets and `ext` (E040), Finset sums (E042), `ring`/`linarith`/`norm_num`/`positivity`/`field_simp` (E034–E045), `nlinarith` and casts (M066, M067), and filters/`Tendsto` for the hard limit problems. Suggested path: E095 → E096 → E097 → E098 → E099 → E100 → E101 → E102 → E103 (one notation each). Then events: M079, M080, M081, M082. Then expectation algebra: M084, M085, M087, M088, M089, M090, M091, M092, M093. Then laws: M083, M101, M086, M094, M095, M096, M099. Then chains and statistics: M097, M098. Then conditional expectation: M100. Hard: H052 and H051 (event algebra); H053, H054, H055 (laws plus linearity); H056 and H057 (inequalities); H050 and H058 (laws of large numbers); H059 (chains); H060 and H061 (condExp and martingales).

## Numerical analysis (E104–E108, topic 07)

Numerical analysis (E104–E108, M102–M125, H062–H075) proves what numerical methods guarantee: polynomial evaluation and interpolation, rounding and floating-point error models, root-finding and fixed-point iteration, finite differences and Taylor remainders, quadrature, ODE and PDE time-stepping, and linear systems.

It uses Mathlib only:
- `Polynomial` and `Lagrange` for polynomials and interpolation
- `HasDerivAt`, `iteratedDeriv`, `taylorWithinEval` and `intervalIntegral` for analysis
- `Filter.Tendsto` with `ciSup`/`ciInf` for limits
- `Matrix` with `*ᵥ`/`⬝ᵥ`, the sup norm and Gershgorin for linear algebra
- `Real.exp`/`Real.sqrt` bounds

**Prerequisites:**
- the Mathlib automation easies E034–E045 (`ring`, `linarith`, `norm_num`, `positivity`, `gcongr`, `field_simp`) and E042 (Finset sums)
- the analysis mediums (around M066–M078: limits, sup, `exists_nat_gt`)
- H049 (Rolle from scratch) as background for H067

**Suggested path:**
1. Vocabulary: E104 (polynomials), E105 (derivatives), E106 (integrals), E107 (contractions), E108 (floor/round).
2. Floating point: M102 (Horner), then M103, M104, M105.
3. Iteration: M106, M107, M108, M109.
4. Approximation: M110, M111, M112.
5. Quadrature and interpolation: M113, M114, M115, M116.
6. Recurrences and ODE methods: M117, M118, M119, M122, M123.
7. Conditioning and nodes: M120, M121, M124, M125.

**Hard problems**, each after the mediums it builds on:
- H062 after M106; H064 after M109
- H065 and H066 after M111
- H067 and H068 after M113/M116
- H069 after M104
- H070 and H071 after M120/M121
- H072 after M119; H073 after M118
- H063, H074 and H075 last

## Quantum computing and information (E109–E114, topic 08)

This area turns finite-dimensional quantum mechanics into Lean. It works in two layers. Mathlib gives raw linear algebra: gates as `Matrix n n ℂ`, states as `n → ℂ`, Kronecker products, `unitaryGroup` and `NormedSpace.exp`. physlib's QuantumInfo gives bundled objects that carry their invariants: `Ket`, `MState`, `𝐔[d]`, `POVM`, `CPTPMap`, `Sᵥₙ` and `TrDistance`. Prerequisites are the core tactics and rewriting (E001-E033) plus the Mathlib automation and casts problems (E034-E045: `ring`, `linarith`, `norm_num`, `field_simp`, `push_cast`/`exact_mod_cast`). Finset sums from E042 and complex numbers help. The easy cards teach the six building blocks in order: Pauli literals (E109), the unitary group (E110), Kronecker products (E111), physlib kets and bra-kets (E112), density matrices (E113), and two-qubit indexing with CNOT (E114). Suggested medium path:
- Single-qubit gates: M126, M127, M128.
- Multi-qubit circuits: M129, M130, M132, M131.
- Bundled states: M133, M134, M137, M136.
- Measurement, reduced states and entropy: M135, M138, M139.
- No-go theorems and Bell tests: M140, M141, M142, M143.
- Channels and distances: M144, M145, M146, M147.
- Error correction and the PPT criterion: M148, M149.

The hard problems build on these:
- State geometry and entanglement: H076, H078.
- Inner-product arguments: H079, H080, H077, H081 (H081 reuses M142's identity and H077's Cauchy-Schwarz).
- Algorithms and Fourier sums: H083, H084, H085, H086.
- Gate synthesis and dynamics: H087, H088.
- Trace distance under partial trace: H082, which follows M147.

## Condensed matter and statistical mechanics (E115–E121, topic 09)

This area covers equilibrium statistical mechanics and simple lattice models.

**Statistical mechanics (physlib).** Most problems use physlib's `CanonicalEnsemble`: partition function, Boltzmann probabilities, mean energy, free energy, entropy and heat capacity. They use two interfaces:
- the Temperature-based one: `T.β`, `kB`, `partitionFunction_of_fintype`, `twoState`, `nsmul`, `+`;
- the β-real one, with kB = 1: `mathematicalPartitionFunctionBetaReal`, `probabilityBetaReal`, `meanEnergyBetaReal`.

**Tight-binding chain (physlib).** `CondensedMatter.TightBindingChain` covers bands, Hermiticity, Bloch states and the spectrum.

**Plain Mathlib.** The Ising chains and rings use `Bool` spins, `Fin.cons`/`Fin.snoc` reindexing and transfer matrices. The Hubbard dimer uses `Matrix`, `*ᵥ` and `⬝ᵥ`. The combinatorics of microstates uses `card_nbij'`, `powersetCard` and stars and bars.

**Prerequisites.**
- The Mathlib tactic layer: E034–E045 (`ring`, `linarith`, `positivity`, `gcongr`, `field_simp`) and `Finset` sums (E042).
- The matrix literals from E109/M097.
- The real-analysis, calculus and limit material from the earlier analysis and probability areas (`HasDerivAt`, `Tendsto`, integrals; e.g. M091–M099). The hard problems use all of these heavily.

**Suggested path.**
1. Easy warm-ups: E115 (Temperature/β), E116–E117 (Z), E120 (heat capacity), E118 (Ising bond), E119 and E121 (tight-binding).
2. The β-real core: M150 → M151 → M152 → M153 → M154. Then the Temperature API: M155, M157, M161, M173.
3. Limits and derivatives: M156, M160, M162.
4. Entropy and counting: M158, M159, M163.
5. Ising: M164 → M165 → M166.
6. Tight-binding: M167 → M170 → M168 → M169 → M171. Then the Hubbard dimer, M172.
7. Hard, thermodynamics: H089 (dU/db = −Var), H090 (Gibbs variational principle), H091 (log Z convex), H092 (third law), H093 (equipartition), H094 (Planck oscillator).
8. Hard, Ising: H095 → H096 → H097 → H102, plus H098 (Curie–Weiss).
9. Hard, tight-binding: H099 → H100, plus H101 (Hubbard ground state).

## Physics with PhysLean (E122–E127, topic 10)

This area proves textbook physics facts against the real definitions in physlib (formerly PhysLean), which sits on top of Mathlib v4.32.0. Each problem imports a single physlib module rather than `import Mathlib`. It covers six strands. Special relativity: `Lorentz.Vector`, `⟪·,·⟫ₘ`, proper time, causal character, the Lorentz group, boosts and `γ`, orthochronous maps and the twin paradox. Vector calculus on `Space`: `∂[i]`, grad, div, curl, Laplacian and the cross product. Classical mechanics on `Time`: the harmonic oscillator, its explicit trajectory, energy, the damped oscillator and plane waves. Electromagnetism from potentials. The quantum harmonic oscillator, with `ℏ`, its eigenvalues, the ground state and Hermite polynomials. Units and dimensions (`WithDim`, `scaleUnit`), and Standard Model anomaly cancellation (`SMνCharges`, `PlusU1`). Prerequisites from earlier IDs are field_simp, push_cast, nlinarith and linear_combination (E034–E045, M066–M072), Finset sums (E042), Real.sqrt (E035–E045), Mathlib derivatives and limits (M107–M108, H089) and matrix and inner-product algebra (E110, H101). A suggested path: E122, E123, E124, E127, E125, E126 to learn the API surface. Then the relativity medium problems M174–M180, followed by M181–M184 (vector calculus), M185 and M192 (oscillator), M186 (EM), M187 (Hermite), M188–M189 (units) and M190–M191 (anomalies). After that come the hard problems by strand: H103–H105 and H107–H108 for Lorentz, H106, H109 and H110 for vector calculus and waves, H111–H113 for the oscillator, H114 for the QHO and H115 for anomalies.

## v3 topics 11–28: per-problem plan

From the v3 catalog (`plan/catalog/lean.md`, BUILD_SPEC §5 B2). Status: `-` planned, `S` stub+solution
written, `G` guide and cheatsheet written, `OK` everything in BUILD_SPEC §12 passes.

### 02_verified_programs (additions)

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M410 | LEB128 varint codec | fun_induction on a well-founded def and on a decoder (with `generalizing x n`), UInt8 ↔ Nat (UInt8.lt_iff_toNat_lt, UInt8.toNat_lt), Nat div/mod with omega, List.take_succ_cons, Option injection | R31 | OK |
| H236 | Quicksort with an accumulator | generalizing over an accumulator, fun_induction on a function that calls itself inside its own argument, List.Perm chains (perm_middle, append_left, append_right), List.pairwise_cons, a bound moved through a permutation (Perm.mem_iff), List.Perm.eq_of_pairwise | R21 | OK |
| H237 | Heapsort on an array | Array.swapIfInBounds and Array.swap_perm, a read-after-swap equation for `a[k]!`, fun_induction on a well-founded def, an invariant with one hole in it, index arithmetic with (j - 1) / 2 in omega, strong induction up the tree, List.pairwise_iff_getElem | R22 | OK |
| H238 | Edit distance with an optimal script | inductive relation as a spec, induction on a derivation, a recurrence as the meaning of a table, rows as lists and cells as `T[i]![j]!`, List.drop bookkeeping, fun_induction on a two-list function, min with omega | R25 | OK |
| H239 | BFS computes shortest distances | a queue loop with fuel, a termination count (queue length + number of unset cells), Array.countP and countP_set, an invariant structure, List.Pairwise on the queue's distances, induction on walks | R26 | OK |
| H240 | Dijkstra on a weight matrix | Option Nat as distances with ∞, Vector over Fin n (Vector.ofFn, getElem_ofFn, getElem_set), a minimum scan, a greedy invariant, List.erase on a Nodup list, induction on paths | R27 | OK |
| H241 | Union-find with ranks and path compression | a ghost function in a representation predicate, fuel justified by a pigeonhole argument, induction with a list of visited nodes, a read-after-write equation for `set!`, an existential ghost update, case analysis on ranks | R28 | OK |

### 07_numerical_analysis (additions)

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M408 | Symplectic maps preserve area | `Matrix (Fin 2) (Fin 2) ℝ`, `!![a, b; c, d]`, `Matrix.det_fin_two_of`, `Matrix.mulVec`, `ring` |  | OK |
| M409 | Leapfrog is time-reversible | `Prod.ext`, `funext`, `simp`, `ring` |  | OK |

### 11_formal_languages_and_compilers

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E128 | Running a DFA on a word | DFA structure (step/start/accept), DFA.accepts, DFA.mem_accepts, DFA.eval, DFA.evalFrom = List.foldl, simp / rfl unfolding |  | OK |
| E129 | A regular expression matches a word | RegularExpression constructors and `*` (comp), matches'_mul / matches'_star / matches'_char, Language `*` and `∗` (open Computability), Language.append_mem_mul, Language.join_mem_kstar with L := [[b],[b]], singleton-language membership by rfl |  | OK |
| E130 | A two-step context-free derivation | ContextFreeGrammar, ContextFreeRule, Symbol.terminal/nonterminal, mem_language_iff, Produces, Derives.trans_produces, Produces.single, ContextFreeRule.Rewrites.head / .cons, Finset membership by simp |  | OK |
| M193 | A DFA that computes a binary number mod 3 | DFA state invariant `(mod3.eval w).val = val w % 3`, DFA.eval_append_singleton with List.reverseRecOn (or induction generalizing start state and accumulator), List.foldl_append, Nat.add_mod / Nat.mul_mod, Fin.ext, Set.ext |  | OK |
| M194 | An NFA guesses the second-from-last symbol | NFA α σ with Set-valued step, NFA.evalFrom / NFA.eval, NFA.stepSet, NFA.mem_stepSet, NFA.eval_append_singleton, NFA.mem_accepts, List.reverseRecOn, case analysis on the last two symbols |  | OK |
| M195 | Union of two ε-NFAs | εNFA, εNFA.IsPath (induction on paths), εNFA.mem_accepts_iff_exists_path, List.reduceOption, Set.image / Set.mem_image, Language.mem_add, Sum injectivity |  | OK |
| M196 | Quotienting a DFA by a congruence preserves its language | Setoid, Quotient, Quotient.map, Quotient.mk, Quotient.sound / Quotient.exact, DFA.evalFrom_cons, DFA.mem_acceptsFrom, DFA.acceptsFrom, Set.ext |  | OK |
| M197 | Equal counts is not regular (Myhill–Nerode) | Language.isRegular_iff_finite_range_leftQuotient, Language.leftQuotient, Language.mem_leftQuotient, injectivity of n ↦ leftQuotient (replicate n .a) with witness replicate n .b, Set.infinite_range_of_injective, Set.Infinite.mono, List.count_append, List.count_replicate |  | OK |
| M198 | Reversing a regular expression | structural induction on Mathlib RegularExpression (zero/epsilon/char/plus/comp/star), matches'_* lemmas, Language.reverse_mul (anti-homomorphism) / reverse_add / reverse_kstar / reverse_one / reverse_zero, Language.ext with mem_reverse for the char case |  | OK |
| M199 | Deciding whether a regular expression matches nothing | induction on RegularExpression, Language.mem_mul, Language.notMem_zero, Language.nil_mem_kstar, Language.ext, Bool.and_eq_true / Bool.or_eq_true, a hand-proved lemma `l * m = 0 ↔ l = 0 ∨ m = 0` |  | OK |
| M200 | Chomsky-normal-form derivations are Mathlib derivations | induction on an inductive predicate, ContextFreeGrammar.Produces / Derives, Rewrites.head, Produces.single, Derives.trans, Derives.append_left / append_right, List.mem_toFinset, List.mem_map, List.map_append |  | OK |
| M201 | A recursive-descent parser for prefix notation | Option bind in do-notation, fuel argument, induction on Expr generalizing fuel and suffix, induction on fuel for soundness, List.append_assoc, length bounds `(print e).length ≤ fuel` |  | OK |
| M202 | Constant propagation through straight-line code | generalising to an environment invariant `Agree env s := ∀ x n, env x = some n → s x = n`, an evaluation lemma for simpA under Agree, `split` on match results, funext, induction on the program generalizing env and s |  | OK |
| M203 | Dead-code elimination, and why one pass is not enough | agreement-on-live-variables generalisation (two states agreeing on live p L, one running dce p L and the other p), update lemmas, if-splitting on list membership, a concrete witness by decide |  | OK |
| M204 | Peephole optimisation of stack code is a refinement | fun_induction on peep, case analysis on the stack shape, Option reasoning, Int.add_zero / Int.mul_one, a decide witness ([.push 0, .add] on an empty stack) |  | OK |
| H116 | Moore's partition refinement computes state equivalence | recursive Prop-valued relation definitions, induction on k generalizing s t, DFA.evalFrom_cons, DFA.mem_acceptsFrom, Set.ext, funext/propext on relations, the Pi.finite instance (Finite (σ → σ → Prop)), Finite.exists_ne_map_eq_of_infinite |  | OK |
| H117 | Thompson's construction: regex to ε-NFA | dependent types computed by recursion on syntax, haveI for Finite instances from IHs, εNFA.IsPath induction and εNFA.isPath_append, εNFA.mem_accepts_iff_exists_path, List.reduceOption_append / _cons_of_some / _cons_of_none, Language.mem_mul, Sum image reasoning, structural induction on RegularExpression |  | OK |
| H118 | The Kleene-star gadget for ε-NFAs | εNFA.IsPath induction from an arbitrary start state, εNFA.isPath_append, εNFA.mem_accepts_iff_exists_path, List.reduceOption lemmas, Language.mem_kstar / join_mem_kstar / nil_mem_kstar, List.flatten, Option case analysis, induction on the list of words in a star |  | OK |
| H119 | aⁿbⁿ is not regular (pumping lemma) | unfolding Language.IsRegular to a DFA with Fintype states, DFA.pumping_lemma, Language.mem_mul and Language.mem_kstar (membership of the pumped word), List.append_inj, List.take / List.IsPrefix of replicate, List.eq_replicate_iff, List.count_append, List.count_replicate, omega |  | OK |
| H120 | The grammar S → aSb \| ε generates exactly aⁿbⁿ | Derives as Relation.ReflTransGen (tail induction, Derives.eq_or_tail), ContextFreeRule.rewrites_iff, Produces, Derives.append_left / append_right, List.append_eq_append_iff, List.map_append / List.map_replicate, List.map_injective_iff (Symbol.terminal is injective), counting nonterminals in a sentential form |  | OK |
| H121 | The CYK table is correct | dynamic programming specified by structural recursion on the row bound, induction on n, List.any_eq_true and List.mem_range, Bool/beq reasoning, List.take/drop arithmetic (List.take_append_drop, List.drop_drop, List.take_take), Gen inversion, omega for index bounds |  | OK |
| H122 | Constant propagation for IMP with loops | induction on a big-step derivation generalizing the env, frame lemma for unassigned variables, idempotence of kill (funext), join soundness, evaluation lemmas for simpA/simpB under Agree, update lemmas |  | OK |
| H123 | Register allocation by interference-graph coloring | simulation invariant across a variable renaming, agreement on live variables, list filter/map membership (List.mem_filter, List.mem_map), update lemmas, induction on the program generalizing both states, decide for the concrete coloring |  | OK |
| M411 | UTF-8: the decoder accepts only shortest forms | `repeat' split at h` on nested `if`/`match`, `all_goals`, `Option.some.injEq` / `Prod.mk.injEq`, `if_pos`/`if_neg` with `by omega` side goals, `UInt8.toNat_inj` and `UInt8.toNat_ofNat'` (bytes to `Nat`), `omega` with `/` and `%` by literals | R30 | OK |

### 12_computer_architecture_and_memory_models

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E131 | Full adder cell | Bool.toNat, ^^, Bool.atLeastTwo, exhaustive case split (cases <;> cases <;> cases <;> rfl, decide +revert) |  | OK |
| E132 | Register file with hardwired x0 | Function.update, Function.update_self, Function.update_of_ne, if_pos/if_neg (rw [wr, if_neg h]) |  | OK |
| E133 | Running the tiny ISA: XOR swap and aliasing | symbolic execution of run/istep/exec by simp, Function.update_apply with register disequalities, BitVec.xor_assoc/xor_self/xor_zero |  | OK |
| E134 | An SC interleaving witness | Relation.ReflTransGen, .refl/.tail (or .head/.single), anonymous-constructor witness, rfl for the guards |  | OK |
| M205 | Ripple-carry adder equals BitVec + | BitVec.carry / carry_succ / carry_zero, induction on the bit index, BitVec.eq_of_getLsbD_eq, getLsbD_ofFnLE (Batteries), getLsbD_add, Bool.xor_assoc |  | OK |
| M206 | Carry-lookahead closed form | ∃/∀ over bounded Nat ranges, induction on i with carry_succ, Bool.atLeastTwo case analysis, Nat.lt_succ_iff_lt_or_eq, omega for the index bookkeeping |  | OK |
| M207 | x0 stays zero on every run | induction generalizing s, match on prog[pc]?, cases on Instr including the beq if, wr lemmas (register_file_x0), Function.update_of_ne with Ne.symm |  | OK |
| M208 | A countdown loop terminates and multiplies | loop invariant over machine states, run_add composition, a one-iteration lemma (4 steps), induction on the trip count, BitVec decrement via 0xFF (toNat + omega), ring on BitVec |  | OK |
| M209 | A reorder buffer commits in program order | rule induction on ReflTransGen, List.map over a modified list (map_map, fst unchanged), List.range_succ, List.range_eq_range' + List.range'_eq_append_iff, witness chain |  | OK |
| M210 | A write-back cache refines flat memory | abstraction-function refinement (view), the invariant needed for silent clean evictions, Function.update, funext, div/mod address arithmetic with omega |  | OK |
| M211 | Directory MSI keeps a single writer | invariant strengthening (directory agrees with caches), rule induction, if-then-else on Fin n functions, Option case analysis |  | OK |
| M212 | Store buffering: forbidden under SC, allowed under TSO | inductive invariant strengthening (pc facts plus the final disjunction), rule induction on ReflTransGen with cases on the step, TSO store-buffer semantics, witness chain |  | OK |
| M213 | Message passing: forbidden under TSO, allowed under PSO | invariant over store-buffer contents (the buffer is the right suffix of [(x,1),(y,1)] for pc0 and the drained count), memory monotonicity (mem y = 1 → mem x = 1), List cases on the buffer, contrasting witness chain |  | OK |
| M214 | Store-to-load forwarding is invisible to one thread | List foldl/reverse/find? reasoning (foldl_cons, reverse_cons, find?_append), induction on buf generalizing mem, abstraction function with stuttering (a drain maps to zero SC steps), ReflTransGen.tail in the simulation |  | OK |
| H124 | Burch-Dill flushing for a 2-stage pipeline with branch squash | Burch-Dill flush abstraction, stuttering refinement (k ∈ {0,1}), pipeline invariant relating latch pc to fetch pc, Option/beq case splits, Function.iterate |  | OK |
| H125 | Parallel-prefix (Sklansky) carry network | well-founded recursion and its functional induction (sk.induct, or strong induction on length), associativity, a scan-append lemma, List.getD/getElem with map/range, BitVec.carry_succ |  | OK |
| H126 | Sequential shift-add multiplier | loop invariant acc + a * b = x * y on a sequential circuit, lsb decomposition b = 2*(b >>> 1) + lsb via toNat, shiftLeft as multiplication by 2, iterated shifts (shiftRight_add), ushiftRight_eq_zero, ring on BitVec |  | OK |
| H127 | 3-stage pipeline with forwarding refines the ISA | Burch-Dill with an invariant, bypass/forwarding correctness, the x0 guard in the forwarding condition, Option/product case splits, Function.iterate induction, a concrete counterexample |  | OK |
| H128 | Out-of-order completion with in-order commit is correct | refinement against a fold-defined reference, an invariant with indexed list facts, youngest-writer lookup via reverse/find?, List.set/take/drop/getElem? lemmas, rule induction |  | OK |
| H129 | Snooping MSI coherence refines an atomic memory | labeled transition systems and trace inclusion, forward simulation with an abstraction value, SWMR plus the data-value invariant, Fin n function updates, case split on the owner |  | OK |
| H130 | Fence before every load makes TSO sequentially consistent | lagging-PC forward simulation (SC pc = TSO pc − \|buf\|), buffer-window invariant (buffered entries are exactly the store instructions just before pc), stuttering simulation, rule induction, List drop/take/getElem? reasoning |  | OK |

### 13_distributed_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E135 | Majority quorums intersect | Finset (Fin n) as a quorum, Finset.card, Finset.inter_nonempty_of_card_lt_card_add_card, Finset.subset_univ, Fintype.card_fin, omega |  | OK |
| E136 | Happens-before through a message | Relation.TransGen (single, head), constructors of an inductive step relation, the frozen Exec structure |  | OK |
| E137 | G-counter merge keeps every increment | Pi lattice ⊔, Pi.sup_apply, le_sup_left, Finset.sum_le_sum |  | OK |
| E138 | A lock server: an inductive invariant over reachable states | Reachable via Relation.ReflTransGen, induction on reachability, cases on Next, Function.update_apply |  | OK |
| M215 | Read/write quorums: R + W > N, and it is tight | Finset.inter_nonempty_of_card_lt_card_add_card, Finset.univ.filter on Fin.val, Fin.card_filter_val_lt, Finset.card_compl, disjoint_compl_right |  | OK |
| M216 | Lamport clocks: the clock condition and its failed converse | TransGen induction, cases on Step, max/omega, a process-preservation invariant to refute HB, building a concrete Exec |  | OK |
| M217 | Consistent cuts form a lattice | TransGen induction, local-step downward closure via omega, Pi.sup_apply / Pi.inf_apply, lt_max_iff / lt_min_iff |  | OK |
| M218 | State-based CRDTs: any merge pattern converges | induction on an inductive tree, least-upper-bound characterization (sup_le_iff), le_antisymm |  | OK |
| M219 | PN-counter: the full merge is exact, a single replica is not | invented invariant (knowledge bounds and exact own slot), ReflTransGen induction, Finset.sup over replicas, Finset.sup_le / Finset.le_sup, funext, push_cast to ℤ, a concrete two-step execution |  | OK |
| M220 | OR-set: fresh tags make a concurrent add win | invented freshness invariant over ReflTransGen, Function.update over Fin 3, Finset.mem_union / mem_insert / mem_filter |  | OK |
| M221 | Two-phase commit is atomic | inductive Next with named guards, ReflTransGen induction, inventing an inductive invariant, Function.update_apply |  | OK |
| M222 | A regular register history that is not linearizable | List.Perm, List.mem_permutations, unfolding List.permutations with simp, rcases over the 6 orders, List.Pairwise, Bool-valued sequential spec |  | OK |
| M223 | Fair token ring: every node gets the token infinitely often | ∀t ∃t'≥t liveness shape, Nat.find for the first move after t, Nat.find_min, induction showing the holder is constant before it, Fin 3 arithmetic by decide, chaining a leads-to step twice |  | OK |
| M224 | Fair gossip makes CRDT replicas converge | monotonicity along the trace (Nat.le_induction), an upper-bound invariant, choose, Finset.sup of the chosen times as T, Finset.sup_le / Finset.le_sup, le_antisymm |  | OK |
| M225 | Consistent hashing: a join moves keys only to the new node | Finset.exists_min_image, injectivity of q ↦ (q + m - p) % m on [0,m) (case split q ≥ p, Nat.mod_eq_of_lt), Finset.mem_insert case split, le_antisymm, lt_of_le_of_ne |  | OK |
| H131 | Vector clocks characterize happens-before | Pi.lt_def / Pi.le_def, Pi.single_apply, TransGen induction, Nat.strong_induction_on on X.time, witness lemma, strict monotonicity of a clock component along a process |  | OK |
| H132 | Chandy-Lamport snapshots are consistent | FIFO channels as lists, Function.update on a doubly indexed channel map, list-shape invariants (xs ++ marker :: ys), ReflTransGen induction, case analysis per action and per channel |  | OK |
| H133 | Paxos voting: chosen values agree | majority quorum intersection, stability of a predicate under all actions, invariant (VotesSafe ∧ OneValuePerBallot), ReflTransGen induction, trichotomy on ballots |  | OK |
| H134 | Paxos: the phase-1 max-vote rule proposes safe values | the phase-1 lemma (ShowsSafe → SafeAt) by trichotomy c < k / c = k / k < c < b, SafeAt stability, an invariant linking votes to proposals to SafeAt, quorum intersection |  | OK |
| H135 | A single-server register is linearizable | ghost linearization log in an existential invariant, List.Perm, List.Pairwise for real-time order, sequential legality of an appended log, Function.update over clients, List.finRange / filterMap |  | OK |
| H136 | Token-ring mutual exclusion is starvation-free | weak fairness as a trace hypothesis, stable predicates, Nat.find for the first change, Fin n ring iteration with ℕ casts (open Fin.NatCast), proof by contradiction over infinite traces |  | OK |

### 14_networks

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E139 | A run through a lossy channel | Relation.ReflTransGen, ReflTransGen.single/.tail/.head, constructors of an inductive step relation, record update syntax |  | OK |
| E140 | A distance-vector round never beats a neighbour's offer | ℕ∞ (ENat) costs with ⊤, Finset.inf, Finset.inf_le, if_neg |  | OK |
| E141 | NetKAT: a write followed by its own test | Set-valued policy semantics, funext + Set.ext, Set.mem_iUnion₂ / biUnion over a singleton, Function.update_self |  | OK |
| E142 | The geometric queue-length law sums to one | HasSum, hasSum_geometric_of_lt_one, HasSum.mul_left, mul_inv_cancel₀ |  | OK |
| M226 | Stop-and-wait with sequence numbers survives any channel | induction on ReflTransGen, cases on the step relation, strengthening to an inductive invariant, List.IsPrefix / prefix_iff_eq_take / take_add_one |  | OK |
| M227 | The alternating-bit protocol fails over a reordering channel | existential witness traces, ReflTransGen.head chains with inferred intermediate states, decide for list membership and prefix |  | OK |
| M228 | Stop-and-wait delivers everything under bounded loss | liveness as progress under bounded fairness, round counters, safety invariant out = take i ∨ out = take (i+1), monotonicity of i, induction on n |  | OK |
| M229 | Next hops chosen on shortest paths cannot loop | Function.iterate (f^[k]) and iterate_succ_apply', a decreasing potential D(nh^[k] v) + k ≤ D v, induction on k |  | OK |
| M230 | Updating routes destination-first keeps every packet delivered | two-phase delivery argument, strong induction (Nat.strong_induction_on) on a rank, composing iterates (Function.iterate_add_apply), counterexample by an invariant on iterates |  | OK |
| M231 | Count to infinity, and poisoned reverse | ℕ∞ arithmetic (WithTop.add_ne_top, gcongr, push_cast), Finset.inf over Fin 3 (Fin.univ_succ, Finset.inf_insert), Function.iterate_succ_apply', Function.iterate_add_apply, Function.iterate_fixed |  | OK |
| M232 | A NetKAT-style equational theory is sound | rule induction on an inductive equivalence, Set.ext under ⋃, Function.update_comm / update_of_ne, building a derivation from axioms (Eqv.trans chains) |  | OK |
| M233 | Multi-hop forwarding with NetKAT star | Kleene star as a union of iterates, Set.mem_iUnion, induction over Function.iterate, invariant-based (safety) reasoning via star_induct, concrete reachability witnesses |  | OK |
| M234 | A token-bucket shaper's output conforms to (b, r) | recursively defined device state, ℕ subtraction under a ≤ hypothesis, Finset.sum_Ico_succ_top, Nat.le_induction with an accumulated invariant |  | OK |
| M235 | Backlog and delay bounds for a rate-latency server | ∃-form service curves, ℕ→ℝ casts (Nat.cast_sub, push_cast), case split on max, le_div_iff₀ / division bounds, monotone arrivals |  | OK |
| M236 | Lindley's recursion and Reich's backlog formula | Finset.sup' over range, Finset.le_sup' / sup'_le, Finset.sum_Ico_succ_top, le_antisymm induction over ℤ |  | OK |
| M237 | Little's law on a finite sample path | card as a sum of indicators (Finset.card_eq_sum_ones, sum_boole or card_filter), Finset.sum_comm, counting a filtered range as Ico (Nat.card_Ico) |  | OK |
| M238 | M/M/1: the chance that k or more packets are waiting is ρ^k | ProbabilityTheory.geometricMeasure, Measure.real of a set, MeasureTheory.measureReal_compl, MeasureTheory.sum_measureReal_singleton, geometricMeasure_real_singleton, geom_sum_mul, unitInterval coercion |  | OK |
| H137 | Alternating-bit protocol over lossy FIFO channels | inventing an inductive invariant, List.Pairwise as 'bits change at most once', Pairwise.sublist and pairwise_append, List.take/IsPrefix, a case split on rb = sb, induction on ReflTransGen |  | OK |
| H138 | Bellman–Ford distance vectors converge in n − 1 rounds | induction on rounds with Finset.inf_le / exists_mem_eq_inf, ℕ∞ addition, list surgery to cut a cycle (nodup_iff_sublist, cons_sublist_iff, append_of_mem), pigeonhole List.Nodup.length_le_card, strong induction on route length |  | OK |
| H139 | Compiling conditional forwarding to a first-match flow table | writing a compiler def, firstMatch over append (Option.or), guarding rules by prepending a test to every pattern, structural induction on policies, Decidable instance for a ∀-pattern |  | OK |
| H140 | Network calculus: tandem servers pay the burst only once | min-plus convolution as Finset.inf', Finset.inf'_le / le_inf', composing ∃-form service guarantees, ℕ-subtraction reindexing (t − s₁) − (s₂ − s₁) = t − s₂, max-of-sums inequalities, reuse of a single-node bound |  | OK |
| H141 | M/M/1 has a stationary law iff λ < μ, and it is geometric | deriving cut equations from global balance by induction, closed form by induction, HasSum.unique, hasSum_geometric_of_lt_one.mul_left, non-summability via Summable.tendsto_atTop_zero, case split on π 0 = 0 |  | OK |
| H142 | AIMD congestion control converges to fairness | an iterated state machine over ℝ × ℝ, invariants (nonnegativity, the difference evolves as δ or βδ), bounded-window liveness (a congestion event within N cycles), tendsto_pow_atTop_nhds_zero_of_lt_one, squeeze_zero / Metric.tendsto_atTop |  | OK |

### 15_databases

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E143 | Cascaded selections merge into one | inductive RA : ℕ → Type, evalSet, Set.ext, simp with Bool.and_eq_true, tauto |  | OK |
| E144 | Selection over UNION ALL keeps multiplicities | Multiset, Multiset.count, Multiset.filter, + as UNION ALL, Multiset.filter_add, Multiset.count_add, Multiset.count_filter |  | OK |
| E145 | WHERE x = NULL returns nothing | inductive TV, Option as NULL, List.filter, List.filter_eq_nil_iff, cases on Option |  | OK |
| E146 | Trivial functional dependencies hold | Agree, SatFD, Finset subset, intro |  | OK |
| E147 | A serialization order rules out 2-cycles | structure Op, Conflict, Edge (recursive precedence graph), SerializableBy, omega |  | OK |
| M239 | A peephole optimizer for relational algebra is sound | induction on an indexed inductive family, helper lemmas mkSel_sound/mkProj_sound by cases on the subquery, Set.ext, Set.image_image, Bool.and_eq_true |  | OK |
| M240 | What transfers from set semantics to bag semantics | induction on RA under a shape hypothesis, Multiset.mem_filter/mem_map/mem_bind/mem_add, Multiset.mem_sub, Multiset.ext with count_filter, concrete counterexamples closed by decide |  | OK |
| M241 | Bag join is commutative up to column order | Multiset.bind_bind, Multiset.bind_singleton, Multiset.map_bind, finAddFlip, Fin.addCases, finAddFlip_apply_castAdd/natAdd, funext |  | OK |
| M242 | NOT IN with a NULL in the subquery returns no rows | induction on the subquery list, three-valued OR absorbing unk, List.filter_eq_nil_iff, case analysis on TV |  | OK |
| M243 | Three-valued logic collapses to Boolean logic without NULLs | structural induction on a condition language, Option cases, TV case analysis, a concrete witness |  | OK |
| M244 | Datalog transitive closure is the least fixed point | OrderHom.lfp, OrderHom.lfp_le (prefixed point), OrderHom.map_lfp, Relation.TransGen.head_induction_on, le_antisymm |  | OK |
| M245 | Conjunctive-query containment via homomorphisms (Chandra–Merlin) | canonical (frozen) database, valuation composition, quantification over V : Type, deciding containment by searching homomorphisms with decide |  | OK |
| M246 | Armstrong's axioms: soundness and derived rules | rule induction on an inductive derivation, building derivation trees from augment + trans, Finset.union_comm/union_self rewriting inside derivations |  | OK |
| M247 | Heath's theorem: lossless two-way decomposition | Set.ext, funext with a case split on a ∈ X ∪ Y, chaining Agree equalities, a concrete spurious tuple |  | OK |
| M248 | Conflict-equivalent schedules have the same precedence graph | Relation.ReflTransGen induction, induction on the prefix list, Edge over append, Conflict symmetry |  | OK |
| M249 | A serial schedule is serializable in its own order | List.flatMap, List.idxOf, List.Nodup, Edge over append (helper lemma), induction on ord |  | OK |
| H143 | A selection-pushdown pass is sound under bag semantics | deep embedding with index arithmetic (Fin (n+m) → Fin n), Option do-notation reasoning, Multiset.filter_bind/filter_map/filter_add/filter_sub, induction on indexed families |  | OK |
| H144 | Semi-naive Datalog evaluation equals naive evaluation | Function.iterate, increasing chains, distributivity of a linear rule over ∪, a strengthened invariant (stage and delta together), Set.mem_iUnion, OrderHom.lfp |  | OK |
| H145 | The attribute-closure algorithm is sound and complete | Function.iterate, Finset.biUnion, a cardinality argument for stabilisation (Finset.card_le_univ, Finset.eq_of_subset_of_card_le), the two-tuple Armstrong relation, semantic FD reasoning |  | OK |
| H146 | BCNF-style decomposition trees are lossless | cylinders as projections, generalised Heath lemma, induction on a decomposition tree generalizing the schema, ⋂ over a list (Set.mem_iInter₂, List.mem_append) |  | OK |
| H147 | Conflict-serializable iff the precedence graph is acyclic | TransGen induction, topological ranking by counting ancestors (Finset.filter, Finset.card_lt_card), tie-breaking with Fintype.equivFin, injectivity via div/mod, classical decidability |  | OK |
| H148 | Strict two-phase locking: serializable and cascadeless | spec-level lock-table state machine over event positions, case split on lock-acquisition order, Nat.find for commit positions, injective tie-breaking, getElem? reasoning |  | OK |
| M412 | B+-tree search agrees with the flattened leaves | nested inductive type, a `mutual … end` pair of theorems with structural recursion, `match` on two lists, `Or.resolve_left` / `Or.resolve_right`, `List.mem_append`, `Option.eq_none_iff_forall_ne_some`, a `decide` witness | R40 | OK |

### 16_security

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E148 | Security labels and low-equivalence | security lattice as an inductive, case analysis on labels, Equivalence structure (refl/symm/trans) |  | OK |
| E149 | One-time pad decrypts | BitVec xor, rw with BitVec.xor_assoc / xor_self / xor_zero |  | OK |
| E150 | Diffie-Hellman key agreement | ZMod p, pow_mul, mul_comm, unfolding defs |  | OK |
| M250 | Noninterference for expressions and assignment | structural induction on Expr, join_eq_low inversion, memory update by if-then-else, pointwise reasoning |  | OK |
| M251 | Implicit flows and the pc label | noninterference as a 2-run property, explicit counterexample memories, confinement lemma for high-pc code, induction on commands generalizing pc |  | OK |
| M252 | Bell-LaPadula: no read up, no write down | state-machine invariant over an inductive Reach, cases on operations, split on if, List.mem_filter / mem_cons, le_trans |  | OK |
| M253 | Constant-time byte comparison | cycle counters as Nat, induction generalizing an accumulator, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, decide on a concrete witness |  | OK |
| M254 | A stack-height verifier for straight-line bytecode | induction generalizing the stack, split at on if/match, Option.bind reasoning, per-instruction case analysis |  | OK |
| M255 | Landlock layers only restrict | List.any/all with Bool reflection, List.isPrefixOf_iff_prefix, IsPrefix.trans, List.Perm.all_eq |  | OK |
| M256 | Seccomp filters: when rule order matters | induction on List.Perm (nil/cons/swap/trans), a membership-based conflict-freedom predicate transported along Perm, decide on concrete rules |  | OK |
| M257 | Jailed path resolution cannot escape | List.foldl with a generalized stack invariant, reverse/append lemmas, IsPrefix, decide counterexample |  | OK |
| M258 | One-time pad perfect secrecy | PMF.ext, PMF.map_apply, tsum_eq_single, uniformOfFintype_apply, group cancellation |  | OK |
| M259 | Reusing a pad leaks the message difference | PMF.map_comp, PMF.map_const, funext to a constant function, congrArg on PMF.map, PMF.pure separation by evaluation, exists_ne |  | OK |
| M260 | Perfect secrecy means every adversary guesses at chance | PMF.bind_comm, PMF.bind_const, rewriting under binders, Bool case analysis on a coin, ℝ≥0∞ value of a uniform Bool |  | OK |
| M261 | A one-time MAC from a pairwise-independent hash | ExistsUnique with an explicit witness, field division in ZMod p, linear_combination, Finset.card_bij |  | OK |
| M262 | Merkle proofs bind the leaf | induction on the path generalizing both digests, by_cases at each level, explicit collision witnesses |  | OK |
| H149 | Noninterference for a while-language with a security type system | rule induction on big-step generalizing the second run, cases inversion, pc-label typing, confinement by rule induction, reuse of expression NI |  | OK |
| H150 | Constant-time programs have secret-independent timing | big-step with leakage outputs, rule induction generalizing the second run, cost as a function of the trace, concrete counterexample |  | OK |
| H151 | A typed bytecode verifier: verified programs never get stuck | well-typedness invariant w.r.t. annotations, progress plus preservation for a small-step machine, induction on Reach, Bool-to-Prop extraction from List.all over List.range, getElem? reasoning |  | OK |
| H152 | Jailed resolution with symlinks stays in the root | well-founded recursion on a lexicographic measure, fun_induction on the resolver, a suffix/prefix invariant on the stack, Option reasoning, induction on fuel |  | OK |
| H153 | Shannon: perfect secrecy needs as many keys as messages | PMF.support, mem_support_map_iff, support_nonempty, choose, Fintype.card_le_of_injective, injectivity from correctness |  | OK |
| H154 | DDH fails in (ZMod p)ˣ: the Legendre symbol leaks | ZMod.euler_criterion, orderOf_dvd_iff_pow_eq_one, pow_mul, parity (Nat.even_mul, p = 2k+1), cancellation in ℕ |  | OK |
| H155 | Schnorr identification: special soundness extracts the key | exponents mod the group order (pow_mod_card), ZMod.val casts, pow_add/pow_mul through val, mul_right_cancel, field inverse in ZMod q |  | OK |

### 17_ml_theory_and_llm_math

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E151 | Softmax is an order-preserving probability vector | Finset.sum_div, div_self with Finset.sum_pos + Finset.univ_nonempty, gcongr / div_le_div_of_nonneg_right + Real.exp_le_exp |  | OK |
| E152 | A bias-free ReLU layer is positively homogeneous | funext, Matrix.mulVec_smul, Pi.smul_apply, mul_max_of_nonneg; `open Matrix` for *ᵥ |  | OK |
| E153 | Dual numbers carry a derivative | DualNumber, DualNumber.eps_mul_eps, TrivSqZeroExt.ext, TrivSqZeroExt.fst_mul / snd_mul, pow_two |  | OK |
| M263 | Max-subtracted softmax and log-sum-exp | Real.exp_sub, funext, Finset.sum_div, Real.log_mul / Real.log_exp, Finset.le_sup', Finset.exists_mem_eq_sup', Finset.single_le_sum, Finset.sum_le_card_nsmul, Real.log_le_log, ℕ casts of n+1 |  | OK |
| M264 | The cross-entropy gradient is p minus one-hot | HasDerivAt.fun_sum, HasDerivAt.exp, HasDerivAt.log, HasDerivAt.sub, HasDerivAt.congr_deriv, Real.log_div, Finset.sum_sub_distrib, Finset.sum_ite_eq |  | OK |
| M265 | Forward-mode AD with dual numbers is correct | structural induction on an inductive type, TrivSqZeroExt.fst_mul / snd_mul / fst_add / snd_add / fst_inl / snd_inl, HasDerivAt.add / mul / exp / hasDerivAt_const / hasDerivAt_id, congr_deriv |  | OK |
| M266 | The descent lemma from a Lipschitz derivative | auxiliary g t = f x + f' x * (t - x) + L/2 * (t - x)^2 - f t, monotoneOn_of_deriv_nonneg on Ici x, antitoneOn_of_deriv_nonpos on Iic x, interior_Ici / interior_Iic, HasDerivAt.deriv, abs_le, nlinarith |  | OK |
| M267 | Symmetric int8 quantization error is at most s/2 | round, round_le_add_half, sub_half_lt_round, abs_sub_round, Int.cast_le / Int.cast_lt, integer bounds by omega after casting, max/min clamp lemmas, Finset.le_sup', mul/div by s |  | OK |
| M268 | Stochastic rounding is unbiased | ProbabilityTheory.bernoulliMeasure, integral_bernoulliMeasure, map_bernoulliMeasure (or integral_map with measurability), Int.fract / Int.floor_add_fract, nlinarith |  | OK |
| M269 | Interval bound propagation through one ReLU layer is sound | unfolding Matrix.mulVec / dotProduct into sums, Finset.sum_le_sum, abs_le, abs_mul, \|x j - μ j\| ≤ r j, relu monotonicity (max_le_max), Matrix.map_apply |  | OK |
| M270 | Causal attention sees only the past, and stacking preserves it | Finset.sum_filter, Finset.sum_congr with filter membership, Finset.sum_pos on a filter containing t, funext, composition of predicates |  | OK |
| M271 | Attention without positions is permutation-equivariant | Equiv.sum_comp (numerator and softmax denominator), funext, Function.comp_apply |  | OK |
| M272 | RoPE scores depend only on relative position | Complex.exp_add, Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_mul_mul_comm, push_cast, Complex.norm_exp_ofReal_mul_I, Finset.sum_congr |  | OK |
| M273 | LayerNorm: shift and scale invariance, zero mean, unit variance | Finset.sum_add_distrib, Finset.sum_const, Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum, Real.sqrt_mul_self / Real.sqrt_sq / Real.sqrt_mul', field_simp, ring |  | OK |
| M274 | Causal linear attention is a recurrent network | induction on t, Finset.sum_range_succ, Matrix.vecMul_add, Matrix.vecMul_vecMulVec (u ᵥ* vecMulVec v w = (u ⬝ᵥ v) • w), Matrix.vecMul_sum / dotProduct_sum, dotProduct_add |  | OK |
| M275 | An autoregressive model defines a distribution over sequences | induction generalizing ctx, Fin.consEquiv + Equiv.sum_comp + Fintype.sum_prod_type, List.ofFn_succ, Finset.mul_sum, helper seqProb ctx (s ++ t) = seqProb ctx s * seqProb (ctx ++ s) t |  | OK |
| M276 | Intervals on the line have VC dimension 2 | Finset.subset_insert-style case split on 0 ∈ T and 1 ∈ T with explicit intervals ([0,1], [0,0], [1,1], [1,0]), Finset.min' / max', Finset.min'_le / le_max', Finset.card_erase_of_mem, by_contra |  | OK |
| H156 | Backpropagation computes the gradient of a 2-layer MLP | HasDerivAt.fun_sum, HasDerivAt.mul, HasDerivAt.comp (chain rule through σ), HasDerivAt.pow / sub_const / div_const, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.single_mulVec, congr_deriv, Finset.mul_sum, Finset.sum_comm, Finset.sum_ite_eq |  | OK |
| H157 | Interval bounds for a deep ReLU network: sound, monotone, tight per layer | List induction generalizing the box and x, the layer soundness lemma, Finset.sum_le_sum, abs_le / abs_mul, existential witness x j = if 0 ≤ W i j then u j else l j, split_ifs, abs_of_nonneg / abs_of_neg |  | OK |
| H158 | Gradient descent on a convex smooth loss: an O(1/k) rate | real_inner_smul_left/right, norm_sub_sq_real, real_inner_self_eq_norm_sq, Finset.sum_range_succ, Finset.sum_range_sub (telescoping), induction, monotone sequence ⇒ sum ≥ k * last term, div_le_iff₀ / field_simp |  | OK |
| H159 | The perceptron makes at most R²/γ² mistakes | rule induction on an inductive Prop, inner_add_right, real_inner_smul_right, norm_add_sq_real, label² = 1 by cases, real_inner_le_norm (Cauchy–Schwarz), nlinarith on k²γ² ≤ ‖w‖² ≤ kR² |  | OK |
| H160 | PAC learning a finite hypothesis class | Measure.pi, Measure.pi_pi, Set.pi univ, prob_compl_eq_one_sub, measure_mono, measure_biUnion_finset_le, Finset.sum_le_card_nsmul, pow_le_pow_left, Real.one_sub_le_exp_neg, Real.exp_log, ENNReal.ofReal_pow / ofReal_sub / ofReal_mul / ofReal_natCast |  | OK |
| H161 | Speculative decoding samples exactly from the target model | min/max case analysis (min_def, max_def, le_total), division by zero (x / 0 = 0), Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_ite_eq', Finset.sum_eq_zero_iff_of_nonneg, min a b + max (a - b) 0 = a, abs via max/min identities, div_mul_cancel₀ |  | OK |
| H162 | KV-cache and sliding-window decoding equal causal attention | induction on T, List.range_succ, List.map_append, List.sum_range_succ, List.drop_append, List.drop_drop, List.map_drop, List.drop_range', List.range_eq_range', Finset.sum_Ico_eq_sum_range, List.ofFn_succ_last, omega on ℕ subtraction, Prod destructuring of let |  | OK |
| M413 | A BPE merge pass preserves the decoded text | `fun_induction` on a two-element pattern, `List.flatMap_cons`, `List.infix_cons_iff` (`<:+:` is 'contiguous sublist'), `List.cons_prefix_cons`, `List.foldl` with a generalized start list, `List.mem_cons_of_mem` | R32 | OK |

### 18_quantitative_finance

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E154 | Call minus put is a forward | max, le_total case split, max_eq_left/max_eq_right, le_max_left/le_max_right |  | OK |
| E155 | The risk-neutral probability of a binomial step | noncomputable def, unfold, field_simp with a ≠ 0 side fact, ring |  | OK |
| E156 | Spot an arbitrage | unfolding definitions, Fin.sum_univ_two, ![..] evaluation, Bool cases, norm_num, Or.inr with an explicit state |  | OK |
| M277 | Dominance pricing | Pi.single portfolios, by_contra / not_lt, Finset.sum over Pi.single (Finset.sum_pi_single'), IsArbitrage witness construction |  | OK |
| M278 | Put-call parity from no-arbitrage | lt_trichotomy, explicit 4-asset portfolio ![K/(1+r), -1, 1, -1] and its negative, Fin.sum_univ_four, payoff identity (from the call-put easy), field_simp |  | OK |
| M279 | Call prices are convex in the strike | pointwise convexity of max(· - K, 0) in K (case analysis), butterfly portfolio ![λ, -1, 1-λ], by_contra, nlinarith |  | OK |
| M280 | State prices rule out arbitrage | Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_pos / mul_pos, rcases on the arbitrage disjunction |  | OK |
| M281 | The one-step binomial model is arbitrage-free iff d < 1 + r < u | Iff with two directions, Fin.sum_univ_two, Bool cases, explicit arbitrage portfolios (buy stock/borrow, short stock/lend), the risk-neutral weights q and 1-q as a certificate, nlinarith |  | OK |
| M282 | Replicating a claim in the binomial model | ExistsUnique (refine ⟨_, _, _⟩), solving a 2×2 linear system (delta hedge Δ = (V true - V false)/((u - d) S0)), field_simp, law of one price via a long-claim/short-replica portfolio |  | OK |
| M283 | Complete markets: unique state prices and Arrow securities | Matrix.mulVec, vecMul, mul_nonsing_inv / nonsing_inv_mul, Matrix.vecMul_vecMul, dotProduct_mulVec, injectivity of mulVec for invertible A, Pi.single |  | OK |
| M284 | Trinomial model: many risk-neutral measures, an interval of prices | funext over Fin 3 (fin_cases / Fin.forall_fin_succ), Fin.sum_univ_three, Set.ext, existential witnesses, linarith |  | OK |
| M285 | Bond price, yield and Macaulay duration | HasDerivAt.fun_sum, HasDerivAt.inv / HasDerivAt.pow, HasDerivAt.congr_deriv, Finset.sum_div, StrictAntiOn, Finset.sum_lt_sum, pow_lt_pow_left₀ / div_lt_div_of_pos_left |  | OK |
| M286 | The Kelly criterion for a two-outcome bet | Real.log_le_sub_one_of_pos, Real.log_lt_sub_one_of_pos, Real.log_div, field_simp, identities 1 + b f* = p(1+b) and 1 - f* = (1-p)(1+b)/b, nlinarith with weighted bounds |  | OK |
| M287 | The two-asset minimum-variance portfolio | Finset.sum_add_distrib, Finset.mul_sum, linearity of E (have-lemmas, E of a constant uses Σ p = 1), ring_nf under sums, completing the square, nlinarith with sq_nonneg (w - w*) |  | OK |
| M288 | No-arbitrage band for the futures basis with a borrow/lend spread | if-then-else financing, ∀/∃ over terminal prices, choosing witness portfolios (cash-and-carry x=1, y=-1; reverse x=-1, y=1), linear-in-ST argument at ST = 0 and at large ST, split_ifs + nlinarith |  | OK |
| H163 | Fundamental theorem for one risky asset over n states | Finset.exists_min_image/exists_max_image, by_contra with push_neg, explicit arbitrage portfolios, constructing q as a mixture of uniform weights and a point mass (if-then-else), Finset.sum_ite_eq', Fintype.card casts, field_simp |  | OK |
| H164 | The Cox-Ross-Rubinstein formula | induction m generalizing s, Finset.sum_range_succ / sum_range_succ', Nat.choose_succ_succ, Finset.sum_add_distrib, pow_succ, natural subtraction m - j with j ≤ m (Finset.mem_range, Nat.sub_add_comm), mul_comm under g's argument |  | OK |
| H165 | Never exercise an American call early | induction generalizing s, risk-neutral martingale identity, le_div_iff₀, linear_combination, max_eq_right, K/(1+r)^m ≤ K via one_le_pow₀ |  | OK |
| H166 | Overbetting: the critical Kelly fraction | HasDerivAt.log, HasDerivAt.const_mul/add, HasDerivAt.deriv, ContinuousOn from HasDerivAt.continuousAt, strictMonoOn_of_deriv_pos, strictAntiOn_of_deriv_neg, interior of Icc/Ico, intermediate_value_Icc', StrictAntiOn.injOn, Real.log_le_log, Real.exp_log, min |  | OK |
| H167 | The global minimum-variance portfolio | Matrix.PosDef, PosDef.inv, PosDef.dotProduct_mulVec_pos (with star_trivial), PosDef.isUnit, mul_nonsing_inv, mulVec_mulVec, dotProduct_mulVec, symmetry via IsHermitian.eq + conjTranspose_eq_transpose_of_trivial + vecMul_transpose, dotProduct_smul, sum as 1 ⬝ᵥ w |  | OK |
| H168 | The tangency portfolio maximises the Sharpe ratio | S-weighted Cauchy-Schwarz by completing the square, PosDef.inv, PosSemidef.dotProduct_mulVec_nonneg, mul_nonsing_inv, symmetric bilinear algebra (dotProduct_mulVec, vecMul_transpose), Real.le_sqrt, Real.sqrt_le_sqrt, Real.div_sqrt, Real.sqrt_mul_self, div_le_iff₀ |  | OK |
| H169 | The fundamental theorem of asset pricing (finite, one period) | LinearMap construction (gain map θ ↦ (none ↦ -cost θ, some ω ↦ value θ ω) into Option Ω → ℝ), LinearMap.range, Submodule.closed_of_finiteDimensional, stdSimplex with convex_stdSimplex / isCompact_stdSimplex / single_mem_stdSimplex, geometric_hahn_banach_compact_closed, StrongDual, map_sum/map_smul coordinate decomposition, Set.disjoint_left, Option case analysis |  | OK |

### 19_randomized_algorithms_and_economics

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E157 | A uniform shuffle of three cards | Equiv.Perm as a deck, PMF.uniformOfFintype on permutations, Fintype.card_perm, Nat.factorial, ℝ≥0∞ numerals |  | OK |
| E158 | Blocking pairs in a 2×2 marriage market | vector literals ![..] as rank tables, unfolding a Prop definition, decide on Fin quantifiers |  | OK |
| E159 | Second-price auction with two bidders | noncomputable def with if, split_ifs, linarith; the definition of a dominant strategy |  | OK |
| E160 | Running the LZ77 decoder | List.foldlM in the Option monad, evaluating a definition by rfl/decide, an inductive token type |  | OK |
| M289 | The naive shuffle is biased | PMF.map_apply, tsum_fintype, Finset.sum_filter, counting a preimage by decide, ℝ≥0∞ → ℝ via toReal |  | OK |
| M290 | Amplifying a one-sided Monte Carlo test | recursive PMF definition, PMF.bind_apply, tsum_bool, PMF.pure_apply, induction on k, ENNReal.pow_le_pow_left or gcongr |  | OK |
| M291 | Von Neumann's fair coin from a biased one | fixed-point characterisation of a Las Vegas loop, PMF.bind_apply, tsum_bool, PMF.tsum_coe, PMF.apply_ne_top, ENNReal.toReal_add/toReal_mul, nlinarith, ENNReal.toReal_eq_toReal_iff' |  | OK |
| M292 | Polynomial identity testing at a random point | Polynomial.mem_roots, Polynomial.card_roots', Multiset.toFinset_card_le, Polynomial.natDegree_sub_le, sub_ne_zero, PMF.toOuterMeasure_uniformOfFintype_apply, Set.toFinset_card, ENNReal.div_le_iff or gcongr |  | OK |
| M293 | Count-min sketch never underestimates | List.foldl with a generalized accumulator, List.countP / List.count, Finset.le_inf', Finset.inf'_le, le_antisymm |  | OK |
| M294 | Kraft's inequality for code trees | structural induction on a tree, List.map_append, List.sum_append, List.map_map, pow_succ, scaling a list sum in ℚ, linarith |  | OK |
| M295 | Huffman is optimal for three symbols | case analysis on tree shape via leaf count, List.Perm.sum_eq, List.Perm.mem_iff, List.Perm.length_eq, omega |  | OK |
| M296 | LZ77 back-references may overlap | List.foldlM_cons in Option, induction generalizing the output list, List.getD_append, List.replicate_succ', a copyN_add lemma |  | OK |
| M297 | Truthful payments are threshold prices | DecidablePred argument in a def, split_ifs, choosing witness valuations, linarith, by_contra |  | OK |
| M298 | Matching pennies has a unique Nash equilibrium | stdSimplex membership, dotProduct/mulVec on Fin 2 (Fin.sum_univ_two, Matrix.cons_val), funext on Fin 2, testing against pure strategies, nlinarith |  | OK |
| M299 | Cut-and-choose: the median cut is the cutter's guarantee | intermediate_value_Icc, Set.mem_image, structure fields as hypotheses, instantiating a ∀ over structures (B := A), split_ifs at, linarith |  | OK |
| M300 | Stable roommates can have no stable matching | case analysis on μ 3 (Fin cases), deriving the rest of μ from the involution laws, exhibiting a witness pair, simp [rank] on concrete entries |  | OK |
| M301 | Gale–Shapley terminates within n² proposals | inductive step relation, Finset.sum_update_of_mem / Finset.add_sum_erase, invariant (∀ m, next m ≤ n) by ReflTransGen induction, strong induction on n*n − progress, by_contra/push_neg on Stuck |  | OK |
| H170 | Fisher–Yates produces a uniform permutation | PMF.bind/map/ext, tsum_fintype, Equiv.Perm.decomposeFin (+ symm_apply_zero/succ), Fintype.card_perm, Fintype.card_prod, Fintype.card_congr, the unique preimage under an Equiv, ℝ≥0∞ inverse arithmetic (ENNReal.mul_inv) |  | OK |
| H171 | Reservoir sampling picks a uniform item | induction with PMF.ext, Fin.lastCases, PMF.bind_apply, PMF.map_apply, tsum_fintype, Fin.castSucc_ne_last, Fin.castSucc_inj, card of {j \| j ≠ 0}, ℝ≥0∞ arithmetic with inverses and the toReal transfer |  | OK |
| H172 | Freivalds' algorithm checks matrix products | Matrix.mulVec_mulVec, Matrix.sub_mulVec, a nonzero entry D i j from D ≠ 0 (Matrix.ext / not_forall), flipping one bit as an involution (Function.update, Bool.not), Finset.card_le_card_of_injOn, Finset.card_filter_add_card_filter_not, Fintype.card_fun, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.div_le_iff |  | OK |
| H173 | Count-min error bound with a random hash | List.countP split into y = x and y ≠ x, Finset.sum_comm (linearity), collision counting with Equiv.piSplitAt or the shift h ↦ update h y (h y + k) under Fin.addCommGroup, Finset.card_nbij', Markov's inequality for a finite uniform average, div/mul bookkeeping in ℝ |  | OK |
| H174 | LZ77 decompression inverts compression | functional induction on compressFrom (fun_induction or the termination measure), List.foldlM_cons in Option, List.take/getElem? arithmetic, induction on match length generalizing the position, a fold invariant for bestMatch |  | OK |
| H175 | Vickrey auction with n bidders | Function.update_self/update_of_ne, Finset.sup over ℕ (le_sup, sup_le, exists_mem_eq_sup), Finset.exists_max_image with a lowest-index tie-break, Fin order lemmas, push_cast to ℤ, win/lose case analysis, omega |  | OK |
| H176 | Gale–Shapley ends in a stable perfect matching | invariant preservation over Relation.ReflTransGen (head_induction_on or tail), Function.update reasoning, Equiv.symm_apply_apply on rankings, pigeonhole via Fintype.card_le_of_injective or Finset.card_le_card_of_injOn, by_contra on Stuck |  | OK |
| H177 | Selfish routing: price of anarchy 4/3 | Finset sums (sum_le_sum, mul_sum, sum_add_distrib), a used link from ∑ f = 1 (by_contra with Finset.sum_nonpos), the variational inequality, the pointwise bound via nlinarith [sq_nonneg (g - f/2)], Fin.sum_univ_two and fin_cases for the instance |  | OK |
| M414 | A Bloom filter has no false negatives | `List.foldl` with a generalized accumulator (twice: over the hashes, then over the keys), `Function.update_of_ne`, `List.any_eq_true` / `List.all_eq_true`, `Bool.eq_iff_iff`, `List.mem_finRange` | R41 | OK |

### 20_control_and_real_time

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E161 | Saturation keeps a command in range | Set.mem_Icc, le_max_left, max_le, min_le_left, max_eq_right/min_eq_right, anonymous constructor |  | OK |
| E162 | A quadratic Lyapunov candidate | Matrix.mulVec, dotProduct, Fin.sum_univ_two, simp unfolding, ring |  | OK |
| E163 | Trajectory of a linear state-space system | structural recursion on time, induction, Matrix.mulVec_mulVec, pow_succ' |  | OK |
| E164 | Utilization of a periodic task set | Fin.sum_univ_three, Nat cast to ℚ, Matrix.cons_val, norm_num |  | OK |
| E165 | Service received under a schedule | Option-valued schedules, Finset.filter, Finset.card, decide |  | OK |
| M302 | A non-normal system needs a weighted Lyapunov function | witness vectors ![..], mulVec/dotProduct unfolding, nlinarith with a square hint, funext/fin_cases for x ≠ 0, noncomputable def |  | OK |
| M303 | Deadbeat control of the double integrator | def hole pinned by theorems, ext + fin_cases, evaluation at basis vectors ![1,0]/![0,1], linarith on entries, smul on vectors |  | OK |
| M304 | Position measurements are enough; velocity measurements are not | def hole, ext/fin_cases, induction over an output trace, inequality of functions via congrFun |  | OK |
| M305 | Proportional control leaves an offset; integral action removes it | affine recursion and its equilibrium x* = r + w/Kp, closed form x_k - x* = (1-Kp)^k (x0 - x*), tendsto_pow_atTop_nhds_zero_iff/abs_lt, Tendsto.const_add/mul_const, tendsto_nhds_unique, Prod.ext_iff |  | OK |
| M306 | Anti-windup: clamped integrators recover, naive ones wind up | invariant over an arbitrary input trace, sat lemmas from the warm-up, closed form J (N + j) = (N - j) * ki by induction, exists_nat_gt, case split on k < N |  | OK |
| M307 | A hysteresis thermostat: safety band and eventual entry | hybrid state machine (discrete mode plus integer plant), decide in the step, split_ifs, omega, liveness by induction on a ℕ measure (Int.toNat of the distance to the band), generalizing s0 |  | OK |
| M308 | A watchdog timer fires exactly after W missed kicks | counter implementation versus window specification, induction on t, ℕ subtraction, omega, case split on kick t |  | OK |
| M309 | Round robin: waiting is bounded by (n-1)·q | turn-based scheduler abstraction, Finset.sum_range_succ, sum bound by induction, ℕ mod arithmetic (Nat.add_mod), choosing k1 = k0 + d with d = (i + n - k0 % n) % n |  | OK |
| M310 | EDF on a full-utilization task set, forever, via the hyperperiod | decide over one hyperperiod, periodicity of a deterministic transition system (stateAt (t + 6) = stateAt t), shift lemmas dl (t+6) i = dl t i + 6 and pick (t+6) = pick t, strong induction or t = 6*(t/6) + t%6 |  | OK |
| M311 | Periodic tasks with U ≤ 1 pass the processor-demand test | disjoint windows (Finset.card_biUnion with PairwiseDisjoint, Nat.card_Ico, Finset.biUnion_subset), card_le_card, casting to ℚ (Nat.cast_sum, push_cast), Finset.sum_le_sum, multiplying out U ≤ 1 |  | OK |
| M312 | Response-time analysis: the iteration terminates at the least fixed point | Monotone, Nat.div_le_div_right, Finset.sum_le_sum, induction, a monotone ℕ sequence that is bounded must stabilize (by contradiction: strict increase for F+1 steps exceeds F) |  | OK |
| H178 | Discrete Lyapunov theorem for 2x2 systems | Sylvester coercivity bounds by sums of squares, the transpose/dotProduct identity (Ax)⬝(P(Ax)) = x⬝((AᵀPA)x), geometric decay by induction, squeeze_zero, tendsto_pi_nhds, Tendsto.sqrt |  | OK |
| H179 | Jury test for second-order loops | real and imaginary parts of a complex equation (congrArg Complex.re/im), Complex.normSq_apply, Complex.sq_norm, the real-root case by nlinarith, eliminating the eigenvector (v 0 ≠ 0), entrywise matrix-vector equations |  | OK |
| H180 | A saturated controller globally stabilizes the integrator | case analysis on the saturation regime, liveness by induction on a ℕ bound, absorbing invariant, closed form after entry, Filter.tendsto_add_atTop_iff_nat, tendsto_pow_atTop_nhds_zero_of_lt_one, Nat.le_ceil |  | OK |
| H181 | No schedule beats utilization 1 | hyperperiod H = ∏ T i (Finset.dvd_prod_of_mem), splitting range into period windows (Finset.Ico_union_Ico_eq_Ico, card_union_of_disjoint), fiberwise counting (Finset.card_eq_sum_card_fiberwise / sum_card_fiberwise_eq_card_filter), casting ℕ sums to ℚ (Nat.cast_sum, Nat.cast_div) |  | OK |
| H182 | EDF meets every deadline under the processor-demand condition | an invariant over a schedule trace, Finset sums over filters, Finset.sum_le_sum, Finset.add_sum_erase, ℕ truncated subtraction, case analysis on the EDF choice |  | OK |
| H183 | Response-time analysis is sound for fixed-priority scheduling | policy predicate over schedules, service bound by induction (served at s implies pending at s), ceilDiv (s+1) T = s/T + 1 (Nat.add_div_right), fiberwise counting of slots (Finset.card_eq_sum_card_fiberwise), proof by contradiction |  | OK |
| H184 | The Liu-Layland bound for two tasks under rate-monotonic | counting slots with mod, Nat.succ_div/Nat.add_mod, case split C1 ≤ r versus C1 > r, real inequalities with Real.sqrt (Real.sq_sqrt), div_le_iff₀, nlinarith with a square-completion hint |  | OK |

### 21_memory_hierarchy

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E166 | Roofline: the ridge point | the roofline definition, min_eq_left / min_eq_right, div_le_iff₀ / le_div_iff₀ |  | OK |
| E167 | A paging run by hand | the shared Run inductive, constructor application `.load/.hit/.evict`, named implicit argument `(v := 2)`, decide for side conditions |  | OK |
| E168 | FIFO's Belady anomaly | decide on a computable cache simulator, structural recursion on the request list |  | OK |
| E169 | Hamming(7,4) codewords have zero syndrome | ZMod 2, !![..] matrix literals, *ᵥ (open Matrix), Pi.single, decide over Fin 4 → ZMod 2 |  | OK |
| M313 | Cache lines touched by a scan | Finset.ext with mem_image/mem_Icc, Nat.div_le_div_right, Nat.div_mul_le_self / Nat.lt_div_mul_add (witness max a (ℓ*B)), Nat.card_Icc |  | OK |
| M314 | A power-of-two stride thrashes a direct-mapped cache | Nat.add_mul_div_right (stride written a + S * B), Nat.add_mul_mod_self_right, Function.update / update_self / update_of_ne, induction on n with a generalized cache-state invariant |  | OK |
| M315 | Any window with k new pages forces a miss | rule induction / cases on Run with a fixed index (the `generalize` index trap), Finset.card_le_card, Finset.erase_subset_erase, Finset.card_erase_of_mem |  | OK |
| M316 | Cold-start misses: every new page costs a miss | rule induction on Run generalizing the start state, Finset sdiff (subset of insert x (σ.toFinset \ C')), Finset.card_insert_le, Finset.card_le_card |  | OK |
| M317 | LRU thrashes on a loop one page too big | generalizing the start state to a periodic LRU state ([3,2,1] after each pass), List.replicate_succ / flatten_cons unfolding with decide on concrete states, a Run block lemma `Run 3 {1,2,3} σ c → Run 3 {1,2,3} (cyc 3 ++ σ) (c + 4)` built by constructors, induction on n and m |  | OK |
| M318 | Roofline: kernel fusion never hurts | max_le, le_max_left/right, max_eq_right, add_div / sub_div, div_le_div_of_nonneg_right |  | OK |
| M319 | LLM decode is bandwidth-bound | le_max_right, max_eq_right, div_le_div_iff₀ / div_lt_div_iff₀, Finset.sum_le_sum, Finset.sum_range_id_mul_two (cast to ℝ), Finset.sum_add_distrib |  | OK |
| M320 | MoE decode reads the union of routed experts | Finset.card_biUnion_le, Finset.card_le_univ + Fintype.card_fin, Finset.card_le_card with subset_biUnion_of_mem, le_min, Nat.cast_le into ℝ, div_le_div_of_nonneg_left |  | OK |
| M321 | Tiled matmul: traffic, reuse and the best tile | Finset.card_product, Nat.card_Ico, Finset.sum_const, Nat.mul_div_cancel_left, a filter-card characterization via I = i / b and K = k / b (bijection with J), Nat.div_le_div_left for monotonicity |  | OK |
| M322 | Write a SECDED(8,4) decoder | writing a def from the syndrome (H8 *ᵥ r), List.finRange / find? column lookup, an inductive result type with DecidableEq, decide over all messages and error patterns |  | OK |
| H185 | LRU is a stack algorithm: no Belady anomaly | List.take / erase lemmas (take_take, take_succ_cons, erase_cons_head, erase_cons_tail), a simulation invariant between two cache sizes, induction on σ generalizing both states, List.mem_of_mem_take |  | OK |
| H186 | LRU keeps every page of a phase | prefix decomposition invariant state = A ++ R with A.Nodup and A.toFinset = pages seen, List.take_append, List.erase_append_left / erase_append_right, Finset card arithmetic on sdiff/insert, a second invariant (state ⊆ seen pages) for the lower bound in (2) |  | OK |
| H187 | Belady's farthest-in-future is optimal | rule induction on Run/FFRun, simulation (coupling) of two runs that differ in one page, Finset.exists_max_image, List.idxOf_cons_ne, insert/erase algebra on Finsets |  | OK |
| H188 | Sleator-Tarjan: LRU is k-competitive | phase decomposition (maximal prefixes with ≤ k distinct pages), splitting a Run at an append, splitting lruMisses at an append, strong induction on length, reuse of the LRU phase lemma and the window lemma |  | OK |
| H189 | No deterministic paging policy beats ratio k (k = 2) | adversary construction by recursion on fuel that simulates P (always request the unique page of Fin 3 outside the online cache), the Policy structure, existential Run construction by two-step strong induction, Fin 3 / Finset case analysis |  | OK |
| H190 | Cache-oblivious transpose needs only compulsory misses | induction on the block level, List.flatten of block traces, block-local ideal-cache run construction (evict a line not used in the current block), Finset.image / card_biUnion_le line counting for aligned rows, the shared Run relation |  | OK |
| H191 | Extended Hamming codes are SECDED (and (72,64) is one) | Nat.testBit, Nat.eq_of_testBit_eq + Nat.testBit_lt_two_pow (positions are determined by their low r bits), linearity of syn/par (Finset.sum_add_distrib, ite_add), Finset.sum_ite_eq' / Pi.single, List.find?_eq_some_iff_getElem / List.find?_eq_none |  | OK |

### 22_interconnects_and_collectives

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E170 | Collectives as functions: all-gather after reduce-scatter is all-reduce | collective semantics as functions, ∑ j notation, funext, rfl |  | OK |
| E171 | Ring addressing with ZMod n | ZMod n, NeZero, ring, ZMod.natCast_self / simp, Equiv.addRight |  | OK |
| E172 | Tensor-parallel shards: a column split gathers, a row split reduces | Fin k × Fin m index splitting, rfl, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, ext + simp |  | OK |
| E173 | A unidirectional 4-ring has a cyclic channel dependency graph | Relation.TransGen, TransGen.single/tail, show … from rfl |  | OK |
| M323 | Design the 4-node ring all-reduce schedule | schedule design as a def hole, step composition, fin_cases, simp +decide with Fin literals, Fin.sum_univ_four, ring |  | OK |
| M324 | Backward pass of collectives: reduce-scatter is the adjoint of all-gather | Finset.sum_mul, Finset.mul_sum, Finset.sum_comm (targeted rw, not simp), dotProduct, Finset.sum_apply / dotProduct_sum |  | OK |
| M325 | Megatron MLP: column-then-row split needs one all-reduce, and the other split is wrong | Matrix.map, shard reindexing, reuse of the warm-up's row-split identity, counterexample witnesses with fun-defined matrices, congrFun, Fin.sum_univ_two, max |  | OK |
| M326 | The shift all-to-all schedule delivers every block exactly once | ZMod.val, ZMod.natCast_zmod_val, ZMod.natCast_eq_natCast_iff', ZMod.val_natCast_of_lt, ∃!, Equiv.addRight, Nat.mod_eq_of_lt |  | OK |
| M327 | All-gather: every node must receive n−1 blocks | List.foldl traces, induction on the trace generalizing the state, Finset.card_insert_le, Function.update_apply, Finset.card_univ / Fintype.card_fin, omega, casts to ℚ |  | OK |
| M328 | Broadcast in the telephone model needs ⌈log₂ n⌉ rounds, and 3 suffice for 8 nodes | Finset.card_union_le, Finset.card_image_le, induction on a List generalizing S, calc with Nat.mul_le_mul_left, Nat.clog_le_iff_le_pow, decide on Finset (Fin 8) |  | OK |
| M329 | Pipeline fill: m microbatches on p stages need m + p − 1 cycles | Set.InjOn / Finset.card_le_card_of_injOn into Finset.range, pigeonhole, induction along stages, omega |  | OK |
| M330 | Dally–Seitz with a channel numbering: no circular wait | Finset.exists_max_image, extremal argument, Finset.Nonempty, obtain/rcases, omega |  | OK |
| M331 | XY routing on a mesh admits a channel numbering; adaptive minimal routing does not | inductive Dir, structure Chan, ranking-function design, route characterisation lemmas with split_ifs, cases on directions, omega/grind, Relation.TransGen with explicit witnesses |  | OK |
| M332 | Dateline virtual channels break the ring's dependency cycle | Fin n × Fin 2 channels, existential path definition, a rank-of-hop helper lemma, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt, by_cases on n ≤ s + k, omega |  | OK |
| M333 | Credit-based flow control never overflows the receiver buffer | inductive step relation, Relation.ReflTransGen induction, strengthening to an inductive invariant (credits + wire + buf + ret = B), structure update syntax, cases on Step, omega |  | OK |
| M334 | A Clos network with m ≥ 2n − 1 never blocks | Finset.image and card_image_le, card_union_le, Finset.exists_mem_notMem_of_card_lt_card, filter_insert / card_insert_of_notMem |  | OK |
| H192 | Ring all-reduce is correct for every n | ZMod n arithmetic with ring, ZMod.natCast_eq_natCast_iff', recursion on steps, induction generalizing the node, Finset.sum_range_succ, Finset.sum_nbij' reindexing range n ≃ ZMod n |  | OK |
| H193 | Recursive-doubling (butterfly) all-reduce on 2^k nodes and a warp of 32 | bit-vector nodes, Function.update, Finset.filter, Finset.sum_union with disjointness, involution flip ∘ flip = id, induction on rounds, Finset.sum_nbij' / Equiv for reindexing the partner's set |  | OK |
| H194 | Reduce-scatter: every node must send n−1 chunks | provenance invariant over traces (List.reverseRecOn / foldl_concat), existential witnesses in a list, injection chunk ↦ message, Finset.card_le_card_of_injOn, List.toFinset_card_le, Finset.card_erase_of_mem |  | OK |
| H195 | Dally–Seitz: an acyclic CDG guarantees wormhole progress | Relation.TransGen as a strict order, Finite.wellFounded_of_trans_of_irrefl with local IsTrans/Std.Irrefl instances, WellFounded.has_min, List.IsChain, List.relationReflTransGen_of_exists_isChain, TransGen.trans_left |  | OK |
| H196 | Credit loop: the buffer must cover the round trip for full throughput | structure state + recursion on cycles, List.count_append/count_tail/count_replicate, shift-register characterisation, Finset.sum_range_succ of indicators, case analysis, omega |  | OK |
| H197 | 1F1B: a valid pipeline order with at most p − s activations in flight | inductive Op, List.flatMap, List.take_append, List.countP_append/countP_flatMap, List.perm_iff_count, prefix reasoning, induction on steady-state pairs |  | OK |

### 23_gpu_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E174 | The naive GEMM kernel is matrix multiplication | Matrix as a function Fin m → Fin n → ℤ, Matrix.mul_apply, Matrix.ext / ext i j, ∑ over Fin k |  | OK |
| E175 | Rescaling a running exponential | Real.exp_add, sub_add_sub_cancel, Finset.sum_mul |  | OK |
| E176 | Global thread id decodes to block and thread | Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt, Nat.mod_eq_of_lt |  | OK |
| E177 | An XOR swizzle is an involution over GF(2) | ZMod 2 arithmetic (1 + 1 = 0), !![..] literals over ZMod 2, `*ᵥ` (open Matrix), decide, funext + fin_cases |  | OK |
| M335 | Tiled GEMM on a CTA grid (divisible sizes) | finProdFinEquiv, Equiv.apply_symm_apply, Equiv.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply |  | OK |
| M336 | Split-K with atomics in any arrival order | List.foldl with a generalized accumulator, List.Perm.sum_eq, Fin.sum_univ_def, finProdFinEquiv reindexing, Matrix.sum_apply |  | OK |
| M337 | Trap: float addition is not associative, so atomics are order-dependent | counterexample witnesses for ¬∀ and ∃, applying a binade lemma with norm_num side conditions, round_eq + norm_num floor evaluation, List.Perm.swap / List.Perm via decide-free construction |  | OK |
| M338 | Shared-memory tree reduction with __syncthreads | induction generalizing the memory, Finset.sum_range_add, pow_succ / mul_two, Finset.sum_add_distrib, foldl over List.range via List.range_succ + List.foldl_append, Function.update_apply with split_ifs |  | OK |
| M339 | Bank conflicts: odd strides and the +1 padding trick | Nat.ModEq, Nat.ModEq.add_left_cancel', Nat.ModEq.cancel_right_of_coprime, Nat.coprime_two_left / Nat.Coprime.pow_right (32 = 2^5), a collision witness (lanes 0 and 16) for even s, Fin.ext |  | OK |
| M340 | XOR-swizzled shared memory: conflict-free rows and columns | Nat.mul_add_mod, Nat.mod_eq_of_lt, Nat.xor_lt_two_pow, Nat.xor_right_injective / Nat.xor_left_injective, div/mod decode (Nat.add_mul_div_left), Prod.ext / Fin.ext |  | OK |
| M341 | Multistage cp.async pipeline: when is buffer reuse safe? | List.foldl state machine over List.range, List.range_add + List.range_succ + List.foldl_append, a 'loads that miss stage b leave it unchanged' lemma by list induction, Function.update_apply, Nat.sub_mod_eq_zero_of_mod_eq + Nat.le_of_dvd for the variable modulus |  | OK |
| M342 | Online softmax: running max and rescaled sum | List.foldl induction generalizing the accumulator, Real.exp_add rescaling, max, List.sum_map / Finset-free list sums, field_simp with exp_pos |  | OK |
| M343 | Merging softmax partial states (warp and CTA tree reductions) | a representation predicate, max_comm / max_assoc, Real.exp_add rescaling, List.map_append / List.sum_append, Prod.ext |  | OK |
| M344 | Row softmax on a 32-lane warp with −∞ padding | WithBot ℝ, Finset.sup vs Finset.sup', Finset.coe_sup', le_antisymm with Finset.sup_le / Finset.le_sup, splitting a Fin 32 sum into valid and masked lanes (Fin.sum_univ_eq_sum_range + Finset.sum_range_add after 32 = N + (32 − N), or Finset.sum_filter), dite on lane validity |  | OK |
| M345 | Causal mask: skip, mask or pass each KV block | Finset.sum_range_add after writing nb = (i/B + 1) + r (Nat.lt_mul_div_succ / Nat.div_lt_iff_lt_mul), Finset.sum_range_succ, Finset.sum_eq_zero with if_neg, Finset.sum_congr with if_pos, Nat.div_mul_le_self, nonlinear ℕ bounds (Nat.mul_le_mul, nlinarith) |  | OK |
| M346 | CuTe rank-2 layouts: non-overlapping strides are injective | Function.Injective on a product of Fin types, Prod.ext / Fin.ext, the cancellation lemma c·d + r = c'·d + r' with r, r' < d → c = c' (Nat.add_mul_div_left / Nat.div_eq_of_lt), Prod.swap composition, explicit collision witnesses |  | OK |
| M347 | CuTe composition with a strided layout | Nat.mul_mod_mul_left, Nat.mul_div_mul_left, ring, refuting an existential by specializing to i = 1 and i = 2, then omega |  | OK |
| H198 | Tiled GEMM with ragged edges: masked loads and guarded stores | ceil-division bounds, Finset.sum_range_add with induction on the number of tiles, zero padding via Finset.sum_eq_zero, Fin.sum_univ_eq_sum_range, div/mod uniqueness (Nat.div_add_mod, Nat.add_mul_div_left), ExistsUnique, dite for masked loads |  | OK |
| H199 | Welford and Chan: one-pass and parallel variance equal the two-pass formula | foldl induction with an invariant in sufficient statistics (n, Σx, Σx²), generalizing the start state together with a prefix, push_cast, field_simp + ring with case splits on empty lists, a two-pass expansion lemma by list induction, structure equality via the field invariant |  | OK |
| H200 | FlashAttention forward pass equals standard attention | a state invariant over nested lists, List.foldl_append / List.flatten_cons / List.sum_flatten, smul algebra on Fin d → ℝ (smul_smul, List smul_sum), Real.exp_add rescaling, cancelling the common factor exp(−m) in the final division |  | OK |
| H201 | CuTe rank-n layouts: injectivity and compact bijections | recursive Prop definitions over lists, list induction with simultaneous case analysis on coordinates, the cancellation lemma c·d + r = c'·d + r' with r, r' < d, the bound offset ≤ maxOff for valid coordinates, a div/mod construction of preimages |  | OK |
| H202 | Triton linear layouts: GF(2) matrices on lane ids | Equiv.symm_apply_apply / apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_add, finFunctionFinEquiv_symm_apply_val, Nat.testBit_eq_decide_div_mod_eq + Nat.testBit_xor, ZMod.val_injective / ZMod.val_add, Equiv.comp_bijective / Equiv.bijective_comp, Matrix.mulVec_injective_iff_isUnit + Matrix.isUnit_iff_isUnit_det, Finite.injective_iff_surjective, Matrix.ext_of_mulVec_single, Matrix.nonsing_inv_mul / mul_nonsing_inv, decide on ZMod 2 matrices |  | OK |
| H203 | Race freedom in a barrier interval implies schedule independence | structures with a proof field, Function.update_comm / update_apply, induction on an inductive relation generalizing the memory, commuting one op past a whole program, a concrete counterexample with two Interleave derivations |  | OK |
| H204 | PTX message passing: release/acquire at GPU scope | inductive step relations, Relation.ReflTransGen induction with a learner-defined inductive invariant, structure update syntax, List.getElem on the message list, Function.update views, explicit execution witnesses |  | OK |

### 24_trading_and_market_microstructure

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E178 | Quotes in ticks: the spread is the round-trip cost | structure with ℤ fields, field projection, unfold, ring, mul_pos |  | OK |
| E179 | Trading at the mark does not change marked wealth | structure over ℚ with an ℤ field, ↑ casts, push_cast, ring |  | OK |
| E180 | Triangular arbitrage as a negative log-cycle | Real.log_mul, Real.log_pos_iff, positivity side conditions |  | OK |
| E181 | Bid-ask bounce on a 32-outcome model | uniform expectation on an explicit Fintype, Fintype.sum_prod_type (with Fintype.sum_bool, a simp lemma), simp with the defs, ring |  | OK |
| M348 | Market-maker PnL = spread capture + inventory mark-to-market | List.foldl over a structure state, induction ... generalizing s, one-step identity lemma, linarith/ring |  | OK |
| M349 | A market order consumes the book in price-time priority | structure records, recursion on List with a partial-fill case, List.IsPrefix (<+:), List.Pairwise, induction generalizing n |  | OK |
| M350 | The crossing tick maximises call-auction volume | List.filter/map/sum curves, induction with List.filter_cons and by_cases, Antitone/Monotone, case split p' ≤ p vs p+1 ≤ p' |  | OK |
| M351 | Inventory-capped quoting keeps inventory bounded | inductive event type, foldl trace, invariant by induction generalizing q, Int.toNat and min with omega, a concrete counterexample |  | OK |
| M352 | No look-ahead: non-anticipating strategies and backtest PnL | dependent prefix types Fin (t+1) → E, dite extension with default, funext/congr, Finset.sum_congr, an explicit counterexample |  | OK |
| M353 | Arbitrage cycles, -log weights and consistent prices | own recursive product/sum along a walk, induction generalizing the start vertex, Real.log_mul with positivity of walk products, telescoping inequality with the walk's last vertex |  | OK |
| M354 | Optimal execution under linear impact: TWAP minimises cost | Finset.sum_range_succ induction for a double sum over s < t, Cauchy-Schwarz on a Finset (sq_sum_le_card_mul_sum_sq), ℕ→ℝ casts, field_simp, div_le_iff₀ |  | OK |
| M355 | Glosten-Milgrom: the competitive ask breaks even | noncomputable defs with division, positivity of the denominator via nlinarith, field_simp then ring, deriving (2) from (1) by linarith after unfolding |  | OK |
| M356 | Kyle: the insider's best response to linear pricing | averaging over an explicit 2-point noise, ring, completing the square with nlinarith [sq_nonneg (2*lam*x - (v - p0))], field_simp/le_div_iff₀ |  | OK |
| M357 | Avellaneda-Stoikov: reservation prices from the exponential ansatz | Real.exp_add, Real.exp_eq_exp, neg_inj, push_cast of ℤ inventory, linear_combination, cancelling γ via mul_eq_zero |  | OK |
| M358 | Optimal quote depth under exponential fill intensity | Real.add_one_le_exp at k*δ - 1, Real.add_one_lt_exp for strictness, exp_add with exp(x)*exp(-x) = 1, mul_le_mul_of_nonneg_left/right, div_le_iff₀ |  | OK |
| H205 | FIFO vs average-cost lots: same total PnL, different realized PnL | FIFO queue recursion with partial lots, invariants through foldl, ℤ→ℚ casts, field_simp when pos + n ≠ 0, the pos + n = 0 case, norm_num/decide witness |  | OK |
| H206 | A limit order book never crosses | List.Pairwise invariants, recursive matching and sorted insertion with merge, mirror involution and List.pairwise_map, invariant preservation over foldl |  | OK |
| H207 | Call-auction uncross: maximal volume and a feasible allocation | argmax scan by recursion with its invariant, out-of-range curve lemmas (demand = 0 above hi, supply = 0 below lo), greedy allocation with min, sums over filtered lists |  | OK |
| H208 | Causal strategies earn nothing on a fair coin (and the discrete Ito isometry) | dependent prefix types, Function.update flip involution, Finset.sum_involution, Finset.sum_comm, Finset.sum_mul_sum expansion of a square, cross-term cancellation for s < t |  | OK |
| H209 | Roll's estimator: the full autocovariance structure | covariance_add_left/right, covariance_sub_left/right, covariance_smul_left/right, IndepFun.covariance_eq_zero, covariance_self, MemLp closure (add, sub, const_smul), Real.sqrt, div bounds |  | OK |
| H210 | Glosten-Milgrom: the spread widens with informed trading, and prices learn from order flow | field_simp/ring for the closed forms, positivity of 1 - μ²c² from \|2θ-1\| < 1, strict monotonicity via a cross-multiplied nlinarith, zpow_add₀ for odds composition, list induction with a 0 < θ < 1 invariant |  | OK |
| H211 | Kyle's one-period linear equilibrium | instantiating a ∀-optimality hypothesis at chosen points, uniqueness of the maximiser, field_simp at a fixed-point equation, Real.sqrt_eq_iff_mul_self_eq / Real.sq_sqrt, StrictMonoOn via Real.sqrt_lt_sqrt |  | OK |

### 25_os_theory

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E182 | A store changes only its own process's memory | Function.update, Function.update_of_ne, Function.update_self |  | OK |
| E183 | Two-stage lookup with Option.bind | Option.bind, Option.bind_eq_some_iff, partial maps as α → Option β |  | OK |
| M359 | A two-level page table implements its map | radix-table address split with Fin.ext + omega, funext, Function.update_apply with case splits, Option match on the allocate and existing-table cases |  | OK |
| M360 | TLB shootdown keeps every CPU coherent | ReflTransGen induction with an inductive invariant, Function.update case splits over Fin 2 × Fin 4, explicit counterexample trace via ReflTransGen.head |  | OK |
| M361 | Disjoint page tables isolate processes | list induction generalizing the memory, Function.update_of_ne with the disjointness hypothesis, existential counterexample |  | OK |
| M362 | Capability derivation only shrinks rights | invariant strengthening to the one-step parent relation, ReflTransGen induction, TransGen induction, Finset.Subset.trans and Finset.inter_subset_left, Function.update over the derivation tree |  | OK |
| M363 | Check-then-sleep without the lock loses the wakeup | explicit trace with ReflTransGen.head, cases on Step to show that no step is enabled, ReflTransGen.head_induction_on for 'stuck forever' |  | OK |
| M364 | Sleeping under the lock never loses the wakeup | invariant strengthening (lock ownership ↔ pcs, flag ↔ signaler pc), ReflTransGen induction, case analysis on a pc match in next |  | OK |
| M365 | A seqlock reader never accepts a torn snapshot | reachable-state invariant relating reader registers to the writer's phase, parity reasoning with % and omega, explicit counterexample trace |  | OK |
| M366 | RCU: one update, two readers, one grace period | ReflTransGen induction, invariant (holding old ⇒ not yet published, or reader in waitset), Finset.erase and Finset.filter over Fin 2, counterexample trace |  | OK |
| M367 | Acquiring locks in order prevents circular wait | TransGen induction with a strengthened statement (wanted locks strictly increase along a chain), Finset membership, lt_irrefl, explicit counterexample |  | OK |
| M368 | Priority inheritance stops the medium thread | reachable-state invariant on mutex ownership and pcs, max reasoning with omega on symbolic priorities, explicit trace, stuck-state proof by cases on the step |  | OK |
| M369 | Write-ahead journaling makes a two-block update atomic | List.take as a crash prefix, List.foldl, by_cases k ≤ 6 with interval_cases, List.take_of_length_le, structure-update simp |  | OK |
| H212 | The unwinding theorem for noninterference | list induction generalizing two states, Equivalence (symm/trans), decidable if-splits in List.filter, instantiating a general theorem with a concrete model, Function.update_of_ne |  | OK |
| H213 | Preemptible revocation removes exactly the derived capabilities | TransGen, Finite.wellFounded_of_trans_of_irrefl (Std.Irrefl), WellFounded.has_min, strong induction on Finset.card with Finset.card_erase_lt_of_mem, ReflTransGen.head_induction_on, invariant preservation |  | OK |
| H214 | Copy-on-write fork refines eager copying | abstraction function and simulation (refinement), decidable ∃ over a Fintype product, Function.update on two levels, freshness invariant, list induction generalizing the state |  | OK |
| H215 | Under fair scheduling the waiter always wakes | traces as ℕ → St, fairness as infinitely-often scheduling, ranking function, strong induction on a natural-number variant, reuse of a safety invariant, explicit periodic schedule |  | OK |
| H216 | RCU grace periods: no reader touches freed memory | invention of a multi-clause inductive invariant, freshness (all ids < fresh), Finset.filter over Fin n, Function.update on reader states, ReflTransGen induction over five step cases |  | OK |
| H217 | Transitive priority inheritance: the CPU always serves an urgent thread | Finset.sup over a filtered univ (classical), Finset.le_sup, Finset.exists_mem_eq_sup, well-founded induction from Finite.wellFounded_of_trans_of_irrefl, TransGen.tail and TransGen.trans |  | OK |

### 26_robotics_geometry_and_estimation

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E184 | A yaw rotation lies in SO(3) | Matrix.specialOrthogonalGroup, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', det_fin_three, ext/fin_cases, Real.sin_sq_add_cos_sq |  | OK |
| E185 | Composing rigid transforms | structure over a Submonoid subtype, coercion ↑, Submonoid.coe_mul, Matrix.mulVec_mulVec, Matrix.mulVec_add, add_assoc |  | OK |
| E186 | Pinhole camera: back-projection at known depth | field_simp with nonzero hypotheses, funext over Fin 3 (ext i; fin_cases i), ![..] vector notation |  | OK |
| M370 | SE(3) inverse, and rigid motions preserve geometry | group inverse in the SO(3) subtype (Submonoid.coe_mul, inv_mul_cancel / mul_inv_cancel), mem_orthogonalGroup_iff', Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, vecMul_one, mulVec_sub |  | OK |
| M371 | Unit quaternions: rotation matrix, composition, double cover | Quaternion (ℍ[ℝ]), Quaternion.normSq_def', Quaternion.re_mul/imI_mul/imJ_mul/imK_mul, Quaternion.ext, det_fin_three, homogeneous identities ((qmat q)ᵀ qmat q = normSq² • 1, det = normSq³), ring, nlinarith |  | OK |
| M372 | The epipolar constraint and the essential matrix | crossProduct with ⨯₃ notation (open Matrix), cross_apply, cross_self, dot_cross_self, Matrix.mulVec_mulVec, mulVec_smul, smul_dotProduct/dotProduct_smul, det_mul, det_fin_three |  | OK |
| M373 | Velocity kinematics and singularities of a planar 2R arm | HasDerivAt.cos/.sin/.const_mul/.add/.congr_deriv, Pi.add_apply, Matrix.det_fin_two_of, Real.sin_add/cos_add, linear_combination, mul_eq_zero |  | OK |
| M374 | Differential-drive arc odometry solves the unicycle model | HasDerivAt chain rule (sin, cos, const_mul, const_add, sub_const), HasDerivAt.congr_deriv, field_simp, nlinarith with sin_sq_add_cos_sq |  | OK |
| M375 | A simulated LiDAR beam returns the first hit | Option-valued spec function with if-then-else, Real.sqrt (Real.sq_sqrt, Real.sqrt_nonneg, Real.sqrt_lt_sqrt / sqrt_lt'), Complex.sq_norm and normSq_apply, the quadratic ‖p + s u - c‖² = s² - 2sb + ‖p - c‖², factorisation (s - d)(s - d'), nlinarith, pow_lt_pow_left₀ / abs_lt_abs to go from squares to norms |  | OK |
| M376 | The scalar Kalman gain minimises posterior variance | ProbabilityTheory.variance, IndepFun.comp, IndepFun.variance_add, MemLp.const_mul, variance_const_mul, completing the square (field_simp; ring), div_le_iff₀ |  | OK |
| M377 | Joseph-form covariance: always PSD, and the short form at the optimal gain | Matrix.PosSemidef, PosSemidef.mul_mul_conjTranspose_same, PosSemidef.add, PosDef.add_posSemidef (+ add_comm), conjTranspose_eq_transpose_of_trivial, PosDef.isUnit, isUnit_iff_isUnit_det, nonsing_inv_mul, noncommutative matrix algebra (mul_sub, sub_mul, mul_assoc, transpose_mul, abel) |  | OK |
| M378 | Log-odds occupancy updates commute and equal the batch posterior | Real.log_prod, Real.log_div, Real.log_mul, Finset.prod_pos, one_sub_div, field_simp, List.Perm.foldl_eq with a RightCommutative instance, List.foldl over List.ofFn, norm_num on max/min |  | OK |
| M379 | One step of Markov localization is the exact Bayes posterior | Finset.sum_comm, Finset.mul_sum, Finset.sum_div, Finset.sum_nonneg, div_nonneg, div_self, explicit finite probability vectors (no Markov-chain library) |  | OK |
| M380 | One translation-only ICP step does not increase the error | Finset.sum_le_sum, pow_le_pow_left₀, centering identity ∑‖d i - t‖² = ∑‖d i - m‖² + N‖m - t‖² via Complex.sq_norm, Complex.normSq_add, Complex.re_sum, Finset.sum_sub_distrib, (N : ℂ) ≠ 0 |  | OK |
| M381 | Orthogonal maps scale cross products by their determinant | Matrix.adjugate, adjugate_fin_three, adjugate_mul, cross_apply, mulVec, Matrix.det_mul, det_transpose, orthogonality RRᵀ = RᵀR = 1, transpose_smul, smul_mulVec, crossProduct ⨯₃ |  | OK |
| H218 | Workspace and closed-form inverse kinematics of a 2-link planar arm | Real.cos_add/sin_add, linear_combination, Real.cos_arccos, Real.arccos range, complex form of fk via Complex.ext and exp_ofReal_mul_I_re/_im, Complex.norm_mul_exp_arg_mul_I, Complex.exp_add/exp_sub, norm of l1 + l2 e^{iθ2} |  | OK |
| H219 | Closed-form 2-D rigid registration (Kabsch in the plane) | centering identity in ℂ, Complex.normSq_sub, Complex.re_sum, Complex.re_le_norm, norm_mul, Complex.mul_conj, starRingEnd ℂ, Finset sums of complex numbers |  | OK |
| H220 | How many RANSAC iterations are enough | Fintype.piFinset, Fintype.mem_piFinset, Fintype.card_piFinset_const, Finset.card_compl, Fintype.card_pi, Nat.cast_sub/Nat.cast_pow, Real.log_neg, div_le_iff_of_neg, Real.log_pow, Real.log_le_log_iff |  | OK |
| H221 | The information form of the Kalman update equals the covariance form | Matrix.PosDef (isUnit, add_posSemidef, inv), isUnit_iff_isUnit_det, Matrix.inv_eq_right_inv, nonsing_inv_mul, mul_nonsing_inv, noncommutative cancellation (Matrix.mul_assoc, mul_sub, sub_mul, abel) |  | OK |
| H222 | The recursive Bayes filter computes the exact trajectory posterior | induction on t, Fin.snocEquiv (splitting a trajectory into prefix and last state), Fintype.sum_equiv, Fin.prod_univ_castSucc, Fin.snoc_last/Fin.snoc_castSucc, Finset.sum_filter, Equiv.funUnique for the base case, Finset.sum_comm |  | OK |

### 27_robot_planning_and_learning_theory

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E187 | One Bellman backup on a two-state docking MDP | MDP structure with proof fields, qval / bellman as Finset.sup' over univ, Fin.univ_succ, Fin.sum_univ_two, norm_num |  | OK |
| E188 | The sup norm on value functions | norm_le_pi_norm, pi_norm_le_iff_of_nonneg, Real.norm_eq_abs, Pi.sub_apply |  | OK |
| E189 | Ticking a behavior tree | nested inductive with List children, mutual structural recursion, decide / rfl on a concrete evaluation |  | OK |
| M382 | Policy evaluation is a γ-contraction with a unique value | ContractingWith, LipschitzWith.of_dist_le_mul, dist_eq_norm, pi_norm_le_iff_of_nonneg, Finset.abs_sum_le_sum_abs, ContractingWith.fixedPoint / fixedPoint_isFixedPt / fixedPoint_unique |  | OK |
| M383 | Blackwell's conditions make the Bellman optimality operator a contraction | Finset.sup'_le, Finset.le_sup', Finset.sup'_add (right to left), gcongr on sums, V ≤ W + ‖V − W‖ pointwise, Pi order |  | OK |
| M384 | The policy improvement theorem | Finite.exists_min (the worst state of V' − V), unfolding the fixed-point equations, Finset.sum_le_sum, ← Finset.sum_mul with P_sum, nlinarith with γ < 1 |  | OK |
| M385 | Expected TD(0) is a damped Bellman iteration that converges to V^π | funext with mul_eq_zero, splitting tdStep into (1−η)(V−W) + η(Tπ V − Tπ W), pi_norm_le_iff_of_nonneg, triangle inequality, ContractingWith with a custom NNReal constant, tendsto_iterate_fixedPoint plus fixedPoint_unique |  | OK |
| M386 | The simulation lemma and sim-to-real transfer | V − V' = γ(P − P')V + γP'(V − V'), Finset.abs_sum_le_sum_abs, coordinate bound by ‖V‖, pi_norm_le_iff_of_nonneg, div_le_iff₀ / le_div_iff₀, a three-term decomposition through the simulator |  | OK |
| M387 | Acting greedily on an approximate value function (Singh–Yee bound) | the decomposition Vs − Vπ = (T Vs − T V) + (Tπ V − Tπ Vs) + (Tπ Vs − Tπ Vπ), a Lipschitz helper for evalOp, sup-norm triangle inequality, solving ‖x‖ ≤ a + γ‖x‖ |  | OK |
| M388 | Scalar LQR, one step: completing the square gives the Riccati update | field_simp with a positivity side condition, ring, nlinarith with sq_nonneg, mul_eq_zero / pow_eq_zero_iff, riccati rewritten as q + a² p r/(r + b² p) |  | OK |
| M389 | A discrete control barrier function keeps a robot off the wall | induction on k with pow_succ, mul_le_mul_of_nonneg_left, min_le_right, division and multiplication cancellation with dt > 0, instantiating a generic lemma |  | OK |
| M390 | A braking-distance shield for a double integrator | split_ifs on the kinematics branch, field_simp; ring for the conserved quantity p + v²/(2b) under braking, induction over the run, a concrete counterexample by norm_num |  | OK |
| M391 | Interval reachability over-approximates a monotone system | induction on k with Function.iterate_succ_apply', Pi order (Pi.le_def), Matrix.mulVec as a sum, Finset.sum_le_sum with mul_le_mul_of_nonneg_left |  | OK |
| M392 | Behavior-tree algebra: flattening, De Morgan, and a fallback that cannot fail | induction on List with the mutual tickSeq/tickFb equations, `cases h : tick t w` on Status, simp only [tick, tickSeq, tickFb] at * |  | OK |
| M393 | STRIPS planning: plans run, and the delete relaxation over-approximates | List.foldlM_cons and Option bind, induction on the plan generalizing the state, split_ifs, Finset subset reasoning with mem_sdiff / mem_union, decide on a concrete domain |  | OK |
| M394 | A* with a consistent heuristic is Dijkstra on reduced costs | recursion on x :: y :: rest, induction on rest generalizing u, List.getLast_cons, linarith |  | OK |
| H223 | Simulated rollouts: Monte-Carlo evaluation is unbiased for the truncated value | sums over function spaces split by Fin.consEquiv (Fintype.sum_equiv, Fintype.sum_prod_type'), Fin.cons_zero / Fin.tail_cons, induction on the horizon generalizing the start state, Finset.mul_sum with P_sum, Function.iterate_succ_apply', LipschitzWith.iterate with Function.IsFixedPt.iterate |  | OK |
| H224 | Value iteration converges, and its greedy policy is optimal | ContractingWith from a Lipschitz bound, the Banach API (fixedPoint, fixedPoint_unique), LipschitzWith.iterate with IsFixedPt.iterate for the rate, the min-gap argument for domination, Finset.exists_mem_eq_sup' with choice for the greedy policy |  | OK |
| H225 | Policy iteration terminates with an optimal policy | policy improvement re-proved as a lemma, strictness from the tie-keeping rule, strict monotonicity of values along the iterates, pigeonhole via Fintype.card_le_of_injective on Fin (card + 1) → (S → A), Finset.sup' evaluated at a stable greedy policy |  | OK |
| H226 | UCB1 with two arms: logarithmic pulls of the bad arm on the good event | Finset.range_add_one with filter/card to step the counts, induction on T from 2, the index inequality μ1 + 2·bonus > μ0, Real.lt_sqrt / Real.sq_sqrt to clear the square root, Real.log_le_log for monotonicity in t, div_le_iff₀ |  | OK |
| H227 | Finite-horizon scalar LQR: the Riccati recursion is the optimal cost | induction on the horizon N generalizing x0 and u, a cost-shift lemma (peel off stage 0 and reindex the tail by k ↦ k+1), the one-step completing-the-square identity, nonnegativity of Pk by induction, building the control sequence by cases on k |  | OK |
| H228 | BFS layers decide reachability in a finite configuration space | Relation.ReflTransGen induction (head/tail), layer monotonicity (subset_union_left), a stabilization lemma, strict card growth with Finset.card_lt_card and Finset.card_le_univ, decide on a concrete Finset computation |  | OK |
| H229 | Every path an RRT tree returns is collision-free | an inductive tree invariant over ReflTransGen (parent < index for j ≥ 1, the root's parent is 0, every parent edge passed ok), List.getD_append, strong induction on j along the pathTo recursion, List.IsChain lemmas (isChain_append, isChain_singleton, IsChain.imp, head?_append, getLast?_append) |  | OK |

### 28_simulation_contact_and_dynamics

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E190 | Newton's restitution law for a 1-D impulse collision | noncomputable def with let, Prod projections, simp only unfolding, field_simp, ring |  | OK |
| E191 | A single contact is a complementarity problem solved by a projection | Prop-valued def, iff, max, case split on the sign of a |  | OK |
| E192 | The tangential part of a contact velocity | EuclideanSpace ℝ (Fin 2), ⟪·,·⟫_ℝ with open scoped InnerProductSpace, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq |  | OK |
| E193 | Simulation as a pure function: restoring a snapshot and replaying | List.foldl, List.foldl_append, List.take_append_drop, simp |  | OK |
| M395 | Impulse collisions conserve momentum and never create energy | discovering and proving the loss identity by field_simp; ring, nonnegativity of a product, mul_eq_zero for the equality case |  | OK |
| M396 | Newton's cradle: equal-mass elastic collisions pass the impulse along | Function.update, Pi.single, induction on the cascade length, funext with case analysis on the index |  | OK |
| M397 | Contact impulse on a spinning planar body: effective mass | structure for the twist, 2-D cross product, effective mass, field_simp plus linear_combination with the unit-normal hypothesis, sign of a quotient |  | OK |
| M398 | Swept collision detection: continuous-time overlap and tunnelling | existential witness by an explicit time of impact s := (a-x)/v or (b-x)/v, min/max case analysis, div_le_iff₀ / div_le_iff_of_neg, abs case split, a concrete counterexample by norm_num |  | OK |
| M399 | Multi-contact LCP: uniqueness and the contact QP | dotProduct and mulVec algebra (Matrix.mulVec_sub, dotProduct_sub, Matrix.dotProduct_mulVec for the symmetric cross term), nonnegativity of a dot product of nonnegative vectors (Finset.sum_nonneg), by_contra |  | OK |
| M400 | Coulomb friction as projection onto the friction disk | split_ifs, norm_smul, norm_neg, positivity side conditions (‖v‖ > 0 in the sliding branch), reverse triangle inequality norm_sub_norm_le, scalar multiples of a vector |  | OK |
| M401 | Velocity projection is Gauss's principle of least constraint | Finset sum algebra (Finset.mul_sum, Finset.sum_sub_distrib), positivity of a sum with one positive term (Finset.sum_pos'), mass-weighted orthogonality (Pythagoras in the kinetic metric) |  | OK |
| M402 | Velocity-level constraints drift: the pendulum rod keeps growing | orthogonality from the projection, norm_add_sq_real, inner_smul_right, induction with a carried invariant (x_k ≠ 0), Finset.sum_range_succ |  | OK |
| M403 | Baumgarte stabilization shrinks the constraint error geometrically | inner-product linearity, closed form by induction, tendsto_pow_atTop_nhds_zero_of_abs_lt_one with Tendsto.mul_const, abs_lt |  | OK |
| M404 | Position-based dynamics: projecting a distance constraint | EuclideanSpace ℝ (Fin 3), norm_smul, norm_pos_iff, match_scalars/module for vector identities, field_simp |  | OK |
| M405 | The parallel axis theorem for the inertia tensor of point masses | Matrix ext with Matrix.sum_apply/smul_apply/one_apply/vecMulVec_apply, Finset.sum_smul, the weighted-deviation identity ∑ m_i (r_i - com) = 0, fin_cases on entries, ring |  | OK |
| M406 | Fix your timestep: the accumulator loop is frame-rate independent | well-founded recursion (termination_by/decreasing_by omega) and its unfolding (rw [drain]), Nat.strong_induction_on, Nat.div_eq_sub_div/Nat.mod_eq_sub_mod, list induction generalizing the accumulator, Function.iterate_add_apply, Nat.add_mul_div_left |  | OK |
| M407 | Separating axis test for convex polygons | convexHull_min, convex_halfSpace_lt/gt with (innerₛₗ ℝ v).isLinear, Set.disjoint_left, geometric_hahn_banach_compact_closed, Set.Finite.isCompact_convexHull, InnerProductSpace.toDual (symm, toDual_symm_apply) |  | OK |
| H230 | A speculative-contact ball never penetrates, never gains energy, and comes to rest | max case analysis, nlinarith with case-split hints, an energy variant for liveness (strong induction or contradiction with E ≥ 0), Nat.ceil bounds, fixed point of the step |  | OK |
| H231 | Projected Gauss–Seidel solves a two-contact LCP | 1-D complementarity as a (scaled) projection, Lipschitz bound of max 0 (abs_max_sub_max_le_abs with max_comm), ContractingWith and the Banach fixed point (ContractingWith.fixedPoint, tendsto_iterate_fixedPoint), Real.toNNReal, iterate shifting, Tendsto.prodMk_nhds, continuity of the first-component map |  | OK |
| H232 | An index-reduced pendulum keeps its length, and the rod does no work | HasDerivAt product and sum rules, HasDerivAt.congr_deriv with field_simp, is_const_of_deriv_eq_zero, a two-level argument (C'' = 0 ⇒ C' constant ⇒ C constant) |  | OK |
| H233 | Torque-free rigid body: two conserved quantities and minor-axis stability | HasDerivAt.pow/const_mul/add chains, congr_deriv with field_simp, is_const_of_deriv_eq_zero, a derived conserved quadratic form (\|L\|^2 - 2 I1 T), coefficient comparison, div_le_iff₀ |  | OK |
| H234 | Next-event time advance agrees with fixed-tick simulation | list insertion invariants (List.Pairwise preserved by ins), filter characterization of insertion (List.filter_append), a simulation relation between a priority queue and a calendar of buckets, induction on the bucket list generalizing state and queue, Function.iterate_add_apply, induction on T |  | OK |
| H235 | Rollback netcode converges to the authoritative simulation | inductive reachability (rule induction), a chain invariant over a List (A × S), List.getLast?/append lemmas, structure updates, match/if unfolding, a replay lemma by induction |  | OK |
| M415 | Sweep-and-prune finds exactly the overlapping pairs | `List.pairwise_cons`, `List.Pairwise.imp`, induction on a list under a sortedness hypothesis, an early stop justified by sortedness, `split`, `List.mem_toFinset`, `Finset` extensionality, a `decide` witness | R63 | OK |
| M416 | Causal handlers keep the simulation clock monotone | generalizing a statement by a lower bound t, induction on fuel, induction on the inserted list generalizing the queue, `List.pairwise_cons`, `List.mem_cons`, a `decide` witness with a constant handler | R64 | OK |
| H242 | The Abelian sandpile: every stabilization topples the same sites equally often | `funext` with `split_ifs`, induction on a log generalizing the configuration, `List.erase` with `List.erase_cons_head` / `List.erase_cons_tail`, `List.perm_cons_erase`, `List.Perm.cons`, `List.count_cons`, proof by contradiction | R66 | OK |
