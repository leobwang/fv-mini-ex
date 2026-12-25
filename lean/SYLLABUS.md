# Lean syllabus

What each problem of the Lean track introduces, in order. The track has 851 problems: 193 easy, 416 medium and 242 hard, in 28 topics.
It uses Lean 4.32.0, Mathlib v4.32.0 and physlib.

How to read the tables:

- **Order.** Do the easy tour in ID order. E001–E033, E046–E062 and E076–E086 need core Lean only (the *core tour*)
  and are enough for topics 01–03; the rest of the tour teaches Mathlib, which most other topics need. Medium and hard problems are grouped by topic folder.
  You can do the topics in any order; inside a topic, do its warm-ups first, then follow the IDs, which run in teaching order.
  A problem numbered far above its neighbours fits best after the rest of its topic and tier.
- **New constructs.** In the easy tier: what the problem introduces, about one thing each. In the medium and hard tiers: the
  constructs, library names and proof ideas it combines, and sometimes its subject. "Your own" marks a part that you design,
  such as an invariant.
- **R.** The tag of a problem that also exists in the two other languages, such as `R04`. The table of
  [shared problems](../README.md#shared-problems) gives the three IDs.

[`INDEX.md`](INDEX.md) lists the same problems with links, times and tags. [`REFERENCE.md`](REFERENCE.md) explains the syntax by subject,
and [`TACTIC_STATES.md`](TACTIC_STATES.md) shows common tactics with the proof state before and after.

## How to work through this track

### Short route

Eight easy problems lead to the first medium. By the problems' own estimates they take 16 to 24 minutes.

| Step | Problems |
|---|---|
| First useful proof: a function that meets its specification | E001 → E002 → E003 → E010 → E011 → E012 |
| First inductions, on numbers and on lists | E014 → E015 |
| First medium | M002 |

After M002, go back to the tour, or continue with topic 01.

### The tour in sessions

Each row is one sitting of at most 25 minutes, by the problems' own estimates. The `/` marks a good place to stop halfway.
Afterwards, answer the question with the files closed, and say what would go wrong with a tempting wrong answer. If you cannot,
open the problem named in the question again. The [answers](#answers) are at the end of this file.

| Session | Problems | What it teaches | Question |
|---|---|---|---|
| 1 | E001–E005 / E006–E008 | proofs by computation; `intro`, `exact`, `apply`; `∧`, `∨`, `∃`, `¬` | E007: `p (n + 2)` holds for some natural number `n`. What is the best lower bound you can promise for a number that satisfies `p`? |
| 2 | E009–E012 / E013–E015 | `rw`, `simp`, `omega`; `if`; first inductions | E015: write `len (app (app xs ys) xs)` as a sum of `len xs` and `len ys`. |
| 3 | E016–E019 / E020–E022 | cases on data; structures, inductive types, instances; `calc`, `have`, `funext` | E020: for natural numbers with `a < b`, `b ≤ c` and `c < d`, what is the smallest possible `d - a`? |
| 4 | E023–E024 / E025–E028 | implicit arguments, list lemmas, `∀ x ∈ xs`, `termination_by`, `@[simp]`, `grind` | E025: every member of a list of natural numbers is positive. Triple them all. What is the largest number that every member is now sure to exceed? |
| 5 | E029–E031 / E032–E033 | constructors, definitions of propositions, combining tactics, `Option`, library search | E032: `safeDiv 7 3 = some q`. Is `3 * q` equal to 7? |
| 6 | E034–E038 / E039–E040 | first Mathlib session: `ring`, `linarith`, `norm_num`, `positivity`; parity, divisibility, sets | E040: `A ⊆ B`. Which of the two sets is `A ∩ B`? Give sets for which the other answer is wrong. |
| 7 | E041–E042 / E043–E045 | `push Not`, finite sums, primes, `gcongr`, `field_simp` | E042: `∑ i ∈ range 5, i ^ 2` is 30. What is the sum over `range 6`? |
| 8 | E046–E048 / E049–E051 | term mode, `match` in proofs, theorems that call themselves, naming goals and hypotheses | E048: how is `evenB (2 * n + 1)` related to `evenB (2 * n)`? |
| 9 | E052–E055 / E056–E058 | pairs, structures that extend others, coercions, sections, `Prop` and `Type`, classical logic | E057: a pair holds a number `n` and an index of type `Fin (n + 1)`. Can the index be `n`? |
| 10 | E059–E061 / E062–E064 | list indexing, integer division, `conv`, `Bool` and `Prop`, casts, `simp_rw` | E060: what is `weekday (-8)`? Which comes first, the remainder or the conversion to `Nat`? |
| 11 | E065–E067 / E068–E070 | proofs by contradiction, ε–δ, `linear_combination`, `nlinarith`, junk values, products | E069: what is `(x / 0) * 0` for a real `x`? What does the rule `(x / y) * y = x` need? |
| 12 | E071–E073 / E074–E075 | inequalities between sums, `fin_cases`, complex numbers, matrices, `fun_prop` | E074: indices start at 0. What is the entry in row 1, column 0 of the transpose of `!![1, 2; 3, 4]`? |
| 13 | E076–E079 / E080–E081 | notation, macros, universes, two-argument and mutual recursion, quotients | E081: which of `Parity.mk 6` and `Parity.mk 7` equals `Parity.mk 0`? |
| 14 | E082–E084 / E085–E086 | arrays, bit vectors, functional induction, accumulators, strings | E084: what is the smallest `c` with `n ≤ pred2 (pred2 n) + c` for every `n`? |
| 15 | E087–E089 / E090–E094 | `∃!`, `generalize`, induction from a base, `choose`, `tauto`, `aesop`, `zify`, `interval_cases` | E087: exactly one number satisfies `p`, and both `p a` and `p (b + 1)` hold. What do you know about `a` and `b`? |

- **E048, E089 and E092** are a little longer than the others (3 to 5 minutes). Look at E020 (`calc`) again before E089.
- **E085** is the only easy problem with `induction … generalizing`. Topics 01–03 use it a lot, so do not skip it.

### Core Lean only

These 181 problems need Lean itself and no Mathlib. They make a complete route if you do not want the large install yet.

| Part | Problems |
|---|---|
| Tour | sessions 1 to 5 (E001–E033), E046–E062, E076–E086 |
| Topics 01–03 | all mediums and hards: M001–M050, M410, H001–H028, H236–H241 |
| Warm-ups of later topics | E131, E148, E149, E173, E176, E183, E189, E193 |
| Mediums of later topics | M201–M204, M206, M250, M251, M253–M257, M262, M331, M332, M392, M411–M413 |
| Hards of later topics | H122, H123, H129, H149–H152, H215 |

M036 and H012 import `Std.Tactic.Do`, which comes with Lean. The others import nothing. `./check` needs the full setup. With only
the Lean compiler, run `lean easy/E001_rfl_and_decide/problem.lean` in the folder `lean/`: a hole gives the warning
``declaration uses `sorry` ``. This does not check the frozen text or the banned names.

### Notes in the topic sections

A topic section can start with a line of advice. "M084 → M085" means: do M084 before M085. Without a topic number, a problem
belongs to the same topic or to the tour. "Pause" names a big step, or a good place to stop inside a long problem. The advice is
optional, since every cheatsheet explains what its problem needs.

## Routes through topics 01–10

ID order works everywhere. For these ten topics, this table groups the problems by theme, in an order that also works,
and names what they build on. "→" means "then".

| Topic | Before you start | Medium | Hard |
|---|---|---|---|
| 01 | core tour; for well-founded recursion E026, for quotients E081 | M001–M005 (induction, inductive predicates) → M006–M010 (dependent types, classes, `Decidable`) → M011–M014 | H001–H003 (logic) → H004–H006 (well-foundedness, rewriting) → H007 → H008 → H009 |
| 02 | core tour; list indexing E059, `fun_induction` E084 | M015–M018 (accumulators, termination, loops) → M020–M024 (lists) → M025–M033 (searches, arithmetic, merging) → M019, M034, M035, M037 (trees, queues) → M036 (`mvcgen`) → M410 | H010, H011 (sorting) → H012, after M036 → H013–H018 → H236, H237 (quicksort, heapsort) → H238–H241 (edit distance, graphs, union-find) |
| 03 | core tour; topic 01 up to M005 | M038–M041 (expressions) → M042–M045 (IMP, Hoare rules), M050 → M046, M047 (static analyses) → M048, M049 (typed lambda calculus) | H019–H021 → H022 → H023–H025 (IMP) → H026–H028 (lambda calculus, combinators) |
| 04 | E034–E045, E063–E075 | M051, M052, M056 (sums, counting) → M055, M057, M053 (primes, `ZMod`) → M054, M059, M060, M063 (groups) → M058, M061, M064, M065 (congruences) → M062 (polynomials) | H029–H038 in order |
| 05 | E034–E045, E065, E066 | M069–M071, M077 (sets, countability) → M066, M072 (inequalities) → M067, M068, M073, M076, M078 (ε-N, ε-δ) → M074, M075 (suprema) | H039, H040 (sets) → H041–H044 (completeness of ℝ) → H045–H047 (compactness, metric spaces) → H049 → H048 (calculus) |
| 06 | E095–E103; limits from topic 05 | M079–M082 (events) → M084, M085, M087–M093 (expectation, variance) → M083, M101, M086, M094–M096, M099 (distributions) → M097, M098 (chains, likelihood) → M100 (conditional expectation) | H052, H051 (events) → H053–H055 (counting, linearity) → H056, H057 (inequalities) → H050, H058 (laws of large numbers) → H059 → H060, H061 (conditional expectation, martingales) |
| 07 | E104–E108; topic 05 up to H049 for H067 | M102–M105 (floating point) → M106–M109 (iteration) → M110–M112 (approximation) → M113–M116 (quadrature, interpolation) → M117–M119, M122, M123, M408, M409 (recurrences, ODE methods) → M120, M121, M124, M125 (conditioning, nodes) | H062 after M106, H064 after M109, H065 and H066 after M111, H067 and H068 after M113 and M116, H069 after M104, H070 and H071 after M120, H072 after M119, H073 after M118 → H063, H074, H075 |
| 08 | E109–E114; matrices E074, complex numbers E073 | M126–M128 (one qubit) → M129, M130, M132, M131 (circuits) → M133, M134, M137, M136 (states) → M135, M138, M139 (measurement, entropy) → M140–M143 (no-go theorems, Bell tests) → M144–M147 (channels, distances) → M148, M149 | H076, H078 (state geometry) → H079, H080, H077, H081 (inner products; H081 uses the identity of M142) → H083–H086 (algorithms) → H087, H088 (gates, dynamics) → H082, after M147 |
| 09 | E115–E121; calculus and limits from topic 05 | M150–M154 (canonical ensemble) → M155, M157, M161, M173 (the `Temperature` API) → M156, M160, M162 (limits, derivatives) → M158, M159, M163 (entropy, counting) → M164–M166 (Ising) → M167, M170, M168, M169, M171 (tight binding) → M172 (Hubbard) | H089–H094 (thermodynamics) → H095–H097, H102 (Ising), H098 (mean field) → H099, H100 (tight binding) → H101 (Hubbard) |
| 10 | E122–E127; E045, E063, E067, E068 | M174–M180 (relativity) → M181–M184 (vector calculus) → M185, M192 (oscillator) → M186 (electromagnetism) → M187 (Hermite polynomials) → M188, M189 (units) → M190, M191 (anomalies) | H103–H105, H107, H108 (relativity) → H106, H109, H110 (fields, waves) → H111–H113 (oscillator) → H114 (quantum oscillator) → H115 (anomalies) |

## Easy

### Tour (E001–E094)

| ID | Title | New constructs | R |
|---|---|---|---|
| E001 | rfl, decide, #eval | rfl, decide, #eval, def |  |
| E002 | Factorial by pattern matching | def, match, structural recursion |  |
| E003 | intro, exact, apply | intro, exact, apply |  |
| E004 | Term-mode proofs | fun, anonymous constructor, term mode |  |
| E005 | And and Iff | constructor, obtain, rintro, Iff |  |
| E006 | Or | cases, rcases, left, right, Or |  |
| E007 | Exists | Exists, exists, obtain, anonymous constructor |  |
| E008 | Not and False | Not, False, absurd, contradiction, exfalso |  |
| E009 | Rewriting | rw, rw ←, rw at |  |
| E010 | simp | simp, simp only, simp at, simp [f] |  |
| E011 | omega | omega, Nat subtraction, Int, casts |  |
| E012 | Absolute value | if-then-else, split, unfold | R01 |
| E013 | Max of two | by_cases | R02 |
| E014 | Induction on Nat | induction, Nat |  |
| E015 | Induction on lists | induction, List |  |
| E016 | Bool and Option cases | cases, Bool, Option, <;> |  |
| E017 | Structures | structure, fields, projections |  |
| E018 | Inductive types | inductive, match, cases |  |
| E019 | Add instance | instance, Add, type classes, ext |  |
| E020 | calc | calc, Nat.add_mul |  |
| E021 | have, show, suffices | have, show, suffices |  |
| E022 | funext | funext, Function.comp |  |
| E023 | Implicit arguments | implicit arguments, @, named arguments |  |
| E024 | List library facts | List.map, List.filter, List.foldl, simp lemmas |  |
| E025 | Bounded quantifiers | ∀ x ∈ xs, List.mem_map, List.mem_append |  |
| E026 | termination_by | termination_by, well-founded recursion, rw unfold |  |
| E027 | simp lemmas | @[simp], attribute, simp |  |
| E028 | grind | grind |  |
| E029 | Constructor injectivity | injection, nomatch, nofun, noConfusion |  |
| E030 | Prop-valued definitions | def Prop, unfold, show |  |
| E031 | Tactic combinators | <;>, all_goals, refine, first, assumption |  |
| E032 | Option-returning functions | Option, if-then-else, match |  |
| E033 | Library search | exact?, apply?, library names |  |
| E034 | ring | ring |  |
| E035 | linarith | linarith |  |
| E036 | norm_num | norm_num |  |
| E037 | positivity | positivity |  |
| E038 | Even and Odd | Even, Odd, obtain rfl |  |
| E039 | Divisibility | Dvd, dvd_add, Dvd.intro |  |
| E040 | Set extensionality | Set, ext, membership, subset |  |
| E041 | use and push Not | use, push Not, push_neg |  |
| E042 | Finset sums | Finset.sum, Finset.range, sum_range_succ |  |
| E043 | Primes by norm_num | Nat.Prime, norm_num |  |
| E044 | gcongr | gcongr, monotonicity |  |
| E045 | field_simp | field_simp, ring |  |
| E046 | Term-mode sugar | term mode, dot notation, anonymous hypothesis, ▸, let pattern, show from |  |
| E047 | match in proofs | match, tactic-mode match, term-mode match |  |
| E048 | Recursive theorems | recursion, match, two-step induction |  |
| E049 | Naming goals | case, next, rename_i, intros, inaccessible names |  |
| E050 | Managing hypotheses | specialize, replace, subst, rw at |  |
| E051 | Congruence | congrArg, congrFun, congr |  |
| E052 | Pairs | Prod, .1, .2, Prod.ext, pattern lambda |  |
| E053 | Structures with extends | structure, extends, toParent, functional update |  |
| E054 | Deriving instances | deriving, DecidableEq, Repr, BEq, decide on data |  |
| E055 | Coercions | Coe, @[coe], ↑, coercion unfolding |  |
| E056 | Sections and variables | section, variable, include, namespace, open in |  |
| E057 | Prop vs Type | proof irrelevance, Subtype, Sigma, Exists |  |
| E058 | Classical logic | Classical.em, Classical.byContradiction, by_cases, absurd |  |
| E059 | Indexing lists | getElem, xs[i], xs[i]'h, xs[i]?, dependent if |  |
| E060 | Int division conventions | Int.ediv, Int.emod, tdiv, toNat, natAbs, omega |  |
| E061 | conv mode | conv, lhs, arg, intro, conv at, conv in, rw occs |  |
| E062 | Bool vs Prop | Bool, decide, = true, beq_iff_eq, List.all |  |
| E063 | Casts | push_cast, norm_cast, exact_mod_cast, Nat.cast |  |
| E064 | simp_rw | simp_rw, rewriting under binders |  |
| E065 | contrapose! and by_contra! | contrapose!, by_contra!, push Not |  |
| E066 | ε–δ binders and abs | ∀ ε > 0, binder predicates, abs_sub_lt_iff, Set.Icc |  |
| E067 | linear_combination | linear_combination, equational reasoning |  |
| E068 | nlinarith with hints | nlinarith, product hints, sq_nonneg |  |
| E069 | Junk values | division by zero, Real.sqrt, Real.log, total functions |  |
| E070 | Products and Fin sums | Finset.prod, prod_range_succ, prod_const, Fin.sum_univ_succ, Fin.sum_univ_three |  |
| E071 | gcongr under sums | gcongr with, Finset.sum, Finset.prod, monotonicity |  |
| E072 | fin_cases and vectors | fin_cases, ![..], Fin, ZMod, simp_all |  |
| E073 | Complex numbers | Complex, re, im, I, conj, Complex.ext, normSq, ring_nf |  |
| E074 | Matrix notation | Matrix, !![..], ![..], mulVec, transpose, det_fin_two, fin_cases |  |
| E075 | fun_prop | fun_prop, Continuous, Differentiable, ContinuousAt, disch |  |
| E076 | Notation | infixl, infixr, notation, precedence, associativity |  |
| E077 | Tactic macros | macro, syntax, macro_rules, tactic quotation, first |  |
| E078 | Universe polymorphism | universe, Type u, Sort u |  |
| E079 | Recursion on two arguments | pattern matching on two args, lexicographic termination, Ackermann |  |
| E080 | Mutual recursion | mutual, Bool, recursive theorem |  |
| E081 | Quotients | Setoid, Quotient.mk, Quotient.lift, Quotient.sound, Quotient.exact |  |
| E082 | Arrays | Array, #[..], push, size, getElem?, unfold, if_neg |  |
| E083 | Bit vectors | BitVec, literals, wraparound, bitwise ops, bv_omega |  |
| E084 | Functional induction | fun_induction, fun_cases, with case names |  |
| E085 | where and let rec | where, let rec, auxiliary definitions, induction generalizing |  |
| E086 | Strings and chars | String, Char, toList, List.countP, decide on literals |  |
| E087 | Unique existence | ExistsUnique, ∃!, anonymous constructor, obtain |  |
| E088 | set and generalize | generalize, set, abbreviations, rcases rfl |  |
| E089 | Induction from a base | Nat.le_induction, induction using, calc |  |
| E090 | choose | choose, Exists.choose, Skolem functions, noncomputable |  |
| E091 | tauto and aesop | tauto, aesop, automation, Set.subset_def |  |
| E092 | zify and lift | zify, lift, norm_cast, Nat subtraction |  |
| E093 | abel and group | abel, group, AddCommGroup, Group, nsmul |  |
| E094 | interval_cases | interval_cases, bounded case split |  |

### Warm-ups (E095–E193)

**Pause:** E136, E138, E147, E156, E163 and E176 hold two or more results. Finish the first, take a break, and then go on. In E138
the first theorem is the long one, and the second one uses it.

#### 06_probability_and_statistics

| ID | Title | New constructs | R |
|---|---|---|---|
| E095 | Events and probability measures | IsProbabilityMeasure, ENNReal, Measure.real, measure_mono, complement |  |
| E096 | Expectation is linear | integral, μ[X] notation, Integrable, integral_add, integral_const |  |
| E097 | Variance of an affine map | variance, Var notation, AEStronglyMeasurable |  |
| E098 | A fair die | PMF, uniformOfFintype, toMeasure, integral_eq_sum, Fin |  |
| E099 | Independent random variables | IndepFun, ⟂ᵢ notation, integral_mul_eq_mul_integral |  |
| E100 | Conditional probability | cond, conditional probability notation, cond_apply, ENNReal inverse |  |
| E101 | Laws: the Gaussian | HasLaw, gaussianReal, distribution of a random variable |  |
| E102 | Jensen's inequality | ConvexOn, map_integral_le, side conditions |  |
| E103 | Conditional expectation | condExp, sub-σ-algebra, Measurable[m] |  |

#### 07_numerical_analysis

| ID | Title | New constructs | R |
|---|---|---|---|
| E104 | Polynomial evaluation | Polynomial, eval, C, X, IsRoot, simp |  |
| E105 | Derivatives with HasDerivAt | HasDerivAt, deriv, product rule, congr_deriv |  |
| E106 | Interval integrals | intervalIntegral, integral_pow, integral_add, IntervalIntegrable |  |
| E107 | Contractions and fixed points | LipschitzWith, ContractingWith, IsFixedPt, NNReal |  |
| E108 | Floor and round | Int.floor, round, casts, Int.floor_eq_iff |  |

#### 08_quantum_computing

| ID | Title | New constructs | R |
|---|---|---|---|
| E109 | Pauli matrices | Matrix, !![..], mul_fin_two, one_fin_two, Complex.I, smul |  |
| E110 | The unitary group | Matrix.unitaryGroup, conjTranspose, star, Submonoid.mul_mem, ext, fin_cases |  |
| E111 | Kronecker products of gates | kroneckerMap, ⊗ₖ, mul_kronecker_mul, one_kronecker_one, rw ← |  |
| E112 | Kets and bra-kets | Ket, Bra, Braket.dot, Ket.basis, structure literal |  |
| E113 | Density matrix of a pure state | MState, MState.pure, MState.m, Born rule, conj, exact_mod_cast |  |
| E114 | CNOT makes a Bell state | Fin 2 × Fin 2, mulVec, Kronecker, ext on pairs, Fintype.sum_prod_type |  |

#### 09_condensed_matter

| ID | Title | New constructs | R |
|---|---|---|---|
| E115 | Temperature and β | Temperature, inverse temperature, NNReal coercions, positivity, field_simp, gcongr |  |
| E116 | Two-state partition function | CanonicalEnsemble, twoState, partitionFunction, Fin.sum_univ_two |  |
| E117 | Infinite temperature counts states | mathematicalPartitionFunctionBetaReal, Finset.sum_const, simp |  |
| E118 | Ising bond energy | Bool, cases, spin variables, simp with definitions |  |
| E119 | Tight-binding bandwidth | TightBindingChain, energyEigenvalue, abs, subtypes |  |
| E120 | Heat capacity is non-negative | heatCapacity, fluctuation-dissipation, instance arguments, integral_nonneg |  |
| E121 | Energy expectation values are real | hermiticity, inner_conj_symm, Complex.im |  |

#### 10_physics_with_PhysLean

| ID | Title | New constructs | R |
|---|---|---|---|
| E122 | Minkowski interval of an event | Lorentz.Vector, minkowskiProduct, properTime, Real.sqrt |  |
| E123 | Angular frequency of the oscillator | structure fields, field_simp |  |
| E124 | Quantum oscillator level spacing | unfold, push_cast, ring, Nat cast |  |
| E125 | Momentum is dimensionally correct | WithDim, Dimension, IsDimensionallyCorrect, scaleUnit |  |
| E126 | Hypercharge cancels the linear anomalies | anomaly cancellation, linear maps, decomp lemmas |  |
| E127 | Divergence of the position field | Space, Space.div, ∂[i], Finset.sum_const |  |

#### 11_formal_languages_and_compilers

| ID | Title | New constructs | R |
|---|---|---|---|
| E128 | Running a DFA on a word | DFA structure (step/start/accept), DFA.accepts, DFA.mem_accepts, DFA.eval, DFA.evalFrom = List.foldl, simp / rfl unfolding |  |
| E129 | A regular expression matches a word | RegularExpression constructors and `*` (comp), matches'_mul / matches'_star / matches'_char, Language `*` and `∗` (open Computability), Language.append_mem_mul, Language.join_mem_kstar with L := [[b],[b]], singleton-language membership by rfl |  |
| E130 | A two-step context-free derivation | ContextFreeGrammar, ContextFreeRule, Symbol.terminal/nonterminal, mem_language_iff, Produces, ContextFreeGrammar.Derives.trans_produces, ContextFreeGrammar.Produces.single, ContextFreeRule.Rewrites.head / .cons, Finset membership by simp |  |

#### 12_computer_architecture_and_memory_models

| ID | Title | New constructs | R |
|---|---|---|---|
| E131 | Full adder cell | Bool.toNat, ^^, Bool.atLeastTwo, exhaustive case split (cases <;> cases <;> cases <;> rfl, decide +revert) |  |
| E132 | Register file with hardwired x0 | Function.update, Function.update_self, Function.update_of_ne, if_pos/if_neg (rw [wr, if_neg h]) |  |
| E133 | Running the tiny ISA: XOR swap and aliasing | ISA semantics, symbolic execution, Function.update, BitVec xor, simp |  |
| E134 | An SC interleaving witness | Relation.ReflTransGen, .refl/.tail (or .head/.single), anonymous-constructor witness, rfl for the guards |  |

#### 13_distributed_systems

| ID | Title | New constructs | R |
|---|---|---|---|
| E135 | Majority quorums intersect | Finset (Fin n) as a quorum, Finset.card, Finset.inter_nonempty_of_card_lt_card_add_card, Finset.subset_univ, Fintype.card_fin, omega |  |
| E136 | Happens-before through a message | Relation.TransGen (single, head), constructors of an inductive step relation, the frozen Exec structure |  |
| E137 | G-counter merge keeps every increment | distributed, CRDT, G-counter, Pi lattice, ⊔, unfold, Pi.sup_apply, Finset.sum_le_sum, le_max_left |  |
| E138 | A lock server: an inductive invariant over reachable states | Reachable via Relation.ReflTransGen, induction on reachability, cases on Next, Function.update_apply |  |

#### 14_networks

| ID | Title | New constructs | R |
|---|---|---|---|
| E139 | A run through a lossy channel | networks, lossy channel, retransmission, transition system, structure update, inductive relation, Relation.ReflTransGen, Relation.ReflTransGen.head, Relation.ReflTransGen.single, Relation.ReflTransGen.tail |  |
| E140 | A distance-vector round is never worse than a neighbour's offer | routing, distance vector, ENat (ℕ∞), Finset.inf, Finset.inf_le, if_neg |  |
| E141 | NetKAT: a write followed by its own test | Set, ⋃ x ∈ s, funext, Set.biUnion_singleton, Function.update_self, if_pos |  |
| E142 | The geometric queue-length law sums to one | HasSum, hasSum_geometric_of_lt_one, HasSum.mul_left, mul_inv_cancel₀ |  |

#### 15_databases

| ID | Title | New constructs | R |
|---|---|---|---|
| E143 | Cascaded selections merge into one | inductive RA : ℕ → Type, evalSet, Set.ext, simp with Bool.and_eq_true, tauto |  |
| E144 | Selection over UNION ALL keeps multiplicities | Multiset, Multiset.count, Multiset.filter, + as UNION ALL, Multiset.filter_add, Multiset.count_add, Multiset.count_filter |  |
| E145 | WHERE x = NULL returns nothing | inductive TV, Option as NULL, List.filter, List.filter_eq_nil_iff, cases on Option |  |
| E146 | Trivial functional dependencies hold | Agree, SatFD, Finset subset, intro |  |
| E147 | A serialization order rules out 2-cycles | structure Op, Conflict, Edge (recursive precedence graph), SerializableBy, omega |  |

#### 16_security

| ID | Title | New constructs | R |
|---|---|---|---|
| E148 | Security labels and low-equivalence | security lattice as an inductive, case analysis on labels, Equivalence structure (refl/symm/trans) |  |
| E149 | One-time pad decrypts | BitVec xor, rw with BitVec.xor_assoc / xor_self / xor_zero |  |
| E150 | Diffie-Hellman key agreement | ZMod p, pow_mul, mul_comm, unfolding defs |  |

#### 17_ml_theory_and_llm_math

| ID | Title | New constructs | R |
|---|---|---|---|
| E151 | Softmax is an order-preserving probability vector | softmax, Real.exp, unfold, positivity, Finset.sum_div, div_self, gcongr |  |
| E152 | A bias-free ReLU layer is positively homogeneous | funext, Matrix.mulVec_smul, Pi.smul_apply, mul_max_of_nonneg; `open Matrix` for *ᵥ |  |
| E153 | Dual numbers carry a derivative | DualNumber, DualNumber.eps_mul_eps, TrivSqZeroExt.ext, TrivSqZeroExt.fst_mul / snd_mul, pow_two |  |

#### 18_quantitative_finance

| ID | Title | New constructs | R |
|---|---|---|---|
| E154 | Call minus put is a forward | max, le_total case split, max_eq_left/max_eq_right, le_max_left/le_max_right |  |
| E155 | The risk-neutral probability of a binomial step | noncomputable def, unfold, field_simp with a ≠ 0 side fact, ring |  |
| E156 | Spot an arbitrage | unfolding definitions, Fin.sum_univ_two, ![..] evaluation, Bool cases, norm_num, Or.inr with an explicit state |  |

#### 19_randomized_algorithms_and_economics

| ID | Title | New constructs | R |
|---|---|---|---|
| E157 | A uniform shuffle of three cards | Equiv.Perm as a deck, PMF.uniformOfFintype on permutations, Fintype.card_perm, Nat.factorial, ℝ≥0∞ numerals |  |
| E158 | Blocking pairs in a 2×2 marriage market | vector literals ![..] as rank tables, unfolding a Prop definition, decide on Fin quantifiers |  |
| E159 | Second-price auction with two bidders | noncomputable def with if, split_ifs, linarith; the definition of a dominant strategy |  |
| E160 | Running the LZ77 decoder | List.foldlM in the Option monad, evaluating a definition by rfl/decide, an inductive token type |  |

#### 20_control_and_real_time

| ID | Title | New constructs | R |
|---|---|---|---|
| E161 | Saturation keeps a command in range | Set.mem_Icc, le_max_left, max_le, min_le_left, max_eq_right/min_eq_right, anonymous constructor |  |
| E162 | A quadratic Lyapunov candidate | Matrix.mulVec, dotProduct, Fin.sum_univ_two, simp unfolding, ring |  |
| E163 | Trajectory of a linear state-space system | structural recursion on time, induction, Matrix.mulVec_mulVec, pow_succ' |  |
| E164 | Utilization of a periodic task set | Fin.sum_univ_three, Nat cast to ℚ, Matrix.cons_val, norm_num |  |
| E165 | Service received under a schedule | Option-valued schedules, Finset.filter, Finset.card, decide |  |

#### 21_memory_hierarchy

| ID | Title | New constructs | R |
|---|---|---|---|
| E166 | Roofline: the ridge point | the roofline definition, min_eq_left / min_eq_right, div_le_iff₀ / le_div_iff₀ |  |
| E167 | A paging run by hand | the shared Run inductive, constructor application `.load/.hit/.evict`, named implicit argument `(v := 2)`, decide for side conditions |  |
| E168 | FIFO's Belady anomaly | decide on a computable cache simulator, structural recursion on the request list |  |
| E169 | Hamming(7,4) codewords have zero syndrome | ZMod 2, !![..] matrix literals, *ᵥ (open Matrix), Pi.single, decide over Fin 4 → ZMod 2 |  |

#### 22_interconnects_and_collectives

| ID | Title | New constructs | R |
|---|---|---|---|
| E170 | Collectives as functions: all-gather after reduce-scatter is all-reduce | collectives, all-reduce, reduce-scatter, all-gather, funext, rw, Finset.sum |  |
| E171 | Ring addressing with ZMod n | ZMod, NeZero, ZMod.val, ring, ZMod.natCast_self, Function.bijective_iff_has_inverse |  |
| E172 | Tensor-parallel shards: a column split gathers, a row split reduces | Fin k × Fin m index splitting, rfl, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, ext + simp |  |
| E173 | A unidirectional 4-ring has a cyclic channel dependency graph | Relation.TransGen, Relation.TransGen.single/tail, show … from rfl |  |

#### 23_gpu_kernels

| ID | Title | New constructs | R |
|---|---|---|---|
| E174 | The naive GEMM kernel is matrix multiplication | Matrix as a function Fin m → Fin n → ℤ, Matrix.mul_apply, Matrix.ext / ext i j, ∑ over Fin k |  |
| E175 | Rescaling a running exponential | Real.exp_add, sub_add_sub_cancel, Finset.sum_mul |  |
| E176 | Global thread id decodes to block and thread | Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt, Nat.mod_eq_of_lt |  |
| E177 | An XOR swizzle is an involution over GF(2) | ZMod 2, GF(2), Matrix, !![..], *ᵥ, decide, ext, fin_cases, CharTwo |  |

#### 24_trading_and_market_microstructure

| ID | Title | New constructs | R |
|---|---|---|---|
| E178 | Quotes in ticks: the spread is the round-trip cost | structure with ℤ fields, field projection, unfold, ring, mul_pos |  |
| E179 | Trading at the mark does not change marked wealth | structure over ℚ with an ℤ field, ↑ casts, push_cast, ring |  |
| E180 | Triangular arbitrage as a negative log-cycle | Real.log_mul, Real.log_pos_iff, positivity side conditions |  |
| E181 | Bid-ask bounce on a 32-outcome model | uniform expectation on an explicit Fintype, Fintype.sum_prod_type (with Fintype.sum_bool, a simp lemma), simp with the defs, ring |  |

#### 25_os_theory

| ID | Title | New constructs | R |
|---|---|---|---|
| E182 | A store changes only its own process's memory | Function.update, Function.update_of_ne, Function.update_self |  |
| E183 | Two-stage lookup with Option.bind | Option.bind, Option.bind_eq_some_iff, partial maps as α → Option β |  |

#### 26_robotics_geometry_and_estimation

| ID | Title | New constructs | R |
|---|---|---|---|
| E184 | A yaw rotation lies in SO(3) | Matrix.specialOrthogonalGroup, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', det_fin_three, ext/fin_cases, Real.sin_sq_add_cos_sq |  |
| E185 | Composing rigid transforms | structure over a Submonoid subtype, coercion ↑, Submonoid.coe_mul, Matrix.mulVec_mulVec, Matrix.mulVec_add, add_assoc |  |
| E186 | Pinhole camera: back-projection at known depth | field_simp with nonzero hypotheses, funext over Fin 3 (ext i; fin_cases i), ![..] vector notation |  |

#### 27_robot_planning_and_learning_theory

| ID | Title | New constructs | R |
|---|---|---|---|
| E187 | One Bellman backup on a two-state docking MDP | MDP structure with proof fields, qval / bellman as Finset.sup' over univ, Fin.univ_succ, Fin.sum_univ_two, norm_num |  |
| E188 | The sup norm on value functions | norm_le_pi_norm, pi_norm_le_iff_of_nonneg, Real.norm_eq_abs, Pi.sub_apply |  |
| E189 | Ticking a behavior tree | nested inductive with List children, mutual structural recursion, decide / rfl on a concrete evaluation |  |

#### 28_simulation_contact_and_dynamics

| ID | Title | New constructs | R |
|---|---|---|---|
| E190 | Newton's restitution law for a 1-D impulse collision | noncomputable def with let, Prod projections, simp only unfolding, field_simp, ring |  |
| E191 | A single contact is a complementarity problem solved by a projection | Prop-valued def, iff, max, case split on the sign of a |  |
| E192 | The tangential part of a contact velocity | EuclideanSpace ℝ (Fin 2), ⟪·,·⟫_ℝ with open scoped InnerProductSpace, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq |  |
| E193 | Simulation as a pure function: restoring a snapshot and replaying | simulation, determinism, replay, List.foldl, foldl_append, take_append_drop |  |

## Medium

### 01_logic_and_types

Inductive predicates, dependent types, type classes, quotients, constructive logic, well-foundedness, proof by reflection.

**Before you start:** E014, E015 (induction) and E085 (`generalizing`). Do M002 before M001: in M002 a plain induction is enough,
while M001 needs an induction hypothesis that holds for every list.

| ID | Title | New constructs | R |
|---|---|---|---|
| M001 | take and drop | induction generalizing, List, cases |  |
| M002 | Peano addition is commutative | inductive, helper lemmas, induction |  |
| M003 | Postage stamps | strong induction, Nat.strongRecOn |  |
| M004 | Even as an inductive predicate | inductive Prop, induction on derivations, cases inversion |  |
| M005 | Reflexive-transitive closure | inductive Prop, parameters, induction on derivations |  |
| M006 | Fin n | Fin, dependent types, Fin.ext, Fin.last, castSucc |  |
| M007 | Subtypes | Subtype, val, property, Subtype.ext |  |
| M008 | Length-indexed vectors | indexed inductive, dependent pattern matching |  |
| M009 | A monoid class with laws | class, instance, proof fields, type classes |  |
| M010 | Decidable instance | Decidable, DecidablePred, decidable_of_iff, decide |  |
| M011 | Lawvere's fixed-point theorem | diagonal argument, congrFun, funext, propext, cast |  |
| M012 | Depth-indexed stack code | indexed families, dependent pattern matching, typed compiler, induction generalizing, fun_induction |  |
| M013 | Type-safe sprintf | dependent types, type-level functions, your own definition, accumulator generalisation |  |
| M014 | A hand-built state monad and tree relabelling | Monad instance, LawfulMonad, do-notation, induction generalizing, List.range' |  |

### 02_verified_programs

Verified functional programs: sorting, searching, trees, graphs, edit distance, LEB128, `mvcgen`.

**Before you start:** E015 (lists), E026 (`termination_by`), E084 (`fun_induction`), E085 (`generalizing`). M030 → M031.
**Pause:** in M030, prove `merge_perm` before `merge_sorted`. In M034, do the queue laws first and the cost bound in a second
sitting. Before M410, check by hand that one byte below 128 decodes correctly in front of any other bytes.

| ID | Title | New constructs | R |
|---|---|---|---|
| M015 | Sum by accumulator | accumulator, induction generalizing, loop invariant | R03 |
| M016 | Reverse with an accumulator | accumulator, List.reverse, getElem? | R07 |
| M017 | Quicksort terminates | decreasing_by, termination_by, fun_induction |  |
| M018 | Count with a for loop | Id.run, do, for, let mut, foldl | R06 |
| M019 | BST insert | inductive tree, inductive invariant, recursive Prop |  |
| M020 | Insertion sort | inductive Sorted, List.Perm, induction on derivations | R14 |
| M021 | Partition is a permutation | List.Perm, List.filter, pairs |  |
| M022 | Linear search | Option, xs[i]?, induction generalizing | R04 |
| M023 | Max of a non-empty list | non-empty list, max, induction generalizing | R05 |
| M024 | Is sorted | List.Pairwise, Bool vs Prop, fun_induction | R08 |
| M025 | Binary search | Array, termination_by, fun_induction, range invariant | R09 |
| M026 | Fibonacci, iterative | accumulator pair, induction generalizing | R10 |
| M027 | Fast exponentiation | fun_induction, Nat.pow lemmas, let | R11 |
| M028 | Integer square root | recursion, nonlinear facts via omega atoms | R12 |
| M029 | GCD by Euclid | well-founded recursion, fun_induction, divisibility | R13 |
| M030 | Merge sorted lists | lexicographic termination, List.Perm, List.Pairwise | R15 |
| M031 | Dedup a sorted list | List.Pairwise, strict order, fun_induction | R16 |
| M032 | Palindrome | Bool check, getElem?, List.ext_getElem? | R17 |
| M033 | Prefix sums | List.map, List.take, getElem?, induction generalizing | R18 |
| M034 | Two-stack queue | data abstraction, abstraction function, Option, split, amortized cost, potential function |  |
| M035 | Iterative in-order traversal | explicit stack, termination_by, well-founded recursion, equation lemmas, generalising the stack |  |
| M036 | Hoare triples for a for-loop (mvcgen warm-up) | Std.Do, Hoare triple, mvcgen, loop invariant, Id.run |  |
| M037 | Rose trees: nested inductives | nested inductive types, structural recursion through map, recursive theorems, List.map_congr_left |  |
| M410 | LEB128 varint codec | fun_induction on a well-founded def and on a decoder (with `generalizing x n`), UInt8 ↔ Nat (UInt8.lt_iff_toNat_lt, UInt8.toNat_lt), Nat div/mod with omega, List.take_succ_cons, Option injection | R31 |

### 03_semantics

IMP and typed lambda calculi: small-step and big-step semantics, Hoare logic, type safety, abstract interpretation, normalisation.

**Before you start:** E018 (inductive types) and M001–M005 (topic 01). M040 → M041; M044 → M050, which are the two halves of one
result: the interpreter is sound, and it is complete.

| ID | Title | New constructs | R |
|---|---|---|---|
| M038 | Constant folding | inductive, evaluator, compiler optimisation, split |  |
| M039 | Except evaluator | Except, do notation, throw, monadic code |  |
| M040 | Small-step arithmetic: progress and determinism | small-step semantics, inductive relation, cases inversion, induction on derivations |  |
| M041 | Small-step arithmetic reaches its value | multi-step closure, congruence lemmas, Star, evaluator agreement |  |
| M042 | The substitution lemma | syntactic substitution, induction on expressions, update, Hoare assignment rule |  |
| M043 | Program equivalence in IMP | behavioural equivalence, big-step inversion, loop unrolling, congruence |  |
| M044 | A fuel-based interpreter is sound and monotone | interpreter with fuel, Option, split at, induction on fuel |  |
| M045 | Hoare rules are sound | Hoare logic, partial correctness, loop invariant, generalize |  |
| M046 | Sign analysis is sound | abstract interpretation, concretisation, case analysis, Int sign lemmas |  |
| M047 | Liveness analysis for straight-line code | dataflow analysis, backward analysis, agreement lemma, List.filter |  |
| M048 | de Bruijn shifting | de Bruijn indices, binders, cutoff, induction generalizing, if-splitting |  |
| M049 | A type checker for STLC | simply typed lambda calculus, Option, soundness and completeness |  |
| M050 | A fuel-based interpreter is complete | interpreter with fuel, completeness, induction on derivations, max of fuels, monotonicity |  |

### 04_algebra_and_number_theory

Primes, congruences, `ZMod`, groups, Lagrange, sums of squares, Gaussian integers.

**Before you start:** E034 (`ring`), E038, E039 (parity, divisibility), E042 (sums), E043 (primes). M051 → M052: try the second
induction without the sheet. **Pause:** before M059, show on paper that if `f` sends `a` and `b` to 1, then it also sends
`a * b⁻¹` to 1.

| ID | Title | New constructs | R |
|---|---|---|---|
| M051 | Gauss sum | Finset.sum, induction, sum_range_succ, ring |  |
| M052 | Geometric sum | Finset.sum, induction, ring |  |
| M053 | Sums of two squares mod 4 | ZMod, Int.cast, push_cast, decide |  |
| M054 | Exponent-2 groups are abelian | Group, inverses, calc |  |
| M055 | Primes and products | Nat.Prime, Euclid's lemma, divisibility |  |
| M056 | Counting with Finset.filter | Finset.filter, Finset.card, induction |  |
| M057 | Solving x² = 4 | mul_eq_zero, factoring, linarith |  |
| M058 | Casting out nines | Nat.ModEq, Nat.digits, strong induction, calc |  |
| M059 | The kernel of a homomorphism | Subgroup, MonoidHom, structure instance, map_mul |  |
| M060 | Cayley's theorem | Equiv, Equiv.Perm, MonoidHom, structure instance, ext |  |
| M061 | Chinese remainder theorem | Int.ModEq, IsCoprime, divisibility witnesses, linear_combination |  |
| M062 | Irreducible quadratics | Polynomial, Irreducible, IsRoot, compute_degree |  |
| M063 | Finiteness arguments in algebra | Finite, injective iff surjective, Nat.card, IsCyclic, zpowers |  |
| M064 | Infinitely many primes ≡ 1 mod 4 | ZMod, casts, Fact, Nat.Prime |  |
| M065 | Infinitely many primes ≡ 3 mod 4 | Nat.mul_mod, interval_cases, factorial, nat subtraction |  |

### 05_analysis_and_sets

ε-N and ε-δ arguments, sup and inf, compactness, fixed points, countability, mean value theorem.

**Before you start:** E034–E045, E066 (ε–δ), E068 (`nlinarith`). For the sets, E040.

| ID | Title | New constructs | R |
|---|---|---|---|
| M066 | Bernoulli's inequality | induction, nlinarith, casts |  |
| M067 | 1/(n+1) tends to 0 | epsilon-N, Archimedean, abs |  |
| M068 | Limit of a sum | epsilon-N, epsilon/2, max, triangle inequality |  |
| M069 | Injective and surjective | Function.Injective, Function.Surjective, composition |  |
| M070 | Image and preimage | Set.image, Set.preimage, ext |  |
| M071 | Cantor's theorem | diagonal argument, Set, Function.Surjective |  |
| M072 | AM-GM for two reals | nlinarith, sq_nonneg, Real.sqrt |  |
| M073 | x² is continuous (ε-δ) | epsilon-delta, min, abs, gcongr |  |
| M074 | Computing a supremum | sSup, IsLUB, Archimedean |  |
| M075 | Monotone convergence | sSup, epsilon-N, exists_lt_of_lt_csSup |  |
| M076 | Uniform limits are continuous | epsilon/3, uniform convergence, triangle inequality |  |
| M077 | Countable unions of countable sets | choose, Nat.pair, iUnion, Set.range, computable def |  |
| M078 | ε-δ continuity ⇔ sequential continuity | epsilon-delta, sequences, push Not, choose |  |

### 06_probability_and_statistics

Markov and Chebyshev, Hoeffding, laws of large numbers, conditional expectation, Markov chains, martingales.

**Before you start:** E095–E103; almost everything builds on E095. M084 → M085 → M087. **Pause:** in M087, stop after
`shifted_markov` and choose the best shift in a second sitting. In M092, prove the identity for plain numbers (`key`) before you
think about expectations.

| ID | Title | New constructs | R |
|---|---|---|---|
| M079 | Inclusion–exclusion for two events | measure_union, disjoint decomposition, set difference, ENNReal |  |
| M080 | The union bound | Finset.induction_on, measure_union_le, Finset sums, ENNReal |  |
| M081 | Total probability and Bayes | cond, partitions, measure_iUnion, simp_rw, ENNReal |  |
| M082 | Complements of independent events | IndepSet, ENNReal subtraction, measure algebra |  |
| M083 | A probabilistic program | PMF, monad, do-notation, tsum_bool, ENNReal arithmetic |  |
| M084 | Markov's inequality | indicator, integral_mono, measurableSet_le, expectation |  |
| M085 | Chebyshev from Markov | variance, Markov, set rewriting, MemLp |  |
| M086 | Gaussian tail bound | mgf, gaussianReal, HasLaw, Chernoff bound, optimisation |  |
| M087 | Cantelli's one-sided inequality | Markov, shifted second moment, optimisation, nlinarith |  |
| M088 | Variance of a 0/1 variable | variance_eq_sub, bounded functions are L², X² = X |  |
| M089 | Mean squared error decomposition | bias-variance, integral algebra, Integrable |  |
| M090 | Cauchy–Schwarz for expectations | discriminant argument, integral algebra, integral_nonneg |  |
| M091 | Variance of an independent sum | IndepFun, variance_eq_sub, MemLp, E[XY] = E[X]E[Y], L² products |  |
| M092 | Unbiased sample variance | sample variance, variance_eq_sub, IndepFun.variance_sum, Finset sums |  |
| M093 | Jensen off a closed domain: E[1/X] ≥ 1/E[X] | convexity, tangent line, integral_mono, integral_pos_iff_support_of_nonneg |  |
| M094 | Mean of the binomial distribution | binomial, integral_binomial, choose identities, binomial theorem |  |
| M095 | Mean of the Poisson distribution | poissonMeasure, tsum, HasSum, index shift |  |
| M096 | The exponential distribution is memoryless | expMeasure, cdf, cond, ENNReal.ofReal, complements |  |
| M097 | Stationary distribution of a 2-state chain | Markov chain, Matrix.vecMul, fin_cases, field_simp |  |
| M098 | Maximum likelihood for a coin | log-likelihood, Gibbs inequality, casts, nlinarith |  |
| M099 | Central limit theorem for coin flips | CLT, HasLaw, gaussianReal, TendstoInDistribution, MemLp |  |
| M100 | Conditional expectation given one summand | condExp, comap σ-algebra, independence, pull-out, filter_upwards |  |
| M101 | Two independent dice (product measure) | Measure.pi, iIndepFun_pi, counting, ENNReal, decide |  |

### 07_numerical_analysis

Root finding, floating-point error, interpolation, quadrature, ODE steppers (area preservation, reversibility), linear systems.

**Before you start:** E104 (polynomials), E105, E106 (derivatives, integrals), E107 (contractions). **Pause:** before M102,
evaluate the coefficient list `[2, 3, 5]` at 2 in both ways; the constant term comes first. In M121, first write down both
relative errors and what keeps each denominator nonzero.

| ID | Title | New constructs | R |
|---|---|---|---|
| M102 | Horner's method | List, induction, Finset.sum, getD, Polynomial.eval |  |
| M103 | Rounding to a grid | round, zpow, relative error, floating point, field_simp |  |
| M104 | Floating-point products | relative error model, list induction, abs, gcongr |  |
| M105 | Interval arithmetic | structure, min, max, case split, soundness, nlinarith |  |
| M106 | Bisection invariants | split_ifs, induction, Prod, pow_succ, loop invariant |  |
| M107 | Fixed-point iteration error | Nat.iterate, induction, a posteriori bound, Tendsto, squeeze |  |
| M108 | cos on [0,1]: contraction and the Dottie number | mean value theorem, Convex, trig bounds, IVT, ExistsUnique |  |
| M109 | One Babylonian step | Real.sqrt, field_simp, nlinarith |  |
| M110 | Richardson extrapolation | error expansion, abs, powers, set, gcongr |  |
| M111 | Forward difference via Taylor | taylor_mean_remainder_lagrange, iteratedDeriv, ContDiff |  |
| M112 | Truncating the exponential series | Real.exp_bound, Finset.sum_range_succ, norm_num |  |
| M113 | Simpson's rule is exact for cubics | intervalIntegral, integral_pow, integrability, ring |  |
| M114 | Polynomial interpolation: existence, and uniqueness by root counting | Lagrange.interpolate, ExistsUnique, degree, roots, Finset.image |  |
| M115 | Interpolatory quadrature is exact | Lagrange.basis, eval_finsetSum, integral_finsetSum, conv |  |
| M116 | Composite trapezoid from the panel bound | sum_integral_adjacent_intervals, Finset sums, abs, gcongr |  |
| M117 | An unstable recurrence | integration by parts, HasDerivAt, factorial, linear_combination, stability |  |
| M118 | Euler's method on y' = λy | recursion, closed form, exp bounds, stability, Tendsto atTop |  |
| M119 | Discrete Gronwall inequality | induction, strengthening, exp bound, error recursion |  |
| M120 | Gershgorin discs for a symmetric matrix | Matrix, eigenvalue, Gershgorin, fin_cases |  |
| M121 | Condition number bound | Matrix norms, mulVec, operator norm, relative error |  |
| M122 | Harmonic oscillator: Euler vs symplectic Euler | Prod, recursion, induction, linear_combination, nlinarith, energy |  |
| M123 | Backward Euler is stable for every step size | implicit methods, field_simp, geometric sequences, Tendsto |  |
| M124 | Catastrophic cancellation and the stable quadratic formula | relative error, condition number, Real.sqrt, let, field_simp, linear_combination |  |
| M125 | Gauss and Chebyshev nodes | intervalIntegral, method of moments, linear_combination, Chebyshev polynomials, trig |  |
| M408 | Symplectic maps preserve area | `Matrix (Fin 2) (Fin 2) ℝ`, `!![a, b; c, d]`, `Matrix.det_fin_two_of`, `Matrix.mulVec`, `ring` |  |
| M409 | Leapfrog is time-reversible | `Prod.ext`, `funext`, `simp`, `ring` | R65 |

### 08_quantum_computing

Gates and circuits, measurement, entanglement, channels, no-cloning, CHSH and Tsirelson, Grover, Fourier transform.

**Before you start:** E073, E074 (complex numbers, matrices), E109–E114. M126 → M127, M128, M129 and many more; M133 → M134.
**Pause:** in M131, stop after the general formula `sdc_overlap`. The four messages are a second sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| M126 | The Hadamard gate | Matrix, !![], ext, fin_cases, Real.sqrt casts, unitary group |  |
| M127 | Z-rotations and the 2π sign | Complex.exp, exp_add, push_cast, unitary group |  |
| M128 | Eigenvalues of involutions | mulVec, eigenvectors, smul_eq_zero, IsHermitian, linear_combination |  |
| M129 | GHZ: Mermin's operator identity | Kronecker product, mixed product, Pauli strings, eigenvalues |  |
| M130 | Deutsch's algorithm | oracle, Kronecker, mulVec, case split, normSq |  |
| M131 | Superdense coding: four orthonormal messages | Ket.MES, adjoint moves, Kronecker mixed product, trace |  |
| M132 | Quantum teleportation | state vectors, Fin 2 indices, corrections, normSq |  |
| M133 | Unitaries preserve normalization | Ket, unitaryGroup, star_mulVec, dotProduct |  |
| M134 | Pure states are projectors | MState, pure, Finset sums |  |
| M135 | Measurement as a POVM | POVM, HermitianMat, Born rule |  |
| M136 | The Bloch ball | MState, 2×2 Hermitian, Matrix.PosSemidef.det_nonneg, nlinarith |  |
| M137 | The singlet is entangled | Ket.IsEntangled, Ket.prod, rintro |  |
| M138 | Reduced Bell state is maximally mixed | MState, partial trace, maximally entangled state, HermitianMat unwrapping |  |
| M139 | Mutual information of the Bell state | von Neumann entropy, mutual information, IsGreatest, library search |  |
| M140 | Linear no-cloning | no-cloning, linearity, superposition, Pi.single, mulVec |  |
| M141 | CHSH inequality for local hidden variables | CHSH, Bell inequality, abs, Finset sums, case bash |  |
| M142 | The CHSH operator identity | CHSH, observables, commutators, noncommutative ring, abel, simp only |  |
| M143 | Correlations of the maximally entangled state; the 2√2 value | maximally entangled state, expectation value, Kronecker product, double sums, ite collapse, linearity |  |
| M144 | Kraus maps are trace preserving and positive | Kraus operators, trace cyclicity, PosSemidef, quadratic forms, simp_rw |  |
| M145 | No-signalling | partial trace, Kraus operators, Kronecker product, Finset.sum_comm |  |
| M146 | The dephasing channel | CPTPMap, Kraus form, MState, fin_cases |  |
| M147 | Trace distance is a unitarily invariant metric | TrDistance, traceNorm, uConj, MState.ext_m, classical instances |  |
| M148 | Three-qubit bit-flip code | quantum error correction, syndromes, projectors, density matrix, linearity, fin_cases |  |
| M149 | The PPT (Peres–Horodecki) criterion | partial transpose, PosSemidef, separability, entanglement witness |  |

### 09_condensed_matter

Boltzmann statistics, Ising and mean field, tight binding, Hubbard dimer, heat capacity, Planck and Fermi–Dirac.

**Before you start:** E115–E121, E042, E070 (sums). **Pause:** before M170, count the allowed wavenumbers of a ring with three
sites. In M171, start with the helper that the GOAL suggests: what translation does to one localized state.

| ID | Title | New constructs | R |
|---|---|---|---|
| M150 | The Boltzmann distribution | probabilityBetaReal, Finset.sum_div, positivity |  |
| M151 | Boltzmann factors | probabilityBetaReal, ratios, monotonicity of exp |  |
| M152 | Mean energy lies in the spectrum's range | meanEnergyBetaReal, Finset.sum_le_sum, calc |  |
| M153 | Shifting the energy zero | structure update, Real.exp_add, funext |  |
| M154 | High-temperature limit | Filter.Tendsto, continuity, fun_prop |  |
| M155 | Two-level paramagnet and Curie's law | probability, tanh, HasDerivAt, chain rule, quotient rule |  |
| M156 | Two-level system freezes out | Filter.atTop, Tendsto, exp limits |  |
| M157 | N independent spins | nsmul, partitionFunction_nsmul, helmholtzFreeEnergy |  |
| M158 | Maximum entropy | negMulLog, concavity, Jensen, Gibbs entropy |  |
| M159 | Density of states of N two-level systems | Finset.card, bijections, powersetCard, sum_fiberwise |  |
| M160 | Mean energy from log Z | HasDerivAt.fun_sum, HasDerivAt.exp, HasDerivAt.log |  |
| M161 | Entropy of a two-level system | thermodynamicEntropy, shannonEntropy, Real.log_div, generalize |  |
| M162 | Fermi–Dirac occupation | Fermi function, bounds, Antitone, Tendsto, field_simp |  |
| M163 | Einstein solids in thermal contact | Nat.card, stars and bars, Fin.append, fiberwise counting, card_nbij' |  |
| M164 | Ising ground state | IsLeast, Set.range, Finset.sum_le_sum, Bool cases, nlinarith |  |
| M165 | No magnetisation at zero field | Equiv, Equiv.sum_comp, involution, spin flip |  |
| M166 | Zero-field transfer matrix | Matrix, !![…], matrix powers, induction, fin_cases, trace, cosh |  |
| M167 | Edges of the tight-binding band | IsLeast, IsGreatest, subtypes, QuantaWaveNumber, ℕ division, cos bounds |  |
| M168 | Bloch states are delocalised | inner products, orthonormal basis, Complex.norm_exp |  |
| M169 | Hermitian Hamiltonians have real eigenvalues | hermiticity, inner_smul_left, cancellation |  |
| M170 | Counting the allowed wavenumbers | Set.ncard, injectivity, casts |  |
| M171 | Translation symmetry and Bloch's theorem | linear maps, basis ext, sum reindexing |  |
| M172 | Superexchange from the Hubbard dimer spectrum | Matrix.mulVec, eigenvalue equations, linear_combination, nlinarith |  |
| M173 | Independent subsystems | product system, Fintype.sum_prod_type, Finset.sum_mul_sum |  |

### 10_physics_with_PhysLean

Special relativity, electromagnetism, oscillators, units, anomaly cancellation, on physlib's own types.

**Before you start:** E122–E127, E067 (`linear_combination`). E125 → M188; M182 → M186; M185 → M192; M190 → M191. **Pause:** M190
starts a new subject, the anomaly equations. Look at E126 again first.

| ID | Title | New constructs | R |
|---|---|---|---|
| M174 | The Lorentz factor is at least 1 | boost matrix entries, Real.sqrt, one_le_div, nlinarith |  |
| M175 | Relativistic Doppler factor | boost, light-cone coordinates, γ_sq, field_simp |  |
| M176 | Causal character is scale invariant | causalCharacter, if-then-else, by_cases, map_smul |  |
| M177 | Time dilation, with its equality case | properTime, Real.sqrt, sums of squares, Finset.sum_eq_zero_iff_of_nonneg |  |
| M178 | Lorentz matrices have determinant ±1 | Matrix.det, det_mul, det_transpose, mul_self_eq_one_iff |  |
| M179 | Time entry of a Lorentz matrix | matrix entries, Matrix.mul_apply, Fintype.sum_sum_type, sums of squares |  |
| M180 | ⟪u, v⟫ₘ = 1 forces equal 4-velocities | Velocity subtype, Cauchy–Schwarz, timelike vs null, funext/match |  |
| M181 | The magnetic force does no work | EuclideanSpace inner product, cross product, PiLp.inner_apply |  |
| M182 | The curl of a gradient vanishes | Space.curl, Space.grad, ext, Schwarz via IsSymmSndFDerivAt, fderiv_clm_apply |  |
| M183 | Laplacian of r² | Δ, ∂[i], laplacian_eq_sum_snd_deriv, funext, fderiv_const_mul |  |
| M184 | Curl of a rigid rotation | ∇ ⨯, fin_cases, fderiv linearity, cross product |  |
| M185 | Energy of the oscillator trajectory | inner products, norm_smul, sin²+cos², linear_combination |  |
| M186 | Faraday's law from the potentials | ElectromagneticPotential, curl, rw with side goals, fun_prop |  |
| M187 | Derivative of physicists' Hermite polynomials | Polynomial.derivative, induction, nsmul, ring |  |
| M188 | Kinetic energy is dimensionally correct | WithDim, scaleUnit, dimScale, field_simp |  |
| M189 | E = c·m·v is not dimensionally correct | counterexample, SIPrimed, scaleUnit, not_forall, norm_num |  |
| M190 | One family: linear solutions are Y plus B−L | ACCSystem, LinSols, decomp lemmas, linarith, funext/match |  |
| M191 | Lepton-flavour charges are anomaly free | ACCSystem, Sols, decomp lemmas, Finset sums, simp only |  |
| M192 | A damped oscillator never gains energy | DampedHarmonicOscillator, Time vs ℝ, chain rule through toRealCLE, antitone_of_deriv_nonpos |  |

### 11_formal_languages_and_compilers

Regular expressions to NFAs, DFA minimization, pumping lemma, CYK, constant propagation, dead code, register allocation, UTF-8.

**Before you start:** E128 (automata), E129 (regular expressions), E130 (grammars). M038 and M047 (topic 03) → M202; M047 → M203.
**Pause:** in M201, the plain induction fails. First ask which inputs the parser meets when it reads the first half of a sum.

| ID | Title | New constructs | R |
|---|---|---|---|
| M193 | A DFA that computes a binary number mod 3 | DFA, Language, foldl, reverse list induction, state invariant, Fin |  |
| M194 | An NFA guesses the second-from-last symbol | NFA, stepSet, mem_stepSet, eval_append_singleton, mem_accepts, Language, reverse list induction, case analysis on the last letters |  |
| M195 | Union of two ε-NFAs | εNFA, IsPath, path induction, Sum, Set.image, Language |  |
| M196 | Quotienting a DFA by a congruence preserves its language | DFA, Language, Setoid, Quotient, Quotient.map, Quotient.exact, list induction |  |
| M197 | Equal counts is not regular (Myhill–Nerode) | Myhill–Nerode, Language, leftQuotient, IsRegular, List.count, injectivity, infinite sets |  |
| M198 | Reversing a regular expression | structural induction on Mathlib RegularExpression (zero/epsilon/char/plus/comp/star), matches'_* lemmas, Language.reverse_mul (anti-homomorphism) / reverse_add / reverse_kstar / reverse_one / reverse_zero, Language.ext with mem_reverse for the char case |  |
| M199 | Deciding whether a regular expression matches nothing | RegularExpression, Language, matches', structural induction, iff, by_contra, zero product, Kleene star |  |
| M200 | Chomsky-normal-form derivations are Mathlib derivations | ContextFreeGrammar, ContextFreeGrammar.Derives.trans, ContextFreeGrammar.Derives.append_left, ContextFreeGrammar.Derives.append_right, ContextFreeGrammar.Produces.single, List.toFinset, induction on a predicate |  |
| M201 | A recursive-descent parser for prefix notation | Option bind in do-notation, fuel argument, induction on Expr generalizing fuel and suffix, induction on fuel for soundness, List.append_assoc, length bounds `(print e).length ≤ fuel` |  |
| M202 | Constant propagation through straight-line code | constant propagation, dataflow invariant, induction generalizing, split, Option, by_cases |  |
| M203 | Dead-code elimination, and why one pass is not enough | agreement-on-live-variables generalisation (two states agreeing on live p L, one running dce p L and the other p), update lemmas, if-splitting on list membership, a concrete witness by decide |  |
| M204 | Peephole optimisation of stack code is a refinement | fun_induction on peep, case analysis on the stack shape, Option reasoning, Int.add_zero / Int.mul_one, a decide witness ([.push 0, .add] on an empty stack) |  |
| M411 | UTF-8: the decoder accepts only shortest forms | UInt8, Option, nested if and match, repeat' split, injEq, omega with / and %, UInt8.toNat | R30 |

### 12_computer_architecture_and_memory_models

Bitvector adders and multipliers, pipeline flushing, reorder buffer, cache coherence, TSO against SC.

**Before you start:** E017, E018 (structures, inductive types), E083 (bit vectors), E131–E134. E133 → M207, M208; E134 → M211,
M212, M213.

| ID | Title | New constructs | R |
|---|---|---|---|
| M205 | Ripple-carry adder equals BitVec + | BitVec.carry / carry_succ / carry_zero, induction on the bit index, BitVec.eq_of_getLsbD_eq, getLsbD_ofFnLE (Batteries), getLsbD_add, Bool.xor_assoc | R33 |
| M206 | Carry-lookahead closed form | computer architecture, BitVec, getLsbD, BitVec.carry, carry_succ, induction on the bit index, bounded exists and forall, rintro, rcases, Nat.lt_succ_iff_lt_or_eq, omega |  |
| M207 | x0 stays zero on every run | computer architecture, ISA semantics, induction generalizing, split, cases, Function.update |  |
| M208 | A countdown loop terminates and multiplies | computer architecture, ISA semantics, loop invariant, termination, induction generalizing, BitVec, toNat, omega, ring |  |
| M209 | A reorder buffer commits in program order | rule induction on ReflTransGen, List.map over a modified list (map_map, fst unchanged), List.range_succ, List.range_eq_range' + List.range'_eq_append_iff, witness chain |  |
| M210 | A write-back cache refines flat memory | abstraction-function refinement (view), the invariant needed for silent clean evictions, Function.update, funext, div/mod address arithmetic with omega | R36 |
| M211 | Directory MSI keeps a single writer | invariant strengthening (directory agrees with caches), rule induction, if-then-else on Fin n functions, Option case analysis |  |
| M212 | Store buffering: forbidden under SC, allowed under TSO | inductive invariant strengthening (pc facts plus the final disjunction), rule induction on ReflTransGen with cases on the step, TSO store-buffer semantics, witness chain |  |
| M213 | Message passing: forbidden under TSO, allowed under PSO | invariant over store-buffer contents (the buffer is the right suffix of [(x,1),(y,1)] for pc0 and the drained count), memory monotonicity (mem y = 1 → mem x = 1), List cases on the buffer, contrasting witness chain |  |
| M214 | Store-to-load forwarding is invisible to one thread | List foldl/reverse/find? reasoning (foldl_cons, reverse_cons, find?_append), induction on buf generalizing mem, abstraction function with stuttering (a drain maps to zero SC steps), ReflTransGen.tail in the simulation | R35 |

### 13_distributed_systems

Quorums, Lamport and vector clocks, CRDTs, Chandy–Lamport, two-phase commit, Paxos, linearizability, liveness over traces.

**Before you start:** E135–E138. E138 shows the main pattern, an invariant that holds in every reachable state. E135 → M215; E136
→ M216, M217; E137 → M218, M219, M224.

| ID | Title | New constructs | R |
|---|---|---|---|
| M215 | Read/write quorums: R + W > N, and it is tight | Finset.inter_nonempty_of_card_lt_card_add_card, Finset.univ.filter on Fin.val, Fin.card_filter_val_lt, Finset.card_compl, disjoint_compl_right | R42 |
| M216 | Lamport clocks: the clock condition and its failed converse | TransGen induction, cases on Step, max/omega, a process-preservation invariant to refute HB, building a concrete Exec |  |
| M217 | Consistent cuts form a lattice | TransGen induction, local-step downward closure via omega, Pi.sup_apply / Pi.inf_apply, lt_max_iff / lt_min_iff |  |
| M218 | State-based CRDTs: any merge pattern converges | induction on an inductive tree, least-upper-bound characterization (sup_le_iff), le_antisymm |  |
| M219 | PN-counter: the full merge is exact, a single replica is not | distributed, CRDT, PN-counter, protocol, state machine, inductive invariant, invariant discovery, Relation.ReflTransGen, Function.update, split_ifs, grind, Finset.sup, Finset.sup_le, Finset.le_sup, decide |  |
| M220 | OR-set: fresh tags make a concurrent add win | invented freshness invariant over ReflTransGen, Function.update over Fin 3, Finset.mem_union / mem_insert / mem_filter | R44 |
| M221 | Two-phase commit is atomic | distributed, two-phase commit, protocol, state machine, message set, Relation.ReflTransGen, finding an inductive invariant, induction, cases, rcases, Function.update, grind | R43 |
| M222 | A regular register history that is not linearizable | distributed, linearizability, regular register, history, List.Perm, List.mem_permutations', List.Pairwise, fin_cases, rintro, simp |  |
| M223 | Fair token ring: every node gets the token infinitely often | distributed, token ring, trace, liveness, fairness, leads-to, Nat.find, Nat.le_induction, by_contra, obtain, rcases, Fin arithmetic, omega |  |
| M224 | Fair gossip makes CRDT replicas converge | monotonicity along the trace (Nat.le_induction), an upper-bound invariant, choose, Finset.sup of the chosen times as T, Finset.sup_le / Finset.le_sup, le_antisymm |  |
| M225 | Consistent hashing: a join moves keys only to the new node | Finset.exists_min_image, injectivity of q ↦ (q + m - p) % m on [0,m) (case split q ≥ p, Nat.mod_eq_of_lt), Finset.mem_insert case split, le_antisymm, lt_of_le_of_ne |  |

### 14_networks

Stop-and-wait and alternating bit, distance vector, loop-free routing, NetKAT fragment, network calculus, M/M/1, AIMD.

**Before you start:** E138 (topic 13: invariants over reachable states) and E139–E142. E141 → M232, M233; E142 → M238. **Pause:**
M226 is much longer than the warm-ups. Reorder two packets and repeat the older one by hand: what may the receiver append? In
M232, the soundness theorem is one sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| M226 | Stop-and-wait with sequence numbers survives any channel | induction on ReflTransGen, cases on the step relation, strengthening to an inductive invariant, List.IsPrefix / prefix_iff_eq_take / take_add_one |  |
| M227 | The alternating-bit protocol fails over a reordering channel | existential witness traces, Relation.ReflTransGen.head chains with inferred intermediate states, decide for list membership and prefix |  |
| M228 | Stop-and-wait delivers everything under bounded loss | liveness as progress under bounded fairness, round counters, safety invariant out = take i ∨ out = take (i+1), monotonicity of i, induction on n |  |
| M229 | Next hops chosen on shortest paths cannot loop | Nat.iterate (f^[k]) and iterate_succ_apply', a decreasing potential D(nh^[k] v) + k ≤ D v, induction on k |  |
| M230 | Updating routes destination-first keeps every packet delivered | networks, routing, next-hop tables, loop freedom, Nat.iterate, strong induction, Nat.strong_induction_on, by_cases, counterexample, invariant, decide |  |
| M231 | Count to infinity, and poisoned reverse | networks, routing, distance vector, ENat (ℕ∞), Finset.inf, Fin.univ_succ, Nat.iterate, induction, push_cast, gcongr |  |
| M232 | A NetKAT-style equational theory is sound | rule induction on an inductive equivalence, Set.ext under ⋃, Function.update_comm / update_of_ne, building a derivation from axioms (Eqv.trans chains) |  |
| M233 | Multi-hop forwarding with NetKAT star | networks, NetKAT, Kleene star, reachability, isolation, Set, ⋃ n, Set.iUnion_subset, Nat.iterate, induction, Set.mem_iUnion, Function.update_of_ne |  |
| M234 | A token-bucket shaper's output conforms to (b, r) | recursively defined device state, ℕ subtraction under a ≤ hypothesis, Finset.sum_Ico_succ_top, Nat.le_induction with an accumulated invariant | R46 |
| M235 | Backlog and delay bounds for a rate-latency server | networks, network calculus, service curve, ℕ to ℝ casts, Nat.cast_sub, le_max_left, mul_le_mul_of_nonneg_left, linarith |  |
| M236 | Lindley's recursion and Reich's backlog formula | Finset.sup' over range, Finset.le_sup' / sup'_le, Finset.sum_Ico_succ_top, le_antisymm induction over ℤ |  |
| M237 | Little's law on a finite sample path | networks, queueing, Little's law, double counting, Finset.sum_comm, card_filter, Finset.Ico, field_simp |  |
| M238 | M/M/1: the chance that k or more packets are in the system is ρ^k | networks, queueing, M/M/1, geometricMeasure, Measure.real, unitInterval, probReal_compl_eq_one_sub, sum_measureReal_singleton, geom_sum_mul_neg |  |

### 15_databases

Relational algebra on sets and bags, three-valued `NULL`, Datalog, query containment, functional dependencies, serializability, strict 2PL, B+-tree search.

**Before you start:** E143–E147, E040 (sets), E062 (`Bool`). M239 → M240, M241; E145 → M242, M243; E146 → M246, M247; E147 → M248,
M249.

| ID | Title | New constructs | R |
|---|---|---|---|
| M239 | A peephole optimizer for relational algebra is sound | induction on an indexed inductive family, helper lemmas mkSel_sound/mkProj_sound by cases on the subquery, Set.ext, Set.image_image, Bool.and_eq_true |  |
| M240 | What transfers from set semantics to bag semantics | relational algebra, Multiset, bag semantics, induction, counterexample, count_filter |  |
| M241 | Bag join is commutative up to column order | relational algebra, bag semantics, Multiset.bind, Fin.append, finAddFlip, Fin.addCases |  |
| M242 | NOT IN with a NULL in the subquery returns no rows | induction on the subquery list, three-valued OR absorbing unk, List.filter_eq_nil_iff, case analysis on TV |  |
| M243 | Three-valued logic collapses to Boolean logic without NULLs | structural induction on a condition language, Option cases, TV case analysis, a concrete witness |  |
| M244 | Datalog transitive closure is the least fixed point | OrderHom.lfp, OrderHom.lfp_le (prefixed point), OrderHom.map_lfp, Relation.TransGen.head_induction_on, le_antisymm |  |
| M245 | Conjunctive-query containment via homomorphisms (Chandra–Merlin) | canonical (frozen) database, valuation composition, quantification over V : Type, deciding containment by searching homomorphisms with decide |  |
| M246 | Armstrong's axioms: soundness and derived rules | rule induction on an inductive derivation, building derivation trees from augment + trans, Finset.union_comm/union_self rewriting inside derivations |  |
| M247 | Heath's theorem: lossless two-way decomposition | Set.ext, funext with a case split on a ∈ X ∪ Y, chaining Agree equalities, a concrete spurious tuple |  |
| M248 | Conflict-equivalent schedules have the same precedence graph | Relation.ReflTransGen induction, induction on the prefix list, Edge over append, Conflict symmetry |  |
| M249 | A serial schedule is serializable in its own order | List.flatMap, List.idxOf, List.Nodup, Edge over append (helper lemma), induction on ord |  |
| M412 | B+-tree search agrees with the flattened leaves | nested inductive type, a `mutual … end` pair of theorems with structural recursion, `match` on two lists, `Or.resolve_left` / `Or.resolve_right`, `List.mem_append`, `Option.eq_none_iff_forall_ne_some`, a `decide` witness | R40 |

### 16_security

Noninterference, constant time, bytecode verifiers, policy layers, path jails, one-time pad, MACs, DDH, Schnorr.

**Before you start:** E148 → M250 → M251; E149 → M253; E149, E150 → M259; E150 → M261. **Pause:** M251 is a big step after M250.
Its three theorems `leak_not_NI`, `confine` and `pc_sound` make three sittings.

| ID | Title | New constructs | R |
|---|---|---|---|
| M250 | Noninterference for expressions and assignment | inductive, structural induction, induction hypothesis with a premise, rw at, obtain, by_cases, if-then-else, information flow |  |
| M251 | Implicit flows and the pc label | noninterference as a 2-run property, explicit counterexample memories, confinement lemma for high-pc code, induction on commands generalizing pc |  |
| M252 | Bell-LaPadula: no read up, no write down | state-machine invariant over an inductive Reach, cases on operations, split on if, List.mem_filter / mem_cons, le_trans |  |
| M253 | Constant-time byte comparison | cycle counters as Nat, induction generalizing an accumulator, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, decide on a concrete witness | R54 |
| M254 | A stack-height verifier for straight-line bytecode | induction generalizing the stack, split at on if/match, Option.bind reasoning, per-instruction case analysis |  |
| M255 | Landlock layers only restrict | List.any/all with Bool reflection, List.isPrefixOf_iff_prefix, IsPrefix.trans, List.Perm.all_eq | R52 |
| M256 | Seccomp filters: when rule order matters | induction on List.Perm (nil/cons/swap/trans), a membership-based conflict-freedom predicate transported along Perm, decide on concrete rules |  |
| M257 | Jailed path resolution cannot escape | List.foldl with a generalized stack invariant, reverse/append lemmas, IsPrefix, decide counterexample | R50 |
| M258 | One-time pad perfect secrecy | PMF.ext, PMF.map_apply, tsum_eq_single, uniformOfFintype_apply, group cancellation |  |
| M259 | Reusing a pad leaks the message difference | PMF.map_comp, PMF.map_const, funext to a constant function, congrArg on PMF.map, PMF.pure separation by evaluation, exists_ne |  |
| M260 | Perfect secrecy means every adversary guesses at chance | PMF.bind_comm, PMF.bind_const, rewriting under binders, Bool case analysis on a coin, ℝ≥0∞ value of a uniform Bool |  |
| M261 | Carter-Wegman one-time MAC | ZMod field, ExistsUnique, field_simp, linear_combination, Finset.filter, Finset.card_bij', message authentication |  |
| M262 | Merkle proof binding | List, Prod, Bool, generalize, induction generalizing, obtain rfl, by_cases, explicit witnesses, Merkle tree, hash collision, crypto |  |

### 17_ml_theory_and_llm_math

Softmax and cross-entropy, autodiff and backprop, interval bounds, quantization error, attention and RoPE, KV cache, speculative decoding, PAC, BPE.

**Before you start:** E035, E037, E042, E045 and E151–E153. E151 → M263 → M264, M267, M269, M270, M273. **Pause:** before M263,
factor `exp (-c)` out of a sum of two exponentials by hand. M273 has four results; do the two invariances first.

| ID | Title | New constructs | R |
|---|---|---|---|
| M263 | Max-subtracted softmax and log-sum-exp | softmax, log-sum-exp, numerical stability, Real.exp_sub, Real.log_div, Finset.sup', Finset.single_le_sum, Finset.sum_le_sum |  |
| M264 | The cross-entropy gradient is p minus one-hot | HasDerivAt.fun_sum, HasDerivAt.exp, HasDerivAt.log, HasDerivAt.sub, HasDerivAt.congr_deriv, Real.log_div, Finset.sum_sub_distrib, Finset.sum_ite_eq |  |
| M265 | Forward-mode AD with dual numbers is correct | forward-mode AD, DualNumber, structural induction, HasDerivAt, product rule, chain rule, HasDerivAt.congr_deriv |  |
| M266 | The descent lemma from a Lipschitz derivative | descent lemma, L-smoothness, gradient step, HasDerivAt, monotoneOn_of_hasDerivWithinAt_nonneg, interior_Ici, abs_of_pos, field_simp |  |
| M267 | Symmetric int8 quantization error is at most s/2 | quantization, int8, round, abs_le, exact_mod_cast, min_eq_right, Finset.sup' |  |
| M268 | Stochastic rounding is unbiased | stochastic rounding, ProbabilityTheory.bernoulliMeasure, integral_bernoulliMeasure, Int.fract, Measure.map, integral_map, integral_const_mul |  |
| M269 | Interval bound propagation through one ReLU layer is sound | unfolding Matrix.mulVec / dotProduct into sums, Finset.sum_le_sum, abs_le, abs_mul, \|x j - μ j\| ≤ r j, relu monotonicity (max_le_max), Matrix.map_apply |  |
| M270 | Causal attention sees only the past, and stacking preserves it | causal attention, transformer, Matrix.mulVec, dotProduct, Finset.filter, Finset.sum_filter, Finset.sum_congr, Finset.sum_pos, split_ifs, list induction |  |
| M271 | Attention without positions is permutation-equivariant | attention, softmax, permutation equivariance, Equiv.Perm, Fintype.sum_equiv, congr, rfl |  |
| M272 | RoPE scores depend only on relative position | Complex.exp_add, Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_mul_mul_comm, push_cast, Complex.norm_exp_ofReal_mul_I, Finset.sum_congr |  |
| M273 | LayerNorm: shift and scale invariance, zero mean, unit variance | layer normalization, mean, variance, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Real.sqrt_mul, Real.sq_sqrt, field_simp |  |
| M274 | Causal linear attention is a recurrent network | linear attention, RNN, induction, Finset.sum_range_succ, Matrix.vecMul_sum, Matrix.vecMul_vecMulVec, dotProduct_sum |  |
| M275 | An autoregressive model defines a distribution over sequences | induction generalizing ctx, Fin.consEquiv + Equiv.sum_comp + Fintype.sum_prod_type, List.ofFn_succ, Finset.mul_sum, helper seqProb ctx (s ++ t) = seqProb ctx s * seqProb (ctx ++ s) t |  |
| M276 | Intervals on the line have VC dimension 2 | VC dimension, shattering, by_cases, Finset.min', Finset.max', Finset.exists_mem_ne, Finset.card_erase_of_mem, obtain rfl |  |
| M413 | A BPE merge pass preserves the decoded text | `fun_induction` on a two-element pattern, `List.flatMap_cons`, `List.infix_cons_iff` (`<:+:` is 'contiguous sublist'), `List.cons_prefix_cons`, `List.foldl` with a generalized start list, `List.mem_cons_of_mem` | R32 |

### 18_quantitative_finance

No-arbitrage pricing, put–call parity, binomial model, fundamental theorem (finite), Kelly, mean–variance.

**Before you start:** E035 (`linarith`), E042 (sums), E154–E156. M277 → M278–M282, M285, M287, M288; M280 → M284. **Pause:** M282
has three results. Stop after `replication_exists_unique`.

| ID | Title | New constructs | R |
|---|---|---|---|
| M277 | Dominance pricing | no-arbitrage, one-period market, dominance, Pi.single portfolios, Finset.sum_ite_eq', by_contra, not_le, Or.inl/Or.inr witnesses, linarith |  |
| M278 | Put-call parity from no-arbitrage | no-arbitrage, one-period market, options, put-call parity, ![..] portfolios, let, Fin.sum_univ_four, le_total, max_eq_left, field_simp, linear_combination, by_contra, linarith |  |
| M279 | Call prices are convex in the strike | no-arbitrage, call options, convexity in the strike, butterfly spread, max_le, le_max_left/right, mul_le_mul_of_nonneg_left, mul_nonneg, Fin.sum_univ_three, ![…] vectors, by_contra, linarith |  |
| M280 | State prices rule out arbitrage | no-arbitrage, state prices, one-period market, Finset.mul_sum, Finset.sum_comm, simp only under ∑, Finset.sum_nonneg, Finset.sum_pos', rcases, linarith |  |
| M281 | The one-step binomial model is arbitrage-free iff d < 1 + r < u | no-arbitrage, one-step binomial model, Iff, by_contra, explicit arbitrage portfolios, Bool cases, rintro, rcases, risk-neutral certificate, mul_pos, nlinarith |  |
| M282 | Replicating a claim in the binomial model | ExistsUnique (refine ⟨_, _, _⟩), solving a 2×2 linear system (delta hedge Δ = (V true - V false)/((u - d) S0)), field_simp, law of one price via a long-claim/short-replica portfolio |  |
| M283 | Complete markets: unique state prices and Arrow securities | Matrix.mulVec, vecMul, mul_nonsing_inv / nonsing_inv_mul, Matrix.vecMul_vecMul, dotProduct_mulVec, injectivity of mulVec for invertible A, Pi.single |  |
| M284 | Trinomial model: many risk-neutral measures, an interval of prices | incomplete market, trinomial model, state prices, risk-neutral probabilities, call options, Fin.sum_univ_three, ![…] vectors, funext, fin_cases, rintro rfl patterns, Set.ext, Set.mem_Ioo, linarith |  |
| M285 | Bond price, yield and Macaulay duration | fixed income, bond price, yield, Macaulay duration, HasDerivAt, quotient rule, HasDerivAt.fun_sum, congr_deriv, rcases on ℕ, field_simp, StrictAntiOn, Finset.sum_lt_sum, gcongr |  |
| M286 | The Kelly criterion for a two-outcome bet | Real.log_le_sub_one_of_pos, Real.log_lt_sub_one_of_pos, Real.log_div, field_simp, identities 1 + b f* = p(1+b) and 1 - f* = (1-p)(1+b)/b, nlinarith with weighted bounds |  |
| M287 | The two-asset minimum-variance portfolio | mean-variance, two-asset portfolio, variance of a portfolio, finite expectation, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_congr, generalize, mul_div_cancel₀, completing the square, linear_combination |  |
| M288 | No-arbitrage band for the futures basis with a borrow/lend spread | if-then-else financing, ∀/∃ over terminal prices, choosing witness portfolios (cash-and-carry x=1, y=-1; reverse x=-1, y=1), linear-in-ST argument at ST = 0 and at large ST, split_ifs + nlinarith |  |

### 19_randomized_algorithms_and_economics

Shuffles and sampling, fingerprinting, count-min and Bloom filters, Huffman and LZ77, stable matching, auctions, equilibria.

**Before you start:** E157–E160, E036 (`norm_num`). E158 → M300; E159 → M297; E160 → M296. **Pause:** before M289, count by hand
how many of the 27 draws leave the three cards in place.

| ID | Title | New constructs | R |
|---|---|---|---|
| M289 | The naive shuffle is biased | PMF.map_apply, tsum_fintype, Finset.sum_filter, counting a preimage by decide, ℝ≥0∞ → ℝ via toReal |  |
| M290 | Amplifying a one-sided Monte Carlo test | PMF, PMF.bind, PMF.pure, tsum_bool, recursive definition, induction, ENNReal, gcongr, error amplification, randomized algorithm |  |
| M291 | Von Neumann's fair coin from a biased one | fixed-point characterisation of a Las Vegas loop, PMF.bind_apply, tsum_bool, PMF.tsum_coe, PMF.apply_ne_top, ENNReal.toReal_add/toReal_mul, nlinarith, ENNReal.toReal_eq_toReal_iff' |  |
| M292 | Polynomial identity testing at a random point | Polynomial, roots, natDegree, Finset.filter, card, calc, PMF.uniformOfFintype, toOuterMeasure, ENNReal, gcongr, randomized algorithm |  |
| M293 | Count-min sketch never underestimates | List.foldl with a generalized accumulator, List.countP / List.count, Finset.le_inf', Finset.inf'_le, le_antisymm |  |
| M294 | Kraft's inequality for code trees | structural induction on a tree, List.map_append, List.sum_append, List.map_map, pow_succ, scaling a list sum in ℚ, linarith |  |
| M295 | Huffman is optimal for three symbols | case analysis on tree shape via leaf count, List.Perm.sum_eq, List.Perm.mem_iff, List.Perm.length_eq, omega |  |
| M296 | LZ77 back-references may overlap | List.foldlM, Option monad, induction generalizing the output, List.replicate, List.flatten, List.getD, LZ77 |  |
| M297 | Truthful payments are threshold prices | mechanism design, Myerson payment, DecidablePred argument, split_ifs at, choosing instances of a ∀ hypothesis, by_contra, linarith |  |
| M298 | Matching pennies has a unique Nash equilibrium | stdSimplex, Matrix, dotProduct, mulVec, Fin.sum_univ_two, Pi.single, fin_cases, linarith, mixed strategy, Nash equilibrium, game theory |  |
| M299 | Cut-and-choose: the median cut is the cutter's guarantee | intermediate_value_Icc, Set.mem_image, structure fields as hypotheses, instantiating a ∀ over structures (B := A), split_ifs at, linarith |  |
| M300 | Stable roommates can have no stable matching | case analysis on μ 3 (Fin cases), deriving the rest of μ from the involution laws, exhibiting a witness pair, simp [rank] on concrete entries |  |
| M301 | Gale–Shapley terminates within n² proposals | stable matching, state machine, structure, inductive relation, Relation.ReflTransGen, reachability, invariant, variant function, Nat.strong_induction_on, Finset.sum_update_of_mem, Function.update, cases, by_cases, omega |  |
| M414 | A Bloom filter has no false negatives | `List.foldl` with a generalized accumulator (twice: over the hashes, then over the keys), `Function.update_of_ne`, `List.any_eq_true` / `List.all_eq_true`, `Bool.eq_iff_iff`, `List.mem_finRange` | R41 |

### 20_control_and_real_time

Discrete Lyapunov stability, saturation and anti-windup, watchdogs, round robin, EDF, rate-monotonic and response-time analysis.

**Before you start:** E161–E165, E074 (matrices). E161 → M306; E163 → M304. **Pause:** before M302, find a state whose plain
energy `x·x` grows in one step, and compute its weighted energy too.

| ID | Title | New constructs | R |
|---|---|---|---|
| M302 | A non-normal system needs a weighted Lyapunov function | Matrix, mulVec, dotProduct, Lyapunov, nlinarith, positivity |  |
| M303 | Deadbeat control of the double integrator | def hole pinned by theorems, ext + fin_cases, evaluation at basis vectors ![1,0]/![0,1], linarith on entries, smul on vectors |  |
| M304 | Position measurements are enough; velocity measurements are not | def hole, Matrix, mulVec, induction, congrFun, observability |  |
| M305 | Proportional control leaves an offset; integral action removes it | Tendsto, induction, field_simp, tendsto_nhds_unique, continuity, Prod, control |  |
| M306 | Anti-windup: clamped integrators recover, naive ones wind up | invariant over an arbitrary input trace, sat lemmas from the warm-up, closed form J (N + j) = (N - j) * ki by induction, exists_nat_gt, case split on k < N |  |
| M307 | A hysteresis thermostat: safety band and eventual entry | hybrid state machine (discrete mode plus integer plant), decide in the step, split_ifs, omega, liveness by induction on a ℕ measure (Int.toNat of the distance to the band), generalizing s0 |  |
| M308 | A watchdog timer fires exactly after W missed kicks | counter implementation versus window specification, induction on t, ℕ subtraction, omega, case split on kick t |  |
| M309 | Round robin: waiting is bounded by (n-1)·q | induction, Finset.sum_range_succ, Nat.mod, existential witness, omega, scheduling |  |
| M310 | EDF on a full-utilization task set, forever, via the hyperperiod | decide over one hyperperiod, periodicity of a deterministic transition system (stateAt (t + 6) = stateAt t), shift lemmas dl (t+6) i = dl t i + 6 and pick (t+6) = pick t, strong induction or t = 6*(t/6) + t%6 |  |
| M311 | Periodic tasks with U ≤ 1 pass the processor-demand test | Finset.biUnion, PairwiseDisjoint, card_le_card, sum_le_sum, casts ℕ → ℚ, real-time scheduling |  |
| M312 | Response-time analysis: the iteration terminates at the least fixed point | Monotone, Nat.div_le_div_right, Finset.sum_le_sum, induction, a monotone ℕ sequence that is bounded must stabilize (by contradiction: strict increase for F+1 steps exceeds F) |  |

### 21_memory_hierarchy

Paging (LRU, Belady, competitiveness), cache-oblivious bounds, roofline, bandwidth-bound decode, tiling, SECDED.

**Before you start:** E011 (`omega`) and E166–E169. E166 → M318, M319, M320; E167 → M315, M316, M317; M313 → M314, M321; E169 →
M322. **Pause:** before M313, scan two neighbouring words that lie in different cache lines. In M319, stop after
`tokensPerSec_eq`.

| ID | Title | New constructs | R |
|---|---|---|---|
| M313 | Cache lines touched by a scan | Finset.ext with mem_image/mem_Icc, Nat.div_le_div_right, Nat.div_mul_le_self / Nat.lt_div_mul_add (witness max a (ℓ*B)), Nat.card_Icc |  |
| M314 | A cache-sized stride thrashes a direct-mapped cache | direct-mapped cache, set-associative cache, LRU, conflict misses, Function.update, Nat division, induction, generalizing the state, simp |  |
| M315 | Any window with k new pages forces a miss | inductive relations, induction, generalize, rcases, Finset.erase, Finset.card, List.toFinset, omega, paging |  |
| M316 | Cold-start misses: every new page costs a miss | rule induction on Run generalizing the start state, Finset sdiff (subset of insert x (σ.toFinset \ C')), Finset.card_insert_le, Finset.card_le_card |  |
| M317 | LRU thrashes on a loop one page too big | generalizing the start state to a periodic LRU state ([3,2,1] after each pass), List.replicate_succ / flatten_cons unfolding with decide on concrete states, a Run block lemma `Run 3 {1,2,3} σ c → Run 3 {1,2,3} (cyc 3 ++ σ) (c + 4)` built by constructors, induction on n and m |  |
| M318 | Roofline: kernel fusion never hurts | roofline model, kernel fusion, Real, max, max_le, le_max_left, le_max_right, max_eq_right, add_div, sub_div, add_le_add, div_nonneg, div_le_div_iff₀, linarith, ring |  |
| M319 | When is LLM decode bandwidth-bound? | roofline model, LLM decode, Real, max, calc, div_le_div_of_nonneg_left, div_le_div_iff₀, div_lt_div_iff₀, mul_le_mul_of_nonneg_left, positivity, linarith, induction, Finset.sum_range_succ, push_cast, linear_combination |  |
| M320 | MoE decode reads the union of routed experts | Finset.card_biUnion_le, Finset.card_le_univ + Fintype.card_fin, Finset.card_le_card with subset_biUnion_of_mem, le_min, Nat.cast_le into ℝ, div_le_div_of_nonneg_left |  |
| M321 | Tiled matmul: traffic, reuse and the best tile | Finset.card_product, Nat.card_Ico, Finset.sum_const, Nat.mul_div_cancel_left, a filter-card characterization via I = i / b and K = k / b (bijection with J), Nat.div_le_div_left for monotonicity |  |
| M322 | Write a SECDED(8,4) decoder | writing a def from the syndrome (H8 *ᵥ r), List.finRange / find? column lookup, an inductive result type with DecidableEq, decide over all messages and error patterns | R38 |

### 22_interconnects_and_collectives

Deadlock freedom (Dally–Seitz), ring and butterfly all-reduce, collective lower bounds, tensor and pipeline parallelism, Clos networks.

**Before you start:** E170–E173. E172 uses the matrix product, which E174 (topic 23) introduces. E170 → M323, M324, M325, M327;
E171 → M326; E172 → M325; E173 → M330, M331, M332; M323 → M328 → M334.

| ID | Title | New constructs | R |
|---|---|---|---|
| M323 | Design the 4-node ring all-reduce schedule | schedule design as a def hole, step composition, fin_cases, simp +decide with Fin literals, Fin.sum_univ_four, ring |  |
| M324 | Backward pass of collectives: reduce-scatter is the adjoint of all-gather | collectives, adjoint, backward pass, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm, conv_rhs, dotProduct |  |
| M325 | Megatron MLP: column-then-row split needs one all-reduce, and the other split is wrong | Matrix.map, shard reindexing, reuse of the warm-up's row-split identity, counterexample witnesses with fun-defined matrices, congrFun, Fin.sum_univ_two, max |  |
| M326 | The shift all-to-all schedule delivers every block exactly once | all-to-all, MoE dispatch, ZMod, ZMod.val, ∃!, beta_reduce, rintro, omega |  |
| M327 | All-gather: every node must receive n−1 blocks | all-gather, receive lower bound, List.foldl traces, induction generalizing, Function.update, Finset.card, split_ifs, omega, casts to ℚ |  |
| M328 | Broadcast in the telephone model needs ⌈log₂ n⌉ rounds, and 3 suffice for 8 nodes | Finset.card_union_le, Finset.card_image_le, induction on a List generalizing S, calc with Nat.mul_le_mul_left, Nat.clog_le_iff_le_pow, decide on Finset (Fin 8) |  |
| M329 | Pipeline fill: m microbatches on p stages need m + p − 1 cycles | Set.InjOn / Finset.card_le_card_of_injOn into Finset.range, pigeonhole, induction along stages, omega |  |
| M330 | Dally–Seitz with a channel numbering: no circular wait | Finset.exists_max_image, extremal argument, Finset.Nonempty, obtain/rcases, omega |  |
| M331 | XY routing on a mesh admits a channel numbering; adaptive minimal routing does not | channel dependency graph, deadlock, dimension-order routing, turn restriction, inductive, structure, match, ranking function design, #eval, obtain, grind, Nat subtraction, Relation.TransGen, refine |  |
| M332 | Dateline virtual channels break the ring's dependency cycle | Fin n × Fin 2 channels, existential path definition, a rank-of-hop helper lemma, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt, by_cases on n ≤ s + k, omega | R48 |
| M333 | Credit-based flow control never overflows the receiver buffer | inductive step relation, Relation.ReflTransGen induction, strengthening to an inductive invariant (credits + wire + buf + ret = B), structure update syntax, cases on Step, omega | R47 |
| M334 | A Clos network with m ≥ 2n − 1 never blocks | Clos network, strict-sense nonblocking, structure, Finset.card, Finset.image, pigeonhole, filter_insert, rcases, split_ifs, omega |  |

### 23_gpu_kernels

Tiled and split-K GEMM, online softmax and FlashAttention, Welford, masking, CuTe and GF(2) layouts, race freedom, PTX litmus test.

**Before you start:** E174–E177. E174 → M335 → M336, M338, M345; E175 → M342, M343, M344; E176 → M339, M340, M346, M347.
**Pause:** in M345, handle the blocks on either side of the diagonal first (`pass_below`, `skip_above`).

| ID | Title | New constructs | R |
|---|---|---|---|
| M335 | Tiled GEMM on a CTA grid (divisible sizes) | finProdFinEquiv, Equiv.apply_symm_apply, Equiv.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply |  |
| M336 | Split-K with atomics in any arrival order | GEMM, split-K, CUDA atomicAdd model, simp only under ∑, finProdFinEquiv, Equiv.sum_comp, Fintype.sum_prod_type_right, induction generalizing, List.foldl, List.Perm.map, List.Perm.sum_eq, Fin.sum_univ_def |  |
| M337 | Trap: float addition is not associative, so atomics are order-dependent | floating-point rounding model, float atomicAdd, arrival order, counterexample for ¬∀, witnesses for ∃, a hypothesis as a conditional rewrite, round, zpow, List.Perm, List.finRange |  |
| M338 | Shared-memory tree reduction with __syncthreads | CUDA tree reduction model, barrier phase, race freedom, induction generalizing, Finset.sum_range_add, Finset.sum_add_distrib, Finset.sum_congr, List.foldl, List.Perm, List.Nodup, Function.update, by_cases, subst, omega |  |
| M339 | Bank conflicts: odd strides and the +1 padding trick | GPU kernels, shared-memory banks, Function.Injective, Nat.ModEq, Nat.Coprime, by_contra, omega, Fin.ext |  |
| M340 | XOR-swizzled shared memory: conflict-free rows and columns | CUDA shared memory banks, XOR swizzle, Nat xor ^^^, Function.Injective, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, Nat.xor_lt_two_pow, Nat.xor_right_injective, Nat.xor_left_injective, Fin.ext, congrArg, Nat.add_mul_div_left, Prod.ext |  |
| M341 | Multistage cp.async pipeline: when is buffer reuse safe? | cp.async multistage pipeline model, write-after-read hazard, List.foldl state machine, induction generalizing, List.range_add, List.foldl_append, Function.update, Nat.sub_mod_eq_zero_of_mod_eq, Nat.div_add_mod |  |
| M342 | Online softmax: running max and rescaled sum | online softmax, Triton kernel model, List.foldl, induction generalizing, List.foldl_cons, Real.exp_add, sub_add_sub_cancel, List.max?, List.sum_map_mul_right, mul_inv_cancel₀, List.sum_pos |  |
| M343 | Merging softmax partial states (warp and CTA tree reductions) | online softmax, warp shuffle reduction, representation predicate, List.map_append, List.sum_append, List.sum_map_mul_right, Real.exp_add, induction on a tree, List.mem_append, le_max_of_le_left, max_comm, max_assoc |  |
| M344 | Row softmax on a 32-lane warp with −∞ padding | Triton softmax model, masked load, WithBot, Finset.sup, Finset.sup', Finset.coe_sup', le_antisymm, split, Fin.sum_congr', Fin.sum_univ_add |  |
| M345 | Causal mask: skip, mask or pass each KV block | FlashAttention-2 causal loop model, Triton causal mask, Finset.range sums, Finset.sum_congr, Finset.sum_eq_zero, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_lt_sum, if_pos, if_neg, split_ifs, Nat.mul_le_mul_left, Nat.mul_div_le, Nat.lt_mul_div_succ, Nat.div_lt_iff_lt_mul, Nat.pos_of_mul_pos_left, Nat.exists_eq_add_of_le, Nat.mod_add_div, omega |  |
| M346 | CuTe rank-2 layouts: non-overlapping strides are injective | Function.Injective on a product of Fin types, Prod.ext / Fin.ext, the cancellation lemma c·d + r = c'·d + r' with r, r' < d → c = c' (Nat.add_mul_div_left / Nat.div_eq_of_lt), Prod.swap composition, explicit collision witnesses |  |
| M347 | CuTe composition with a strided layout | Nat.mul_mod_mul_left, Nat.mul_div_mul_left, ring, refuting an existential by specializing to i = 1 and i = 2, then omega |  |

### 24_trading_and_market_microstructure

Order book and auction uncross, Roll, Glosten–Milgrom, Kyle, Avellaneda–Stoikov, arbitrage cycles, PnL identities, no look-ahead.

**Before you start:** E034, E035 (`ring`, `linarith`), E085 (`generalizing`), E178–E181. M348 → M349, M351, M352; E180 → M353;
E181 → M356. **Pause:** before M348, draw a timeline with one price move and one trade. Which inventory earns the price move?

| ID | Title | New constructs | R |
|---|---|---|---|
| M348 | Market-maker PnL = spread capture + inventory mark-to-market | List.foldl over a structure state, induction ... generalizing s, one-step identity lemma, linarith/ring |  |
| M349 | A market order consumes the book in price-time priority | structure records, recursion on List with a partial-fill case, List.IsPrefix (<+:), List.Pairwise, induction generalizing n | R59 |
| M350 | Call-auction volume peaks at the crossing tick or the next one | List.filter, List.map, List.sum, induction, by_cases, omega, Antitone, Monotone, min, max |  |
| M351 | Inventory-capped quoting keeps inventory bounded | inductive event type, foldl trace, invariant by induction generalizing q, Int.toNat and min with omega, a concrete counterexample |  |
| M352 | No look-ahead: non-anticipating strategies and backtest PnL | dependent prefix types Fin (t+1) → E, dite extension with default, funext/congr, Finset.sum_congr, an explicit counterexample |  |
| M353 | Arbitrage cycles, -log weights and consistent prices | own recursive product/sum along a walk, induction generalizing the start vertex, Real.log_mul with positivity of walk products, telescoping inequality with the walk's last vertex |  |
| M354 | Optimal execution under linear impact: TWAP minimises cost | Finset.sum_range_succ induction for a double sum over s < t, Cauchy-Schwarz on a Finset (sq_sum_le_card_mul_sum_sq), ℕ→ℝ casts, field_simp, div_le_iff₀ |  |
| M355 | Glosten-Milgrom: the competitive ask breaks even | noncomputable defs with division, positivity of the denominator via nlinarith, field_simp then ring, deriving (2) from (1) by linarith after unfolding |  |
| M356 | Kyle: the insider's best response to linear pricing | averaging over an explicit 2-point noise, ring, completing the square with nlinarith [sq_nonneg (2\*lam\*x - (v - p0))], field_simp/le_div_iff₀ |  |
| M357 | Avellaneda-Stoikov: reservation prices from the exponential ansatz | Real.exp_add, Real.exp_eq_exp, neg_mul, neg_inj, push_cast, ℤ→ℝ casts, Iff, mul_left_cancel₀, linear_combination |  |
| M358 | Optimal quote depth under exponential fill intensity | Real.exp, Real.add_one_le_exp, Real.add_one_lt_exp, exp_add, multiplying inequalities, le_div_iff₀, strict inequalities, ≠ hypotheses |  |

### 25_os_theory

Page tables and TLBs, isolation as noninterference, capabilities, RCU, seqlock, lost wakeups, priority inheritance, copy-on-write, journaling.

**Before you start:** E182, E183 and E138 (topic 13: invariants over reachable states). M363, M364 → M368. **Pause:** in M360,
stop after `reachable_safe`. The failing run `local_leaks` is a second sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| M359 | A two-level page table implements its map | radix-table address split with Fin.ext + omega, funext, Function.update_apply with case splits, Option match on the allocate and existing-table cases |  |
| M360 | TLB shootdown keeps every CPU coherent | ReflTransGen induction with an inductive invariant, Function.update case splits over Fin 2 × Fin 4, explicit counterexample trace via ReflTransGen.head | R56 |
| M361 | Disjoint page tables isolate processes | list induction generalizing the memory, Function.update_of_ne with the disjointness hypothesis, existential counterexample |  |
| M362 | Capability derivation only shrinks rights | operating systems, capabilities, access control, inductive invariant, Relation.ReflTransGen, Relation.TransGen, Function.update, Finset, grind | R55 |
| M363 | Check-then-sleep without the lock loses the wakeup | operating systems, lost wakeup, step relation, interleaving, ReflTransGen, counterexample trace, cases on a step |  |
| M364 | Sleeping under the lock never loses the wakeup | invariant strengthening (lock ownership ↔ pcs, flag ↔ signaler pc), ReflTransGen induction, case analysis on a pc match in next |  |
| M365 | A seqlock reader never accepts a torn snapshot | reachable-state invariant relating reader registers to the writer's phase, parity reasoning with % and omega, explicit counterexample trace | R58 |
| M366 | RCU: one update, two readers, one grace period | ReflTransGen induction, invariant (holding old ⇒ not yet published, or reader in waitset), Finset.erase and Finset.filter over Fin 2, counterexample trace |  |
| M367 | Acquiring locks in order prevents circular wait | operating systems, deadlock, locks, Relation.TransGen, induction, Option, Finset |  |
| M368 | Priority inheritance stops the medium thread | operating systems, scheduling, priority inversion, priority inheritance, mutex, step relation, Relation.ReflTransGen, inductive invariant, grind |  |
| M369 | Write-ahead journaling makes a two-block update atomic | List.take as a crash prefix, List.foldl, by_cases k ≤ 6 with interval_cases, List.take_of_length_le, structure-update simp |  |

### 26_robotics_geometry_and_estimation

Rigid motions and quaternions, epipolar constraint, 2R arm kinematics, unicycle odometry, LiDAR beam, Kalman filter forms, Bayes filter, ICP, RANSAC trial count.

**Before you start:** E034, E074 (matrices), E184–E186. **Pause:** before M370, move two points by a pure translation. What stays
the same?

| ID | Title | New constructs | R |
|---|---|---|---|
| M370 | SE(3) inverse, and rigid motions preserve geometry | group inverse in the SO(3) subtype (Submonoid.coe_mul, inv_mul_cancel / mul_inv_cancel), mem_orthogonalGroup_iff', Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, vecMul_one, mulVec_sub |  |
| M371 | Unit quaternions: rotation matrix, composition, kernel {1, -1} | Quaternion, normSq, rotation matrix, specialOrthogonalGroup, det_fin_three, ring, nlinarith |  |
| M372 | The epipolar constraint and the essential matrix | crossProduct with ⨯₃ notation (open Matrix), cross_apply, cross_self, dot_cross_self, Matrix.mulVec_mulVec, mulVec_smul, smul_dotProduct/dotProduct_smul, det_mul, det_fin_three |  |
| M373 | Velocity kinematics and singularities of a planar 2R arm | HasDerivAt, chain rule, Jacobian, Matrix.det, sin_add, linear_combination |  |
| M374 | Differential-drive arc odometry solves the unicycle model | HasDerivAt, chain rule, congr_deriv, field_simp, linear_combination, sin and cos |  |
| M375 | A simulated LiDAR beam returns the first hit | ray casting, Option, if-then-else, split_ifs, Real.sqrt, complex norm, linear_combination, linarith |  |
| M376 | The scalar Kalman gain minimises posterior variance | ProbabilityTheory.variance, IndepFun.comp, IndepFun.variance_add, MemLp.const_mul, variance_const_mul, completing the square (field_simp; ring), div_le_iff₀ |  |
| M377 | Joseph-form covariance: always PSD, and the short form at the optimal gain | Kalman filter, Matrix.PosSemidef, Matrix.PosDef, matrix inverse, noncommutative algebra, abel |  |
| M378 | Log-odds occupancy updates commute and equal the batch posterior | occupancy grid, Bayes, Real.log, Finset.prod, List.foldl, List.Perm, RightCommutative, induction |  |
| M379 | One step of Markov localization is the exact Bayes posterior | Finset.sum_comm, Finset.mul_sum, Finset.sum_div, Finset.sum_nonneg, div_nonneg, div_self, explicit finite probability vectors (no Markov-chain library) |  |
| M380 | One translation-only ICP step does not increase the error | Finset.sum_le_sum, pow_le_pow_left₀, centering identity ∑‖d i - t‖² = ∑‖d i - m‖² + N‖m - t‖² via Complex.sq_norm, Complex.normSq_add, Complex.re_sum, Finset.sum_sub_distrib, (N : ℂ) ≠ 0 |  |
| M381 | Orthogonal maps scale cross products by their determinant | cross product, orthogonalGroup, specialOrthogonalGroup, adjugate, determinant, mulVec |  |

### 27_robot_planning_and_learning_theory

Bellman contractions, value and policy iteration, TD(0), simulation lemma, UCB1, LQR, control barrier and braking shields, STRIPS, behavior trees, A*, BFS, RRT safety.

**Before you start:** E035, E071 (inequalities between sums), E187–E189, and E107 (topic 07: contractions) for M382. M382 → M385,
M387; E187 → M383; E189 → M392. **Pause:** before M382, work out the value for one state and one action.

| ID | Title | New constructs | R |
|---|---|---|---|
| M382 | Policy evaluation is a γ-contraction with a unique value | ContractingWith, LipschitzWith.of_dist_le_mul, dist_eq_norm, pi_norm_le_iff_of_nonneg, Finset.abs_sum_le_sum_abs, ContractingWith.fixedPoint / fixedPoint_isFixedPt / fixedPoint_unique |  |
| M383 | Blackwell's conditions make the Bellman optimality operator a contraction | MDP, Bellman optimality operator, Finset.sup', gcongr, sup norm, Pi order |  |
| M384 | The policy improvement theorem | Finite.exists_min (the worst state of V' − V), unfolding the fixed-point equations, Finset.sum_le_sum, ← Finset.sum_mul with P_sum, nlinarith with γ < 1 |  |
| M385 | Expected TD(0) is a damped Bellman iteration that converges to V^π | funext with mul_eq_zero, splitting tdStep into (1−η)(V−W) + η(Tπ V − Tπ W), pi_norm_le_iff_of_nonneg, triangle inequality, ContractingWith with a custom NNReal constant, tendsto_iterate_fixedPoint plus fixedPoint_unique |  |
| M386 | The simulation lemma and sim-to-real transfer | MDP, simulator model error, sup norm, abs_sum_le_sum_abs, calc, le_div_iff₀ |  |
| M387 | Acting greedily on an approximate value function (Singh–Yee bound) | MDP, Bellman operators, sup norm, fixed point, triangle inequality |  |
| M388 | Scalar LQR, one step: completing the square gives the Riccati update | field_simp, positivity, linarith, mul_eq_zero, LQR, optimal control |  |
| M389 | A discrete control barrier function keeps a robot off the wall | control barrier function, safety filter, induction, min, le_div_iff₀, abs |  |
| M390 | A braking-distance shield for a double integrator | split_ifs on the kinematics branch, field_simp; ring for the conserved quantity p + v²/(2b) under braking, induction over the run, a concrete counterexample by norm_num | R68 |
| M391 | Interval reachability over-approximates a monotone system | induction, Nat.iterate, Pi order, mulVec, Finset.sum_le_sum, reachability |  |
| M392 | Behavior-tree algebra: flattening, De Morgan, and a fallback that cannot fail | induction on List with the mutual tickSeq/tickFb equations, `cases h : tick t w` on Status, simp only [tick, tickSeq, tickFb] at * |  |
| M393 | STRIPS planning: plans run, and the delete relaxation over-approximates | STRIPS, Finset, Option, List.foldlM, induction generalizing, split_ifs, decide |  |
| M394 | The reduced-cost identity behind A* | recursion on x :: y :: rest, induction on rest generalizing u, List.getLast_cons, linarith |  |

### 28_simulation_contact_and_dynamics

Impulse collisions, swept collision, contact LCPs, friction, constraint stabilization, rigid bodies, separating axis, sweep-and-prune, fixed timestep, event loops, sandpile, rollback netcode.

**Before you start:** E035, E037, E045 and E190–E193. E191 → M399; E192 → M402, M403, M407; E193 → M406; M395 → M396, M397.
**Pause:** in M395, prove `collide_momentum` and `collide_energy_le` first. The equality case is harder.

| ID | Title | New constructs | R |
|---|---|---|---|
| M395 | Impulse collisions conserve momentum and never create energy | discovering and proving the loss identity by field_simp; ring, nonnegativity of a product, mul_eq_zero for the equality case | R62 |
| M396 | Newton's cradle: equal-mass elastic collisions pass the impulse along | impulse collision, Function.update, Pi.single, induction, ext, by_cases, field_simp |  |
| M397 | Contact impulse on a spinning planar body: effective mass | structure for the twist, 2-D cross product, effective mass, field_simp plus linear_combination with the unit-normal hypothesis, sign of a quotient |  |
| M398 | Swept collision detection: continuous-time overlap and tunnelling | existential witness, min/max, div_le_iff₀, abs, case analysis |  |
| M399 | Multi-contact LCP: uniqueness and the contact QP | linear complementarity problem, KKT conditions, dotProduct, mulVec, by_contra |  |
| M400 | Coulomb friction as projection onto the friction disk | Coulomb friction, EuclideanSpace, norm_smul, split_ifs, match_scalars, reverse triangle inequality |  |
| M401 | Velocity projection is Gauss's principle of least constraint | Finset sum algebra (Finset.mul_sum, Finset.sum_sub_distrib), positivity of a sum with one positive term (Finset.sum_pos'), mass-weighted orthogonality (Pythagoras in the kinetic metric) |  |
| M402 | Velocity-level constraints drift: the pendulum rod keeps growing | EuclideanSpace, inner product, norm_add_sq_real, induction, Finset.sum_range_succ |  |
| M403 | Baumgarte stabilization shrinks the constraint error geometrically | inner-product linearity, closed form by induction, tendsto_pow_atTop_nhds_zero_of_abs_lt_one with Tendsto.mul_const, abs_lt |  |
| M404 | Position-based dynamics: projecting a distance constraint | EuclideanSpace ℝ (Fin 3), norm_smul, norm_pos_iff, match_scalars/module for vector identities, field_simp |  |
| M405 | The parallel axis theorem for the inertia tensor of point masses | inertia tensor, Matrix.vecMulVec, matrix entries, Finset.sum, weighted average |  |
| M406 | Fix your timestep: the accumulator loop is frame-rate independent | well-founded recursion (termination_by/decreasing_by omega) and its unfolding (rw [drain]), Nat.strong_induction_on, Nat.div_eq_sub_div/Nat.mod_eq_sub_mod, list induction generalizing the accumulator, Function.iterate_add_apply, Nat.add_mul_div_left | R61 |
| M407 | Separating axis theorem for convex polygons | convexHull_min, convex_halfSpace_lt/gt with (innerₛₗ ℝ v).isLinear, Set.disjoint_left, geometric_hahn_banach_compact_closed, Set.Finite.isCompact_convexHull, InnerProductSpace.toDual (symm, toDual_symm_apply) |  |
| M415 | Sweep-and-prune finds exactly the overlapping pairs | `List.pairwise_cons`, `List.Pairwise.imp`, induction on a list under a sortedness hypothesis, an early stop justified by sortedness, `split`, `List.mem_toFinset`, `Finset` extensionality, a `decide` witness | R63 |
| M416 | Causal handlers keep the simulation clock monotone | generalizing a statement by a lower bound t, induction on fuel, induction on the inserted list generalizing the queue, `List.pairwise_cons`, `List.mem_cons`, a `decide` witness with a constant handler | R64 |

## Hard

### 01_logic_and_types

| ID | Title | New constructs | R |
|---|---|---|---|
| H001 | Hilbert calculus: deduction theorem and soundness | inductive Prop, induction on derivations, rcases, Bool semantics |  |
| H002 | Kripke semantics: excluded middle is not intuitionistic | natural deduction, Kripke models, structure, soundness, countermodel |  |
| H003 | Diaconescu: choice implies excluded middle | Classical foundations, funext, propext, proof irrelevance, subst, AXIOMS |  |
| H004 | Well-founded relations: Acc, lex, descending chains | WellFounded, Acc, Prod.Lex, classical choice, Nat.rec |  |
| H005 | NNF rewriting terminates | termination of rewriting, weight function into Nat, Subrelation.wf, InvImage, Nat.pow |  |
| H006 | Newman's lemma | abstract rewriting, confluence, well-founded induction, counterexample |  |
| H007 | Integers as a quotient of Nat × Nat | Quotient, Setoid, Quotient.lift₂, well-definedness, grind |  |
| H008 | Proof by reflection: a commutative-monoid normaliser | reflection, decide, syntax vs semantics, List.Perm, type classes with laws |  |
| H009 | Intrinsically typed terms and a type checker | intrinsic typing, Sigma types, dependent match, type erasure, split |  |

### 02_verified_programs

**Before you start:** M030 → H010; M036 → H012; H011 → H237. **Pause:** before H013, encode `[a, a, b]` by hand and ask which
round trip needs the canonical form.

| ID | Title | New constructs | R |
|---|---|---|---|
| H010 | Merge sort | well-founded recursion, fun_induction, List.Perm, List.Pairwise | R20 |
| H011 | Dutch national flag | Array, swap, loop invariant, fun_induction | R19 |
| H012 | Boyer-Moore majority vote with mvcgen | Std.Do, Hoare triples, mvcgen, loop invariants, imperative for-loop, composing specs |  |
| H013 | Run-length encoding, both directions | write the function, canonical forms, List.replicate, round trip, split | R23 |
| H014 | BST delete | inductive invariant, Option match, helper specs, BST, split at |  |
| H015 | Leftist heap | priority queue, rank invariant, List.Perm, fun_induction |  |
| H016 | Prefix codes from a code tree | Huffman-style codes, prefix-free, decoding, List.IsPrefix, Option, split at |  |
| H017 | Greedy interval scheduling is optimal | greedy algorithm, exchange argument, List.Sublist, List.Pairwise, induction generalizing |  |
| H018 | Kadane's maximum segment sum | foldl invariant, List.IsInfix, List.IsSuffix, optimality spec, max | R24 |
| H236 | Quicksort with an accumulator | generalizing over an accumulator, fun_induction on a function that calls itself inside its own argument, List.Perm chains (perm_middle, append_left, append_right), List.pairwise_cons, a bound moved through a permutation (List.Perm.mem_iff), List.Perm.eq_of_pairwise | R21 |
| H237 | Heapsort on an array | Array.swapIfInBounds and Array.swap_perm, a read-after-swap equation for `a[k]!`, fun_induction on a well-founded def, an invariant with one hole in it, index arithmetic with (j - 1) / 2 in omega, strong induction up the tree, List.pairwise_iff_getElem | R22 |
| H238 | Edit distance with an optimal script | inductive relation as a spec, induction on a derivation, a recurrence as the meaning of a table, rows as lists and cells as `T[i]![j]!`, List.drop bookkeeping, fun_induction on a two-list function, min with omega | R25 |
| H239 | BFS computes shortest distances | a queue loop with fuel, a termination count (queue length + number of unset cells), Array.countP and countP_set, an invariant structure, List.Pairwise on the queue's distances, induction on walks | R26 |
| H240 | Dijkstra on a weight matrix | Option Nat as distances with ∞, Vector over Fin n (Vector.ofFn, getElem_ofFn, getElem_set), a minimum scan, a greedy invariant, List.erase on a Nodup list, induction on paths | R27 |
| H241 | Union-find with ranks and path compression | a ghost function in a representation predicate, fuel justified by a pigeonhole argument, induction with a list of visited nodes, a read-after-write equation for `set!`, an existential ghost update, case analysis on ranks | R28 |

### 03_semantics

**Before you start:** M046 → H025; M048 → H026. **Pause:** in H020, first prove what a value of number type and a value of boolean
type look like (`canonical_nat`, `canonical_bool`).

| ID | Title | New constructs | R |
|---|---|---|---|
| H019 | Compiling expressions to a stack machine | compiler correctness, induction generalizing, List | R29 |
| H020 | Type safety | inductive relations, progress, preservation, cases inversion |  |
| H021 | IMP big-step semantics | inductive semantics, determinism, generalize, induction on derivations |  |
| H022 | Regex matcher | inductive semantics, Brzozowski derivatives, inversion lemmas |  |
| H023 | Small-step and big-step IMP agree | small-step semantics, configurations, Star, induction on derivations, generalize |  |
| H024 | Hoare logic: weakest preconditions and relative completeness | Hoare logic, weakest liberal precondition, fixpoint equation, relative completeness, induction on commands |  |
| H025 | An abstract interpreter for IMP | abstract interpretation, sign domain, join, post-fixpoint, Kleene iteration, induction on commands |  |
| H026 | STLC progress and preservation with de Bruijn substitutions | simply typed lambda calculus, parallel substitution, renaming lemma, progress and preservation |  |
| H027 | Typed combinators are normalising (Tait) | logical relations, reducibility, weak normalisation, combinatory logic, structural recursion on types |  |
| H028 | Church-Rosser for combinatory logic | confluence, parallel reduction, diamond property, inversion lemmas, strip lemma, combinatory logic |  |

### 04_algebra_and_number_theory

**Before you start:** H029 → H033.

| ID | Title | New constructs | R |
|---|---|---|---|
| H029 | Infinitely many primes | strong induction, Nat.Prime, factorial |  |
| H030 | √2 is irrational | infinite descent, parity, casts, Irrational |  |
| H031 | Bézout and Euclid's lemma | gcd induction, Int casts, exact_mod_cast |  |
| H032 | Fermat's little theorem | binomial theorem, Nat.ModEq, induction, Finset.sum |  |
| H033 | Wilson's theorem in a finite field | Finset.prod_involution, Field, Finset.erase, Nat.prime_def |  |
| H034 | When is −1 a square mod p? | ZMod, Fermat, Wilson, factorial products |  |
| H035 | Euler's theorem | Nat.totient, Finset.prod_image, bijection on residues, Nat.ModEq |  |
| H036 | σ is multiplicative | Nat.divisors, Finset.sum_image, InjOn, coprimality |  |
| H037 | Lagrange's theorem | cosets, Finset.card, fibers, Nat.card |  |
| H038 | Division with remainder in ℤ[i] | GaussianInt, Zsqrtd.norm, rounding, nlinarith |  |

### 05_analysis_and_sets

**Before you start:** M075 → H044 → H045, H046.

| ID | Title | New constructs | R |
|---|---|---|---|
| H039 | Knaster–Tarski | fixed points, Set, sInter, sUnion |  |
| H040 | Schröder–Bernstein | fixed points, injections, invFun, classical |  |
| H041 | Intermediate value theorem | sSup, completeness, epsilon-delta, by_contra |  |
| H042 | Cauchy ⇔ convergent in ℝ | Cauchy sequences, completeness, sSup, epsilon-N |  |
| H043 | ℝ is uncountable | nested intervals, recursive def, split_ifs, sSup |  |
| H044 | Bolzano–Weierstrass | peaks, subsequences, Nat.nth, choose, iterate |  |
| H045 | Extreme value theorem | sequential compactness, Filter.Tendsto, subsequences, sSup, filter_upwards |  |
| H046 | Heine–Borel for [0, 1] | open covers, sSup, Finset, Metric.isOpen_iff |  |
| H047 | Banach fixed-point theorem | metric spaces, Cauchy sequences, geometric series, Filter.Tendsto |  |
| H048 | Riemann sums of monotone functions | intervalIntegral, sandwich, telescoping, epsilon-N |  |
| H049 | Rolle and the mean value theorem | HasDerivAt, IsLocalMax, compactness, ContinuousOn |  |

### 06_probability_and_statistics

**Before you start:** M094 → H053; M090 → H056. **Pause:** before H053, write `k²` as `k(k − 1) + k`, and name the two averages
that you then need.

| ID | Title | New constructs | R |
|---|---|---|---|
| H050 | Weak law of large numbers | TendstoInMeasure, Chebyshev, variance of sums, ENNReal limits, squeeze |  |
| H051 | Borel–Cantelli lemma | limsup of sets, tsum tails, ENNReal, filters, almost everywhere |  |
| H052 | Inclusion–exclusion for n events | indicators, Finset.prod_sub, powerset sums, integral_finsetSum |  |
| H053 | Variance of the binomial distribution | binomial, factorial moments, variance_eq_sub, choose identities, binomial theorem |  |
| H054 | Fixed points of a random permutation | uniform PMF, linearity, double counting, Finset.card_bij, Equiv.swap |  |
| H055 | Coupon collector: expected time from waiting-time laws | geometric law, HasLaw, linearity, tsum, reindexing |  |
| H056 | Paley–Zygmund inequality | second moment method, Cauchy–Schwarz, indicators, integral_mono |  |
| H057 | Hoeffding's inequality | Hoeffding's lemma, mgf of independent sums, Chernoff bound, optimisation |  |
| H058 | Empirical frequencies converge | strong law of large numbers, empirical CDF, indicators, IdentDistrib, ae_all_iff, a.e. filters, filter_upwards, order topology |  |
| H059 | Convergence of a 2-state chain | Markov chain, matrix powers, induction, limits |  |
| H060 | Random-walk martingales | Martingale, natural filtration, condExp, independence, pull-out |  |
| H061 | Conditional expectation is the best predictor | condExp, L² projection, pull-out, tower property |  |

### 07_numerical_analysis

**Before you start:** M106 → H062; M109 → H064; M111, H065 → H066; M119 → H072.

| ID | Title | New constructs | R |
|---|---|---|---|
| H062 | Bisection finds a root | nested intervals, ciSup, monotone convergence, Filter.Tendsto, continuity |  |
| H063 | Power iteration converges | Matrix, mulVec, dotProduct, eigenvectors, Rayleigh quotient, Filter.Tendsto |  |
| H064 | Heron's method converges | monotone convergence, ciInf, limit identification, Filter.Tendsto, Real.sqrt |  |
| H065 | Newton's method: the quadratic error bound | Taylor, iteration, quadratic convergence |  |
| H066 | Central differences are second order | Taylor n=2 and n=3, iteratedDerivWithin, symmetric cancellation |  |
| H067 | Linear interpolation error | Rolle's theorem, auxiliary function, HasDerivAt |  |
| H068 | Trapezoid rule error | integration by parts, Peano kernel, HasDerivAt, integral bounds |  |
| H069 | Floating-point summation error | inductive types, structural induction, relative error model, gcongr |  |
| H070 | Diagonally dominant ⇒ invertible | Matrix, det, mulVec, kernel vector, max index, Finset.sum, Gershgorin |  |
| H071 | Jacobi iteration converges | Matrix, sup norm, contraction, Nat.iterate, Filter.Tendsto, squeeze_zero |  |
| H072 | Global error of Euler's method | ODE, mean value theorem, Lipschitz, discrete Gronwall, error recursion, HasDerivAt |  |
| H073 | Euler's method for y' = y converges to exp | limits, exp bounds, telescoping powers, squeeze_zero', Filter.Eventually |  |
| H074 | Least squares and the normal equations | Matrix, dotProduct, transpose, quadratic expansion, optimality |  |
| H075 | Explicit heat scheme: stability, instability, error accumulation | finite differences, PDE, maximum principle, Nat.iterate, zpow, Lax |  |

### 08_quantum_computing

**Before you start:** M126 → H078, H084, H087, H088. **Pause:** review M130 before H083. After its helper lemmas, H083 has three
separate results.

| ID | Title | New constructs | R |
|---|---|---|---|
| H076 | The Bloch sphere: pure iff on the sphere | MState, Ket construction, Bloch vector, 2×2 Hermitian |  |
| H077 | Robertson's uncertainty relation | expectation values, Hermitian adjoints, shifted observables, Cauchy–Schwarz |  |
| H078 | Concurrence and reduced purity | partial trace, purity, Prob subtype, Lagrange identity |  |
| H079 | The no-cloning theorem | unitarity, inner products, Ket.prod, Braket.dot |  |
| H080 | The swap test | controlled-SWAP, circuit, Finset sums over d × d, normSq |  |
| H081 | Tsirelson's bound | CHSH, Cauchy–Schwarz, Hermitian involutions, EuclideanSpace |  |
| H082 | Trace distance contracts under partial trace | TrDistance, variational trace norm, Kronecker unitaries, classical instances |  |
| H083 | Walsh–Hadamard: Bernstein–Vazirani and Deutsch–Jozsa | Hadamard transform, character sums, Fintype.prod_sum, Finset.sum_comm |  |
| H084 | The quantum Fourier transform is unitary | roots of unity, geometric sums, IsPrimitiveRoot, unitary group |  |
| H085 | Qudit one-time pad (Weyl twirl) | ZMod d, clock and shift, roots of unity, double sums, conjugate transpose |  |
| H086 | Grover's amplitude formula | Grover iteration, invariant subspace, induction, trigonometry, Real.arcsin, field_simp, linear_combination |  |
| H087 | ZYZ decomposition of a qubit gate | unitary group, 2x2 matrices, polar form, Complex.arg, Real.arccos, linear_combination |  |
| H088 | Time evolution: exp(−iθX/2) and unitarity | matrix exponential, diagonalisation, NormedSpace.exp, Matrix.exp_diagonal, Hermitian generators |  |

### 09_condensed_matter

**Before you start:** H095 → H096; M166, H097 → H102. **Pause:** before H096, check the claim by hand for distance 0 and distance
1.

| ID | Title | New constructs | R |
|---|---|---|---|
| H089 | Heat capacity as an energy variance | HasDerivAt, quotient rule, variance, Antitone |  |
| H090 | Gibbs variational principle | free energy, entropy, log inequality, negMulLog |  |
| H091 | log Z is convex in β | ConvexOn, Hölder inequality, rpow |  |
| H092 | Third law: a unique ground state | Tendsto, squeeze, negMulLog, continuity |  |
| H093 | Equipartition | Gaussian integrals, Gamma function, rpow, CanonicalEnsemble on ℝ |  |
| H094 | Thermal quantum oscillator (Planck) | CanonicalEnsemble on ℕ, counting measure, tsum, geometric series |  |
| H095 | Open Ising chain partition function | Fin.cons, Equiv.sum_comp, induction, cosh |  |
| H096 | Spin correlations in the Ising chain | Fin.snoc, Fin.snocEquiv, Nat.le_induction, tanh, correlation length |  |
| H097 | Transfer matrix of the Ising ring | Matrix powers, path sums, trace, Fin.consEquiv, Real.exp_sum |  |
| H098 | Mean-field Curie–Weiss transition | tanh inequalities, derivative monotonicity, intermediate value theorem |  |
| H099 | Tight-binding sum rules | roots of unity, geometric sums, Complex.re, cos² |  |
| H100 | The tight-binding spectrum is the band | orthogonality, linear independence, dimension count, span induction |  |
| H101 | Two-site Hubbard model ground state | Matrix, mulVec, dotProduct, eigenvector, variational bound, linear_combination, nlinarith |  |
| H102 | Thermodynamic limit of the Ising ring | Tendsto, log, dominant eigenvalue, transfer matrix, Filter.Tendsto.congr' |  |

### 10_physics_with_PhysLean

**Before you start:** M179 → H105.

| ID | Title | New constructs | R |
|---|---|---|---|
| H103 | Collinear boosts compose (velocity addition) | LorentzGroup, boost, mulVec, ext, field identities |  |
| H104 | Boosts along different axes do not compose to a boost | boost, matrix entries, Fin d sums with ite, symmetric matrices |  |
| H105 | Orthochronous transformations are closed under products | IsOrthochronous, matrix entries, Cauchy–Schwarz on Finset sums, nlinarith |  |
| H106 | Gauss's law for magnetism from the vector potential | Space.div, Space.curl, Fin 3 sums, fderiv of a difference, Schwarz |  |
| H107 | Orthogonal null vectors are parallel | lightlike vectors, norm of a difference, nlinarith, funext/match |  |
| H108 | Twin paradox: the travelling twin is never older | causal cones, reverse triangle inequality, Real.sqrt |  |
| H109 | The Coulomb field is divergence free off the charge | HasFDerivAt, chain rule, Space.div, norm calculus |  |
| H110 | Plane waves solve the wave equation | Δᵥ, ∂ₜ, chain rule, fderiv_comp, inner product with a unit vector |  |
| H111 | Oscillator energy conservation from scratch | Time.deriv, fderiv of inner products, is_const_of_fderiv_eq_zero |  |
| H112 | Uniqueness of oscillator trajectories | linearity of the EOM, energy method, Time.deriv |  |
| H113 | Back in the initial state exactly after whole periods | trigonometry, inner products, Real.cos_eq_one_iff, iff |  |
| H114 | The QHO ground state solves the Schrödinger equation | deriv of ℝ → ℂ, chain rule, Complex.exp, casts, field_simp |  |
| H115 | Hypercharge can be added to any anomaly-free assignment | ACCSystem, Sols, bilinear and trilinear forms, sums over families, change |  |

### 11_formal_languages_and_compilers

**Before you start:** M196 → H116; M195 → H117, H118; M197 → H119; M200 → H121; M202 and H021 (topic 03) → H122; M203 → H123.
**Pause:** before H116, find two states that agree on the empty word and differ after one letter.

| ID | Title | New constructs | R |
|---|---|---|---|
| H116 | Moore's partition refinement computes state equivalence | DFA, Language, partition refinement, recursive relation, induction generalizing, Nat.le induction, pigeonhole, Finite.exists_ne_map_eq_of_infinite |  |
| H117 | Thompson's construction: regex to ε-NFA | εNFA, IsPath, RegularExpression, matches', Thompson's construction, types by recursion, Finite, path induction, isPath_append, reduceOption, Language.mem_mul, Kleene star |  |
| H118 | The Kleene-star gadget for ε-NFAs | εNFA, IsPath, path induction, two-part invariant, isPath_append, Language, mem_kstar, List.flatten, reduceOption, Option, Set.image |  |
| H119 | aⁿbⁿ is not regular (pumping lemma) | pumping lemma, DFA.pumping_lemma, Language, IsRegular, Language.mem_mul, Language.mem_kstar, List.append_eq_append_iff, List.count, List.replicate, congrArg, omega |  |
| H120 | The grammar S → aSb or ε generates exactly aⁿbⁿ | ContextFreeGrammar, Derives, Produces, ContextFreeRule.Rewrites.exists_parts, rewrites_iff, induction on a derivation, invariant, List.replicate, List.append_cons_inj_of_notMem, List.map_injective_iff, Language.IsContextFree |  |
| H121 | The CYK table is correct | context-free grammar, Chomsky normal form, CYK, dynamic programming, List.any_eq_true, List.mem_range, List.take, List.drop, List.append_inj, induction generalizing, generalize, inductive predicate, omega |  |
| H122 | Constant propagation for IMP with loops | induction on a big-step derivation generalizing the env, frame lemma for unassigned variables, idempotence of kill (funext), join soundness, evaluation lemmas for simpA/simpB under Agree, update lemmas |  |
| H123 | Register allocation by interference-graph coloring | compiler pass, graph coloring, simulation, liveness, renaming, List.filter, decide |  |

### 12_computer_architecture_and_memory_models

**Before you start:** M207 → H124 → H127; M205, M206 → H125; M209 → H128; M211 → H129.

| ID | Title | New constructs | R |
|---|---|---|---|
| H124 | Burch-Dill flushing for a 2-stage pipeline with branch squash | computer architecture, pipeline, branch squash, Burch-Dill flushing, stuttering refinement, invariant, match, split, induction generalizing, omega |  |
| H125 | Parallel-prefix (Sklansky) carry network | well-founded recursion and its functional induction (sk.induct, or strong induction on length), associativity, a scan-append lemma, List.getD/getElem with map/range, BitVec.carry_succ | R34 |
| H126 | Sequential shift-add multiplier | loop invariant acc + a * b = x * y on a sequential circuit, lsb decomposition b = 2\*(b >>> 1) + lsb via toNat, shiftLeft as multiplication by 2, iterated shifts (shiftRight_add), ushiftRight_eq_zero, ring on BitVec |  |
| H127 | 3-stage pipeline with forwarding refines the ISA | Burch-Dill with an invariant, bypass/forwarding correctness, the x0 guard in the forwarding condition, Option/product case splits, Nat.iterate induction, a concrete counterexample | R37 |
| H128 | Out-of-order completion with in-order commit is correct | refinement against a fold-defined reference, an invariant with indexed list facts, youngest-writer lookup via reverse/find?, List.set/take/drop/getElem? lemmas, rule induction |  |
| H129 | Snooping MSI coherence refines an atomic memory | labeled transition systems and trace inclusion, forward simulation with an abstraction value, SWMR plus the data-value invariant, Fin n function updates, case split on the owner |  |
| H130 | Fence before every load makes TSO sequentially consistent | computer architecture, memory model, TSO, store buffer, fence, sequential consistency, simulation relation, stuttering, inductive invariant, Relation.ReflTransGen, Function.update, List lookup, convert |  |

### 13_distributed_systems

**Before you start:** M216 → H131; M221 → H132, H134; H133 → H134; M222 → H135; M223 → H136.

| ID | Title | New constructs | R |
|---|---|---|---|
| H131 | Vector clocks characterize happens-before | Pi.lt_def / Pi.le_def, Pi.single_apply, TransGen induction, Nat.strong_induction_on on X.time, witness lemma, strict monotonicity of a clock component along a process |  |
| H132 | Chandy-Lamport snapshots are consistent | FIFO channels as lists, Function.update on a doubly indexed channel map, list-shape invariants (xs ++ marker :: ys), ReflTransGen induction, case analysis per action and per channel |  |
| H133 | Paxos voting: chosen values agree | distributed, protocol, consensus, Paxos, quorum, state machine, Function.update, Relation.ReflTransGen, inductive invariant, stability, Finset.card, le_total, grind |  |
| H134 | Paxos: the phase-1 max-vote rule proposes safe values | the phase-1 lemma (ShowsSafe → SafeAt) by trichotomy c < k / c = k / k < c < b, SafeAt stability, an invariant linking votes to proposals to SafeAt, quorum intersection | R45 |
| H135 | A single-server register is linearizable | ghost linearization log in an existential invariant, List.Perm, List.Pairwise for real-time order, sequential legality of an appended log, Function.update over clients, List.finRange / filterMap |  |
| H136 | Token-ring mutual exclusion is starvation-free | distributed, token ring, mutual exclusion, starvation freedom, trace, liveness, weak fairness, leads-to, Nat.le_induction, by_contra, rcases, Function.update, grind, generalize, Fin arithmetic, push_cast, abel |  |

### 14_networks

**Before you start:** M226 → H137; M235 → H140. **Pause:** M226 gives you the invariant, and H137 asks you to find it. First trace
an old acknowledgement whose bit is in use again, and say what the fixed order of the channel rules out.

| ID | Title | New constructs | R |
|---|---|---|---|
| H137 | Alternating-bit protocol over lossy FIFO channels | inventing an inductive invariant, List.Pairwise as 'bits change at most once', Pairwise.sublist and pairwise_append, List.take/IsPrefix, a case split on rb = sb, induction on ReflTransGen |  |
| H138 | Bellman–Ford distance vectors converge in n − 1 rounds | networks, routing, distance vector, Bellman-Ford, ENat (ℕ∞), Finset.inf, List.Nodup, pigeonhole, strong induction |  |
| H139 | Compiling conditional forwarding to a first-match flow table | writing a compiler def, firstMatch over append (Option.or), guarding rules by prepending a test to every pattern, structural induction on policies, Decidable instance for a ∀-pattern |  |
| H140 | Network calculus: tandem servers pay the burst only once | min-plus convolution as Finset.inf', Finset.inf'_le / le_inf', composing ∃-form service guarantees, ℕ-subtraction reindexing (t − s₁) − (s₂ − s₁) = t − s₂, max-of-sums inequalities, reuse of a single-node bound |  |
| H141 | M/M/1 has a stationary law iff λ < μ, and it is geometric | deriving cut equations from global balance by induction, closed form by induction, HasSum.unique, hasSum_geometric_of_lt_one.mul_left, non-summability via Summable.tendsto_atTop_zero, case split on π 0 = 0 |  |
| H142 | AIMD congestion control converges to fairness | networks, congestion control, AIMD, Nat.iterate, split_ifs, Nat.ceil, Antitone, Filter.Tendsto, squeeze |  |

### 15_databases

**Before you start:** M239 → H143; M244 → H144; M246 → H145; M247 → H146; E147 → H147, H148.

| ID | Title | New constructs | R |
|---|---|---|---|
| H143 | A selection-pushdown pass is sound under bag semantics | relational algebra, bag semantics, query optimizer, deep embedding, Option do-notation, Fin.append, Multiset.filter, induction |  |
| H144 | Semi-naive Datalog evaluation equals naive evaluation | Datalog, semi-naive evaluation, Nat.iterate, strengthened induction, set difference, Set.mem_iUnion, OrderHom.lfp |  |
| H145 | The attribute-closure algorithm is sound and complete | functional dependency, attribute closure, Nat.iterate, Finset.biUnion, Finset.card, fixed point, two-tuple countermodel, decide |  |
| H146 | BCNF-style decomposition trees are lossless | cylinders as projections, generalised Heath lemma, induction on a decomposition tree generalizing the schema, ⋂ over a list (Set.mem_iInter₂, List.mem_append) |  |
| H147 | Conflict-serializable iff the precedence graph is acyclic | TransGen induction, topological ranking by counting ancestors (Finset.filter, Finset.card_lt_card), tie-breaking with Fintype.equivFin, injectivity via div/mod, classical decidability |  |
| H148 | Strict two-phase locking: serializable and cascadeless | spec-level lock-table state machine over event positions, case split on lock-acquisition order, Nat.find for commit positions, injective tie-breaking, getElem? reasoning |  |

### 16_security

**Before you start:** M251 → H149 → H150; M254 → H151; M257 → H152; M258, M260 → H153. **Pause:** in H149, compare two runs of a
loop with a public guard, then two runs with a secret guard. Only the second pair can take different numbers of rounds.

| ID | Title | New constructs | R |
|---|---|---|---|
| H149 | Volpano noninterference | inductive relation, big-step semantics, type system, rule induction, induction generalizing, cases inversion, information flow | R53 |
| H150 | Constant-time type system | inductive relation, rule induction, induction generalizing, cases inversion, obtain, absurd, omega, existential witnesses, constant time, information flow |  |
| H151 | Bytecode verifier never stuck | bytecode, type safety, progress and preservation, inductive relations, Option, split at, cases, rcases patterns, List.all, induction on a relation |  |
| H152 | Symlink jail resolution | inductive, well-founded recursion, termination_by, fun_induction, induction, List.IsSuffix, List.IsPrefix, Option, cases, split, omega, sandbox | R51 |
| H153 | Shannon key space bound | PMF, PMF.support, PMF.map, mem_support_map_iff, structure fields, isEmpty_or_nonempty, choose, Function.Injective, Subtype, Nat.card, Finite.of_injective, Nat.card_le_card_of_injective, perfect secrecy |  |
| H154 | DDH fails mod p | ZMod, IsSquare, Euler's criterion, orderOf, pow_mul, Even, Nat divisibility, obtain, omega, rw at, Fact.out, decisional Diffie-Hellman |  |
| H155 | Schnorr special soundness | CommGroup, ZMod, ZMod.val, pow_mod_card, pow_add, pow_mul, rw at, mul_right_cancel, field inverse, orderOf, Nat.ModEq, Schnorr identification, special soundness |  |

### 17_ml_theory_and_llm_math

**Before you start:** M264 → H156; M269 → H157; M266 → H158; E095, M080 and M101 (topic 06) → H160.

| ID | Title | New constructs | R |
|---|---|---|---|
| H156 | Backpropagation computes the gradient of a 2-layer MLP | backpropagation, 2-layer MLP, gradient, chain rule, HasDerivAt, HasDerivAt.comp_of_eq, HasDerivAt.mul, HasDerivAt.fun_sum, HasDerivAt.congr_deriv, Matrix.mulVec, Matrix.vecMulVec, Matrix.single, Finset.sum_congr |  |
| H157 | Interval bounds for a deep ReLU network: sound, monotone, tight per layer | List induction generalizing the box and x, the layer soundness lemma, Finset.sum_le_sum, abs_le / abs_mul, existential witness x j = if 0 ≤ W i j then u j else l j, split_ifs, abs_of_nonneg / abs_of_neg |  |
| H158 | Gradient descent on a convex smooth loss: an O(1/k) rate | gradient descent, convexity, L-smoothness, inner product space, real_inner_smul_right, norm_sub_sq_real, field_simp, linarith, induction, Finset.sum_range_succ, Antitone, Finset.card_nsmul_le_sum, le_div_iff₀ |  |
| H159 | The perceptron makes at most R²/γ² mistakes | perceptron, online learning, rule induction, inner product space, Cauchy–Schwarz, norm_add_sq_real, real_inner_smul_right |  |
| H160 | PAC learning a finite hypothesis class | Measure.pi, Measure.pi_pi, Set.pi univ, prob_compl_eq_one_sub, measure_mono, measure_biUnion_finset_le, Finset.sum_le_card_nsmul, pow_le_pow_left, Real.one_sub_le_exp_neg, Real.exp_log, ENNReal.ofReal_pow / ofReal_sub / ofReal_mul / ofReal_natCast |  |
| H161 | Speculative decoding samples exactly from the target model | speculative decoding, rejection sampling, total probability, min/max case analysis, division by zero, Finset.sum_ite_eq', Finset.sum_eq_zero_iff_of_nonneg, mul_div_cancel₀, max_sub_min_eq_abs' |  |
| H162 | KV-cache and sliding-window decoding equal causal attention | induction on T, List.range_succ, List.map_append, List.sum_range_succ, List.drop_append, List.drop_drop, List.map_drop, List.drop_range', List.range_eq_range', Finset.sum_Ico_eq_sum_range, List.ofFn_succ_last, omega on ℕ subtraction, Prod destructuring of let |  |

### 18_quantitative_finance

**Before you start:** M281 → H163 → H169; M280 → H169; M282 → H164, H165; M286 → H166; M287 → H167 → H168.

| ID | Title | New constructs | R |
|---|---|---|---|
| H163 | Fundamental theorem for one risky asset over n states | fundamental theorem of asset pricing, no-arbitrage, risk-neutral probability, one-period market, explicit arbitrage portfolios, Finset sums, Finset.mul_sum, Finset.sum_pos', by_cases, push Not, Fintype.card casts, if-then-else weights, split_ifs, field_simp, linear_combination, div_lt_one |  |
| H164 | The Cox-Ross-Rubinstein formula | binomial model, CRR, backward induction, risk-neutral pricing, induction generalizing, Finset.sum_range_succ, Pascal's rule, Nat.choose, ℕ subtraction, Finset.sum_congr |  |
| H165 | Early exercise never improves an American call | induction generalizing s, risk-neutral martingale identity, le_div_iff₀, linear_combination, max_eq_right, K/(1+r)^m ≤ K via one_le_pow₀ |  |
| H166 | Overbetting: the critical Kelly fraction | Kelly criterion, overbetting, log-optimal betting, HasDerivAt, deriv, strictMonoOn_of_deriv_pos, strictAntiOn_of_deriv_neg, interior, ContinuousOn, intermediate value theorem, ExistsUnique, Real.log, Real.exp, field_simp, nlinarith |  |
| H167 | The global minimum-variance portfolio | Matrix.PosDef, PosDef.inv, PosDef.dotProduct_mulVec_pos (with star_trivial), PosDef.isUnit, mul_nonsing_inv, mulVec_mulVec, dotProduct_mulVec, symmetry via IsHermitian.eq + conjTranspose_eq_transpose_of_trivial + vecMul_transpose, dotProduct_smul, sum as 1 ⬝ᵥ w |  |
| H168 | The tangency portfolio maximises the Sharpe ratio | mean-variance, Sharpe ratio, tangency portfolio, covariance matrix, Matrix.PosDef, inverse matrix, dotProduct, mulVec, Cauchy-Schwarz, completing the square, generalize, nlinarith, Real.sqrt, div_le_iff₀ |  |
| H169 | The fundamental theorem of asset pricing (finite, one period) | LinearMap construction (gain map θ ↦ (none ↦ -cost θ, some ω ↦ value θ ω) into Option Ω → ℝ), LinearMap.range, Submodule.closed_of_finiteDimensional, stdSimplex with convex_stdSimplex / isCompact_stdSimplex / single_mem_stdSimplex, geometric_hahn_banach_compact_closed, StrongDual, map_sum/map_smul coordinate decomposition, Set.disjoint_left, Option case analysis |  |

### 19_randomized_algorithms_and_economics

**Before you start:** M289 → H170, H171, H172; M293 → H173; M296 → H174; E159 → H175; M301 → H176.

| ID | Title | New constructs | R |
|---|---|---|---|
| H170 | Fisher–Yates produces a uniform permutation | PMF.bind/map/ext, tsum_fintype, Equiv.Perm.decomposeFin (+ symm_apply_zero/succ), Fintype.card_perm, Fintype.card_prod, Fintype.card_congr, the unique preimage under an Equiv, ℝ≥0∞ inverse arithmetic (ENNReal.mul_inv) |  |
| H171 | Reservoir sampling picks a uniform item | PMF, PMF.pure, PMF.uniformOfFintype, PMF.map, PMF.bind, induction, Fin.lastCases, Fin.castSucc, Finset.card, ENNReal, randomized algorithm, streaming |  |
| H172 | Freivalds' algorithm checks matrix products | Matrix.mulVec, Function.update, Pi.single, Finset.card, injection, PMF, PMF.uniformOfFintype, PMF.toOuterMeasure, ENNReal, randomized algorithm |  |
| H173 | Count-min error bound with a random hash | random hash function, expectation, linearity, indicator, collision counting, Finset.card_nbij', Function.update, Markov's inequality, List.countP, div_le_div_iff₀, sketch |  |
| H174 | LZ77 decompression inverts compression | functional induction on compressFrom (fun_induction or the termination measure), List.foldlM_cons in Option, List.take/getElem? arithmetic, induction on match length generalizing the position, a fold invariant for bestMatch |  |
| H175 | Vickrey auction with n bidders | mechanism design, dominant strategy, second price, tie-breaking, Function.update, Finset.sup, Finset.exists_max_image, ∃!, split_ifs, lt_trichotomy, omega |  |
| H176 | Gale–Shapley ends in a stable perfect matching | stable matching, state machine, inductive invariant, Relation.ReflTransGen, Function.update, Equiv.symm_apply_eq, rcases, choose, Finite.surjective_of_injective, pigeonhole, by_contra |  |
| H177 | Selfish routing: price of anarchy 4/3 | Finset sums (sum_le_sum, mul_sum, sum_add_distrib), a used link from ∑ f = 1 (by_contra with Finset.sum_nonpos), the variational inequality, the pointwise bound via nlinarith [sq_nonneg (g - f/2)], Fin.sum_univ_two and fin_cases for the instance |  |

### 20_control_and_real_time

**Before you start:** M302 → H178; M311 → H182; M312 → H183; E164, E165 → H181, H184.

| ID | Title | New constructs | R |
|---|---|---|---|
| H178 | Discrete Lyapunov theorem for 2x2 systems | Sylvester coercivity bounds by sums of squares, the transpose/dotProduct identity (Ax)⬝(P(Ax)) = x⬝((AᵀPA)x), geometric decay by induction, squeeze_zero, tendsto_pi_nhds, Tendsto.sqrt |  |
| H179 | Jury test for second-order loops | real and imaginary parts of a complex equation (congrArg Complex.re/im), Complex.normSq_apply, Complex.sq_norm, the real-root case by nlinarith, eliminating the eigenvector (v 0 ≠ 0), entrywise matrix-vector equations |  |
| H180 | A saturated controller globally stabilizes the integrator | control, saturation, integrator, abs, min, max, linarith, induction, Nat.ceil, Tendsto, tendsto_pow_atTop_nhds_zero_of_lt_one |  |
| H181 | No schedule beats utilization 1 | Finset.sum, induction, card_union_of_disjoint, card_biUnion, sum_le_sum, dvd_prod_of_mem, Nat.cast_div, casts ℕ → ℚ, real-time scheduling |  |
| H182 | EDF meets every deadline under the processor-demand condition | an invariant over a schedule trace, Finset sums over filters, Finset.sum_le_sum, Finset.add_sum_erase, ℕ truncated subtraction, case analysis on the EDF choice |  |
| H183 | Response-time analysis is sound for fixed-priority scheduling | real-time, fixed priority, response-time analysis, Finset.filter, Finset.card, Finset.sum_insert, Nat.add_div_right, gcongr, split_ifs, induction, by_contra |  |
| H184 | The Liu-Layland bound for two tasks under rate-monotonic | Finset.filter, card, induction, Nat.div, Nat.mod, omega, Real.sqrt, min, field_simp, nlinarith, exact_mod_cast, real-time scheduling |  |

### 21_memory_hierarchy

**Before you start:** M317 → H185; M316, M317 → H186; M315 → H187, H188, H189; H185, H186 → H188; M313, M316 → H190; M322 → H191.

| ID | Title | New constructs | R |
|---|---|---|---|
| H185 | LRU is a stack algorithm: no Belady anomaly | List.take / erase lemmas (take_take, take_succ_cons, erase_cons_head, erase_cons_tail), a simulation invariant between two cache sizes, induction on σ generalizing both states, List.mem_of_mem_take | R39 |
| H186 | LRU keeps every page of a phase | prefix decomposition invariant state = A ++ R with A.Nodup and A.toFinset = pages seen, List.take_append, List.erase_append_left / erase_append_right, Finset card arithmetic on sdiff/insert, a second invariant (state ⊆ seen pages) for the lower bound in (2) |  |
| H187 | Belady's farthest-in-future is optimal | rule induction, cases inversion, induction generalizing, coupling, exchange argument, rcases rfl, Finset insert/erase, grind, List.idxOf, Finset.exists_max_image, paging |  |
| H188 | Sleator-Tarjan: LRU is k-competitive | phase decomposition (maximal prefixes with ≤ k distinct pages), splitting a Run at an append, splitting lruMisses at an append, strong induction on length, reuse of the LRU phase lemma and the window lemma |  |
| H189 | No deterministic paging policy beats ratio k (k = 2) | adversary construction by recursion on fuel that simulates P (always request the unique page of Fin 3 outside the online cache), the Policy structure, existential Run construction by two-step strong induction, Fin 3 / Finset case analysis |  |
| H190 | Cache-oblivious transpose needs only compulsory misses | ideal cache, cache-oblivious, tall cache, demand paging, induction generalizing, List.flatten, List.toFinset, Finset.image, Finset.card, pigeonhole, Nat division, divisibility |  |
| H191 | Extended Hamming codes are SECDED (and (72,64) is one) | ZMod 2, Pi.single, Finset.sum, Nat.testBit, List.finRange, List.find?, Fin.castLE, linearity, by_cases, rcases h :, cases, obtain, by_contra, push Not, ECC, SECDED |  |

### 22_interconnects_and_collectives

**Before you start:** M323 → H192, H193; M330 → H195; M333 → H196; M329 → H197.

| ID | Title | New constructs | R |
|---|---|---|---|
| H192 | Ring all-reduce is correct for every n | ZMod n arithmetic with ring, ZMod.natCast_eq_natCast_iff', recursion on steps, induction generalizing the node, Finset.sum_range_succ, Finset.sum_nbij' reindexing range n ≃ ZMod n | R49 |
| H193 | Recursive-doubling (butterfly) all-reduce on 2^k nodes and a warp of 32 | bit-vector nodes, Function.update, Finset.filter, Finset.sum_union with disjointness, involution flip ∘ flip = id, induction on rounds, Finset.sum_nbij' / Equiv for reindexing the partner's set |  |
| H194 | Reduce-scatter: every node must send n−1 chunks | reduce-scatter, send lower bound, provenance invariant, List.foldl traces, snoc induction, List.reverseRecOn, generalizing, existential witnesses, rcases, obtain, Finset.card, List.toFinset, card_le_card, omega, casts to ℚ |  |
| H195 | Dally–Seitz: an acyclic CDG guarantees wormhole progress | channel dependency graph, wormhole switching, deadlock freedom, Dally–Seitz theorem, structure, Relation.TransGen, Relation.ReflTransGen, Relation.TransGen.head', flip, local instances, IsTrans, Std.Irrefl, Finite.wellFounded_of_trans_of_irrefl, WellFounded.has_min, Set.image, Set.univ, List.IsChain, List.relationReflTransGen_of_exists_isChain, List.append_of_mem, List.getLast, List.getLast_append_of_ne_nil, simp only under a dependent proof, rintro, by_contra |  |
| H196 | Credit loop: the buffer must cover the round trip for full throughput | credit flow control, bandwidth-delay product, shift register, structure state, recursion on cycles, induction, cases, by_cases, split_ifs, List.count, List.drop, List.range, Finset.sum_range_succ, omega |  |
| H197 | 1F1B: a valid stage order with at most p − s activations in flight | pipeline parallelism, 1F1B, PipeDream-flush, activation memory, inductive types, List.flatMap, List.take_append, List.countP, List.Perm, prefix reasoning, induction, omega |  |

### 23_gpu_kernels

**Before you start:** M335 → H198; M342 → H199; M342, M343 → H200; M346 → H201; E177 → H202. **Pause:** before H198, draw a tile
with one valid output. Padding a load with zeros and skipping a store are two different repairs.

| ID | Title | New constructs | R |
|---|---|---|---|
| H198 | Tiled GEMM with ragged edges: masked loads and guarded stores | GEMM, CUDA tiled kernel model, ragged tiles, ceil division, masked loads, guarded stores, row-major flat addresses, finProdFinEquiv, Equiv.injective, dite, ExistsUnique, Nat.div_mod_unique, Finset.sum_range_add, Finset.sum_subset, Fin.sum_univ_eq_sum_range, induction, omega |  |
| H199 | Welford and Chan: one-pass and parallel variance equal the two-pass formula | foldl induction with an invariant in sufficient statistics (n, Σx, Σx²), generalizing the start state together with a prefix, push_cast, field_simp + ring with case splits on empty lists, a two-pass expansion lemma by list induction, structure equality via the field invariant |  |
| H200 | FlashAttention forward pass equals standard attention | FlashAttention-2, online softmax, Triton kernel model, loop invariant over nested lists, List.foldl, induction generalizing, List.flatten_cons, List.smul_sum, List.map_map, smul_smul, Real.exp_add, div_mul_cancel_left₀, grind |  |
| H201 | CuTe rank-n layouts: injectivity and compact bijections | recursive Prop definitions over lists, list induction with simultaneous case analysis on coordinates, the cancellation lemma c·d + r = c'·d + r' with r, r' < d, the bound offset ≤ maxOff for valid coordinates, a div/mod construction of preimages |  |
| H202 | Triton linear layouts: GF(2) matrices on lane ids | GPU kernels, Triton linear layouts, invertAndCompose, convert_layout, CuTe swizzle, GF(2), ZMod 2, Matrix, *ᵥ, Equiv, finFunctionFinEquiv, XOR, Nat.xor_div_two_pow, ZMod.val_injective, Function.Bijective, IsUnit, Matrix.det, nonsing_inv, ext_of_mulVec_single, decide |  |
| H203 | Race freedom in a barrier interval implies schedule independence | GPUVerify race freedom, barrier interval, data race, shared memory, structure with a proof field, Function.update, Function.update_comm, inductive relation, induction generalizing, list induction, counterexample |  |
| H204 | PTX message passing: release/acquire at GPU scope | inductive step relations, Relation.ReflTransGen induction with your own inductive invariant, structure update syntax, List.getElem on the message list, Function.update views, explicit execution witnesses |  |

### 24_trading_and_market_microstructure

**Before you start:** M348 → H205; M349 → H206, H207; M350 → H207; M352 → H208; E181 and M091 (topic 06) → H209; M355 → H210; M356
→ H211.

| ID | Title | New constructs | R |
|---|---|---|---|
| H205 | FIFO vs average-cost lots: same total PnL, different realized PnL | lot accounting, FIFO queue with partial lots, average cost over ℚ, inductive Trade, cases, List.foldl, induction generalizing, by_cases, if_pos/if_neg, omega, ℕ subtraction casts, push_cast, mul_div_cancel₀, linarith, decide, norm_num | R60 |
| H206 | A limit order book never crosses | List.Pairwise invariants, recursive matching and sorted insertion with merge, mirror involution and List.pairwise_map, invariant preservation over foldl |  |
| H207 | Call-auction uncross: maximal volume and a feasible allocation | argmax scan by recursion with its invariant, out-of-range curve lemmas (demand = 0 above hi, supply = 0 below lo), greedy allocation with min, sums over filtered lists |  |
| H208 | Causal strategies earn nothing on a fair coin (and the discrete Ito isometry) | dependent prefix types, Function.update flip involution, Finset.sum_involution, Finset.sum_comm, Finset.sum_mul_sum expansion of a square, cross-term cancellation for s < t |  |
| H209 | Roll's estimator: the full autocovariance structure | covariance_add_left/right, covariance_sub_left/right, covariance_smul_left/right, IndepFun.covariance_eq_zero, covariance_self, MemLp closure (add, sub, const_smul), Real.sqrt, div bounds |  |
| H210 | Glosten-Milgrom: the spread widens with informed trading, and prices learn from order flow | field_simp/ring for the closed forms, positivity of 1 - μ²c² from \|2θ-1\| < 1, strict monotonicity via a cross-multiplied nlinarith, zpow_add₀ for odds composition, list induction with a 0 < θ < 1 invariant |  |
| H211 | Kyle's one-period linear equilibrium | Kyle model, linear equilibrium, instantiating a ∀ hypothesis, field_simp at, linear_combination, le_antisymm, pow_eq_zero_iff, uniqueness of the maximiser, Real.sqrt_eq_iff_mul_self_eq, Real.sq_sqrt, rintro rfl, obtain from an iff, comparative statics, Real.sqrt_lt_sqrt, div_lt_div_of_pos_left |  |

### 25_os_theory

**Before you start:** M361 → H212, H214; M362 → H213; M363, M364 → H215; M366 → H216; M368 → H217. **Pause:** in H212, remove one
invisible action from a short run, and say how the two states must agree so that the rest of the run can follow.

| ID | Title | New constructs | R |
|---|---|---|---|
| H212 | The unwinding theorem for noninterference | list induction generalizing two states, Equivalence (symm/trans), decidable if-splits in List.filter, instantiating a general theorem with a concrete model, Function.update_of_ne |  |
| H213 | Preemptible revocation removes exactly the derived capabilities | operating systems, capabilities, revocation, preemption, Relation.ReflTransGen, Relation.TransGen, well-founded relation, strong induction, inductive invariant, Finset.erase |  |
| H214 | Copy-on-write fork refines eager copying | abstraction function and simulation (refinement), decidable ∃ over a Fintype product, Function.update on two levels, freshness invariant, list induction generalizing the state | R57 |
| H215 | Under fair scheduling the waiter always wakes | operating systems, condition variable, lost wakeup, liveness, fairness, trace, inductive invariant, ranking function, strong induction, Nat.strongRecOn, deterministic step function, grind |  |
| H216 | RCU grace periods: no reader touches freed memory | invention of a multi-clause inductive invariant, freshness (all ids < fresh), Finset.filter over Fin n, Function.update on reader states, ReflTransGen induction over five step cases |  |
| H217 | Transitive priority inheritance: the CPU always serves an urgent thread | operating systems, scheduling, priority inversion, priority inheritance, locks, Relation.TransGen, well-founded induction, Finset.sup, Finset.filter, counterexample |  |

### 26_robotics_geometry_and_estimation

**Before you start:** M373 → H218; M380 → H219; M377 → H221; M379 → H222.

| ID | Title | New constructs | R |
|---|---|---|---|
| H218 | Workspace and closed-form inverse kinematics of a 2-link planar arm | Complex.arg, Real.arccos, cos_arccos, Complex.exp_add, norm_mul_exp_arg_mul_I, Complex.normSq, sin_add, nlinarith, linear_combination |  |
| H219 | Closed-form 2-D rigid registration (Kabsch in the plane) | point-set registration, Kabsch, ICP, complex plane, unit complex rotation, centroid, completing the square, Finset sums, normSq, split_ifs |  |
| H220 | How many RANSAC iterations are enough | Fintype.piFinset, Finset.card_compl, counting functions, Nat.cast_sub, push_cast, Real.log, div_le_iff_of_neg, probability by counting, RANSAC, robotics |  |
| H221 | The information form of the Kalman update equals the covariance form | Matrix.PosDef (isUnit, add_posSemidef, inv), isUnit_iff_isUnit_det, Matrix.inv_eq_right_inv, nonsing_inv_mul, mul_nonsing_inv, noncommutative cancellation (Matrix.mul_assoc, mul_sub, sub_mul, abel) |  |
| H222 | The recursive Bayes filter computes the exact trajectory posterior | Bayes filter, hidden Markov model, forward algorithm, induction, Fin.snoc, Fin.snocEquiv, Finset.sum, sum_comm, sum_filter |  |

### 27_robot_planning_and_learning_theory

**Before you start:** M382 → H223; M383, M384 → H224; M384 → H225; M388 → H227.

| ID | Title | New constructs | R |
|---|---|---|---|
| H223 | Simulated rollouts: Monte-Carlo evaluation is unbiased for the truncated value | sums over function spaces split by Fin.consEquiv (Fintype.sum_equiv, Fintype.sum_prod_type'), Fin.cons_zero / Fin.tail_cons, induction on the horizon generalizing the start state, Finset.mul_sum with P_sum, Function.iterate_succ_apply', LipschitzWith.iterate with Function.IsFixedPt.iterate |  |
| H224 | Value iteration converges, and its greedy policy is optimal | ContractingWith from a Lipschitz bound, the Banach API (fixedPoint, fixedPoint_unique), LipschitzWith.iterate with IsFixedPt.iterate for the rate, the min-gap argument for domination, Finset.exists_mem_eq_sup' with choice for the greedy policy |  |
| H225 | Policy iteration terminates with an optimal policy | policy improvement re-proved as a lemma, strictness from the tie-keeping rule, strict monotonicity of values along the iterates, pigeonhole via Fintype.card_le_of_injective on Fin (card + 1) → (S → A), Finset.sup' evaluated at a stable greedy policy |  |
| H226 | UCB1 with two arms: logarithmic pulls of the bad arm on the good event | bandits, UCB1, regret, Finset.filter, Finset.card, Nat.le_induction, Real.sqrt, Real.log |  |
| H227 | Finite-horizon scalar LQR: the Riccati recursion is the optimal cost | induction on the horizon N generalizing x0 and u, a cost-shift lemma (peel off stage 0 and reindex the tail by k ↦ k+1), the one-step completing-the-square identity, nonnegativity of Pk by induction, building the control sequence by cases on k |  |
| H228 | BFS layers decide reachability in a finite configuration space | Relation.ReflTransGen induction (head/tail), layer monotonicity (subset_union_left), a stabilization lemma, strict card growth with Finset.card_lt_card and Finset.card_le_univ, decide on a concrete Finset computation |  |
| H229 | Every path an RRT tree returns is collision-free | an inductive tree invariant over ReflTransGen (parent < index for j ≥ 1, the root's parent is 0, every parent edge passed ok), List.getD_append, strong induction on j along the pathTo recursion, List.IsChain lemmas (isChain_append, isChain_singleton, IsChain.imp, head?_append, getLast?_append) | R69 |

### 28_simulation_contact_and_dynamics

**Before you start:** E191 and E107 (topic 07) → H231; E105 (topic 07) → H233; M416 → H234, H235. **Pause:** before H234, draw the
events of the current tick and the queue of later ones. Where does it matter that every delay is positive?

| ID | Title | New constructs | R |
|---|---|---|---|
| H230 | A speculative-contact ball never penetrates, never gains energy, and comes to rest | max case analysis, nlinarith with case-split hints, an energy variant for liveness (strong induction or contradiction with E ≥ 0), Nat.ceil bounds, fixed point of the step |  |
| H231 | Projected Gauss–Seidel solves a two-contact LCP | 1-D complementarity as a (scaled) projection, Lipschitz bound of max 0 (abs_max_sub_max_le_abs with max_comm), ContractingWith and the Banach fixed point (ContractingWith.fixedPoint, tendsto_iterate_fixedPoint), Real.toNNReal, iterate shifting, Tendsto.prodMk_nhds, continuity of the first-component map |  |
| H232 | An index-reduced pendulum keeps its length, and the rod does no work | HasDerivAt, product rule, HasDerivAt.congr_deriv, is_const_of_deriv_eq_zero, structure, field_simp |  |
| H233 | Torque-free rigid body: two conserved quantities and minor-axis stability | HasDerivAt, congr_deriv, is_const_of_deriv_eq_zero, linear_combination, le_div_iff₀ |  |
| H234 | Next-event time advance agrees with fixed-tick simulation | discrete-event simulation, event queue, simulation relation, List.Pairwise, List.filter, Function.update, Nat.iterate, generalizing |  |
| H235 | Rollback netcode agrees with the authoritative simulation | inductive reachability (rule induction), a chain invariant over a List (A × S), List.getLast?/append lemmas, structure updates, match/if unfolding, a replay lemma by induction | R67 |
| H242 | The Abelian sandpile: every stabilization topples the same sites equally often | `funext` with `split_ifs`, induction on a log generalizing the configuration, `List.erase` with `List.erase_cons_head` / `List.erase_cons_tail`, `List.perm_cons_erase`, `List.Perm.cons`, `List.count_cons`, proof by contradiction | R66 |

## Answers

These answer the questions of [the tour in sessions](#the-tour-in-sessions).

1. 2: the number `n + 2` satisfies `p`. A bound of 3 fails when only 2 satisfies `p`.
2. `len xs + len ys + len xs`. The first list counts twice.
3. 2: each `<` adds at least one. The numbers 0, 1, 1, 2 show that 3 is too much.
4. 2: a positive number is at least 1, so its triple is at least 3. The list `[1]` gives `[3]`, which does not exceed 3.
5. No. `q` is 2 and `3 * 2` is 6. Division drops the remainder 1.
6. `A`. With `A = ∅` and `B = {0}`, the intersection is not `B`.
7. 55. `range 6` adds the index 5, so the new term is 25, not 36.
8. It is the negation: `evenB (2 * n)` is `true` and `evenB (2 * n + 1)` is `false`.
9. Yes. `Fin (n + 1)` holds the numbers below `n + 1`, so its largest value is `n`.
10. 6. The remainder comes first: `(-8) % 7` is 6 for `Int`. Converting `-8` to `Nat` first would give 0.
11. 0, because `x / 0` is 0 and anything times 0 is 0. The rule needs `y ≠ 0`.
12. 2. It is the entry in row 0, column 1 of the original.
13. `Parity.mk 6`: 6 and 0 have the same remainder modulo 2.
14. 4: use `n ≤ pred2 n + 2` twice. For `n = 4` the value is 0, so 3 is not enough.
15. `a = b + 1`, because both numbers satisfy `p` and only one number does.
