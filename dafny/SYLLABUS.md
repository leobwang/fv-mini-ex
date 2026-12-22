# Dafny syllabus (author plan + progress tracker)

Dafny 4.11.0. One row per problem, from the v3 catalog (`plan/catalog/dafny.md`, BUILD_SPEC §5 B2).
Planned: 145 easy, 286 medium, 161 hard. Each easy problem introduces about one construct, in order;
medium and hard problems are grouped by topic folder. `[Rnn]` = shared problem (DESIGN.md §7).
Status: `-` planned, `S` stub+solution written, `G` guide and cheatsheet written, `OK` everything in
BUILD_SPEC §12 passes.

## Easy

### Tour (E001–E074)

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E001 | Absolute value | `method`, `requires`/`ensures`, `if`/`else` | R01 | OK |
| E002 | Max of two | method call `var m := M(..)`; callers see only the contract | R02 | OK |
| E003 | Min as a function | `function`, `if … then … else` expression, function `ensures` |  | OK |
| E004 | Leap year | `predicate`, `%`, test lemma |  | OK |
| E005 | Sum of a range | recursive function, explicit `decreases` |  | OK |
| E006 | Sum 0..n by loop | `while`, `invariant`, `decreases` | R03 | OK |
| E007 | Factorial by for-loop | `for i := lo to hi` |  | OK |
| E008 | All positive | `array<int>`, `a.Length`, `forall i :: …` |  | OK |
| E009 | Adjacent equal pair | `exists i :: …`, negated-exists invariant |  | OK |
| E010 | Array sum | `reads a` for functions over arrays |  | OK |
| E011 | Increment all | `modifies a`, `old(a[i])`, frame invariant |  | OK |
| E012 | Rotate left | `seq`: `\ | s\ | OK |
| E013 | Set filter and symmetric difference | `set` ops `+ - *`, `in`, comprehension |  | OK |
| E014 | Swap | `multiset`, parallel assignment |  | OK |
| E015 | Histogram increment | `map`: `k in m`, `m[k]`, `m[k := v]` |  | OK |
| E016 | A square witness | `lemma`, `assert` as a hint/witness |  | OK |
| E017 | Sum of odd numbers | lemma by induction (recursive call), `{:induction false}` |  | OK |
| E018 | Product of powers | `calc` with `{ lemma(); }` hints |  | OK |
| E019 | Shape area | `datatype`, `match`, `.Ctor?`, destructors |  | OK |
| E020 | Positive integers | subset type `type T = x: int \ | P witness w`, `nat` | OK |
| E021 | Distance on nat | `nat` subtraction trap |  | OK |
| E022 | Division with remainder | multiple returns, `var q, r := M(..)` |  | OK |
| E023 | Generic replace | generics `<T(==)>`, recursion on `s[1..]` |  | OK |
| E024 | All powers positive | `forall` statement, `assert forall … by` |  | OK |
| E025 | Max element value | `ghost var` witness | R05 | OK |
| E026 | Pick from a set | `: | ` (assign such that), set cardinality | OK |
| E027 | Uppercase string | `string` = `seq<char>`, char literals, `as int`/`as char` |  | OK |
| E028 | Find with Option | generic `datatype Option<T>`, `Some`/`None` |  | OK |
| E029 | Integer list length | recursive datatype, structural recursion |  | OK |
| E030 | Length of append | structural induction lemma with `match` |  | OK |
| E031 | Move money | datatype update `p.(x := e)` |  | OK |
| E032 | Call a lemma | calling a lemma from a method |  | OK |
| E033 | Array of squares | `new int[n](i => e)`, `fresh` |  | OK |
| E034 | Double in place | aggregate `forall i \ | … { a[i] := … }` | OK |
| E035 | Integer range | `seq(n, i => e)` comprehension |  | OK |
| E036 | Mean of two | `real`, `as real`, `2.0` |  | OK |
| E037 | Blit | slices of arrays in `ensures`, `old(a[..k])` |  | OK |
| E038 | Compose | function types `int -> int`, lambdas |  | OK |
| E039 | Count digits | "done + remaining" invariant |  | OK |
| E040 | Slice of a slice | seq extensionality `assert s[..i+1][..i] == s[..i]` |  | OK |
| E041 | Set image and map comprehension | `set x \ | x in s :: f(x)`, `map k \ | OK |
| E042 | Even plus even | existential elimination `var k :\ | P(k)` in a lemma | OK |
| E043 | Recursive maximum | recursive function proving its own `ensures`, `var x := e; body` let |  | OK |
| E044 | Horner's rule | `for i := hi downto lo` |  | OK |
| E045 | Strip factors of two | explicit loop `decreases` |  | OK |
| E046 | Ghost predicate vs compiled code | ghost predicate / ghost function, ghost vs compiled contexts (resolution error when compiled code calls ghost), witness assert |  | OK |
| E047 | Ghost parameter as a promise | ghost method parameter (erased at run time, usable in invariants/decreases), ghost out-parameter `returns (r: int, ghost g: nat)` shown on the card |  | OK |
| E048 | Lemma that returns its witness | lemma with out-parameters (`lemma L(..) returns (k: T)`), binding a lemma result |  | OK |
| E049 | Opaque function | `opaque function`, `reveal F();` statement |  | OK |
| E050 | Reveal inside assert-by | `assert P by { ... }` (proof scoped to one assertion; facts inside do not leak) |  | OK |
| E051 | Explicit trigger | `{:trigger t}` on a quantifier; instantiation happens only when a matching term is present |  | OK |
| E052 | Lexicographic decreases | lexicographic tuple `decreases a, b`, default decreases = parameters in order |  | OK |
| E053 | Multiset multiplicity | multiset multiplicity `m[x]`, multiplicity update `m[x := n]` |  | OK |
| E054 | Split and rotate with a tuple | tuple types and literals `(a, b)`, tuple destructuring `var (a, b) := e;` in statements and in expressions |  | OK |
| E055 | Kleene conjunction | match on a tuple scrutinee `match (a, b)`, wildcard `_` and overlapping cases (first match wins) |  | OK |
| E056 | Multiplication table | `array2<T>`, `new T[m, n]((i, j) => e)`, `Length0`/`Length1`, `t[i, j]` |  | OK |
| E057 | Inversion pairs | set comprehension with two bound variables and a tuple term |  | OK |
| E058 | Disjoint map union | map union `m1 + m2` (right-biased override), disjointness `!!`, `.Keys` |  | OK |
| E059 | First negative with break | `break` in a while loop; after the loop the verifier knows 'guard false or broke' |  | OK |
| E060 | Two digits with :- | failure-compatible datatype (IsFailure/PropagateFailure/Extract), `:-` elision in a function expression |  | OK |
| E061 | Deposit with a ghost history | ghost constructor field in a datatype (erased; compiled code may update but not read it) |  | OK |
| E062 | Leaves of a rose tree | datatype nested through `seq<...>`, mutual recursion across a tree and its forest, default termination via 'element of a seq field is smaller than the datatype' |  | OK |
| E063 | A DFA as a record of functions | function-typed datatype fields, lambdas stored in a datatype, the variance annotation `<!S>` required when S appears left of an arrow, `const` with a datatype value |  | OK |
| E064 | A cell object | `class`, field, `constructor`, `new C(args)`, `modifies this`, `old(field)` |  | OK |
| E065 | Next value or own value | nullable class type `C?` vs non-null `C`, `null`, the 'target object might be null' obligation |  | OK |
| E066 | Class invariant Valid() | `ghost predicate Valid() reads this` class invariant, `reads this` on functions over fields |  | OK |
| E067 | Modify one field only | field-granular frame expressions ``c`f`` in modifies (and reads) |  | OK |
| E068 | Use only what is exported | `module`, `import X = M`, export set `export provides ... reveals ...` (signature-only vs full definition) |  | OK |
| E069 | Refine an abstract max | `abstract module`, bodiless function in an abstract module, `module B refines A`, abstract import `import S : Spec` and its concrete instantiation `import S = Impl` |  | OK |
| E070 | Two bytes into a halfword | bit-vector types bv8/bv16, `as` conversions between widths and to int, `<<`, `>>`, `\|`; `!` and `^` on the card |  | OK |
| E071 | Even by rules | `least predicate` (inductive definition), `least lemma` (induction on derivations, implicit prefix predicate Ev#[k]) |  | OK |
| E072 | Stream of evens | `codatatype`, corecursive (guarded, non-terminating) function, inductive lemma over an index into a stream |  | OK |
| E073 | Increment equals shift, up to depth k | prefix equality `s ==#[k] t` on codatatypes, k: nat |  | OK |
| E074 | Every element at least m | `greatest predicate` (coinductive definition), `greatest lemma` (coinduction; recursive calls need no decreases) |  | OK |

### Topic warm-ups

#### 01_specs_lemmas_proof_engineering

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E075 | Unfolding depth | limited unfolding of recursive functions on symbolic arguments (fuel), intermediate assert as an unfolding hint |  | OK |
| E076 | Lemma call inside an expression | lemma call as a statement prefix in a function expression (L(x); e), assert ... by inside expressions |  | OK |
| E077 | Hide and reveal statements | hide *; reveal F, G; (statement-level visibility control) |  | OK |

#### 02_arrays_search_sort_partition

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E078 | Sort three by compare-exchange | a helper method's contract as the unit of verification, conditional parallel-assignment swap, the sorted + permutation spec shape |  | OK |
| E079 | Index of the minimum of a suffix | argmin returning an index, a spec quantified over a suffix range, for-loop invariant 'm is an argmin of [lo, j)' |  | OK |
| E080 | Insertion point by linear scan | two-sided insertion-point spec (no -1 sentinel), loop guard with short-circuit &&, sortedness used at loop exit |  | OK |

#### 03_functional_data_structures

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E081 | Linear-time in-order flatten | generalizing an accumulator into a helper lemma quantified over every acc |  | OK |
| E082 | Rotate right preserves in-order | nested constructor pattern `case Node(Node(a, x, b), y, c)`, a requires on the tree's shape |  | OK |
| E083 | Local heap order gives a global minimum | structural induction that picks the child containing x, multiset membership |  | OK |
| E084 | Leftist smart constructor | datatype with a cached field checked by an invariant, smart constructor |  | OK |

#### 04_objects_and_dynamic_frames

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E085 | Fresh cells in a loop | fresh in a loop invariant, new inside a loop, object distinctness |  | OK |
| E086 | The reads clause is the frame | reads clause on a function, frame axiom, opaque function (known from M009) |  | OK |
| E087 | Frames that name a field | field-granular frame expression o`f in modifies |  | OK |

#### 05_number_theory_and_arithmetic

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E088 | Common divisors divide linear combinations | Divides as an exists predicate (the topic-wide definition), two `:\|` unpackings, a witness assert with distributivity `assert a * x + b * y == d * (i * x + j * y);` |  | OK |
| E089 | C-style truncated division | Dafny's Euclidean `/` and `%` (0 <= a % m < m even for a < 0) vs truncation, multiple returns |  | OK |
| E090 | A composite witness | refuting a bounded forall with an instance (`assert 91 % 7 == 0;`), the topic-wide IsPrime predicate |  | OK |

#### 06_graphs_and_dynamic_programming

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E091 | Adjacency matrix from an edge set | array2 allocation with a two-argument initializer lambda `new bool[n, n]((i, j) => ...)`, Length0/Length1, fresh, tuple membership in a set |  | OK |
| E092 | A closed set traps every walk | induction on a walk by dropping its last vertex (recursive call on p[..\|p\| - 1]) |  | OK |
| E093 | Weight of an extended walk | induction lemma on a seq (recursive call on p[1..]) plus the seq extensionality step `(p + [v])[1..] == p[1..] + [v]` |  | OK |
| E094 | DP table borders | aggregate `forall i \| ... { T[i, 0] := i; }` statement on an array2 (no loop invariants), old on array2 cells |  | OK |

#### 07_strings_parsing_encodings

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E095 | Starts with | seq prefix operators `<=` / `<`, refuting a prefix with a differing index |  | OK |
| E096 | Parse one character | Option of a tuple, `.value.0`/`.value.1` projections, the parser contract s == consumed + rest |  | OK |
| E097 | Cancel a common prefix | slice of a concatenation `(a + x)[\|a\|..] == x` as an extensionality hint |  | OK |

#### 08_languages_compilers_automata

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E098 | Smart constructor for addition | function postconditions over a datatype; .Ctor? discriminators and destructors; a forall over environments in an ensures |  | OK |
| E099 | Evaluation depends only on free variables | structural induction with match and recursive calls whose precondition follows from FV(a) <= FV(e) |  | OK |
| E100 | Running a DFA on a concatenation | lemma by induction on a sequence (recursive call on u[1..]); seq extensionality assert (u + v)[1..] == u[1..] + v |  | OK |

#### 09_refinement_modules_coinduction

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E101 | Refine an abstract counter | abstract module, refines, bodiless declarations, re-declaring a function with a body (same parameter names) |  | OK |
| E102 | Infinite sets and total maps | iset comprehension, imap comprehension, imap update, iset union/intersection |  | OK |
| E103 | A first infinite stream | codatatype, corecursive (guarded) function, destructors on codatatypes |  | OK |

#### 10_computer_architecture

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E104 | Register file with hardwired x0 | seq update `s[i := v]`, if-then-else expression, the x0 convention |  | OK |
| E105 | Sign-extend a 12-bit immediate | bv12/bv32 types, widening `as bv32`, `&`/`\|` with hex literals, `as int` gives the unsigned value |  | OK |
| E106 | Little-endian byte lanes | narrowing `as bv8` needs a mask first, shift amount type |  | OK |

#### 11_distributed_protocols

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E107 | Safe on every behavior | behaviors as seq<State>, induction on the prefix b[..\|b\|-1], forall statement calling a lemma |  | OK |
| E108 | Safety is not inductive | existential witness with datatype literals (a counterexample to induction, CTI) |  | OK |
| E109 | Two majorities of three meet | set cardinality (\|a + b\| + \|a * b\| == \|a\| + \|b\| is automatic), calling a given lemma, :\| to produce the witness |  | OK |

#### 12_network_protocols

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E110 | Three-way handshake trace | trace witness over IsTrace, `assert Action(s_i, s_i+1, m)` to supply an existential message witness, datatype and set literals |  | OK |
| E111 | Serial-number comparison is not an order | existential witness by assert of an instance, int `%`-free wrap-around comparison |  | OK |

#### 13_storage_engines_and_indexes

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E112 | Read through a memtable | map membership `k in m`, datatype discriminator `.Put?` / match, user-defined Option |  | OK |
| E113 | Bloom filter insert | seq update `s[i := v]`, chained updates |  | OK |
| E114 | B+-tree leaf split (copy-up) | seq slices `s[..i]`, `s[i..]`, tuple return |  | OK |

#### 14_transactions_and_recovery

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E115 | Losers at a crash | set comprehension over seq indices in a compiled function, named function result, ensures with <==> |  | OK |
| E116 | Conflicting operations | predicate over a datatype, discriminators .Read?/.Write?, shared destructors, test lemma |  | OK |
| E117 | Lock grant check | while loop with an iff invariant over a prefix and an early-exit witness, tuple .0/.1 |  | OK |
| E118 | Write skew under snapshot isolation | existential witness, assert to unfold concrete function values |  | OK |

#### 15_security_and_sandboxing

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E119 | One path resolution step | match on the sandbox's Seg datatype, seq slice `cur[..\|cur\|-1]`, the POSIX '/..' = '/' clamp |  | OK |
| E120 | Adding a rule never removes access | forall statement over set members, `:\|` to extract the witness rule index, `(rules + [r])[i] == rules[i]` |  | OK |
| E121 | Join in a diamond security lattice | function with case analysis over a finite datatype; a frozen lemma as the specification |  | OK |

#### 16_trading_systems_and_ledgers

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E122 | Tick-grid rounding | %, integer division by a const, if/else |  | OK |
| E123 | Pre-trade risk check | predicate over a datatype, test lemmas |  | OK |
| E124 | Order status transition | datatype update o.(f := v), match on events |  | OK |

#### 17_memory_hierarchy

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E125 | Cache address split | integer `/` and `%` in functions, function postconditions; introduces tag/index/offset |  | OK |
| E126 | Flush one dirty line | map update `m[k := v]` and key removal `m - {k}`; introduces the overlay view used by the write-back problems |  | OK |
| E127 | Earliest legal ACT | optimality postcondition (legal and minimal), max of constraints; introduces cycle-counter timing |  | OK |

#### 18_rdma_and_collectives

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E128 | Verb gating on a queue pair | datatype update qp.(f := e), set-literal membership on an enum datatype, multiple returns |  | OK |
| E129 | 24-bit PSN classification | const with a hex literal, Euclidean % by a literal constant, function body checked by a frozen lemma |  | OK |
| E130 | Memory region remote access check | set membership in a contract, conjunction of bounds, % 8 alignment |  | OK |

#### 19_gpu_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E131 | One synchronous shared-memory phase | seq comprehension with `i requires 0 <= i < n =>` (partial lambda); the topic's synchronous phase semantics |  | OK |
| E132 | Find the race in a warp-synchronous tail | existential witness for a negated forall, membership in a set comprehension, datatype values |  | OK |
| E133 | A guarded launch covers exactly 0..N | forall statement with a witness (b, t) = (i / BLOCK, i % BLOCK) for set-comprehension membership |  | OK |

#### 20_processes_and_scheduling

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E134 | Process state transitions | match on a tuple `match (s, e)` with a wildcard case; set-of-tuples membership |  | OK |
| E135 | Interrupt-disable nesting counter | datatype update with two fields `i.(depth := i.depth + 1, enabled := false)` in a function body |  | OK |
| E136 | Zombie children of a process | set comprehension over indices with discriminators `.Used?` and `.Zombie?` |  | OK |

#### 21_file_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E137 | Directory lookup | map membership and lookup guarded by a datatype discriminator (`d in fs && fs[d].Dir?`), Option result; introduces the topic's inode-table model |  | OK |
| E138 | Block bitmap as a set | set comprehension as the abstraction of a bitmap, `modifies` + `old(bm[..])` in a set-valued postcondition |  | OK |
| E139 | Untouched blocks survive a crash | lemma by induction on a write sequence (recursive call on ws[1..]); introduces the topic's frozen crash model (atomic block writes, program order, crash after any prefix) |  | OK |

#### 22_robot_planning_and_supervisory_control

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E140 | Grid neighbours, 4-connected | set comprehension over a set literal of candidates, function ensures |  | OK |
| E141 | A safe-RL shield | function requires/ensures, if-then-else expression |  | OK |

#### 23_discrete_event_and_physics_simulation

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E142 | Fixed-timestep accumulator with a spiral-of-death clamp | multiple return values, / and % by a named constant, clamping |  | OK |
| E143 | An AABB overlap test is exact | existential postcondition, witness by assert, if-then-else expression |  | OK |
| E144 | A hashed timing wheel fires exactly the due timers and loses none | datatype update, seq update s[k := v], constant modulus |  | OK |

## Medium

### 01_specs_lemmas_proof_engineering

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M001 | Sum of a concatenation | seq induction, extensionality assert (a + b)[1..] == a[1..] + b, splitting s == s[..k] + s[k..] |  | OK |
| M002 | Assert by | assert P by { L(); }, {:induction false} lemma, loop decreases that relies on a lemma |  | OK |
| M003 | Lemma for every element | forall statement calling a lemma, pair quantifier, induction on the distance by shrinking n |  | OK |
| M004 | Mutual recursion | mutually recursive predicates, mutually recursive lemmas, termination of a mutual recursion group |  | OK |
| M005 | Ackermann | lexicographic decreases m, n on functions and loops, induction that uses a previous lemma at a computed argument |  | OK |
| M006 | McCarthy 91: termination needs the postcondition | decreases on int with an expression measure, intrinsic function postcondition used for termination of nested recursion, intrinsic vs extrinsic spec |  | OK |
| M007 | Right-associating sums: a termination measure | learner-designed measure on a datatype, lexicographic decreases over function calls (Size(e), LeftSize(e)), a proof line inside a function expression to justify the decrease, a lemma with the same custom decreases |  | OK |
| M008 | Calc chain with inequalities | calc with mixed relations (==, >=), induction from a non-zero base, a variables-only nonlinear helper lemma as a calc hint, unfolding the base case |  | OK |
| M009 | Opaque function | opaque, reveal F(), interface lemmas, loop invariant over an opaque predicate |  | OK |
| M010 | Triggers | {:trigger}, multi-triggers, quantifier instantiation by mentioning terms |  | OK |
| M011 | Heap check: matching loops | matching-loop warning, deciding on an explicit {:trigger}, loop invariant over a parent-index quantifier, lemma recursion on (i - 1) / 2 (non-structural decreases), forall statement calling the helper |  | OK |
| M012 | Function by method | function ... by method, loop invariant tying a local to the spec function |  | OK |
| M013 | Result and :- | failure-compatible types, :- (elephant operator), datatype member functions with requires |  | OK |

### 02_arrays_search_sort_partition

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M014 | Linear search | array loop, first-occurrence invariant, -1 sentinel, early return | R04 | OK |
| M015 | Is sorted | pair quantifier vs adjacent check, all-pairs invariant on the scanned prefix | R08 | OK |
| M016 | Count occurrences | spec-level count, snoc helper lemma by induction, prefix extensionality | R06 | OK |
| M017 | All distinct | nested for-loops, pair invariants, early exit from both loops |  | OK |
| M018 | Elements to set | set accumulation, set comprehension over indices, cardinality bound |  | OK |
| M019 | Reverse in place | two-index loop, old(a[k]) in invariants, swap, three-zone invariant | R07 | OK |
| M020 | Prefix sums | new array + fresh, running-total invariant, slice extensionality step | R18 | OK |
| M021 | Filter into a fresh array | two passes, new array of computed size, prefix-count lemma \|Pos(s[..i])\| <= \|Pos(s)\| |  | OK |
| M022 | Matrix transpose | array2, Length0/Length1, nested loops, in-place 2-D swap with a done/untouched cell invariant |  | OK |
| M023 | Binary search | sorted precondition, half-open window [lo, hi), midpoint, discard-a-half invariant | R09 | OK |
| M024 | Lower bound within a probe budget | query-complexity model via a probe oracle with hidden state (module export sets), ghost snapshot of the oracle contents, halving invariant (hi - lo) * Pow2(probes) <= n, nonlinear helper lemma |  | OK |
| M025 | Equal range and multiplicity | multiset multiplicity m[x], upper bound as LowerBound(key + 1) on integers, three-way split a[..] == a[..lo] + a[lo..hi] + a[hi..], constant-run multiplicity lemma by induction, ordering of two call results |  | OK |
| M026 | Two-sum on a sorted array | two pointers moving inward, pair-elimination invariant, several out-parameters |  | OK |
| M027 | Dedup a sorted sequence | strictly increasing output, element-set equality invariant, last-element relation | R16 | OK |
| M028 | Merge two sorted sequences | two-pointer merge, multiset + sortedness invariants, 'c below the next heads' invariant | R15 | OK |
| M029 | Partition evens first | in-place swaps, two growing zones, multiset invariant |  | OK |
| M030 | Selection sort | sorted prefix + cross-partition invariant (forall p, q :: 0 <= p < i <= q < a.Length ==> a[p] <= a[q]), calling a contract-specified helper inside a loop, a swap preserves the multiset automatically |  | OK |

### 03_functional_data_structures

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M031 | Generic list append | generic datatype, two type parameters, higher-order function parameter, structural induction with match |  | OK |
| M032 | List reverse involution | helper-lemma discovery, induction on the first list, calc (optional) |  | OK |
| M033 | Map and filter | higher-order functions on seq, seq comprehension, extensionality `(a + b)[1..] == a[1..] + b` |  | OK |
| M034 | Tree mirror | generic tree, structural induction on two children, a reverse-of-concatenation seq helper lemma |  | OK |
| M035 | Rose trees: size, flatten and map | nested datatype through seq, mutually recursive lemmas with lexicographic decreases tuples, seq slice extensionality |  | OK |
| M036 | Balanced BST from a sorted sequence | recursion on slices s[..m] and s[m+1..], helper lemmas Contents(t) == set of Inorder(t) and Size(t) == \|Inorder(t)\|, sortedness of slices |  | OK |
| M037 | BST as a finite map | map-valued abstraction, map union `+` and update `m[k := v]`, map extensionality, Option result, domain lemma `Model(t).Keys == Keys(t)` called inside function bodies |  | OK |
| M038 | Persistent vector on a perfect tree | seq model of a tree, index arithmetic against Pow2(d - 1), a length lemma called inside a function body, seq update over concatenation |  | OK |
| M039 | Segment tree: range-sum query | cached aggregate checked by an invariant, range decomposition (left part, right part, or both), Sum over a concatenation lemma, slice-of-concatenation identities, factoring a proof into lemmas to stay under the resource limit |  | OK |
| M040 | Braun tree as a flexible array | size-balance invariant, interleaving seq model, index lemmas Interleave(a, b)[2j] == a[j] and [2j + 1] == b[j], length lemma \|ToSeq(t)\| == Size(t) |  | OK |
| M041 | Trie with a Contents set | recursive datatype through map values, set comprehension over a map domain, existential elimination `var c, v :\| ...`, set extensionality by two forall statements |  | OK |

### 04_objects_and_dynamic_frames

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M042 | Counter class | class, fields, constructor, this, modifies this, modifies a, b, old on fields, fresh, aliasing |  | OK |
| M043 | Two-state lemma | twostate lemma, old in lemmas, seq update s[i := v], helper induction lemma |  | OK |
| M044 | Growable stack | Valid(), ghost Repr, ghost Contents, fresh(Repr - old(Repr)), copying into a fresh array |  | OK |
| M045 | Snapshot keeps its own frame | fresh(s.Repr) for a returned object, client-side disjointness, writing fields of a freshly allocated object |  | OK |
| M046 | Array-backed set with autocontracts | {:autocontracts} (what it generates: Repr, requires/ensures Valid(), modifies Repr, fresh(Repr - old(Repr)), Repr update after a field swap), set comprehension over an array prefix, learner-designed Valid |  | OK |
| M047 | Grow-and-shrink vector: amortized copy cost | ghost cost instrumentation tied to reallocation by a two-state ensures, potential-function invariant, Valid composed of a learner-written conjunct |  | OK |
| M048 | Linked nodes with a recursive Valid | nullable class types, recursive Valid with decreases Repr, recursive method with decreases Repr, updating ghost state after a recursive call |  | OK |
| M049 | Iterator over a linked list | an object whose Valid reads another object's Repr, ghost const field, modifies this only, client loop with invariants on another object's ghost state, old@label |  | OK |
| M050 | Node pool: ownership transfer | moving objects into and out of Repr, fresh-or-previously-owned postconditions, set extensionality on owned sets |  | OK |
| M051 | Subject and observers | invariant spanning objects the class does not own, modifies a ghost set of objects, loop over a seq with distinctness and a loop modifies clause, frame of an unrelated invariant |  | OK |
| M052 | Shapes trait | trait, extends, override specs, dynamic dispatch, upcast with as |  | OK |
| M053 | Composite accumulator through a trait | dynamic frames through a trait interface, Valid of children by dynamic dispatch, decreases Repr, 1, compositional Repr with disjointness |  | OK |

### 05_number_theory_and_arithmetic

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M054 | Fibonacci | two-variable invariant x == Fib(i) && y == Fib(i + 1), simultaneous assignment, for loop | R10 | OK |
| M055 | Integer square root | nonlinear guard `(r + 1) * (r + 1) <= n`, invariant `r * r <= n`, guessed decreases | R12 | OK |
| M056 | Fast exponentiation | accumulator invariant, helper lemma by induction, parity case split, nat subtraction trap | R11 | OK |
| M057 | Sum of cubes | nonlinear induction, calc with lemma hints, a helper lemma (Gauss) |  | OK |
| M058 | Byte newtype | newtype with a range, `as int` / `as u8` conversions, range checks as verification errors (no wrap-around), a saturation invariant over a prefix sum |  | OK |
| M059 | Bit tricks | bv8, & \| ^ ! << >>, two's-complement negation `x & -x`, `x & (x - 1)` | `, `<<`, `as` | OK |
| M060 | Euclidean division is unique (mod toolkit) | case split on the quotient difference, a monotonicity helper `d * m >= m`, calling DivModUnique with chosen q and r, a decomposition assert |  | OK |
| M061 | GCD by Euclid | invariant quantified over all divisors, a % step lemma, forall statement calling the lemma, witness repacking | R13 | OK |
| M062 | Extended Euclid (Bezout coefficients) | recursive method with multiple returns and a frozen `decreases b`, the coefficient update (y', x' - (a / b) * y') proved in its own lemma or calc, Divides witness repacking through a = b * q + a % b, lifting DividesLinear with a forall statement |  | OK |
| M063 | Modular inverse | calling a specified method (ExtGcd), an Option result, the 'None implies no inverse exists' forall, a 'g >= 2 divides a and m, so it divides 1' contradiction lemma, normalizing x % m |  | OK |
| M064 | Chinese remainder: construct the solution | the CRT combination formula x = (a*n*v + b*m*u) % (m*n), rewriting with the certificate (n*v == 1 - m*u), ModAddMul with chosen multipliers, regrouping asserts |  | OK |
| M065 | Euclid's lemma and CRT uniqueness | the Bezout trick k == k*(m*u + n*v), equal residues give Divides(m, x - y), 'a multiple of p strictly between -p and p is 0' lemma, an explicit associativity hint |  | OK |
| M066 | Trial division up to sqrt(n) | cofactor argument (n == j*k, j < k, j*j <= n), a monotone-product helper lemma, forall statement with a contradiction, a loop with the nonlinear guard `d * d <= n`, bridging 'no divisor below d and d*d > n' to the d-free premise |  | OK |
| M067 | Short division of a bignum | for loop with a value invariant `Val(q, B) * d + r == Val(a[..i], B)`, seq extensionality `a[..i+1][..i] == a[..i]`, nonlinear helper lemmas (t < d*B implies t/d < B; the step calc) |  | OK |

### 06_graphs_and_dynamic_programming

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M068 | Transpose a graph | seq-of-seq construction `seq(n, _ => [])`, nested update `h[v := h[v] + [u]]`, nested for loops with membership invariants over a prefix `g[u][..i]` |  | OK |
| M069 | Reachability | least predicate, least lemma (induction on derivations), building derivations by recursion |  | OK |
| M070 | Shortest-path certificate | walk induction on a prefix (lower bound), a lemma with an out-parameter that builds a walk by recursion on `decreases dist[v]`, `:\|` to pick the tight predecessor |  | OK |
| M071 | Simple walks suffice | strong induction on \|p\| through a lemma out-parameter (`decreases \|p\|`), `:\|` on a negated universal (`var i, j :\| 0 <= i < j < \|p\| && p[i] == p[j]`), cutting `p[..i] + p[j..]` |  | OK |
| M072 | Long walks repeat a vertex | set cardinality `\|S\|` with a recursive element-set function, a CardBelow induction (\|S\| <= n when S lies below n), a distinctness-implies-cardinality lemma, proof by contradiction on Distinct(p) |  | OK |
| M073 | Topological order check | inverse-position array `pos[order[i]] := i` with its invariant (suggested), nested loop over adjacency lists, a potential function along a walk (position strictly increases), ghost index lookup `var k :\| 0 <= k < n && order[k] == v` |  | OK |
| M074 | Critical path in a task DAG | DP over a DAG in topological order, inner max loop over predecessors carrying a ghost witness chain, a ghost seq of witnesses W, the seq extensionality step `w[..\|w\| - 1] == W[u]`, a walk-induction upper-bound lemma, `{:trigger}` on the pair invariant |  | OK |
| M075 | Quick-find union | partition-join spec with old, a relabelling loop with a single 'processed prefix vs untouched suffix' invariant, snapshotting values before a loop |  | OK |
| M076 | Memoized grid paths | top-down memoization: a map invariant threaded through recursive method calls, map update `m[k := v]`, method recursion with decreases, early return on a memo hit |  | OK |
| M077 | Coin change ways, in place | in-place 1-D rolling DP: a two-generation invariant (the prefix holds generation i+1, the suffix still holds generation i), reading an already-updated cell T[x - c], a BANNED keyword |  | OK |
| M078 | Subset sum | boolean DP that decides an existential spec, a row-by-row table as `seq<bool>` built with `seq(n, s requires ... => ...)`, a two-direction step lemma (`:\|` elimination on the last bit, witness extension `m + [b]` with `(m + [b])[..i] == m`) |  | OK |

### 07_strings_parsing_encodings

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M079 | Palindrome check | two pointers on a string, mirror-index invariant j == \|s\| - 1 - i | R17 | OK |
| M080 | Lexicographic order on strings | char `<`, induction over three strings at once, a common-prefix loop invariant s[..i] == t[..i], a 'drop the common prefix' helper lemma |  | OK |
| M081 | Split on a separator | seq<string>, `!in` on a string, the invariant 'closed fields + current field' (Join(parts + [cur], sep) == s[..i]) |  | OK |
| M082 | Word frequency | map<string, nat> update and membership, a spec count, the 'absent keys have count 0' invariant |  | OK |
| M083 | Run-length encoding | tuples, a decode spec, an append-at-the-back helper lemma for Decode |  | OK |
| M084 | Binary round trip | seq<bool>, div/mod induction, canonical forms |  | OK |
| M085 | Hex encoding round trip | byte newtype and the `as byte` range obligation, nibble arithmetic (/ 16 and % 16), a two-direction round trip by induction in steps of 2 chars |  | OK |
| M086 | UTF-8: the decoder accepts only shortest forms | RFC 3629 byte table as range tests, a per-length case split, a quotient helper lemma with a literal divisor, `cp / 4096 == cp / 64 / 64` steps, a slice-to-literal assert |  | OK |
| M087 | Prefix-free codes decode uniquely | the prefix operator on seq<bool>, 'two prefixes of one sequence are comparable', cancelling a common prefix, induction on a message |  | OK |
| M088 | Quoted string literals | escaping, a scanner with an escape state, a completeness + soundness pair for a prefix parser, generalising over the rest |  | OK |
| M089 | Parse what you print | a function postcondition used for termination, structural induction on an AST with the rest generalised, seq associativity asserts (x + y)[1..] == ... |  | OK |
| M090 | Borders of a string | prefix/suffix slice equalities, a downward search with a 'nothing longer works' invariant, termination at the trivial border 0, slice-of-slice extensionality |  | OK |
| M287 | LEB128 varint round trip | recursive decoder over a variable-length prefix, nested Option/tuple match, checked narrowing from int to a u64 newtype, induction on x / 128 with an arbitrary rest, induction on s[1..], one extensionality step per direction | R31 | OK |
| M288 | One BPE merge pass | remaining-work loop invariant (`r + ApplyMerge(ids[i..], …) == ApplyMerge(ids, …)`), a loop that steps by 1 or 2, an append lemma for a fold that peels the back, induction that follows a two-element-pattern recursion | R32 | OK |

### 08_languages_compilers_automata

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M091 | Constant folding | smart constructors (MkAdd/MkMul) with their own ensures; structural induction; a syntactic normal-form postcondition alongside a semantic one |  | OK |
| M092 | Small steps reach the big-step value | multi-step relation; congruence lemmas (Steps(a, a2, n) ==> Steps(Add(a, b), Add(a2, b), n)); transitivity of Steps; building an existential witness by adding step counts |  | OK |
| M093 | Type checker: sound and complete, well-typed never errs | decision procedure against a declarative relation (both directions); existential elimination with :\| over a finite type; type soundness by structural induction |  | OK |
| M094 | Sign analysis: sound and best | abstract interpretation (concretization, best abstract transformer); instantiating a hypothesis quantifier with chosen concrete witnesses; case analysis over a finite datatype; structural induction |  | OK |
| M095 | Peephole optimization refines undefined behaviour | Option-valued semantics; refinement ("preserves defined results") as opposed to equivalence; a lemma by induction on \|r\| for the smart constructor; a concrete counterexample witness |  | OK |
| M096 | More fuel never changes a result | lexicographic `decreases fuel, c` on a lemma; induction on a fuel-indexed interpreter; extracting the intermediate state of Seq with .value |  | OK |
| M097 | Liveness analysis is sound | two-run relational property; the EvalAgree helper (from the warm-up); a Get/Upd frame lemma; a forall statement that re-establishes Agree after an update |  | OK |
| M098 | Dead-code elimination | a program transformation proved by a simulation relation between two different programs; generalizing to two states that agree on Live(DCE(code, out), out); a syntactic optimality postcondition |  | OK |
| M099 | Maximal-munch lexer | recursive function consuming a maximal prefix; a lemma about the first token of the recursive result; Flatten over concatenation; the longest-match rule for two-character operators |  | OK |
| M100 | Is a regular expression empty? | decision procedure for a language property; a universal claim over all splits proved with a forall statement; constructing a witness word (concatenation for Cat, [] for Star) with slice equalities |  | OK |
| M101 | Design a DFA for multiples of three | designing a finite automaton for a frozen language; strengthening the claim to a state invariant (Run(0, w) == Value(w) % 3); a snoc lemma Run(q, w + [b]) == Delta(Run(q, w), b) to reconcile the recursion directions; a small modular step lemma |  | OK |
| M102 | Product construction: intersection and union | tuple state types; lambdas in datatype fields; generalizing a lemma from the start state to an arbitrary state pair; generic lemmas |  | OK |
| M103 | Subset construction | set comprehension over two bound variables; the generalized lemma q2 in DRun(n, Q, w) <==> exists q :: q in Q && Path(n, q, w, q2); :\| witness extraction in both directions |  | OK |

### 09_refinement_modules_coinduction

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M104 | Modules | module, export provides, import opened, import alias, qualified names |  | OK |
| M105 | Opaque handles with named export sets | named export sets, provides vs reveals on a datatype (opaque type), import A`E, lemma calls through an opaque interface |  | OK |
| M106 | A timer over a replaceable clock | replaceable module, replaces, contracts inherited by the replacement, loop decreases through an abstract contract, bv8 to nat conversion |  | OK |
| M107 | Functional queue | abstraction function, data invariant, datatype update, lemma call inside a function body |  | OK |
| M108 | Association list refines a map spec | abstract module with an abstraction function, refines, recursive helper functions over the concrete type, map cardinality lemma |  | OK |
| M109 | Descriptor ring with free-running indices | const refinement, total abstraction function (no added requires), seq comprehension with a requires lambda, modular slot indexing |  | OK |
| M110 | A sharding functor over any map implementation | abstract import inside a refining module (module parameter), refines, finite map comprehension over a union of key sets, shared types via an imported module, functor instantiation and nesting |  | OK |
| M111 | Sparse memory refines total memory | imap comprehension and update, map minus / filtered map comprehension, canonical representation, pointwise extensionality |  | OK |
| M112 | Watermarks are monotone | greatest predicate, greatest lemma, corecursive lemma call, generalizing the coinduction hypothesis, codatatype equality by co-lemma |  | OK |
| M113 | Stream equality from finite observations | prefix equality ==#[k] with nat k, (forall k: nat :: s ==#[k] t) implies s == t, induction on k with decreases k, codatatype equality without ORDINAL |  | OK |
| M114 | Byte streams that may or may not close | codatatype with a base constructor, greatest predicate as 'infinite', induction for the finite part vs coinduction for the infinite part, codatatype equality from a co-lemma |  | OK |
| M115 | Railroad crossing: safe forever | greatest predicate over a non-coinductive state, coinduction principle (invariant implies gfp), inductive strengthening |  | OK |
| M116 | Gray-code counter matches a binary counter | equivalence of two machines as stream equality, simulation relation as a co-lemma precondition, greatest predicate on output traces, bv3 bit operations |  | OK |

### 10_computer_architecture

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M117 | ALU subtract flags and signed branches | bv8 xor/and/shift, ghost spec functions vs compiled code, unsigned vs signed order on bitvectors |  | OK |
| M118 | Ripple-carry adder equals + | structural induction on seq<bool>, full-adder case lemma, seq slice extensionality |  | OK |
| M119 | Instruction decode round trip | bit-field extraction with shift/mask, datatype construction from fields, splitting bitvector proofs into per-opcode lemmas |  | OK |
| M120 | ISA invariants: x0, PC alignment, traps | match over an instruction datatype, modular-arithmetic helper lemma, induction over a step count |  | OK |
| M121 | Three-stage pipeline with a bypass | Burch-Dill flushing abstraction, commuting diagram, bypass design, Option latches, induction over cycles |  | OK |
| M122 | Register renaming and the free list | invariant design with injectivity, set difference/union, set cardinality, abstraction function to the ISA register file |  | OK |
| M123 | MSI coherence: single writer, many readers | inductive invariant strengthening (SWMR + data-value invariant), enum datatype states, ghost history variable |  | OK |
| M124 | MESI without a ghost history | refinement mapping instead of a ghost variable, seq comprehension for broadcast state changes, silent transitions |  | OK |
| M125 | Store buffering: SC forbids, TSO allows | invariant over an interleaving semantics, existential witness by an explicit event trace, recursive function unfolding (fuel) |  | OK |
| M126 | SIMT reconvergence stack | strengthening a non-inductive safety property (laminar family), set operations on lane masks, seq concatenation reasoning |  | OK |
| M289 | A write-back cache refines memory | abstraction function computed from the state, controller functions checked by frozen refinement lemmas, index/tag address arithmetic (the victim's address is tag * LINES + Idx(a), not a), datatype and seq updates, building a concrete counterexample state | R36 | OK |

### 11_distributed_protocols

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M127 | Epoch lock server | inductive invariant over a message set, ghost helper function (max epoch), quantifiers over messages and nodes |  | OK |
| M128 | The channel model decides safety | multiset channel, counting function + point-update lemma by induction, behavior witness |  | OK |
| M129 | Lock server refines one lock | abstraction function with let-such-that :\|, stuttering refinement, existential spec-step witness |  | OK |
| M130 | Two-phase commit | invariant over map + set network, per-step lemmas, Option<Decision> case analysis |  | OK |
| M131 | Chang-Roberts on a 3-ring | invariant with a ring 'between' relation, per-step lemmas, witness via :\| (the message's owner), distinctness of ids |  | OK |
| M132 | Lamport clocks respect happens-before | ghost history variable (event log), least predicate + least lemma, max update |  | OK |
| M133 | G-counter replicas never overcount | CRDT state machine with a snapshot network, pointwise order invariant, Sum monotonicity by induction |  | OK |
| M134 | OR-set: unique tags and add-wins | ghost op history, abstraction state == Eval(ops) over set comprehensions, freshness invariant for tags, set-comprehension membership witness |  | OK |
| M135 | Quorums intersect for any n | induction over sets with :\| element removal, set extensionality (Range(n) == Range(n-1) + {n-1}), union/intersection cardinality |  | OK |
| M136 | Raft-lite election safety | invariant with an existential quorum witness, named predicate Elected(s, q, c, t), quorum intersection, carrying a witness across a step |  | OK |
| M137 | Quorum reads see completed writes | ghost real-time snapshot (read floor), recorded quorum in a ghost map, quorum intersection with a max over replies, named quorum predicates |  | OK |

### 12_network_protocols

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M138 | AS-path loop detection keeps BGP routes simple | inductive invariant triple, strengthening Safety with a quantified in-flight message conjunct |  | OK |
| M139 | TCP connection FSM keeps its history straight | transition function by `match (state, event)`, fold over seq<Ev>, generalized helper lemma (strengthened induction hypothesis) with a recursive call, per-state fact table |  | OK |
| M140 | Alternating bit fails over a reordering network | choosing a bad schedule, counterexample trace, witness asserts for message-parameterized steps, refuting a seq prefix with a concrete index |  | OK |
| M141 | QUIC packet-number decoding | int `%` with a constant modulus, case analysis on window edges, optimality (closest-candidate) postcondition, the boundary cases at 0 and 2^62 |  | OK |
| M142 | Selective-repeat receive ring | ghost abstraction `Buffered(r): map<nat,int>` by map comprehension over the window, modular slot index, delivery while-loop with invariant, Option |  | OK |
| M143 | Incremental credits are conserved | frozen conservation invariant, spec function Sum over a channel's contents, Sum-of-append induction lemma (learner helper), `:\|` to name the step parameter |  | OK |
| M144 | Token bucket output obeys its arrival curve | generalized induction lemma carrying the token state (`SumOut(i, j) + tok(j) <= tok(i) + R * (j - i)`), recursive spec functions over tick indices, `{:induction false}` |  | OK |
| M145 | Distance-vector routing stays loop-free (4 nodes) | unfolding a recursive Hop function, forall statement, using strict decrease of d along next hops on a small instance |  | OK |
| M146 | RIP counts to infinity through a routing loop | counterexample trace built by a while loop, IsTrace loop invariant over a growing seq, witness asserts per appended step, decreases on a counting metric, state-dependent cost table |  | OK |
| M147 | IP fragment reassembly | map update in a loop, Option, building a seq in a loop, extensionality `r == P`, 'not found implies a missing byte' postcondition |  | OK |
| M148 | NAPT mapping table stays a bijection | two-map inverse invariant, search loop with an 'all ports below the cursor are used' invariant, Option result, map update preserving injectivity |  | OK |

### 13_storage_engines_and_indexes

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M149 | Slotted page insert | datatype record update, seq slice assembly `data[..s] + rec + data[free..]`, slice-equality reasoning, pairwise-disjoint invariant |  | OK |
| M150 | Slotted page compaction keeps RowIds stable | building a fresh page by prepending records, ghost sum over a seq with a prefix/monotonicity lemma, invariant relating processed slots to offsets measured from the end, the slot-indirection lesson |  | OK |
| M151 | Range scan on a sorted secondary index | calling a contract-only method, existential ensures with witnesses, coverage argument with `r in idx` and `:\|` to get the position, slice indexing `idx[b..e][p-b]` |  | OK |
| M152 | Hash index refines map<K, set<RowId>> | nested set comprehension as abstraction function, bucket invariant, pointwise map refinement, set-of-seq accumulation, 'only one bucket matters' lemma |  | OK |
| M153 | Bloom filter: exact bits, no false negatives | array<bool> with modifies, nested loop over keys and K, an exists-valued <==> invariant with a lexicographic progress bound, witnesses across k1 + k2, seq comprehension for bitwise OR |  | OK |
| M154 | B+-tree search (fan-out 3) refines a sorted map | structural recursion on a multi-constructor datatype, bound-parameterised invariant, helper lemma 'keys of a child lie in its range', map union reasoning |  | OK |
| M155 | LSM read path: newest run wins | loop running opposite to the spec's fold, 'k absent from runs[..i]' invariant, induction lemma: absent from the newer runs ==> Logical(runs) agrees with Logical(runs[i..]) at k, tombstone case |  | OK |
| M156 | LSM merge of two sorted runs with shadowing | two-pointer merge with an equal-key case, strict sortedness invariant 'every out key < both heads', append-then-Find lemma, 'key below head is absent' lemma from sortedness |  | OK |
| M157 | Buffer pool: page table and frames stay in sync | learner-designed data invariant over two redundant indexes (page table and frame array), state-machine steps as functions, abstraction function through the page table, map extensionality |  | OK |
| M158 | Nested-loop join equals the relational join | doubly nested while loops, outer invariant out == Join(R[..i], S), inner invariant on Matches(R[i], S[..j]), two concatenation lemmas proved by induction |  | OK |
| M159 | Hash join: build on S, probe with R | map<int, seq<int>> build-phase invariant (ht lookup == PayloadsOf(S[..i], k), absent means empty), lemma Matches(r, S) == Pair(r, PayloadsOf(S, r.0)), probe-phase invariant |  | OK |
| M160 | Two-phase GROUP BY with AVG partials | seq induction on the right operand, map extensionality over a key union, induction over a seq of partitions, existential counterexample lemma |  | OK |

### 14_transactions_and_recovery

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M161 | Build the precedence graph | nested while loops, set-accumulation invariant over a pair comprehension, set extensionality assert between loop levels |  | OK |
| M162 | Swapping non-conflicting neighbours | ReadsOf composition lemma over p + q (state-passing), seq slicing/extensionality, case analysis on R/W pairs |  | OK |
| M163 | A two-cycle rules out conflict serializability | existential elimination `var i, j :\| ...` from comprehension membership, proof by contradiction with the contiguity quantifier, concrete witness asserts |  | OK |
| M164 | Strict 2PL lock table | map update and filtered map comprehension, data-invariant predicate, ensures stated through an observer function, witness `:\|` for a non-empty set difference |  | OK |
| M165 | Strict 2PL prevents dirty reads | learner-designed inductive invariant, state-machine step case split, reasoning through a map comprehension in Commit |  | OK |
| M166 | Wait-die has no deadlock cycle | induction on path length via p[1..], strengthening the goal to ts[p[0]] < ts[p[\|p\|-1]], invariant preservation over set update |  | OK |
| M167 | Snapshot read visibility | backward while loop with a 'suffix is invisible' invariant, Option discrimination, max-witness spec |  | OK |
| M168 | First-committer-wins commit | `var k :\| k in rem` set iteration with decreases \|rem\|, sorted-chain lemma (last version has the max cts), map comprehension for the append |  | OK |
| M169 | Log before page | learner inductive invariant, seq prefix reasoning across truncation, crash as an ordinary step |  | OK |
| M170 | Redo-only recovery (no-steal) | two sequential loops, set-building invariant `C == CommittedSet(L[..i])`, prefix-fold invariant with L[..i+1][..i] == L[..i] extensionality |  | OK |
| M171 | Crash during redo: pageLSN makes redo idempotent | generalized per-page induction lemmas (decreases \|L\| - i and decreases m), forall statement + `var m :\|` lifting a per-page lemma to a map comprehension |  | OK |

### 15_security_and_sandboxing

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M172 | Canonicalize a raw path | 'done + remaining' invariant `Resolve(r, Parse(raw)[i..]) == Resolve([], Parse(raw))`, seq extensionality `Parse(raw)[i..][1..] == Parse(raw)[i+1..]`, string equality tests |  | OK |
| M173 | A chroot jail is a virtual root | generalized induction lemma (root + c for an arbitrary c), seq slice algebra `(root + c)[..\|root + c\|-1] == root + c[..\|c\|-1]`, `decreases \|p\|` |  | OK |
| M174 | RESOLVE_BENEATH checker | running-depth loop with a prefix-quantified invariant, snoc lemma `Depth(q + [s]) == Depth(q) + D(s)` (needed because Depth recurses from the front), `p[..i+1] == p[..i] + [p[i]]` |  | OK |
| M175 | Landlock layer check | set accumulation invariant `g == Granted(l.rules[..i], path)` over a set comprehension, `for` loop, seq prefix test, final slice `l.rules[..\|l.rules\|] == l.rules` |  | OK |
| M176 | Stacked Landlock layers only restrict | characterization lemma `Allows(ls) <==> forall l :: l in ls ==> LayerAllows(l)` by induction, multiset membership `l in a <==> l in multiset(a)`, reuse of one lemma for two theorems |  | OK |
| M177 | Undo log restores the file tree | map update/removal and map extensionality, a 'rollback of a cons' lemma `Rollback(s, [u] + rest) == ApplyUndo(Rollback(s, rest), u)` that bridges front-recursive Run and back-recursive Rollback, induction on ops |  | OK |
| M178 | Stack-map bytecode checker | loop with early exit and a forall invariant over the checked pcs, a diagnostic witness output with a minimality clause, a match-heavy predicate used as the spec |  | OK |
| M179 | Dynamic taint tracking is sound | two-run (relational) induction, a generalized agreement invariant (equal taints, equal out and ok, equal values on untainted registers), datatype update `s.(val := ..., taint := ...)` |  | OK |
| M180 | CHERI capabilities cannot be forged | machine-state invariant over registers AND memory (generalizing from the initial state), induction over the program, record update on nested datatypes |  | OK |
| M181 | Bell-LaPadula reference monitor | local checks with bounded quantifiers `forall t \| t in b && t.0 == s && t.2 == W :: ...`, a `:\|` witness to show that a refused request really was insecure, induction over request sequences |  | OK |
| M182 | Oblivious table lookup | ghost trace invariant `m.Trace() == t0 + Scan(i)`, value-capture invariant `i > secret ==> v == m.Cells()[secret]`, `modifies m`, `old(...)` on a ghost function, seq comprehension snoc step, a no-early-exit accumulator for constant-time compare |  | OK |
| M183 | TOCTOU: check the fd, not the path | the three obligations over a frozen Inv, induction on the schedule, a concrete counterexample existential with step-by-step asserts |  | OK |

### 16_trading_systems_and_ledgers

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M184 | Price-time priority insert | two-key pairwise sortedness predicate, scan loop to find the insertion point, slice concatenation + extensionality, multiset |  | OK |
| M185 | Order lifecycle over any event stream | induction over an event sequence with {:induction false}, fold-split lemma with seq extensionality, unfolding a fold on literal sequences (fuel) |  | OK |
| M186 | Cancel/replace priority rules | find-by-id loop, removal preserving sortedness, reinsert with a new timestamp, filter spec function + append lemma |  | OK |
| M187 | Market, IOC, FOK and post-only | loop computing a filtered sum with a split lemma, case analysis on a datatype, min |  | OK |
| M188 | Self-trade prevention modes | partition loop by owner, early exit with break, multiset invariant, 3-way quantity conservation with a sum-append lemma |  | OK |
| M189 | Iceberg refill loses priority | datatype with hidden state, rotation of a seq, cons lemma for snoc-defined sums ({:induction false}) |  | OK |
| M190 | Order protection across three venues | compare-swap sorting network on indices, greedy straight-line allocation, sequence update |  | OK |
| M191 | FIFO lots and the PnL identity | loop over a FIFO queue with a partial head, ledger invariant, induction lemma with products |  | OK |
| M192 | ERC-20 supply conservation | class + Valid() + modifies this, Sum-update lemma by induction, map with tuple keys |  | OK |
| M193 | Exactly-once posting from an at-least-once feed | seen-set (idempotency key) loop, recursive dedup spec, snoc lemmas for map-valued folds, using a no-alteration channel precondition |  | OK |
| M194 | Feed handler with gap detection | refinement invariant against a ghost log, map-valued book, prefix extensionality |  | OK |
| M195 | Order throttle and kill switch | counting spec function + snoc lemma, window-roll lemma, latch invariant with nested quantifiers |  | OK |
| M196 | Limit up-limit down bands and pause | timer state machine tracking the run start in an Option<nat>, existential witness, earliest-start argument with monotone time, explicit triggers |  | OK |
| M290 | Market order sweep | scan loop with an early return for the partial fill, two conservation invariants (lots of the order, lots of the book), folds that peel the end their sequence changes at, an explicit `nat` local | R59 | OK |

### 17_memory_hierarchy

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M197 | Write-back simulates write-through | simulation relation between two concrete machines, refinement via abstraction function, loop over a shrinking set with compiled `:\|`, map extensionality |  | OK |
| M198 | Non-blocking cache MSHRs | data invariant over nested map/seq, map key removal, set equality, quantified uniqueness across entries |  | OK |
| M199 | Tree-PLRU, 4 ways | datatype update in a function, existential witnesses (one built from w, one concrete counterexample) |  | OK |
| M200 | CLOCK eviction | array `modifies` + `old`, modular index, loop invariants with a frame condition, `decreases`, ghost out-parameter assigned from a compiled counter |  | OK |
| M201 | LRU cache: map plus recency list | seq removal with distinctness/element-set lemmas, map removal, multiple returns with a ghost out-parameter |  | OK |
| M202 | Look-aside cache with leases | inductive invariant over in-flight operations (token == version implies value current), split read/fill steps to expose the race, witness execution |  | OK |
| M203 | Consistent hashing: a join moves only the new arc | sorted insertion into a seq with an element-set proof, predecessor with wraparound, quantified movement postcondition discharged by a lemma in a forall statement |  | OK |
| M204 | ASID-tagged TLB | array of datatypes with `modifies`/`old`, loop invariants with per-entry frame conditions, ghost parameters for the before/after page table |  | OK |
| M205 | Single-bank DRAM timing | ghost trace, summary-register invariant ('latest ACT/PRE time in the trace'), pairwise-from-latest via monotone time, optimality |  | OK |
| M206 | tRRD and tFAW | sliding-window (bounded history) invariant as a seq suffix, append-characterization lemma, max of several constraints, optimality |  | OK |
| M207 | Open-page command sequences | partial replay function with Option, append lemma `Run(o, a + b)` by induction, loop accumulating a command list |  | OK |
| M208 | SECDED memory ECC | bv8 bit extraction, syndrome computation, quantified error patterns, result datatype |  | OK |
| M291 | Store buffer forwarding | snoc lemma for a fold that peels the front, sequence extensionality asserts, backward-scan loop with early return, loop invariant over the unscanned prefix `buf[..i]`, existential postcondition, ghost view of an executable state | R35 | OK |

### 18_rdma_and_collectives

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M209 | QP state machine: no send without RTR then RTS | state machine as a fold over seq, induction on trace prefixes with a strengthened statement, existential witness, seq extensionality trace[..k+1][..k] == trace[..k] |  | OK |
| M210 | RC responder: in order, exactly once, one NAK per gap | loop invariants over a ghost spec function of the input prefix, seq extensionality for sent[..e+1], a nakSent flag tied to the reply history, existential invariant |  | OK |
| M211 | Duplicate atomics are replayed, not re-executed | learner-written invariant over a map cache and two multiset channels, Sum snoc lemma with seq extensionality, :\| on step labels, IsTrace witness |  | OK |
| M212 | Send-queue completions with selective signaling | filter-style ghost spec function on a seq prefix, running-max invariant, nested loop that emits CQEs for [count, a), last-element lemma |  | OK |
| M213 | Spinlock from one-sided CAS | ghost predicate Next with :\| on step labels, match on steps, seq-of-seq update frames (forall d \| d != c ensures ...), ownership-token invariant |  | OK |
| M214 | WRITE completion is not durability | recursive function over pending with a seq<bool> mask, {:induction false} snoc lemma for ApplyW, forall over masks, existential witness |  | OK |
| M215 | Fence: SEND after READ sees the read data | state machine with per-WR progress counters, invariant over SQ prefixes, last-writer ghost function, existential witness run |  | OK |
| M216 | Consistent one-sided READ with per-line versions | interleaved state machine with an append-only ghost history, per-element invariant forall j :: line[j].val == hist[line[j].ver][j] (and the same for sampled lines), IsTrace counterexample |  | OK |
| M217 | Ring reduce-scatter | recursive spec function over steps, induction on k with a two-part invariant (the reduced chunk is a window sum; the untouched chunks are original data), linear ring-index helpers |  | OK |
| M218 | Two-level all-reduce equals flat all-reduce | nested finite sums, a sum-swap lemma by induction on G, ColSum over concatenation, a sum congruence lemma |  | OK |
| M219 | All-to-all by pairwise exchange | array2 with nested loops and fresh, step-major invariant forall i, j :: Dist(i, j) < s ==> out[j, i] == inp[i, j], ring-distance witness Dist(i, j), onto lemma with an explicit preimage Back(j, s) |  | OK |
| M220 | 1F1B: per-stage activation bound | seq concatenation and seq comprehension with partial lambdas, count-over-concatenation lemma, induction over the steady-state segment |  | OK |
| M221 | Dateline virtual lanes break the ring cycle | ghost predicate with exists over (src, dst, k), induction on a recursive route with a strengthened lemma, witness routes |  | OK |
| M222 | Ring all-reduce = reduce-scatter + all-gather | two-phase induction with separate invariants, range-sum split and reindexing lemmas, linear ring helpers |  | OK |

### 19_gpu_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M223 | Interleaved-addressing reduction step is race-free | forall statement over pairs of set elements, case split on comprehension parts, nonlinear helper lemmas (2st == 2su ==> t == u; 2st != 2su + s) |  | OK |
| M224 | Bitonic compare-exchange partners via xor | bv8 xor and `as` conversions, opaque/reveal, an involution lemma Partner(Partner(i, j), j) == i with 0 <= Partner(i, j) < 128, case analysis on two writes per thread |  | OK |
| M225 | Barrier divergence: misplaced and early-exit __syncthreads | {:induction false} induction on the halving stride, lambdas as predicate arguments, divergence witnesses, a two-direction iff with a case split on the partial block |  | OK |
| M226 | Shared-memory tree reduction equals the sum | sum split lemma Sum(a) == Sum(a[..k]) + Sum(a[k..]), pairwise-sum lemma, a generalized induction (Sum(Run(sh, s)[..1]) == Sum(sh[..2s]) for s in {1, 2, ..., 64}), seq slicing extensionality |  | OK |
| M227 | Hillis-Steele inclusive scan | doubling-offset induction, range-split lemma SumR(lo, hi) == SumR(lo, mid) + SumR(mid, hi), the invariant x[t] == SumR(input, max(0, t - d + 1), t + 1), forall statement inside the step |  | OK |
| M228 | Scan-based stream compaction scatters without races | monotonicity of a prefix count by induction on the gap, induction relating a recursive filter to the scan positions, slice-of-slice extensionality (f[..j][..i] == f[..i]) |  | OK |
| M229 | Grid-stride loop processes every element exactly once | multiset-valued recursive functions, multiset counts ms[x], two generalized inductions (per-thread count, per-prefix-of-threads count) with constant-modulus arithmetic |  | OK |
| M230 | Triton grouped tile ordering covers a ragged output once | writing the inverse of an index swizzle (/, %, min with a ragged last group), method postconditions over frozen functions, an existential witness composed from TileToPid and r / 16, r % 16 |  | OK |
| M231 | Tiled shared-memory transpose for any multiple-of-32 size | nonlinear index algebra with a symbolic row length (a * R + b == a2 * R + b2 with 0 <= b, b2 < R ==> a == a2 && b == b2), distributivity and monotonicity helper lemmas, a div/mod witness for coverage |  | OK |
| M232 | Tiled K-loop with zero-padded tail equals the naive dot product | generalized induction over tiles with a clamped bound min(t * TILE, K), an inner induction over k within a tile, masked (zero-padded) loads |  | OK |
| M233 | Double-buffered cp.async pipeline never reads a buffer being overwritten | state-machine datatype with update syntax, writing an inductive invariant (counter bounds + forall k in [consumed, landed): content[k % 2] == k), an explicit counterexample trace |  | OK |
| M234 | Last-block-done reduction needs a threadfence | IsPerm orders, index uniqueness via distinctness, every non-last block's ticket < G - 1, pointwise-equal sums, a counterexample witness |  | OK |
| M235 | Warp-shuffle reduction: lane 0 holds the sum | strided-sum spec function SS(a, l, off, c) with a nonlinear precondition, even/odd split lemma for strided sums, a per-lane invariant valid only for lanes l < off, reindexing induction |  | OK |

### 20_processes_and_scheduling

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M236 | Exit reparents orphans to init | for loop over an array with modifies, old(procs[i]) in a frame invariant, datatype update stored into an array, preserving a quantified predicate |  | OK |
| M237 | waitpid(-1, WNOHANG) on a slot table | search loop with two running facts (has-a-child flag, no zombie child below i), a three-outcome postcondition on a result datatype, early return, frame via old(procs[..]) |  | OK |
| M238 | Cyclic PID allocation | wraparound loop driven by a scan counter k, a 'first free in scan order' invariant over a frozen position function, modifies + old frame, -1 sentinel |  | OK |
| M239 | Context switch saves and restores registers | array2 row reads and writes, two loops (save, then load) with frame invariants on the other rows, modifies of two objects, reasoning across a call that has only a modifies clause |  | OK |
| M240 | vCPU exits: trap-and-emulate equals native | match/if on exit reasons with the exit-qualification field, datatype update in a code hole, {:induction false} induction over an instruction sequence that generalizes the EPT state |  | OK |
| M241 | Round-robin bounded waiting | {:induction false} induction on a seq of operations with a second helper lemma (zero head steps keep the head), seq slicing q[1..] + [q[0]], match on an op datatype |  | OK |
| M242 | CFS tick and monotone min_vruntime | argmin loop with a tie-breaking invariant, a second loop computing the minimum tied to a recursive spec through slice extensionality (s[..i+1][..i] == s[..i]), max, quantified window invariant |  | OK |
| M243 | Per-CPU run queues: each task in exactly one queue | multiset(seq) sums, seq split hints before a multiset equation, the topic's trace-induction pattern (first appearance), case analysis over parameterized steps |  | OK |
| M244 | Wait queue never loses a wakeup | inductive invariant stronger than safety (pc-dependent conjuncts), trace induction, existential witness by a concrete seq of states |  | OK |
| M245 | Synchronous IPC endpoint (rendezvous) | seq-as-queue membership after q[1..] and q + [t], a distinctness invariant, datatype with seq payloads, trace induction |  | OK |
| M246 | Pipe: in order, EOF, EPIPE | ghost history fields, seq prefix `<=`, slicing buf[..m] / buf[m..], min, a non-inductive Safety strengthened by `delivered + buf == written` |  | OK |
| M247 | Capability derivation never amplifies authority | fuel-indexed recursive function, induction on fuel for a local-to-global lemma, set subset `<=` and intersection, map freshness, trace induction |  | OK |
| M292 | Seqlock readers never accept a torn snapshot | optimistic read validated by a version counter, inductive invariant with parity and a stale snapshot (s1 <= seqno), ghost history with seq membership, whole-slice extensionality, trace induction, existential witness by an explicit run | R58 | OK |

### 21_file_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M248 | Iterative path walk | loop invariant relating an iterative state to a recursive spec on the remaining suffix (`Walk(fs, ROOT, p) == Walk(fs, cur, p[i..])`), slice identity `p[i..][1..] == p[i+1..]`, early return on a failed lookup |  | OK |
| M249 | Path concatenation and .. at the root | induction on a seq with concatenation (`(p + q)[1..] == p[1..] + q`), Option chaining in a postcondition, induction on k with `seq(k, f)` comprehensions |  | OK |
| M250 | Symlinks: ELOOP is a budget, not a cycle detector | lemma induction on fuel with a step of 2 (mirroring two expansions), a one-expansion helper lemma with a seq-literal identity (`[t] + [n][1..] == [t]`), case split on the fuel threshold, error-result datatype |  | OK |
| M251 | mkdir and rmdir keep a connected tree | existential witnesses of two kinds (a ranking map built as `depth[f := depth[d] + 1]`, and a name path `p + [n]`), induction lemma that old walks survive a map update (Mkdir adds an unused name; Rmdir removes a leaf, so a walk through c must end at c), `:\|` elimination |  | OK |
| M252 | Link counts equal directory entries | set comprehension of pairs, cardinality of `S + {x}` / `S - {x}` with x not in / in S, set extensionality for the files whose link sets do not change |  | OK |
| M253 | ext4 orphan chain | ghost method parameter and ghost loop index tying a pointer walk to a ghost sequence, termination by `decreases \|c\| - k`, seq slicing in a structural invariant |  | OK |
| M254 | Inode generations and stale handles | class with arrays and ghost state, learner-designed `Valid()` (key clause: an issued handle of a free slot has gen < gen[slot], one of a used slot has gen <= gen[slot]), search loop with a decreases clause |  | OK |
| M255 | Bitmap agrees with block lists | invariant with an `exists` on one side of an iff, forall statements with `:\|` elimination, a disjointness argument (a block cleared by Truncate has no other owner) |  | OK |
| M256 | fsck pass 5: rebuild and compare the bitmap | nested loops over a seq of seqs building a fresh array, an `exists` over processed inodes in the outer invariant plus a slice `tbl[i][..j]` in the inner one, a comparison loop |  | OK |
| M257 | Extent map insert with merge | recursive function over a sorted seq, {:induction false} induction lemmas that mirror the function's case split, a pointwise functional-equality postcondition, a structural size postcondition that forces merging, exists elimination |  | OK |
| M258 | Clone and delete keep refcounts exact | counting functions over a seq of seqs, induction lemma for removing an element from the middle (`Refs(files[..i] + files[i+1..], b) + CountIn(files[i], b) == Refs(files, b)`), per-block delta update of a count vector |  | OK |
| M259 | Physical journal replay is idempotent | last-writer characterisation by induction (with a prefix-split lemma), sequence extensionality to turn pointwise equality into `==` on seqs, an existential proved by an explicit witness |  | OK |
| M260 | Two-block journaled transaction | prefix-step lemma `Apply(d, ws + [w]) == Apply(d, ws)[w.addr := w.val]`, a ghost loop that enumerates crash points with per-phase invariants, an existential counterexample |  | OK |
| M261 | Ordered mode never exposes stale data | safety property quantified over all crash points and the recovery function, write-ordering argument (data before the metadata commit), existential counterexample crash point |  | OK |
| M262 | Crash-safe rename | induction over an op sequence with a k - 4 crash-point decomposition, seq-prefix extensionality ops[..(k+3)/4] == [ops[0]] + ops[1..][..(k-1)/4], datatype update, string-keyed map algebra |  | OK |

### 22_robot_planning_and_supervisory_control

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M263 | Occupancy-grid path checker | array2 indexing with bounds guards, a loop with two prefix invariants (free cells, adjacent pairs), early return, reads clause on a ghost predicate |  | OK |
| M264 | Configuration space of a square robot | new array2, four nested loops with quantified row/column/footprint invariants, break out of an inner scan |  | OK |
| M265 | Manhattan heuristic is admissible on a 4-grid | function-typed parameter, {:induction false} recursion on p[1..] combined with a one-step lemma, existential counterexample |  | OK |
| M266 | First conflict between two agents' plans | loop up to the horizon max(\|a\|, \|b\|) with a no-conflict-so-far invariant, a forall statement reducing every u >= horizon to horizon - 1, nat-quantified postconditions |  | OK |
| M267 | STRIPS plan validator | set difference/union/subset, a loop with a 'remaining validity' invariant (Valid(s0, plan, goal) <==> Valid(s, plan[i..], goal)), prefix slices with Final(s0, plan[..i]) == s and a Final-snoc helper, diagnostic out-parameter |  | OK |
| M268 | A heartbeat watchdog bounds unsupervised travel | strengthening the induction hypothesis (the bound grows with Min(now - lastHB, T)), recursion on evs[..\|evs\|-1], match on events |  | OK |
| M269 | Simplex monitor: recoverable set by braking | designing a recursive spec function (stopping distance and stop time), {:induction false} upper-bound and attainment lemmas, forall-n introduction, an index-shift lemma for Iter |  | OK |
| M270 | Interval reachability for a 2-D integer linear plant | composing six scalar soundness facts per step (the empty composition runs out of resources), induction over time steps, a safety corollary from an over-approximation |  | OK |
| M271 | ReLU policy output stays within actuator limits | seq dot-product induction, forall statement over output neurons, layer composition, ReLU monotonicity |  | OK |
| M272 | Clamped log-odds occupancy updates | induction over a fold with two sequences in lockstep, monotonicity of Clamp, concrete counterexample for an exists |  | OK |
| M273 | Voxel-grid downsampling | a compiled seen-set alongside a seq accumulator, a membership invariant with exists, an explicit index proof after append, a final forall statement for the exists postcondition |  | OK |
| M274 | ROS 2 KEEP_LAST(depth) subscription queue | {:induction false} induction on evs[..\|evs\|-1], index-mapping helpers for snoc and drop-oldest on concatenations, a membership-subset assert, match on events |  | OK |

### 23_discrete_event_and_physics_simulation

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M275 | Causal handlers keep the simulation clock monotone | discovering a generalized induction (a clock lower bound as an extra parameter), higher-order function parameter, multiset membership to transport a bound, counterexample witness with a lambda |  | OK |
| M276 | Replaying a single-server queue log: Lindley's recursion in closed form | max-plus induction with :\| witness extraction, case split on which argument of Max wins, accumulator loop |  | OK |
| M277 | Replay seek: restore a periodic snapshot and re-simulate | fold over an input log, snoc lemma for a front-recursive fold, map lookup with a computed key, ghost parameters that keep the full log out of executable code, loop invariant tying a state to a fold |  | OK |
| M278 | Double-buffered Life on a torus with ping-pong buffers | array2 nested loops reading one buffer and writing another, aliasing precondition src != dst, swapping references `cur, nxt := nxt, cur`, ghost iteration Gen |  | OK |
| M279 | Torus Life commutes with translation | per-neighbour transport lemma (Wrap(Wrap(i + d) - 1) == Wrap(Wrap(i - 1) + d)), lifting to the 8-neighbour count, nested forall statements for seq-of-seq extensionality, {:isolate_assertions} as the fix for an out-of-resource extensionality proof |  | OK |
| M280 | A falling-sand gravity tick conserves grains | prefix induction with a boundary carry term, slice extensionality, lifting a per-column fact to a sum over columns |  | OK |
| M281 | Sandpile toppling terminates: a concave potential | ghost potential in a decreases clause, assign-such-that `var v :\| ...`, weighted-sum update lemma, sink boundary via W(-1) = W(n) = 0 |  | OK |
| M282 | No tunneling: a speed bound below the wall thickness | discrete intermediate-value induction on xs[1..], existential witness lifting by index shift, sequence-literal counterexample |  | OK |
| M283 | Integer position Verlet is bit-exactly time-reversible | a commuting lemma (Run(f, Fwd(f, s), n) == Run(f, s, n + 1)), induction through a time flip, function-typed parameter, non-injectivity witness |  | OK |
| M284 | Semi-implicit Euler keeps a shadow energy; explicit Euler blows up | n-step induction over an integrator, completing the square as an explicit assert, calc with reassociation of a nonlinear product |  | OK |
| M285 | Uniform-grid neighbour query is complete when the cell size covers the radius | Euclidean division facts with a symbolic divisor, a nonlinear monotonicity helper lemma, set comprehension over map buckets, counterexample instance |  | OK |
| M286 | Sweep-and-prune along x finds every overlapping pair | pruning lemma from sortedness (everything past the break is separated on x), recursion over a pair index, set-of-tuples extensionality |  | OK |
| M293 | A collision impulse conserves momentum and never creates energy | nonlinear integer arithmetic split into helper lemmas on bare variables, quadratic difference factored as `j * ((m1 + m2)*j - 2*d)`, floor division by a variable, exact division by a uniqueness lemma, conditional lemma call in a method, counterexample witness | R62 | OK |

## Hard

### 01_specs_lemmas_proof_engineering

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H001 | Sum is invariant under permutation | lemma library for sequences, induction driven by a multiset hypothesis, :\| to name the index of s[0] in t, multiset of a seq with one element removed, extensionality splits |  | OK |
| H002 | A sort spec pins down its output | spec completeness (uniqueness) lemma, minimum-element argument, multiset length and removal, induction on \|a\| with two sequences |  | OK |
| H003 | Ackermann is monotone in both arguments | lemma termination measures (decreases m, n and decreases b - a), interdependent lemma chain, lemma applied at a computed argument (Ack(m, n - 1)), {:induction false} |  | OK |
| H004 | Pascal's triangle: generalize before you induct | generalizing a lemma so the induction goes through, calc over a recursive sum, lemma library over a two-argument recursive function, {:induction false}, nat-subtraction edge cases (k == 0, k == n) |  | OK |
| H005 | Worklist reachability: a cardinality measure | frozen cardinality measure, lemma library over finite sets (subset ==> smaller cardinality), :\| with an explicit witness, closure invariant on processed nodes, invariant quantified over all sets (leastness), ghost snapshot of the state at the start of an iteration |  | OK |
| H006 | Fast-doubling Fibonacci: isolating nonlinear steps | out-of-resource diagnosis, {:isolate_assertions}, variables-only arithmetic helper lemmas, calc / unfolding asserts, recursive method with decreases n on n / 2 |  | OK |
| H007 | A bag behind an opaque abstraction | opaque at scale (one characterization lemma as the whole interface, reveal confined to one lemma), multiset extensionality via pointwise multiplicities (forall y ensures A[y] == B[y]), multiset multiplicity update, loop invariant over an opaque abstraction |  | OK |

### 02_arrays_search_sort_partition

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H008 | Dutch national flag | four-zone invariant, datatype enumeration, swaps with a multiset invariant, decreases b - w | R19 | OK |
| H009 | Insertion sort | nested loops, 'sorted except at j' inner invariant, sorted + permutation | R14 | OK |
| H010 | Merge sort | recursion on seq halves, method-level decreases, multiset split of s[..k] + s[k..] | R20 | OK |
| H011 | External merge sort over runs | seq<seq<int>> as disk runs, a Flatten append lemma (seq equality, not just multiset), a loop stepping by 2 with an odd leftover run, an outer loop decreasing the number of runs, chunking with slices s[i..e] |  | OK |
| H012 | Quicksort | recursion on array ranges with range-multiset + frame contracts, Lomuto partition, ghost slice snapshots, permutation-preserves-bounds lemma |  | OK |
| H013 | Quickselect | a loop narrowing a window around a target index, 'fenced window' invariants (everything left of lo <= everything from lo on; everything before hi <= everything from hi on), the values-come-from-the-window argument after an opaque call (ghost snapshot + :\| witness), loop decreases hi - lo with early return |  | OK |
| H014 | Heapsort | implicit binary tree by index arithmetic, sift-down with a 'heap except at k' invariant (plus the grandparent bridge), opaque ghost predicates + reveal in lemmas, explicit {:trigger} against matching loops, root-is-max lemma by induction along parents, extraction loop with an opaque sorted-suffix + cross-partition invariant, permutation-preserves-bound after an opaque call |  | OK |
| H015 | Counting sort | multiset multiplicity as an array of counts, a multiplicity-shaped nested-loop invariant (forall x :: multiset(r)[x] == if 0 <= x < v then c[x] else if x == v then t else 0), out-of-range values have multiplicity 0, multiset extensionality, a length from multiset equality (\|multiset(s)\| == \|s\|), copying a seq into a fresh array |  | OK |
| H016 | LSD radix sort on 4-bit keys | stability as an order-preserving filter, sorting by a digit key (SortedBy), digit decomposition x == 4 * (x / 4) + x % 4, ghost functions that exec code cannot call, a chain of induction lemmas over snoc-defined filters, splitting a proof to stay under the resource limit |  | OK |
| H017 | Binary heap insert | array method with modifies, a 'heap except at k' loop invariant, {:trigger} against matching loops, multiset of a slice |  | OK |

### 03_functional_data_structures

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H018 | Leftist heap: merge and the logarithmic right spine | merge along right spines, transitivity of heap order across a multiset union (forall assert in a function body), induction using the leftist inequality, Pow2 monotonicity helper lemma |  | OK |
| H019 | Binary search tree | Contents abstraction, BST invariant, tuple-returning RemoveMin, in-order index case split |  | OK |
| H020 | Join-based set operations on BSTs | tuple result (Tree, bool, Tree) with destructuring `var (a, f, b) := Split(t2, k)`, set-comprehension contents specs, concatenating two ordered trees without a middle key, divide and conquer on two trees |  | OK |
| H021 | Treap: delete by join, and unique representation | two orders in one invariant (BST on keys, heap on priorities), rotations, merging two treaps by priority, a canonical-form (uniqueness) theorem by induction, structural equality derived from equal abstractions |  | OK |
| H022 | AVL insert with rotations | cached-height invariant, single and double rotations, a rebalance function with a carefully stated contract, height-change postcondition |  | OK |
| H023 | Red-black insert (Okasaki) | Okasaki's 4-case balance via nested patterns on a tuple, an intermediate 'infrared' invariant (a red-red violation allowed only at the root), black-height preservation, blackening the root, a strengthened induction for the height bound |  | OK |
| H024 | Binomial heap | nested datatype through seq with a rank-indexed shape invariant, linking equal-rank trees, carry propagation (binary increment) as insertion, merge with a carry, mutual lemmas over seq<BTree>, geometric sum over the kids |  | OK |

### 04_objects_and_dynamic_frames

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H025 | Circular buffer queue | learner-designed Valid, modular ring indices without %, ghost Contents abstraction |  | OK |
| H026 | Linked queue with a tail pointer and O(1) concat | ghost spine seq<Node> owned by the container, invariants tying head/tail to the spine, moving nodes between two Reprs |  | OK |
| H027 | Doubly linked list with removal by handle | bidirectional link invariant, ghost index parameter, old-heap link facts, index-shift reasoning over Nodes[..i] + Nodes[i + 1..] |  | OK |
| H028 | In-place list reversal | loop that mutates the heap, loop invariants over two node segments, framing of the untouched suffix, seq lemma about Rev |  | OK |
| H029 | Mutable binary search tree with object nodes | recursive ownership tree (child Repr inside parent Repr, siblings disjoint), learner-designed recursive Valid, iterative pointer descent with frame invariants |  | OK |
| H030 | Hash table with chaining refines a map | abstraction to a ghost map, array of value-type buckets, rehash into a fresh array (Repr change), nested loop invariants over processed buckets |  | OK |
| H031 | Mark phase of a mark-sweep collector | object graph with cycles, worklist loop over heap objects, field-granular frames (modifies heap`marked), ghost path witnesses, completeness by a closure lemma, older parameters |  | OK |

### 05_number_theory_and_arithmetic

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H032 | Prime factorization by trial division | loop with lexicographic `decreases m, m - d`, invariants Product(fs) * m == n and 'm has no divisor in [2, d)', 'the smallest divisor is prime' lemma, divisor transfer through a quotient, a seq-append product lemma |  | OK |
| H033 | Uniqueness of prime factorization | Euclid's lemma for primes from a Bezout certificate (gcd(p, \|a\|) is 1 or p), lemma with an out-parameter (`lemma ... returns (j: nat)`) as a constructive witness, induction peeling the largest factor, sortedness to compare last elements, cancellation of a positive factor, mutual lemmas with lexicographic decreases |  | OK |
| H034 | Sieve of Eratosthenes | frozen-algorithm correctness, generalizing a recursion into an invariant predicate, a characterization lemma for Cross by induction on \|marks\| - j, 'a non-prime p adds nothing' via its smaller factor, the sqrt-cutoff argument at exit |  | OK |
| H035 | Chinese remainder for k pairwise-coprime moduli | fold over moduli with invariant 'x solves the prefix modulo M == Prod(ms[..i])', obtaining a Bezout certificate for (M, ms[i]) from ExtGcd (g == 1 because g \| 1), coprimality of a product by induction, transferring residues from M to a factor of M |  | OK |
| H036 | Montgomery reduction (REDC) | the REDC algorithm m := ((T % R) * Np) % R; t := (T + m * N) / R; conditional subtraction; divisibility of T + m*N by R; bounding t < 2N; congruence mod N; extracting the certificate N*(-Np) + R*((N*Np)/R + 1) == 1 for Euclid's lemma |  | OK |
| H037 | Bignum addition and subtraction | carry invariant `Value(r) + carry * Pow(B, i) == Value(a[..min(i, \|a\|)]) + Value(b[..min(i, \|b\|)])` (missing digits read as 0), borrow invariant, a prefix-extension lemma, a value bound showing the final borrow is 0, seq extensionality, variables-only carry algebra lemmas |  | OK |
| H038 | Bignum schoolbook multiplication | unnormalized digit vector (entries may exceed B), a seq-update value lemma, nested loop invariant over (i, j), carry normalization with an unbounded carry, Pow(B, x + y) == Pow(B, x) * Pow(B, y), showing the final carry is 0 from a value bound |  | OK |

### 06_graphs_and_dynamic_programming

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H039 | Maximum subarray | Kadane's two-layer invariant (best ending here / best so far), optimality over all slices, witness indices |  | OK |
| H040 | BFS shortest distances | FIFO queue in a fixed-size array with head/tail, a ghost discovered set with a cardinality bound, ghost witness walks, a layered queue invariant, termination measure n - head, a final walk-induction lemma |  | OK |
| H041 | Union-find with ranks and path compression | ghost abstraction (root map) of a pointer forest in arrays, a termination measure from a ghost bound (MaxRank - rank[r]), a lemma that rank increases toward the root, path compression that preserves the invariant, ghost seq update with `seq(n, i requires ... => ...)` |  | OK |
| H042 | Longest common subsequence | array2 DP table equal to a recursive spec, nested-loop invariants (rows above, row prefix), `{:trigger T[p, q]}` against matching loops, loop modifies frames |  | OK |
| H043 | Matrix-chain order | interval DP filled by increasing length (not row-major) in an array2, a length-indexed table invariant, an inner min loop running downward to match a recursive helper, `{:trigger T[p, q]}` on table invariants |  | OK |
| H044 | Edit distance with an optimal script | semantic optimality over a datatype of scripts, a lower-bound lemma by induction on the script with match, an array2 table filled backward (downto) over suffixes, a recursive traceback that builds the witness script, suffix-slice extensionality |  | OK |
| H045 | Dijkstra on a dense graph | greedy invariant over a settled set (bool array plus ghost set), ghost witness paths, splitting a path at its first exit from a set, cardinality to show that an unsettled vertex exists, relaxation loop |  | OK |
| H046 | Topological sort with a cycle certificate | remaining-set bookkeeping (a removed flag seq plus ghost set R), a source scan with a 'no predecessor' invariant, a backward walk built by prepending, pigeonhole to extract a cycle, early exit with a failure certificate, a named predicate to break a matching loop |  | OK |

### 07_strings_parsing_encodings

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H047 | Balanced parentheses: counter = grammar | a ghost existential grammar predicate, depth additivity, strong induction on \|s\|, a ghost 'first return to zero' search, opaque/reveal or {:isolate_assertions} against out-of-resource |  | OK |
| H048 | Precedence parser and minimal-parenthesis printer | mutually recursive lemmas on the same value with lexicographic decreases e, rank; a generalised induction hypothesis ('continue as if e had just been parsed'); left-associativity through tail functions |  | OK |
| H049 | LZ77: decompress inverts compress | overlapping copy semantics, a trigger-friendly position quantifier, induction on \|s\| - i with a growing output prefix, Option-valued decoding |  | OK |
| H050 | Base64 with padding | bit regrouping 3x8 = 4x6 in integer arithmetic, quotient-uniqueness lemmas with literal divisors, padding tails, a canonicity proof, induction in 4-char / 3-byte steps |  | OK |
| H051 | UTF-8 validation by automaton | a byte-level state machine as a spec function, relating automaton states to the decoder's arithmetic range tests, explicit unfolding of a recursive function over a short prefix, strong induction on the buffer, a suffix-form loop invariant |  | OK |
| H052 | Horspool string search | skip soundness (no match in the skipped window), a 'last occurrence' recursive spec with an induction lemma, a map-valued loop invariant (last write wins), frozen code with invariant slots and a lemma hook |  | OK |
| H053 | KMP prefix function | border algebra (a border of a border), an inner fallback loop with decreases j, a maximality invariant over skipped candidates, array writes with a 'prefix of pi correct' invariant that the inner loop must restate, frozen code with lemma hooks |  | OK |

### 08_languages_compilers_automata

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H054 | Expression compiler | datatypes, compiler correctness, a generalized induction hypothesis (any stack), Exec over concatenation |  | OK |
| H055 | Compiling conditionals with jumps | program-counter semantics; code-in-context reasoning (pre + Compile(e) + post); jump-offset arithmetic; seq associativity rewrites |  | OK |
| H056 | Type safety with let-bindings | substitution lemma under map contexts; map update commutation and overwrite (g[y := A][x := B] == g[x := B][y := A] for x != y); canonical forms; induction on n for multi-step safety |  | OK |
| H057 | Verification-condition generator | predicate transformers as lambdas; ghost predicates quantifying over states; induction on (fuel, c); choosing a loop invariant; unfolding Wp one assignment at a time |  | OK |
| H058 | Validating a register allocation | translation validation of a compiler pass; simulation between virtual and physical states through a renaming; a compilable bounded quantifier in a checker; index-shifting lemmas over code[i+1..]; reuse of Live and EvalAgree |  | OK |
| H059 | CYK parser | array2<set<nat>> DP table filled by increasing span length; a table invariant against a ghost spec Cell(i, len); set comprehensions over rules and split points; an explicit {:trigger} on a set comprehension |  | OK |
| H060 | Pumping lemma for DFAs | pigeonhole on a finite state space; run decomposition (the RunAppend shape from the warm-up); a loop lemma by induction on k; constructing seq witnesses for a nested exists/forall |  | OK |

### 09_refinement_modules_coinduction

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H061 | Block allocator: one spec, two implementations | two refinements of one abstract module, method refinement (give a body only), generic method verified in the abstract module and re-verified per refinement, bv8 bitmap reasoning, set cardinality |  | OK |
| H062 | Merging timestamped event streams | greatest lemma with case split, mixing coinductive predicates with inductive proofs about Nth, existential witnesses through :\|, lexicographic decreases with a stream-dependent int measure, bounded-response statement instead of 'eventually' |  | OK |
| H063 | Safety is a greatest fixpoint | greatest predicate with forall over nondeterministic successors, coinduction principle with a function-valued invariant, gfp vs 'all finite runs' (both directions), generic theorem in an abstract module instantiated by refinement, lambda argument x => Inv(x), existential thread witness |  | OK |
| H064 | Bisimulation is finer than trace equivalence | bisimulation as a greatest predicate with existential successors, witness extraction outside the co-lemma (let-such-that ghost functions), coinduction up to a learner-chosen relation, induction on finite traces, distinguishing a concrete pair by unfolding a greatest predicate, {:isolate_assertions} |  | OK |
| H065 | Diverging loops by coinduction | greatest predicate as divergence (gfp semantics), greatest lemma with explicit existential witnesses, fuel monotonicity by induction, mixing induction (fuel) with a greatest predicate |  | OK |
| H066 | Lifting step refinement to infinite traces | generic theorem over an abstract module, discharging bodiless lemma obligations in a refinement, greatest lemma with a strengthened precondition (Inv instead of LInit), corecursive MapAbs, from a coinductive trace to a per-cycle fact by induction |  | OK |

### 10_computer_architecture

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H067 | Parallel-prefix (Sklansky) adder | associativity of a monoid on circuit signals, divide-and-conquer recursion on seq, scan concatenation lemma, `{:isolate_assertions}` |  | OK |
| H068 | Verifying a machine-code loop | inductive assertion method on machine code (an assertion per pc), loop invariant over machine registers, Wrap identity under bounds, induction over steps |  | OK |
| H069 | Four-stage pipeline with load-use stall | stuttering refinement, drain order in Flush, load-use hazard, data memory in the abstraction, existential step count |  | OK |
| H070 | Speculative fetch with any branch predictor | control-hazard squash inside the abstraction, refinement universally quantified over a predictor function, stuttering with a disjunctive step |  | OK |
| H071 | Directory MSI with invalidation messages | transient states, message-set invariants, quantified invariants over N caches, set comprehension of messages |  | OK |
| H072 | TSO store buffers and message passing | FIFO buffer as seq with snoc lemmas, view preservation under internal steps, invariant on buffer contents vs program order |  | OK |

### 11_distributed_protocols

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H073 | Paxos picks a safe value | nested quantifiers with witnesses, case split on the highest reported ballot, quorum intersection, instantiating a hypothesis about an earlier vote |  | OK |
| H074 | Chang-Roberts for any ring size | quantified ring invariant over general n, linear ring distance, per-step lemmas, Constants/WF pattern |  | OK |
| H075 | 2PC with timeouts, any n | invariant quantified over 0 <= i < c.n, map domains for recorded votes, timeout steps, Option case splits |  | OK |
| H076 | No false termination detection | counting channel, deficit accounting invariant (sum of explicit terms), acyclicity via ghost ranks, minimal-element argument in a case analysis |  | OK |
| H077 | Chain replication refines a register | labelled refinement with stuttering, seq prefix invariant (<=), message invariant, seq slicing lemmas |  | OK |
| H078 | Raft-lite log matching | invariant over node logs and ghost message snapshots, seq prefix/slice reasoning, history variable leaderLog, consistency-check lemma |  | OK |
| H079 | Sharded KV store refines a map | map union and key removal, ownership-uniqueness invariant, sequence-number dedup invariant, abstraction via :\| |  | OK |
| H080 | Chandy-Lamport snapshot conserves money | FIFO channel model (seq, head receive), ghost message tags, sums over seq with update/append lemmas, ordering invariant inside a channel |  | OK |
| H081 | Single-decree Paxos agreement | multi-message inductive invariant, SafeAt/Blocks definitions over the protocol state, quorum intersection, reuse of the value-selection lemma |  | OK |

### 12_network_protocols

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H082 | Alternating-bit protocol over a lossy FIFO | designing a phase-disjunction invariant, block-shaped channel predicates over seq indices (all old-bit then all new-bit), LossyFifo, trace induction from the three obligations |  | OK |
| H083 | Go-Back-N with 3-bit sequence numbers | FIFO pairwise ordering invariant (`dc[j].k < dc[l].k + W` for j < l), sliding lower bound `\|out\| <= k + W`, monotone ack channel, mod-8 decoding, ghost constructor fields, drop preservation |  | OK |
| H084 | Selective repeat: in-order delivery and a bounded buffer | received-set reasoning (acked k ==> k < rb or k in buf), contiguous-delivery function, cardinality of a subset of an interval (user induction), map invariants, per-packet ack invariant |  | OK |
| H085 | Handshake rejects old duplicate SYNs | freshness invariants (numbers in net bounded by ISN counters, one SynAck per server ISN), implication chains over message kinds, absorbing-state reasoning |  | OK |
| H086 | FIN takes a sequence number: graceful close | per-direction stream invariant (prefix, FIN only at \|D\|, ack <= RcvNxt), state-indexed conjuncts linking each endpoint's state to its FIN history, symmetric invariants over a tagged message set |  | OK |
| H087 | Asynchronous distance vector is loop-free (n routers) | message monotonicity invariant (dv >= d[v]), next-hop inequality, induction on hop count, pigeonhole via set cardinality |  | OK |
| H088 | DHCP leases never double-assign an address | timed invariants over an integer clock, guard comparisons, per-client map state, fresh transaction ids, an in-flight Ack invariant with a disjunction (already expired, or still the current lease) |  | OK |

### 13_storage_engines_and_indexes

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H089 | B+-tree insert with splits (fan-out 3) | learner-designed intermediate result datatype (Fit(t) \| Split(l, sep, r)), nested match on recursive results, per-case lemmas, map-update algebra over disjoint unions, balance invariant |  | OK |
| H090 | Extendible hashing: bucket split under a directory | bitstring-indexed directory (map over AllBits), map comprehension repointing, seq<Bucket> with fresh id \|buckets\|, partition of a map by a bit, multi-part data invariant, refinement of map update |  | OK |
| H091 | LSM write path and compaction refine a map | state machine of map-valued runs, induction over a seq of runs at an arbitrary position, seq slicing algebra (runs[..i] + [x] + runs[i+2..]), overlay associativity, counterexample by explicit witness |  | OK |
| H092 | Log-structured hash store: keydir, recovery, compaction | append-only log as seq, index as derived state, snoc lemmas for a left fold, last-occurrence function, iteration over a map's keys with `:\|`, crash model (volatile index rebuilt from the durable log) |  | OK |
| H093 | Buffer pool with LRU, pins and crash safety | general-F state machine, argmin with a filter (unpinned) and tie-break, logical clock, composition of verified steps, crash as a state reset, durability theorem, loop over frames (FlushAll) |  | OK |
| H094 | Grace hash join: partition, then join each partition | partition loop building seq<seq<(int,int)>> with a snoc lemma for a front-recursive filter, 'matching tuples land in the same partition' lemma, multiset reasoning over a fixed 4-way split, reuse of a per-partition join loop |  | OK |
| H095 | Sort-merge join with duplicate keys | two-pointer loop with group boundaries, three nested loops, sortedness-based skipping lemmas, Join distributing over prefix/suffix splits, Matches restricted to a key group |  | OK |

### 14_transactions_and_recovery

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H096 | Acyclic precedence graph implies serializable | equivalence relation on schedules closed under context, repeated adjacent swaps, recursive 'conflicts go forward' characterization, induction on ord |  | OK |
| H097 | Strict 2PL orders conflicts by commit | ghost replay function over prefixes, prefix invariants with h[..n+1][..n] extensionality, ghost predicates with unbounded TxId quantifiers, contradiction with the Valid lock invariant |  | OK |
| H098 | Basic timestamp ordering | replayed scheduler state, monotone max-invariants over prefixes, three-case edge lemma |  | OK |
| H099 | Optimistic concurrency control | function-typed datatype fields, map restriction and merge, frame lemma by induction from start to p, induction on the history |  | OK |
| H100 | MVCC readers see a consistent snapshot | per-key chains built from a global history, sorted-chain invariant, prefix-of-history lemma, latest-writer characterization of a fold |  | OK |
| H101 | ARIES-lite: redo then undo | page projection of a global replay, redo-from-prefix lemma, reverse-order undo induction, strictness reasoning about a suffix of a page's records |  | OK |
| H102 | Crash during undo: compensation log records | log extended by recovery's own records, 'already compensated' reasoning, redo from any consistent prefix, composition of partial and full undo |  | OK |

### 15_security_and_sandboxing

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H103 | RESOLVE_BENEATH paths cannot escape | induction generalized over cur with a depth slack (\|cur\| - \|root\|), prefix-of-prefix extensionality `p[..k+1][1..] == p[1..][..k]`, forall statement to transfer the prefix hypothesis to p[1..], an existential counterexample |  | OK |
| H104 | RESOLVE_IN_ROOT with symlinks | while loop with lexicographic `decreases fuel, \|pending\|`, 'done + remaining' invariant against a recursive spec, generalized containment induction, fuel-monotonicity induction, concrete map counterexample |  | OK |
| H105 | Compile a Landlock ruleset to a trie | recursive datatype nested in a map (termination via `t.kids[k]`), a lemma about Insert for every query, prefix case analysis on p[0] == q[0], Granted snoc, iterative tree walk invariant `acc + Lookup(node, path[i..]) == Lookup(t, path)` |  | OK |
| H106 | Crash-safe patch rollback | general lemma 'Rollback(s, log) equals s outside Touched(log) and fs0 on Touched(log)', bounded map comprehension `map p \| p in (s.Keys - T) + (fs0.Keys * T) :: ...`, reasoning over the set of touched paths, prefix decomposition of Run, three corollaries |  | OK |
| H107 | Verified bytecode never gets stuck | learner-designed inductive invariant (pointwise value typing against the frame at pc, ref validity, heap object shape), preservation lemma by case split on the instruction, induction on fuel n, invariant implies not Stuck |  | OK |
| H108 | Noninterference for a security type system | expression lemma by induction, confinement lemma (a High-context command leaves low variables unchanged), relational induction with lexicographic `decreases fuel, c` and a generalized pc, Option destructuring of intermediate states |  | OK |

### 16_trading_systems_and_ledgers

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H109 | Limit order matching | matching sweep with break and partial last fill, prefix-sum split lemma, priority insert, uncrossed-book invariant |  | OK |
| H110 | Pro-rata allocation with FIFO remainder | nonlinear floor-division reasoning, calc with lemma hints, sum-update lemma, two-phase loop with a ghost copy of the base allocation |  | OK |
| H111 | Call auction uncross | argmax loop with a lexicographic tie-break invariant, recursive demand/supply functions, prefix-equals-filter lemma on a sorted side, greedy allocation |  | OK |
| H112 | Order-state reconciliation under reordered reports | characterizing a fold by max/exists, witness extraction with :\|, set-equality transfer, monotone-sequence lemma |  | OK |
| H113 | Feed recovery with reorder buffer and snapshot | class invariant against a ghost log, drain loop with a weakened loop invariant, map comprehension to prune the buffer, completeness argument (every seqNo seen is below next or buffered) |  | OK |
| H114 | Escrow refunds under re-entrant interleavings | learner-designed inductive invariant over an interleaving model, sum-update and pointwise-sum lemmas, induction over schedules, existential witness by computation |  | OK |
| H115 | Market maker against an adversarial market | strategy design under a frozen exchange model, exposure-based risk invariant, per-case step lemmas, ledger-from-fills identity, induction over adversarial event sequences |  | OK |

### 17_memory_hierarchy

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H116 | LRU refines most-recent-k | two-layer refinement (implementation to recursive Recency(t) to the declarative counting spec), set cardinality of seq elements, index/prefix reasoning, induction on append |  | OK |
| H117 | Tree-PLRU protects the last h accesses | structural recursion on a bit tree, induction on height generalized over the access list, filter/projection lemma, concrete witness |  | OK |
| H118 | Inclusive two-level write-back hierarchy | composed abstraction functions, inclusion invariant, back-invalidation, stutter lemmas for internal evictions, `:\|` victim choice |  | OK |
| H119 | Invalidation protocol over FIFO channels | multi-party protocol invariant over message channels, position facts in FIFO seqs (Inv is last), seq comprehension broadcast, set-of-messages reasoning |  | OK |
| H120 | TLB shootdown on three cores | IronFleet-style invariant over per-core state, injectivity invariant, disjunctive 'current or pending-stale' entries, forall statements over cores |  | OK |
| H121 | Four-bank DRAM controller timing | per-bank summary registers, monotone-time pairwise lemma, sliding window of last 4 ACTs, set cardinality (min index, subset cardinality by induction) |  | OK |
| H122 | Refresh within the retention window | counter arithmetic invariant with `/` and `%` by consts, derived ghost count of issued REFs (now / tREFI - owed), round-robin index reasoning, witness index in a lemma |  | OK |
| H123 | FR-FCFS with a starvation cap | strengthened inductive invariant indexed by queue position, seq removal with index shift, policy case analysis, bounded-response as a safety invariant |  | OK |
| H162 | LRU inclusion: one more frame never misses more | simulation relation between two runs of one machine with different capacities, induction on the trace generalized over both start states, NoDup and slice reasoning, snoc lemma, one lemma carrying both the state and the counting claim, counterexample by a run written out step by step | R39 | OK |

### 18_rdma_and_collectives

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H124 | RC transport with 24-bit PSNs over a lossy fabric | ghost true counters refined by 24-bit fields, two multiset channels, wraparound lemma, learner-found inductive invariant |  | OK |
| H125 | Reader-writer lock from FETCH_ADD and CAS | counting ghost functions over seq<PC> and queued verbs, count-under-update lemmas, learner-found token invariant |  | OK |
| H126 | Crash-atomic log append over RDMA | learner-written program as data, induction over program prefixes, forall over crash masks, frame lemmas on cells, case split on the tail cell |  | OK |
| H127 | 1F1B timing: dependencies, one op per cycle, makespan | learner-written closed form, position-in-sequence lemmas for a concatenated Order, case analysis on warm-up/steady/cool-down segments, linear arithmetic with min |  | OK |
| H128 | Lossless dateline ring never gets stuck | learner-found invariant about routes not yet completed, recursive lemma returning a maximum (highest-rank occupied buffer), existential conclusion, IsTrace witness |  | OK |
| H129 | Deadlock freedom on a 2D torus with dimension-order routing | learner-designed rank over a composite channel type, induction over route segments (X segment, turn, Y segment), walk induction, existential witnesses |  | OK |

### 19_gpu_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H130 | Race-free phases are order-independent (GPUVerify reduction) | datatypes with function-typed fields, ghost predicates quantifying over seq<int>, let-such-that (:\|) reasoning, induction on order prefixes with a closed-form invariant, frame reasoning |  | OK |
| H131 | Blelloch work-efficient exclusive scan | recursion indexed by tree level, a reindexing sum lemma Sum(a[..2i]) == Sum(Contract(a)[..i]), induction on k, even/odd position case split |  | OK |
| H132 | atomicAdd histogram equals the sequential histogram in any order | set-comprehension cardinality, distinctness of order, union of a disjoint singleton, set equality from a permutation, relating a recursive count to a cardinality |  | OK |
| H133 | Shared-memory tiled GEMM kernel equals naive GEMM | Access sets over two shared arrays, a race witness, reading other threads' shared writes after a barrier, masked loads, tile-sum induction (M001's lemma lifted to shared tiles), constant-tile index algebra |  | OK |
| H134 | mbarrier parity waits in a 4-stage async-copy pipeline | learner-designed inductive invariant over per-stage phase counters, parity-versus-count reasoning, counting tiles per residue class (constant divisors), state-machine datatype with seq updates |  | OK |
| H135 | Decoupled look-back single-pass scan | interleaved per-block program counters, a learner-designed system invariant (per-status consistency + per-block look-back accumulator), datatype match in predicates, suffix-sum algebra, monotone status upgrades |  | OK |

### 20_processes_and_scheduling

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H136 | Process tree: every process reaches init | rank invariant on a ghost field (born[parent] < born[child]), fuel monotonicity lemma, induction on a nat rank, map update and comprehension reasoning, trace induction |  | OK |
| H137 | Round-robin with time quanta: wait bound in ticks | position-weighted linear invariant over seq indices, distinctness and partition of {0,1,2} into ready/cur/blocked, index-shift lemma after removing the head, integer tick counters, trace induction |  | OK |
| H138 | Trap frames and context switch restore user registers | stack-of-frames invariant (bottom frame == userRegs[t]), nesting depth as \|kstack\|, current-thread vs other-thread case split, seq-of-seq-of-seq updates, trace induction |  | OK |
| H139 | Capability revocation removes exactly the descendants | loop over a shrinking map with :\| choice, ghost depth used to find a leaf (a descendant of maximal depth), stability of Up under leaf deletion, map removal cardinality for termination |  | OK |
| H140 | IPC Call/ReplyRecv with one-shot reply capabilities | Option-valued capability field, a queue plus capability-ownership invariant, a two-phase atomic step (reply, then receive) in one transition, trace induction |  | OK |
| H141 | Futex mutex: mutual exclusion and no lost wakeup | multi-thread pc model with seq<Pc>, counting invariant over thread indices (owners <= 1), atomic check-and-sleep step, a nondeterministic choice of the woken thread, quantifier over 3 threads, trace induction |  | OK |
| H142 | Chase-Lev work-stealing deque under SC | interleaved owner/thief pc model with thread-local snapshots, CAS as an atomic conditional step, invariant over stale snapshots (t <= top), the last-element race, multiset bookkeeping, trace induction |  | OK |

### 21_file_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H143 | realpath: resolve and canonicalize through inodes | loop with lexicographic `decreases fuel, \|rest\|`, a name stack popped on "..", a refinement invariant against a non-tail-recursive spec, WF-dependent lemmas |  | OK |
| H144 | Directory rename keeps the tree acyclic | parent-chain loop whose termination comes from a ghost ranking witness (decreases depth[x]), subtree reasoning via existential paths, constructing a new witness by shifting a subtree's depths (map comprehension), exact characterisation of an error result |  | OK |
| H145 | fsck: clone multiply-claimed blocks | nested loops with a growing `seen` set and a pool cursor, a pointwise content-preservation invariant across in-place copies, pairwise-distinctness invariant over a rewritten prefix |  | OK |
| H146 | Copy-on-write write isolation | counting lemmas under a pointwise seq update, an argument that rc == 1 means the only reference, a free block being unreferenced, isolation postcondition over all other files |  | OK |
| H147 | LFS segment cleaner | loop over a summary block with a liveness test, a slot cursor bounded by SEG, relocation invariant, maintaining a reverse map (summary) alongside the forward map (imap) |  | OK |
| H148 | Journaled transactions are atomic and durable | crash model over a structured plan, parsing a journal prefix, replay as Apply of a flattened prefix, last-writer idempotence for a crash during checkpoint |  | OK |
| H149 | Soft-updates rename: crashes only leak | learner-designed write order checked against a frozen per-crash-point safety property (soft-updates rules: raise a link count before adding the entry; never free before removing the last pointer), set-cardinality lemmas for map updates, crash-point enumeration with a prefix-step lemma, map extensionality for the final-state equality |  | OK |

### 22_robot_planning_and_supervisory_control

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H150 | RRT whose every edge is collision-free | growing parallel seqs as a tree with an ordering invariant, a nearest-neighbour scan proved equal to a recursive argmin, a collision loop over obstacles using a given lemma, parent-pointer extraction with decreases, a driver loop over an input sample stream related to a ghost fold |  | OK |
| H151 | Prioritized MAPF with an exact reservation table | a learner-designed abstraction invariant over tuple sets and maps, compiled set/map membership checks, infinite-horizon case analysis (moving vs parked agents), set comprehensions over plan indices, a driver loop |  | OK |
| H152 | Solve a safety game, then shield an agent | greatest-fixpoint iteration on sets (while true, decreases \|W\|), a set comprehension with an inner exists, strict-subset cardinality, a maximality invariant over all controlled invariants, a recursive action-search function, run induction |  | OK |
| H153 | Sensor timestamp pairing: valid, injective, maximal | a two-pointer loop with a sum decreases, cross invariants over unused indices, monotonicity of a ghost 'used' predicate under append, forall proofs for skipped elements using sortedness |  | OK |
| H154 | Integer trapezoidal velocity profile that stops at the goal | seq construction by concatenation (ramp up, plateau, ramp down with one repeated speed), front-recursive Sum with an append lemma, a nonlinear peak-loop invariant, a remainder loop instead of / and %, index reasoning across concatenation boundaries |  | OK |

### 23_discrete_event_and_physics_simulation

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H155 | An event-driven single-server queue simulator agrees with Lindley's recursion | discrete-event state machine with an earliest-event-first guard, inductive invariant discovery, relating a simulator to a recursive analytic model |  | OK |
| H156 | Conservative parallel DES (Chandy-Misra-Bryant) never receives a straggler | multi-component state machine with FIFO channels as seqs, invariant across sender and receiver state, safe-time reasoning, Step datatype for Next |  | OK |
| H157 | Rollback netcode: re-simulating after a misprediction reproduces the authoritative state | fold over paired input logs, ring buffer indexed by frame % 8 within a bounded window, a recursive re-simulation function with a correctness lemma, state-machine invariant over predicted vs confirmed inputs |  | OK |
| H158 | In-place Life with two line buffers equals the double-buffered step | in-place array2 update with frame reasoning (rows below i are untouched), line-buffer invariants, opaque cell rule to control resource use, 8-neighbour count from mixed sources (buffers and live rows) |  | OK |
| H159 | The HPP lattice gas conserves mass and momentum exactly | double sums over a 2-D torus, cyclic-shift invariance of a sum, congruence of sums under a per-cell invariant, linearity of Total, function-typed quantity parameter |  | OK |
| H160 | The Abelian sandpile: every stabilization topples the same sites equally often | closed form of a fold (configuration depends only on toppling counts), least-action induction over a legal log, contradiction with stability, prefix legality |  | OK |
| H161 | Sweep-line broad phase over endpoint events is sound and complete | position reasoning in a sorted event permutation, active-set invariant of a sweep fold, interval-interleaving characterization of overlap, tuple normalization |  | OK |


<!-- The coverage table below predates v3: it covers only the 100 problems that existed before it, and its ID ranges (written for the old IDs) were renumbered endpoint by endpoint, so a range may include problems it did not mean. -->
## Coverage of DESIGN.md §8 (Dafny)

| Syllabus item | Problems |
|---|---|
| `method`/`requires`/`ensures` | E001, E002 |
| `if`/`else` | E001, E002 |
| `function` vs `method` | E003 |
| `predicate` | E004 |
| recursive function + `decreases` | E005, E045 (loop), M005 |
| `while` + `invariant` + `decreases` | E006, E022, E039, E045 |
| `for i := 0 to n` (and `downto`) | E007, E044 |
| arrays: `a.Length`, `a[..]`, `forall`, `exists` | E008, E009, E040 |
| `reads a` | E010 |
| `modifies a` + `old(a[..])` | E011, E037, M019 |
| `seq` ops | E012, E023, E035 |
| `set` ops and comprehension | E013, E041, M018 |
| `multiset` | E014, M028, M029, H009 |
| `map` | E015, E041, M082 |
| `assert` | E016, E040 |
| lemma by induction | E017, E030, M001, M031 |
| `calc` | E018, M057 |
| `datatype` + `match` + `.Ctor?` + destructors | E019, E028, E029 |
| `nat` and subset types with `witness` | E020, E021 |
| tuples, multiple returns | E022, M083, H019 |
| generics `<T>` | E023, E028, M031 |
| `forall` statement / `assert forall … by` | E024, M003 |
| `ghost var` | E025, H017, H012 |
| `:|` | E026, E042 |
| `string` as `seq<char>` | E027, M079 |
| shared R04–R13, R15–R18 | M014–M020 |
| classes: fields, `constructor`, `this`, `modifies this`, `fresh` | M042 |
| `Valid()` + `ghost var Repr` (dynamic frames) | M044, H025 |
| `ghost var Contents: seq<T>` abstraction | M044, H025 |
| `opaque function` + `reveal` | M009 |
| `{:trigger}` | M010, H017, H042 |
| lexicographic `decreases` (Ackermann) | M005 |
| mutual recursion | M004 |
| `assert … by { }` | M002, M061 |
| `forall` statement calling a lemma for all elements | M003, M061 |
| generic `List<T>`/`Tree<T>` with lemmas | M031, M032, M034 |
| `trait` + `extends` | M052 |
| `twostate` / `old` in lemmas | M043 |
| failure-compatible `Result` and `:-` | M013 |
| `newtype` with a range | M058 |
| bit-vectors `bv8` | M059 |
| `module`/`import` | M104 |
| `function … by method` | M012 |
| hard: insertion sort (R14), merge sort (R20), Dutch flag (R19) | H009, H010, H008 |
| hard: circular buffer, BST, heap insert, compiler, Kadane | H025–H039 |
| hard (replacements): quicksort, LCS DP | H012, H042 (instead of union-find and KMP) |
