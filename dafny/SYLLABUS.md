# Dafny syllabus

What each problem of the Dafny track introduces, in order. The track has 599 problems: 144 easy, 293 medium and 162 hard, in 23 topics.
It uses Dafny 4.11.0 and no library.

How to read the tables:

- **Order.** Do the easy tour in ID order: it introduces the language step by step. Medium and hard problems are grouped by topic folder.
  You can do the topics in any order; inside a topic, do its warm-ups first, then follow the IDs, which run in teaching order.
  A problem numbered far above its neighbours fits best after the rest of its topic and tier.
- **New constructs.** In the easy tier: what the problem introduces, about one thing each. In the medium and hard tiers: the
  constructs, library names and proof ideas it combines, and sometimes its subject. "Your own" marks a part that you design,
  such as an invariant.
- **R.** The tag of a problem that also exists in the two other languages, such as `R04`. The table of
  [shared problems](../README.md#shared-problems) gives the three IDs.

[`INDEX.md`](INDEX.md) lists the same problems with links, times and tags. [`REFERENCE.md`](REFERENCE.md) explains the syntax by subject,
and [`ANNOTATION_EFFECTS.md`](ANNOTATION_EFFECTS.md) shows what each annotation changes for the verifier.

## How to work through this track

### Short route

A few easy problems lead to the first medium. Pick the row that you like better, and come back for the rest of the tour.

| Route | First useful proof | Then | First medium |
|---|---|---|---|
| Loops (5 to 9 minutes of easy problems) | E001: a method that meets its contract | E006 (first loop) → E008 (loop over an array) | M014, a linear search |
| Lemmas (4 to 8 minutes) | E004: a definition that passes its test lemmas | E016 (a lemma with a hint) → E017 (first induction) | M001, the sum of a concatenation |

### The tour in sessions

Each row is one sitting of at most 25 minutes, by the problems' own estimates. The `/` marks a good place to stop halfway.
Afterwards, answer the question with the files closed, and say what would go wrong with a tempting wrong answer. If you cannot,
open the problem named in the question again. The [answers](#answers) are at the end of this file.

| Session | Problems | What it teaches | Question |
|---|---|---|---|
| 1 | E001–E004 / E005–E007 | contracts, functions, predicates; recursion; first loops and invariants | E006: by how much does `SumTo(7)` exceed `SumTo(6)`? |
| 2 | E008–E010 / E011–E015 | loops over arrays, `reads`, `modifies`, `old`; sequences, sets, multisets, maps | E011: you call `IncrementAll(a)` twice. How does `a[i]` compare with its value before the first call? |
| 3 | E016–E018 / E019–E022 | lemmas, hints, induction, `calc`; datatypes, subset types, several results | E018: write `Pow2(n + n)` using only `Pow2(n)`. |
| 4 | E023–E026 / E027–E030 | generics, `forall` statements, ghost variables, `:\|`; strings, `Option`, lists | E030: what is the length of `Append(Append(a, Cons(0, Nil)), b)`? |
| 5 | E031–E035 / E036–E038 | datatype update, calling lemmas, new arrays, `forall` assignment, comprehensions; `real`, array slices, lambdas | E037: `Blit` copies an array of length 2 into one of length 4, at position 1. Which cells keep their value for certain? |
| 6 | E039–E041 / E042–E045 | richer invariants, equality of sequences, comprehensions; witnesses, loops downwards, `decreases` | E045: can `StripTwos(12)` return the exponent 0? Use only the contract. |
| 7 | E046–E048 / E049–E053 | ghost code, lemmas that return a witness; `opaque`, `reveal`, triggers | E051: change the goal to `Good(9)`. Which term must the proof mention? |
| 8 | E054–E057 / E058–E061 | tuples, two-dimensional arrays, set comprehensions; maps, `break`, `:-`, ghost fields | E059: why can `FirstNeg([0, -2, -3])` not return 2? |
| 9 | E062–E064 / E065–E068 | nested datatypes, function fields, classes; `null`, class invariants, frames, modules | E065: two nodes with values 4 and 9 point to each other. What does `NextVal` return for the node with value 4? |
| 10 | E069–E071 / E072–E074 | refinement, bit vectors, inductive predicates; infinite streams and coinduction | E073: for which `k` does `Inc(From(n)) ==#[k] From(n + 2)` hold? |

- **E018** needs two hints. First prove `Pow2(a + b + c) == Pow2(a + b) * Pow2(c)` as one `calc` step, then split `a + b`.
- **E025** has two goals: `m` is an upper bound, and `m` occurs in the array. Do them one after the other.

### Notes in the topic sections

A topic section can start with a line of advice. "M001 → M011" means: do M001 before M011. Without a topic number, a problem
belongs to the same topic or to the tour. "Pause" names a big step, or a good place to stop inside a long problem. The advice is
optional, since every cheatsheet explains what its problem needs.

## Easy

### Tour (E001–E074)

| ID | Title | New constructs | R |
|---|---|---|---|
| E001 | Absolute value | `method`, `requires`/`ensures`, `if`/`else` | R01 |
| E002 | Max of two | method call `var m := M(..)`; callers see only the contract | R02 |
| E003 | Min as a function | `function`, `if … then … else` expression, function `ensures` |  |
| E004 | Leap year | `predicate`, `%`, test lemma |  |
| E005 | Sum of a range | recursive function, explicit `decreases` |  |
| E006 | Sum 0..n by loop | `while`, `invariant`, `decreases` | R03 |
| E007 | Factorial by for-loop | `for i := lo to hi` |  |
| E008 | All positive | `array<int>`, `a.Length`, `forall i :: …` |  |
| E009 | Adjacent equal pair | `exists i :: …`, negated-exists invariant |  |
| E010 | Array sum | `reads a` for functions over arrays |  |
| E011 | Increment all | `modifies a`, `old(a[i])`, frame invariant |  |
| E012 | Rotate left | `seq`: `\|s\|`, `s[i]`, `s[..k]`, `s[k..]`, `+`, `[x]` |  |
| E013 | Set filter and symmetric difference | `set` ops `+ - *`, `in`, comprehension |  |
| E014 | Swap | `multiset`, parallel assignment |  |
| E015 | Histogram increment | `map`: `k in m`, `m[k]`, `m[k := v]` |  |
| E016 | A square witness | `lemma`, `assert` as a hint/witness |  |
| E017 | Sum of odd numbers | lemma by induction (recursive call), `{:induction false}` |  |
| E018 | Product of powers | `calc` with `{ lemma(); }` hints |  |
| E019 | Shape area | `datatype`, `match`, `.Ctor?`, destructors |  |
| E020 | Positive integers | subset type `type T = x: int \| P witness w`, `nat` |  |
| E021 | Distance on nat | `nat` subtraction trap |  |
| E022 | Division with remainder | multiple returns, `var q, r := M(..)` |  |
| E023 | Generic replace | generics `<T(==)>`, recursion on `s[1..]` |  |
| E024 | All powers positive | `forall` statement, `assert forall … by` |  |
| E025 | Max element value | `ghost var` witness | R05 |
| E026 | Pick from a set | `:\|` (assign such that), set cardinality |  |
| E027 | Uppercase string | `string` = `seq<char>`, char literals, `as int`/`as char` |  |
| E028 | Find with Option | generic `datatype Option<T>`, `Some`/`None` |  |
| E029 | Integer list length | recursive datatype, structural recursion |  |
| E030 | Length of append | structural induction lemma with `match` |  |
| E031 | Move money | datatype update `p.(x := e)` |  |
| E032 | Call a lemma | calling a lemma from a method |  |
| E033 | Array of squares | `new int[n](i => e)`, `fresh` |  |
| E034 | Double in place | aggregate `forall i \| … { a[i] := … }` |  |
| E035 | Integer range | `seq(n, i => e)` comprehension |  |
| E036 | Mean of two | `real`, `as real`, `2.0` |  |
| E037 | Blit | slices of arrays in `ensures`, `old(a[..k])` |  |
| E038 | Compose | function types `int -> int`, lambdas |  |
| E039 | Count digits | "done + remaining" invariant |  |
| E040 | Slice of a slice | seq extensionality `assert s[..i+1][..i] == s[..i]` |  |
| E041 | Set image and map comprehension | `set x \| x in s :: f(x)`, `map k \| k in s :: e` |  |
| E042 | Even plus even | existential elimination `var k :\| P(k)` in a lemma |  |
| E043 | Recursive maximum | recursive function proving its own `ensures`, `var x := e; body` let |  |
| E044 | Horner's rule | `for i := hi downto lo` |  |
| E045 | Strip factors of two | explicit loop `decreases` |  |
| E046 | Ghost predicate vs compiled code | ghost predicate / ghost function, ghost vs compiled contexts (resolution error when compiled code calls ghost), witness assert |  |
| E047 | Ghost parameter as a promise | ghost method parameter (erased at run time, usable in `invariant` and `decreases`) |  |
| E048 | Lemma that returns its witness | lemma with out-parameters (`lemma L(..) returns (k: T)`), binding a lemma result |  |
| E049 | Opaque function | `opaque function`, `reveal F();` statement |  |
| E050 | Reveal inside assert-by | `assert P by { ... }` (proof scoped to one assertion; facts inside do not leak) |  |
| E051 | Explicit trigger | `{:trigger t}` on a quantifier; instantiation happens only when a matching term is present |  |
| E052 | Lexicographic decreases | lexicographic tuple `decreases a, b`, default decreases = parameters in order |  |
| E053 | Multiset multiplicity | multiset multiplicity `m[x]`, multiplicity update `m[x := n]` |  |
| E054 | Split and rotate with a tuple | tuple types and literals `(a, b)`, tuple destructuring `var (a, b) := e;` in statements and in expressions |  |
| E055 | Kleene conjunction | match on a tuple scrutinee `match (a, b)`, wildcard `_` and overlapping cases (first match wins) |  |
| E056 | Multiplication table | `array2<T>`, `new T[m, n]((i, j) => e)`, `Length0`/`Length1`, `t[i, j]` |  |
| E057 | Inversion pairs | set comprehension with two bound variables and a tuple term |  |
| E058 | Disjoint map union | map union `m1 + m2` (right-biased override), disjointness `!!`, `.Keys` |  |
| E059 | First negative with break | `break` in a while loop; after the loop the verifier knows 'guard false or broke' |  |
| E060 | Two digits with :- | failure-compatible datatype (IsFailure/PropagateFailure/Extract), `:-` elision in a function expression |  |
| E061 | Deposit with a ghost history | ghost constructor field in a datatype (erased; compiled code may update but not read it) |  |
| E062 | Leaves of a rose tree | datatype nested through `seq<...>`, mutual recursion across a tree and its forest, default termination via 'element of a seq field is smaller than the datatype' |  |
| E063 | A DFA as a record of functions | function-typed datatype fields, lambdas stored in a datatype, the variance annotation `<!S>` required when S appears left of an arrow, `const` with a datatype value |  |
| E064 | A cell object | `class`, field, `constructor`, `new C(args)`, `modifies this`, `old(field)` |  |
| E065 | Next value or own value | nullable class type `C?` vs non-null `C`, `null`, the 'target object might be null' obligation |  |
| E066 | Class invariant Valid() | `ghost predicate Valid() reads this` class invariant, `reads this` on functions over fields |  |
| E067 | Modify one field only | field-granular frame expressions ``c`f`` in modifies (and reads) |  |
| E068 | Use only what is exported | `module`, `import X = M`, export set `export provides ... reveals ...` (signature-only vs full definition) |  |
| E069 | Refine an abstract max | `abstract module`, bodiless function in an abstract module, `module B refines A`, abstract import `import S : Spec` and its concrete instantiation `import S = Impl` |  |
| E070 | Two bytes into a halfword | bit-vector types `bv8`/`bv16`, `as` conversions between widths and to `int`, `<<`, `>>`, `\|` |  |
| E071 | Even by rules | `least predicate` (inductive definition), `least lemma` (induction on derivations, implicit prefix predicate Ev#[k]) |  |
| E072 | Stream of evens | `codatatype`, corecursive (guarded, non-terminating) function, inductive lemma over an index into a stream |  |
| E073 | Increment equals shift, up to depth k | prefix equality `s ==#[k] t` on codatatypes, k: nat |  |
| E074 | Every element at least m | `greatest predicate` (coinductive definition), `greatest lemma` (coinduction; recursive calls need no decreases) |  |

### Warm-ups (E075–E144)

**Pause:** in E110, write the first two states and check the step between them. Then add the other three.

#### 01_specs_lemmas_proof_engineering

| ID | Title | New constructs | R |
|---|---|---|---|
| E075 | Unfolding depth | limited unfolding of recursive functions on symbolic arguments (fuel), intermediate assert as an unfolding hint |  |
| E076 | Lemma call inside an expression | lemma call as a statement prefix in a function expression (L(x); e), assert ... by inside expressions |  |
| E077 | Hide and reveal statements | hide *; reveal F, G; (statement-level visibility control) |  |

#### 02_arrays_search_sort_partition

| ID | Title | New constructs | R |
|---|---|---|---|
| E078 | Sort three by compare-exchange | a helper method's contract as the unit of verification, conditional parallel-assignment swap, the sorted + permutation spec shape |  |
| E079 | Index of the minimum of a suffix | argmin returning an index, a spec quantified over a suffix range, for-loop invariant 'm is an argmin of [lo, j)' |  |
| E080 | Insertion point by linear scan | two-sided insertion-point spec (no -1 sentinel), loop guard with short-circuit &&, sortedness used at loop exit |  |

#### 03_functional_data_structures

| ID | Title | New constructs | R |
|---|---|---|---|
| E081 | Linear-time in-order flatten | generalizing an accumulator into a helper lemma quantified over every acc |  |
| E082 | Rotate right preserves in-order | nested constructor pattern `case Node(Node(a, x, b), y, c)`, a requires on the tree's shape |  |
| E083 | Local heap order gives a global minimum | structural induction that picks the child containing x, multiset membership |  |
| E084 | Leftist smart constructor | datatype with a cached field checked by an invariant, smart constructor |  |

#### 04_objects_and_dynamic_frames

| ID | Title | New constructs | R |
|---|---|---|---|
| E085 | Fresh cells in a loop | fresh in a loop invariant, new inside a loop, object distinctness |  |
| E086 | The reads clause is the frame | `reads` clause on a function, frame axiom, an `opaque` function (E049) |  |
| E087 | Frames that name a field | field-granular frame expression ``o`f`` in modifies |  |

#### 05_number_theory_and_arithmetic

| ID | Title | New constructs | R |
|---|---|---|---|
| E088 | Common divisors divide linear combinations | divisibility, existential elimination, witness term |  |
| E089 | C-style truncated division | Dafny's Euclidean `/` and `%` (0 <= a % m < m even for a < 0) vs truncation, multiple returns |  |
| E090 | A composite witness | refuting a bounded forall with an instance (`assert 91 % 7 == 0;`), the topic-wide IsPrime predicate |  |

#### 06_graphs_and_dynamic_programming

| ID | Title | New constructs | R |
|---|---|---|---|
| E091 | Adjacency matrix from an edge set | nested seq comprehension, sequence membership, adjacency list |  |
| E092 | A closed set traps every walk | induction on a walk by dropping its last vertex (recursive call on p[..\|p\| - 1]) |  |
| E093 | Weight of an extended walk | induction lemma on a seq (recursive call on p[1..]) plus the seq extensionality step `(p + [v])[1..] == p[1..] + [v]` |  |
| E094 | DP table borders | aggregate `forall i \| ... { T[i, 0] := i; }` statement on an array2 (no loop invariants), old on array2 cells |  |

#### 07_strings_parsing_encodings

| ID | Title | New constructs | R |
|---|---|---|---|
| E095 | Starts with | seq prefix operators `<=` / `<`, refuting a prefix with a differing index |  |
| E096 | Parse one character | Option of a tuple, `.value.0`/`.value.1` projections, the parser contract s == consumed + rest |  |
| E097 | Cancel a common prefix | slice of a concatenation `(a + x)[\|a\|..] == x` as an extensionality hint |  |

#### 08_languages_compilers_automata

| ID | Title | New constructs | R |
|---|---|---|---|
| E098 | Smart constructor for addition | function postconditions over a datatype; .Ctor? discriminators and destructors; a forall over environments in an ensures |  |
| E099 | Evaluation depends only on free variables | structural induction with match and recursive calls whose precondition follows from FV(a) <= FV(e) |  |
| E100 | Running a DFA on a concatenation | lemma by induction on a sequence (recursive call on u[1..]); seq extensionality assert (u + v)[1..] == u[1..] + v |  |

#### 09_refinement_modules_coinduction

| ID | Title | New constructs | R |
|---|---|---|---|
| E101 | Refine an abstract counter | abstract module, refines, bodiless declarations, re-declaring a function with a body (same parameter names) |  |
| E102 | Infinite sets and total maps | iset comprehension, imap comprehension, imap update, iset union/intersection |  |
| E103 | A first infinite stream | codatatype, corecursive (guarded) function, destructors on codatatypes |  |

#### 10_computer_architecture

| ID | Title | New constructs | R |
|---|---|---|---|
| E104 | Register file with hardwired x0 | seq update `s[i := v]`, if-then-else expression, the x0 convention |  |
| E105 | Sign-extend a 12-bit immediate | bv12/bv32 types, widening `as bv32`, `&`/`\|` with hex literals, `as int` gives the unsigned value |  |
| E106 | Little-endian byte lanes | narrowing `as bv8` needs a mask first, shift amount type |  |

#### 11_distributed_protocols

| ID | Title | New constructs | R |
|---|---|---|---|
| E107 | Safe on every behavior | behaviors as `seq<State>`, induction on the prefix b[..\|b\|-1], forall statement calling a lemma |  |
| E108 | Safety is not inductive | existential witness with datatype literals (a counterexample to induction, CTI) |  |
| E109 | Two majorities of three meet | set cardinality (\|a + b\| + \|a * b\| == \|a\| + \|b\| is automatic), calling a given lemma, :\| to produce the witness |  |

#### 12_network_protocols

| ID | Title | New constructs | R |
|---|---|---|---|
| E110 | Three-way handshake trace | state machine, trace, exists witness, datatype literal, set network, network protocols |  |
| E111 | Serial-number comparison is not an order | existential witness by assert of an instance, int `%`-free wrap-around comparison |  |

#### 13_storage_engines_and_indexes

| ID | Title | New constructs | R |
|---|---|---|---|
| E112 | Read through a memtable | map membership `k in m`, datatype discriminator `.Put?` / match, user-defined Option |  |
| E113 | Bloom filter insert | seq update `s[i := v]`, chained updates |  |
| E114 | B+-tree leaf split (copy-up) | seq slices `s[..i]`, `s[i..]`, tuple return |  |

#### 14_transactions_and_recovery

| ID | Title | New constructs | R |
|---|---|---|---|
| E115 | Losers at a crash | set comprehension over seq indices in a compiled function, named function result, ensures with <==> |  |
| E116 | Conflicting operations | predicate over a datatype, discriminators .Read?/.Write?, shared destructors, test lemma |  |
| E117 | Lock grant check | while loop with an iff invariant over a prefix and an early-exit witness, tuple .0/.1 |  |
| E118 | Write skew under snapshot isolation | existential witness, assert to unfold concrete function values |  |

#### 15_security_and_sandboxing

| ID | Title | New constructs | R |
|---|---|---|---|
| E119 | One path resolution step | match on the sandbox's Seg datatype, seq slice `cur[..\|cur\|-1]`, the POSIX '/..' = '/' clamp |  |
| E120 | Adding a rule never removes access | forall statement over set members, `:\|` to extract the witness rule index, `(rules + [r])[i] == rules[i]` | R52 |
| E121 | Join in a diamond security lattice | function with case analysis over a finite datatype; a frozen lemma as the specification |  |

#### 16_trading_systems_and_ledgers

| ID | Title | New constructs | R |
|---|---|---|---|
| E122 | Tick-grid rounding | %, integer division by a const, if/else |  |
| E123 | Pre-trade risk check | predicate over a datatype, test lemmas |  |
| E124 | Order status transition | datatype update o.(f := v), match on events |  |

#### 17_memory_hierarchy

| ID | Title | New constructs | R |
|---|---|---|---|
| E125 | Cache address split | integer `/` and `%` in functions, function postconditions; introduces tag/index/offset |  |
| E126 | Flush one dirty line | map update `m[k := v]` and key removal `m - {k}`; introduces the overlay view used by the write-back problems |  |
| E127 | Earliest legal ACT | optimality postcondition (legal and minimal), max of constraints; introduces cycle-counter timing |  |

#### 18_rdma_and_collectives

| ID | Title | New constructs | R |
|---|---|---|---|
| E128 | Verb gating on a queue pair | datatype update qp.(f := e), set-literal membership on an enum datatype, multiple returns |  |
| E129 | 24-bit PSN classification | const with a hex literal, Euclidean % by a literal constant, function body checked by a frozen lemma |  |
| E130 | Memory region remote access check | set membership in a contract, conjunction of bounds, % 8 alignment |  |

#### 19_gpu_kernels

| ID | Title | New constructs | R |
|---|---|---|---|
| E131 | One synchronous shared-memory phase | seq comprehension with `i requires 0 <= i < n =>` (partial lambda); the topic's synchronous phase semantics |  |
| E132 | Find the race in a warp-synchronous tail | existential witness for a negated forall, membership in a set comprehension, datatype values |  |
| E133 | A guarded launch covers exactly 0..N | forall statement with a witness (b, t) = (i / BLOCK, i % BLOCK) for set-comprehension membership |  |

#### 20_processes_and_scheduling

| ID | Title | New constructs | R |
|---|---|---|---|
| E134 | Process state transitions | match on a tuple `match (s, e)` with a wildcard case; set-of-tuples membership |  |
| E135 | Interrupt-disable nesting counter | datatype update with two fields `i.(depth := i.depth + 1, enabled := false)` in a function body |  |
| E136 | Zombie children of a process | set comprehension over indices with discriminators `.Used?` and `.Zombie?` |  |

#### 21_file_systems

| ID | Title | New constructs | R |
|---|---|---|---|
| E137 | Directory lookup | map membership and lookup guarded by a datatype discriminator (`d in fs && fs[d].Dir?`), Option result; introduces the topic's inode-table model |  |
| E138 | Block bitmap as a set | set comprehension as the abstraction of a bitmap, `modifies` + `old(bm[..])` in a set-valued postcondition |  |
| E139 | Untouched blocks survive a crash | lemma by induction on a write sequence (recursive call on ws[1..]); introduces the topic's frozen crash model (atomic block writes, program order, crash after any prefix) |  |

#### 22_robot_planning_and_supervisory_control

| ID | Title | New constructs | R |
|---|---|---|---|
| E140 | Grid neighbours, 4-connected | set comprehension over a set literal of candidates, function ensures |  |
| E141 | A safe-RL shield | function requires/ensures, if-then-else expression |  |

#### 23_discrete_event_and_physics_simulation

| ID | Title | New constructs | R |
|---|---|---|---|
| E142 | Fixed-timestep accumulator with a spiral-of-death clamp | multiple return values, / and % by a named constant, clamping | R61 |
| E143 | An AABB overlap test is exact | existential postcondition, witness by assert, if-then-else expression |  |
| E144 | A hashed timing wheel fires exactly the due timers and loses none | datatype update, seq update s[k := v], constant modulus |  |

## Medium

### 01_specs_lemmas_proof_engineering

Termination measures, triggers, opaque definitions, calc chains, induction strategy.

**Before you start:** E016, E017, E030 (lemmas and induction). M001 → M006, M011; M005 → M006 → M007; M010 → M011. **Pause:**
before M011, follow one element of a small heap up through its parents. The check compares an element with its parent, not with
its neighbour.

| ID | Title | New constructs | R |
|---|---|---|---|
| M001 | Sum of a concatenation | seq induction, extensionality assert (a + b)[1..] == a[1..] + b, splitting s == s[..k] + s[k..] |  |
| M002 | Assert by | assert P by { L(); }, {:induction false} lemma, loop decreases that relies on a lemma |  |
| M003 | Lemma for every element | forall statement calling a lemma, pair quantifier, induction on the distance by shrinking n |  |
| M004 | Mutual recursion | mutually recursive predicates, mutually recursive lemmas, termination of a mutual recursion group |  |
| M005 | Ackermann | lexicographic decreases m, n on functions and loops, induction that uses a previous lemma at a computed argument |  |
| M006 | McCarthy 91: termination needs the postcondition | decreases on int with an expression measure, intrinsic function postcondition used for termination of nested recursion, intrinsic vs extrinsic spec |  |
| M007 | Right-associating sums: a termination measure | your own measure on a datatype, lexicographic decreases over function calls (Size(e), LeftSize(e)), a proof line inside a function expression to justify the decrease, a lemma with the same custom decreases |  |
| M008 | Calc chain with inequalities | calc with mixed relations (==, >=), induction from a non-zero base, a variables-only nonlinear helper lemma as a calc hint, unfolding the base case |  |
| M009 | Opaque function | opaque, reveal F(), interface lemmas, loop invariant over an opaque predicate |  |
| M010 | Triggers | {:trigger}, multi-triggers, quantifier instantiation by mentioning terms |  |
| M011 | Heap check: matching loops | matching-loop warning, deciding on an explicit {:trigger}, loop invariant over a parent-index quantifier, lemma recursion on (i - 1) / 2 (non-structural decreases), forall statement calling the helper |  |
| M012 | Function by method | function ... by method, loop invariant tying a local to the spec function |  |
| M013 | Result and :- | failure-compatible types, :- (elephant operator), datatype member functions with requires |  |

### 02_arrays_search_sort_partition

Sorts, searches, partitions, array heaps.

**Before you start:** E006, E008, E011 (loops and arrays), E040 (slices), E014 (multisets, for sorting). Do M020 even if you skip
others: problems in twelve other topics refer to it. M020 → M021; E080 → M024, M025; M023 → M024; M029 → M030. **Pause:** in M021,
count and allocate first. Filling the array is a second sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| M014 | Linear search | array, loop, first occurrence | R04 |
| M015 | Is sorted | pair quantifier vs adjacent check, all-pairs invariant on the scanned prefix | R08 |
| M016 | Count occurrences | spec-level count, snoc helper lemma by induction, prefix extensionality | R06 |
| M017 | All distinct | nested for-loops, pair invariants, early exit from both loops |  |
| M018 | Elements to set | set accumulation, set comprehension over indices, cardinality bound |  |
| M019 | Reverse in place | two-index loop, old(a[k]) in invariants, swap, three-zone invariant | R07 |
| M020 | Prefix sums | new array + fresh, running-total invariant, slice extensionality step | R18 |
| M021 | Filter into a fresh array | two passes, new array of computed size, prefix-count lemma \|Pos(s[..i])\| <= \|Pos(s)\| |  |
| M022 | Matrix transpose | array2, Length0/Length1, nested loops, in-place 2-D swap with a done/untouched cell invariant |  |
| M023 | Binary search | sorted precondition, half-open window [lo, hi), midpoint, discard-a-half invariant | R09 |
| M024 | Lower bound within a probe budget | query-complexity model via a probe oracle with hidden state (module export sets), ghost snapshot of the oracle contents, halving invariant (hi - lo) * Pow2(probes) <= n, nonlinear helper lemma |  |
| M025 | Equal range and multiplicity | multiset multiplicity m[x], upper bound as LowerBound(key + 1) on integers, three-way split a[..] == a[..lo] + a[lo..hi] + a[hi..], constant-run multiplicity lemma by induction, ordering of two call results |  |
| M026 | Two-sum on a sorted array | two pointers moving inward, pair-elimination invariant, several out-parameters |  |
| M027 | Dedup a sorted sequence | strictly increasing output, element-set equality invariant, last-element relation | R16 |
| M028 | Merge two sorted sequences | two-pointer merge, multiset + sortedness invariants, 'c below the next heads' invariant | R15 |
| M029 | Partition evens first | in-place swaps, two growing zones, multiset invariant |  |
| M030 | Selection sort | sorted prefix + cross-partition invariant (forall p, q :: 0 <= p < i <= q < a.Length ==> a[p] <= a[q]), calling a contract-specified helper inside a loop, a swap preserves the multiset automatically |  |

### 03_functional_data_structures

Functional heaps, balanced trees, tries, persistent vectors.

**Before you start:** E019, E029, E030 (datatypes, lists, induction) and E081–E084. M035 → M040.

| ID | Title | New constructs | R |
|---|---|---|---|
| M031 | Generic list append | generic datatype, two type parameters, higher-order function parameter, structural induction with match |  |
| M032 | List reverse involution | helper-lemma discovery, induction on the first list, calc (optional) |  |
| M033 | Map and filter | higher-order functions on seq, seq comprehension, extensionality `(a + b)[1..] == a[1..] + b` |  |
| M034 | Tree mirror | generic tree, structural induction on two children, a reverse-of-concatenation seq helper lemma |  |
| M035 | Rose trees: size, flatten and map | nested datatype through seq, mutually recursive lemmas with lexicographic decreases tuples, seq slice extensionality |  |
| M036 | Balanced BST from a sorted sequence | recursion on slices s[..m] and s[m+1..], helper lemmas Contents(t) == set of Inorder(t) and Size(t) == \|Inorder(t)\|, sortedness of slices |  |
| M037 | BST as a finite map | map-valued abstraction, map union `+` and update `m[k := v]`, map extensionality, Option result, domain lemma `Model(t).Keys == Keys(t)` called inside function bodies |  |
| M038 | Persistent vector on a perfect tree | seq model of a tree, index arithmetic against Pow2(d - 1), a length lemma called inside a function body, seq update over concatenation |  |
| M039 | Segment tree: range-sum query | cached aggregate checked by an invariant, range decomposition (left part, right part, or both), Sum over a concatenation lemma, slice-of-concatenation identities, factoring a proof into lemmas to stay under the resource limit |  |
| M040 | Braun tree as a flexible array | size-balance invariant, interleaving seq model, index lemmas Interleave(a, b)[2j] == a[j] and [2j + 1] == b[j], length lemma \|ToSeq(t)\| == Size(t) |  |
| M041 | Trie with a Contents set | datatype nested through a map, set comprehension, map update, assign such that, set extensionality, lemma call in a function body |  |

### 04_objects_and_dynamic_frames

Classes, `Valid()`/`Repr`, linked structures, iterators, a mark phase.

**Before you start:** E011 (`modifies`, `old`), E064–E067 (classes and frames). M044 → M045 → most of the topic: the pair
`Valid()` and `Repr` comes back everywhere. M048 → M049; M052 → M053.

| ID | Title | New constructs | R |
|---|---|---|---|
| M042 | Counter class | class, fields, constructor, this, modifies this, modifies a, b, old on fields, fresh, aliasing |  |
| M043 | Two-state lemma | twostate lemma, old in lemmas, seq update s[i := v], helper induction lemma |  |
| M044 | Growable stack | Valid(), ghost Repr, ghost Contents, fresh(Repr - old(Repr)), copying into a fresh array |  |
| M045 | Snapshot keeps its own frame | fresh(s.Repr) for a returned object, client-side disjointness, writing fields of a freshly allocated object |  |
| M046 | Array-backed set with autocontracts | {:autocontracts} (what it generates: Repr, requires/ensures Valid(), modifies Repr, fresh(Repr - old(Repr)), Repr update after a field swap), set comprehension over an array prefix, your own Valid |  |
| M047 | Grow-and-shrink vector: amortized copy cost | ghost cost instrumentation tied to reallocation by a two-state ensures, potential-function invariant, Valid composed of your own conjunct |  |
| M048 | Linked nodes with a recursive Valid | nullable class types, recursive Valid with decreases Repr, recursive method with decreases Repr, updating ghost state after a recursive call |  |
| M049 | Iterator over a linked list | an object whose Valid reads another object's Repr, ghost const field, modifies this only, client loop with invariants on another object's ghost state, old@label |  |
| M050 | Node pool: ownership transfer | moving objects into and out of Repr, fresh-or-previously-owned postconditions, set extensionality on owned sets |  |
| M051 | Subject and observers | invariant spanning objects the class does not own, modifies a ghost set of objects, loop over a seq with distinctness and a loop modifies clause, frame of an unrelated invariant |  |
| M052 | Shapes trait | trait, extends, override specs, dynamic dispatch, upcast with as |  |
| M053 | Composite accumulator through a trait | dynamic frames through a trait interface, Valid of children by dynamic dispatch, decreases Repr, 1, compositional Repr with disjointness |  |

### 05_number_theory_and_arithmetic

Euclid, CRT, primes, Montgomery reduction, bignums, bit tricks.

**Before you start:** E006, E022 (division with remainder), E088–E090. M060 → M063–M067: its three facts about division are given
there. **Pause:** in M056, trace base 3 and exponent 5 by hand, and look for a product that never changes. In M060, stop after
`DivModUnique`; the other two lemmas follow from it.

| ID | Title | New constructs | R |
|---|---|---|---|
| M054 | Fibonacci | two-variable invariant x == Fib(i) && y == Fib(i + 1), simultaneous assignment, for loop | R10 |
| M055 | Integer square root | nonlinear guard `(r + 1) * (r + 1) <= n`, invariant `r * r <= n`, guessed decreases | R12 |
| M056 | Fast exponentiation | accumulator invariant, helper lemma by induction, parity case split, nat subtraction trap | R11 |
| M057 | Sum of cubes | nonlinear induction, calc with lemma hints, a helper lemma (Gauss) |  |
| M058 | Byte newtype | newtype with a range, `as int` / `as u8` conversions, range checks as verification errors (no wrap-around), a saturation invariant over a prefix sum |  |
| M059 | Bit tricks | bv8, & \| ^ ! << >>, two's-complement negation `x & -x`, `x & (x - 1)` |  |
| M060 | Euclidean division is unique (mod toolkit) | case split on the quotient difference, a monotonicity helper `d * m >= m`, calling DivModUnique with chosen q and r, a decomposition assert |  |
| M061 | GCD by Euclid | invariant quantified over all divisors, a % step lemma, forall statement calling the lemma, witness repacking | R13 |
| M062 | Extended Euclid (Bezout coefficients) | recursive method, multiple out-parameters, Bezout certificate, GIVEN lemma, forall statement |  |
| M063 | Modular inverse | calling a specified method (ExtGcd), an Option result, the 'None implies no inverse exists' forall, a 'g >= 2 divides a and m, so it divides 1' contradiction lemma, normalizing x % m |  |
| M064 | Chinese remainder: construct the solution | the CRT combination formula x = (a\*n\*v + b\*m\*u) % (m\*n), rewriting with the certificate (n\*v == 1 - m\*u), ModAddMul with chosen multipliers, regrouping asserts |  |
| M065 | Euclid's lemma and CRT uniqueness | Bezout certificate, witness terms, quotient witness, regrouping assert, helper lemma |  |
| M066 | Trial division up to sqrt(n) | cofactor argument (n == j\*k, j < k, j\*j <= n), a monotone-product helper lemma, forall statement with a contradiction, a loop with the nonlinear guard `d * d <= n`, bridging 'no divisor below d and d*d > n' to the d-free premise |  |
| M067 | Short division of a bignum | bignum, big-endian digits, quotient digit bound, nonlinear helper lemma, seq append, GIVEN MulLe |  |

### 06_graphs_and_dynamic_programming

Reachability, BFS, Dijkstra, union-find, topological order, DP tables.

**Before you start:** E024, E026, E035 and E091–E094. E092 → M070–M074; M068 → M070, M073. **Pause:** before M068, reverse a small
graph by hand that has a loop and a repeated edge. In M072, prove the facts about the set of values first and use the walk last.
In M078, prove the lemma that adds one item before the loop.

| ID | Title | New constructs | R |
|---|---|---|---|
| M068 | Transpose a graph | seq-of-seq construction `seq(n, _ => [])`, nested update `h[v := h[v] + [u]]`, nested for loops with membership invariants over a prefix `g[u][..i]` |  |
| M069 | Reachability | least predicate, least lemma (induction on derivations), building derivations by recursion |  |
| M070 | Shortest-path certificate | walk induction on a prefix (lower bound), a lemma with an out-parameter that builds a walk by recursion on `decreases dist[v]`, `:\|` to pick the tight predecessor |  |
| M071 | Simple walks suffice | strong induction on \|p\| through a lemma out-parameter (`decreases \|p\|`), `:\|` on a negated universal (`var i, j :\| 0 <= i < j < \|p\| && p[i] == p[j]`), cutting `p[..i] + p[j..]` |  |
| M072 | Long walks repeat a vertex | set cardinality `\|S\|` with a recursive element-set function, a CardBelow induction (\|S\| <= n when S lies below n), a distinctness-implies-cardinality lemma, proof by contradiction on Distinct(p) |  |
| M073 | Topological order check | inverse-position array `pos[order[i]] := i` with its invariant (suggested), nested loop over adjacency lists, a potential function along a walk (position strictly increases), ghost index lookup `var k :\| 0 <= k < n && order[k] == v` |  |
| M074 | Critical path in a task DAG | DP over a DAG in topological order, inner max loop over predecessors carrying a ghost witness chain, a ghost seq of witnesses W, the seq extensionality step `w[..\|w\| - 1] == W[u]`, a walk-induction upper-bound lemma, `{:trigger}` on the pair invariant |  |
| M075 | Quick-find union | partition-join spec with old, a relabelling loop with a single 'processed prefix vs untouched suffix' invariant, snapshotting values before a loop |  |
| M076 | Memoized grid paths | top-down memoization: a map invariant threaded through recursive method calls, map update `m[k := v]`, method recursion with decreases, early return on a memo hit |  |
| M077 | Coin change ways, in place | in-place 1-D rolling DP: a two-generation invariant (the prefix holds generation i+1, the suffix still holds generation i), reading an already-updated cell T[x - c], a banned keyword |  |
| M078 | Subset sum | boolean DP that decides an existential spec, a row-by-row table as `seq<bool>` built with `seq(n, s requires ... => ...)`, a two-direction step lemma (`:\|` elimination on the last bit, witness extension `m + [b]` with `(m + [b])[..i] == m`) |  |

### 07_strings_parsing_encodings

Text and byte codecs, parsers and printers, string search, UTF-8, base64, LEB128, LZ77, BPE.

**Before you start:** E012, E027, E040 (sequences, strings, slices), E028 (`Option`). E095, E097 → M087; E096 → M086, M088, M089;
M080 → M085 → M086. **Pause:** before M079, pair up the positions of a five-letter word. What is left to compare when the two ends
meet?

| ID | Title | New constructs | R |
|---|---|---|---|
| M079 | Palindrome check | two pointers on a string, mirror-index invariant j == \|s\| - 1 - i | R17 |
| M080 | Lexicographic order on strings | char `<`, induction over three strings at once, a common-prefix loop invariant s[..i] == t[..i], a 'drop the common prefix' helper lemma |  |
| M081 | Split on a separator | `seq<string>`, `!in` on a string, the invariant 'closed fields + current field' (Join(parts + [cur], sep) == s[..i]) |  |
| M082 | Word frequency | `map<string, nat>` update and membership, a spec count, the 'absent keys have count 0' invariant |  |
| M083 | Run-length encoding | tuples, a decode spec, an append-at-the-back helper lemma for Decode | R23 |
| M084 | Binary round trip | `seq<bool>`, div/mod induction, canonical forms |  |
| M085 | Hex encoding round trip | byte newtype and the `as byte` range obligation, nibble arithmetic (/ 16 and % 16), a two-direction round trip by induction in steps of 2 chars |  |
| M086 | UTF-8: the decoder accepts only shortest forms | RFC 3629 byte table as range tests, a per-length case split, a quotient helper lemma with a literal divisor, `cp / 4096 == cp / 64 / 64` steps, a slice-to-literal assert | R30 |
| M087 | Prefix-free codes decode uniquely | the prefix operator on `seq<bool>`, 'two prefixes of one sequence are comparable', cancelling a common prefix, induction on a message |  |
| M088 | Quoted string literals | escaping, a scanner with an escape state, a completeness + soundness pair for a prefix parser, generalising over the rest |  |
| M089 | Parse what you print | recursive-descent parser, termination by a function postcondition, structural induction, generalised rest, seq regrouping |  |
| M090 | Borders of a string | prefix/suffix slice equalities, a downward search with a 'nothing longer works' invariant, termination at the trivial border 0, slice-of-slice extensionality |  |
| M287 | LEB128 varint round trip | recursive decoder over a variable-length prefix, nested Option/tuple match, checked narrowing from int to a u64 newtype, induction on x / 128 with an arbitrary rest, induction on s[1..], one extensionality step per direction | R31 |
| M288 | One BPE merge pass | remaining-work loop invariant (`r + ApplyMerge(ids[i..], …) == ApplyMerge(ids, …)`), a loop that steps by 1 or 2, an append lemma for a fold that peels the back, induction that follows a two-element-pattern recursion | R32 |

### 08_languages_compilers_automata

Type checkers, interpreters, static analyses, compilers, automata, CYK.

**Before you start:** E019 (datatypes) and E098–E100. M091 → M092–M096, M099, M100; E099 → M097 → M098; E100 → M102, M103.
**Pause:** M091 is a big step after the warm-ups. Find an expression in which folding the children creates a new operation on two
constants.

| ID | Title | New constructs | R |
|---|---|---|---|
| M091 | Constant folding | smart constructors (MkAdd/MkMul) with their own ensures; structural induction; a syntactic normal-form postcondition alongside a semantic one |  |
| M092 | Small steps reach the big-step value | multi-step relation; congruence lemmas (Steps(a, a2, n) ==> Steps(Add(a, b), Add(a2, b), n)); transitivity of Steps; building an existential witness by adding step counts |  |
| M093 | Type checker: sound and complete, well-typed never errs | decision procedure against a declarative relation (both directions); existential elimination with :\| over a finite type; type soundness by structural induction |  |
| M094 | Sign analysis: sound and best | abstract interpretation (concretization, best abstract transformer); instantiating a hypothesis quantifier with chosen concrete witnesses; case analysis over a finite datatype; structural induction |  |
| M095 | Peephole optimization is a refinement, not an equivalence | Option semantics, refinement, smart constructors, decreases, sequence extensionality, existential witness |  |
| M096 | More fuel never changes a result | lexicographic `decreases fuel, c` on a lemma; induction on a fuel-indexed interpreter; extracting the intermediate state of Seq with .value |  |
| M097 | Liveness analysis is sound | two-run relational property; the EvalAgree helper (from the warm-up); a Get/Upd frame lemma; a forall statement that re-establishes Agree after an update |  |
| M098 | Dead-code elimination | a program transformation proved by a simulation relation between two different programs; generalizing to two states that agree on Live(DCE(code, out), out); a syntactic optimality postcondition |  |
| M099 | Maximal-munch lexer | recursive function consuming a maximal prefix; a lemma about the first token of the recursive result; Flatten over concatenation; the longest-match rule for two-character operators |  |
| M100 | Is a regular expression empty? | decision procedure for a language property; a universal claim over all splits proved with a forall statement; constructing a witness word (concatenation for Cat, [] for Star) with slice equalities |  |
| M101 | Design a DFA for multiples of three | designing a finite automaton for a frozen language; strengthening the claim to a state invariant (Run(0, w) == Value(w) % 3); a snoc lemma Run(q, w + [b]) == Delta(Run(q, w), b) to reconcile the recursion directions; a small modular step lemma |  |
| M102 | Product construction: intersection and union | tuple state types; lambdas in datatype fields; generalizing a lemma from the start state to an arbitrary state pair; generic lemmas |  |
| M103 | Subset construction | set comprehension over two bound variables; the generalized lemma q2 in DRun(n, Q, w) <==> exists q :: q in Q && Path(n, q, w, q2); :\| witness extraction in both directions |  |

### 09_refinement_modules_coinduction

Abstract modules and `refines`, export sets, codatatypes, co-lemmas, bisimulation.

**Before you start:** for modules, E068, E069, E101; for streams, E072–E074, E103. M104 → M105 → M106, M110; E101 → M106,
M108–M111; E103 → M112 → M114, M115, M116.

| ID | Title | New constructs | R |
|---|---|---|---|
| M104 | Modules | module, export provides, import opened, import alias, qualified names |  |
| M105 | Opaque handles with named export sets | named export sets, provides vs reveals on a datatype (opaque type), import ``A`E``, lemma calls through an opaque interface |  |
| M106 | A timer over a replaceable clock | replaceable module, replaces, contracts inherited by the replacement, loop decreases through an abstract contract, bv8 to nat conversion |  |
| M107 | Functional queue | abstraction function, data invariant, datatype update, lemma call inside a function body |  |
| M108 | Association list refines a map spec | abstract module with an abstraction function, refines, recursive helper functions over the concrete type, map cardinality lemma |  |
| M109 | Descriptor ring with free-running indices | const refinement, total abstraction function (no added requires), seq comprehension with a requires lambda, modular slot indexing |  |
| M110 | A sharding functor over any map implementation | abstract import inside a refining module (module parameter), refines, finite map comprehension over a union of key sets, shared types via an imported module, functor instantiation and nesting |  |
| M111 | Sparse memory refines total memory | imap comprehension and update, map minus / filtered map comprehension, canonical representation, pointwise extensionality |  |
| M112 | Watermarks are monotone | greatest predicate, greatest lemma, corecursive lemma call, generalizing the coinduction hypothesis, codatatype equality by co-lemma |  |
| M113 | Stream equality from finite observations | prefix equality ==#[k] with nat k, (forall k: nat :: s ==#[k] t) implies s == t, induction on k with decreases k, codatatype equality without ORDINAL |  |
| M114 | Byte streams that may or may not close | codatatype with a base constructor, greatest predicate as 'infinite', induction for the finite part vs coinduction for the infinite part, codatatype equality from a co-lemma |  |
| M115 | Railroad crossing: safe forever | greatest predicate over a non-coinductive state, coinduction principle (invariant implies gfp), inductive strengthening |  |
| M116 | Gray-code counter matches a binary counter | equivalence of two machines as stream equality, simulation relation as a co-lemma precondition, greatest predicate on output traces, bv3 bit operations |  |

### 10_computer_architecture

Adders, ISA interpreter, pipelines, register renaming, MSI/MESI, TSO store buffers, SIMT stack.

**Before you start:** E070 (bit vectors) and E104–E106. M117 → M119, M125; M123 → M125, M126; M124 → M125. **Pause:** before M117,
subtract 1 from the signed byte −128 by hand. Which flags show that the sign of the result is wrong? In M119, do one instruction
format in both directions first.

| ID | Title | New constructs | R |
|---|---|---|---|
| M117 | ALU subtract flags and signed branches | bv8 xor/and/shift, ghost spec functions vs compiled code, unsigned vs signed order on bitvectors |  |
| M118 | Ripple-carry adder equals + | structural induction on `seq<bool>`, full-adder case lemma, seq slice extensionality | R33 |
| M119 | Instruction decode round trip | bit-field extraction with shift/mask, datatype construction from fields, splitting bitvector proofs into per-opcode lemmas |  |
| M120 | ISA invariants: x0, PC alignment, traps | match over an instruction datatype, modular-arithmetic helper lemma, induction over a step count |  |
| M121 | Three-stage pipeline with a bypass | Burch-Dill flushing abstraction, commuting diagram, bypass design, Option latches, induction over cycles | R37 |
| M122 | Register renaming and the free list | invariant design with injectivity, set difference/union, set cardinality, abstraction function to the ISA register file |  |
| M123 | MSI coherence: single writer, many readers | inductive invariant strengthening (SWMR + data-value invariant), enum datatype states, ghost history variable |  |
| M124 | MESI without a ghost history | refinement mapping instead of a ghost variable, seq comprehension for broadcast state changes, silent transitions |  |
| M125 | Store buffering: SC forbids, TSO allows | invariant over an interleaving semantics, existential witness by an explicit event trace, recursive function unfolding (fuel) |  |
| M126 | SIMT reconvergence stack | strengthening a non-inductive safety property (laminar family), set operations on lane masks, seq concatenation reasoning |  |
| M289 | A write-back cache refines memory | abstraction function computed from the state, controller functions checked by frozen refinement lemmas, index/tag address arithmetic (the victim's address is tag * LINES + Idx(a), not a), datatype and seq updates, building a concrete counterexample state | R36 |

### 11_distributed_protocols

State machines: lock server, leader election, 2PC, Paxos, Raft-lite, chain replication, CRDTs, snapshots.

**Before you start:** E042 (`:|`), E031 (datatype update) and E107–E109. M127 → everything except M135: it shows how an invariant
is stated and proved. E071 → M132; E109 → M135; E109 → M136 → M137. **Pause:** in M128, leave the counterexample
`SetChannelUnsafe` for a second sitting. Before M131, send one identifier once around the ring by hand.

| ID | Title | New constructs | R |
|---|---|---|---|
| M127 | Epoch lock server | state machine, set network, inductive invariant, exists witness, assign such that, case split on Next |  |
| M128 | The channel model decides safety | multiset channel, counting function + point-update lemma by induction, behavior witness |  |
| M129 | Lock server refines one lock | abstraction function with let-such-that :\|, stuttering refinement, existential spec-step witness |  |
| M130 | Two-phase commit | invariant over map + set network, per-step lemmas, `Option<Decision>` case analysis | R43 |
| M131 | Chang-Roberts on a 3-ring | invariant with a ring 'between' relation, per-step lemmas, witness via :\| (the message's owner), distinctness of ids |  |
| M132 | Lamport clocks respect happens-before | ghost history variable (event log), least predicate + least lemma, max update |  |
| M133 | G-counter replicas never overcount | CRDT state machine with a snapshot network, pointwise order invariant, Sum monotonicity by induction |  |
| M134 | OR-set: unique tags and add-wins | ghost op history, abstraction state == Eval(ops) over set comprehensions, freshness invariant for tags, set-comprehension membership witness | R44 |
| M135 | Quorums intersect for any n | induction over sets with :\| element removal, set extensionality (Range(n) == Range(n-1) + {n-1}), union/intersection cardinality | R42 |
| M136 | Raft-lite election safety | invariant with an existential quorum witness, named predicate Elected(s, q, c, t), quorum intersection, carrying a witness across a step |  |
| M137 | Quorum reads see completed writes | ghost real-time snapshot (read floor), recorded quorum in a ghost map, quorum intersection with a max over replies, named quorum predicates |  |

### 12_network_protocols

Alternating bit, Go-Back-N, selective repeat, TCP handshake and close, routing, NAT, DHCP.

**Before you start:** E107 (topic 11: safety on every run), E110, E111. Do M138 first. E110 → M140, M146.

| ID | Title | New constructs | R |
|---|---|---|---|
| M138 | AS-path loop detection keeps BGP routes simple | inductive invariant triple, strengthening Safety with a quantified in-flight message conjunct |  |
| M139 | TCP connection FSM keeps its history straight | transition function by `match (state, event)`, fold over `seq<Ev>`, generalized helper lemma (strengthened induction hypothesis) with a recursive call, per-state fact table |  |
| M140 | Alternating bit fails over a reordering network | choosing a bad schedule, counterexample trace, witness asserts for message-parameterized steps, refuting a seq prefix with a concrete index |  |
| M141 | QUIC packet-number decoding | int `%` with a constant modulus, case analysis on window edges, optimality (closest-candidate) postcondition, the boundary cases at 0 and 2^62 |  |
| M142 | Selective-repeat receive ring | datatype, ring buffer, modular index, while loop, loop invariant, loop measure, helper lemma |  |
| M143 | Incremental credits are conserved | frozen conservation invariant, spec function Sum over a channel's contents, Sum-of-append induction lemma (your helper), `:\|` to name the step parameter | R47 |
| M144 | Token bucket output obeys its arrival curve | generalized induction lemma carrying the token state (`SumOut(i, j) + tok(j) <= tok(i) + R * (j - i)`), recursive spec functions over tick indices, `{:induction false}` | R46 |
| M145 | Distance-vector routing stays loop-free (4 nodes) | unfolding a recursive Hop function, forall statement, using strict decrease of d along next hops on a small instance |  |
| M146 | RIP counts to infinity through a routing loop | counterexample trace built by a while loop, IsTrace loop invariant over a growing seq, witness asserts per appended step, decreases on a counting metric, state-dependent cost table |  |
| M147 | IP fragment reassembly | method, map update in a loop, datatype update, Option, building a seq in a loop, search loop, first-missing postcondition, RFC 791 fragmentation |  |
| M148 | NAPT mapping table stays a bijection | two-map inverse invariant, search loop with an 'all ports below the cursor are used' invariant, Option result, map update preserving injectivity |  |

### 13_storage_engines_and_indexes

Slotted pages, hash index, Bloom filter, B+-tree, LSM, buffer pool, joins, aggregation.

**Before you start:** E015 (maps), E112–E114. M149 → M150; E113 → M153; E114 → M154; E112 → M155, M156. **Pause:** before M149,
draw a slot directory with a dead entry between two live ones. Before M158, join by hand two rows with the same key.

| ID | Title | New constructs | R |
|---|---|---|---|
| M149 | Slotted page insert | datatype record update, seq slice assembly `data[..s] + rec + data[free..]`, slice-equality reasoning, pairwise-disjoint invariant |  |
| M150 | Slotted page compaction keeps RowIds stable | building a fresh page by prepending records, ghost sum over a seq with a prefix/monotonicity lemma, invariant relating processed slots to offsets measured from the end, the slot-indirection lesson |  |
| M151 | Range scan on a sorted secondary index | calling a contract-only method, existential ensures with witnesses, coverage argument with `r in idx` and `:\|` to get the position, slice indexing `idx[b..e][p-b]` |  |
| M152 | Hash index refines `map<K, set<RowId>>` | nested set comprehension as abstraction function, bucket invariant, pointwise map refinement, set-of-seq accumulation, 'only one bucket matters' lemma |  |
| M153 | Bloom filter: exact bits, no false negatives | array initializer, nested loops, exists in an invariant, accumulator loop, assign such that, witnesses, forall statement, seq comprehension, Bloom filter | R41 |
| M154 | B+-tree search (fan-out 3) refines a sorted map | datatypes, match, structural recursion, induction lemma, map union, B+-tree, storage engines | R40 |
| M155 | LSM read path: newest run wins | loop running opposite to the spec's fold, 'k absent from runs[..i]' invariant, induction lemma: absent from the newer runs ==> Logical(runs) agrees with Logical(runs[i..]) at k, tombstone case |  |
| M156 | LSM merge of two sorted runs with shadowing | two-pointer merge with an equal-key case, strict sortedness invariant 'every out key < both heads', append-then-Find lemma, 'key below head is absent' lemma from sortedness |  |
| M157 | Buffer pool: page table and frames stay in sync | your own data invariant over two redundant indexes (page table and frame array), state-machine steps as functions, abstraction function through the page table, map extensionality |  |
| M158 | Nested-loop join computes Join in nested-loop order | datatypes, tuples, nested loops, lemma, induction, sequence append, extensionality, relational join, query processing |  |
| M159 | Hash join: build on S, probe with R | `map<int, seq<int>>` build-phase invariant (ht lookup == PayloadsOf(S[..i], k), absent means empty), lemma Matches(r, S) == Pair(r, PayloadsOf(S, r.0)), probe-phase invariant |  |
| M160 | Two-phase GROUP BY with AVG partials | seq induction on the right operand, map extensionality over a key union, induction over a seq of partitions, existential counterexample lemma |  |

### 14_transactions_and_recovery

Precedence graphs, strict 2PL, timestamp ordering, optimistic control, MVCC, WAL, ARIES-lite.

**Before you start:** E015 (maps), E041 (comprehensions), E115–E118. M161 → M162, M163, M170; E117 → M164; M127 (topic 11) → M169.
**Pause:** before M161, take a history with two conflicts between the same two transactions. What does the second one add? In
M164, first treat the keys that do not change.

| ID | Title | New constructs | R |
|---|---|---|---|
| M161 | Build the precedence graph | nested while loops, set-accumulation invariant over a pair comprehension, set extensionality assert between loop levels |  |
| M162 | Swapping non-conflicting neighbours | ReadsOf composition lemma over p + q (state-passing), seq slicing/extensionality, case analysis on R/W pairs |  |
| M163 | A two-cycle rules out conflict serializability | datatypes, tuples, set comprehension, assign such that, set equality, proof by contradiction, literals, precedence graph, conflict serializability |  |
| M164 | Strict 2PL lock table | map update and filtered map comprehension, data-invariant predicate, ensures stated through an observer function, witness `:\|` for a non-empty set difference |  |
| M165 | Strict 2PL prevents dirty reads | your own inductive invariant, state-machine step case split, reasoning through a map comprehension in Commit |  |
| M166 | Wait-die has no deadlock cycle | induction on path length via p[1..], strengthening the goal to ts[p[0]] < ts[p[\|p\|-1]], invariant preservation over set update |  |
| M167 | Snapshot read visibility | backward while loop with a 'suffix is invisible' invariant, Option discrimination, max-witness spec |  |
| M168 | First-committer-wins commit | `var k :\| k in rem` set iteration with decreases \|rem\|, sorted-chain lemma (last version has the max cts), map comprehension for the append |  |
| M169 | Log before page | your own inductive invariant, seq prefix reasoning across truncation, crash as an ordinary step |  |
| M170 | Redo-only recovery (no-steal) | two sequential loops, set-building invariant `C == CommittedSet(L[..i])`, prefix-fold invariant with L[..i+1][..i] == L[..i] extensionality |  |
| M171 | Crash during redo: pageLSN makes redo idempotent | generalized per-page induction lemmas (decreases \|L\| - i and decreases m), forall statement + `var m :\|` lifting a per-page lemma to a map comprehension |  |

### 15_security_and_sandboxing

Path resolution, Landlock rules, rollback log, bytecode verifier, taint and noninterference, oblivious access.

**Before you start:** E012, E027 and E119–E121. M172 → M173, M174, M178–M181; E120 → M175, M176; E121 → M181; M180 → M183; M032
(topic 03) → M177. The slices come from M020 (topic 02). **Pause:** before M172, normalize a path that starts with two `..` by
hand, and write down the result after each part.

| ID | Title | New constructs | R |
|---|---|---|---|
| M172 | Canonicalize a raw path | 'done + remaining' invariant `Resolve(r, Parse(raw)[i..]) == Resolve([], Parse(raw))`, seq extensionality `Parse(raw)[i..][1..] == Parse(raw)[i+1..]`, string equality tests |  |
| M173 | A chroot jail is a virtual root | generalized induction lemma (root + c for an arbitrary c), seq slice algebra `(root + c)[..\|root + c\|-1] == root + c[..\|c\|-1]`, `decreases \|p\|` | R50 |
| M174 | RESOLVE_BENEATH checker | running-depth loop with a prefix-quantified invariant, snoc lemma `Depth(q + [s]) == Depth(q) + D(s)` (needed because Depth recurses from the front), `p[..i+1] == p[..i] + [p[i]]` |  |
| M175 | Landlock layer check | set accumulation invariant `g == Granted(l.rules[..i], path)` over a set comprehension, `for` loop, seq prefix test, final slice `l.rules[..\|l.rules\|] == l.rules` |  |
| M176 | Stacked Landlock layers only restrict | characterization lemma `Allows(ls) <==> forall l :: l in ls ==> LayerAllows(l)` by induction, multiset membership `l in a <==> l in multiset(a)`, reuse of one lemma for two theorems | R52 |
| M177 | Undo log restores the file tree | map update/removal and map extensionality, a 'rollback of a cons' lemma `Rollback(s, [u] + rest) == ApplyUndo(Rollback(s, rest), u)` that bridges front-recursive Run and back-recursive Rollback, induction on ops |  |
| M178 | Stack-map bytecode checker | loop with early exit and a forall invariant over the checked pcs, a diagnostic witness output with a minimality clause, a match-heavy predicate used as the spec |  |
| M179 | Dynamic taint tracking is sound | two-run (relational) induction, a generalized agreement invariant (equal taints, equal out and ok, equal values on untainted registers), datatype update `s.(val := ..., taint := ...)` |  |
| M180 | CHERI capabilities cannot be forged | machine-state invariant over registers AND memory (generalizing from the initial state), induction over the program, record update on nested datatypes |  |
| M181 | Bell-LaPadula reference monitor | local checks with bounded quantifiers `forall t \| t in b && t.0 == s && t.2 == W :: ...`, a `:\|` witness to show that a refused request really was insecure, induction over request sequences |  |
| M182 | Oblivious table lookup | ghost trace invariant `m.Trace() == t0 + Scan(i)`, value-capture invariant `i > secret ==> v == m.Cells()[secret]`, `modifies m`, `old(...)` on a ghost function, seq comprehension snoc step, a no-early-exit accumulator for constant-time compare | R54 |
| M183 | TOCTOU: check the fd, not the path | the three obligations over a frozen Inv, induction on the schedule, a concrete counterexample existential with step-by-step asserts |  |

### 16_trading_systems_and_ledgers

Matching engine and order types, auctions, order lifecycle, feed recovery, risk gates, ERC-20, escrow, a market maker.

**Before you start:** E022, E024 and E122–E124. M184 → M186, M188; E124 → M185; E064, E066 and M043 (topic 04) → M192; E078 (topic
02) → M190; M001 (topic 01) → M188.

| ID | Title | New constructs | R |
|---|---|---|---|
| M184 | Price-time priority insert | two-key pairwise sortedness predicate, scan loop to find the insertion point, slice concatenation + extensionality, multiset |  |
| M185 | Order lifecycle over any event stream | induction over an event sequence with {:induction false}, fold-split lemma with seq extensionality, unfolding a fold on literal sequences (fuel) |  |
| M186 | Cancel/replace priority rules | find-by-id loop, removal preserving sortedness, reinsert with a new timestamp, filter spec function + append lemma |  |
| M187 | Market, IOC, FOK and post-only | loop computing a filtered sum with a split lemma, case analysis on a datatype, min |  |
| M188 | Self-trade prevention modes | partition loop by owner, early exit with break, multiset invariant, 3-way quantity conservation with a sum-append lemma |  |
| M189 | Iceberg refill loses priority | datatype with hidden state, rotation of a seq, cons lemma for snoc-defined sums ({:induction false}) |  |
| M190 | Order protection across three venues | compare-swap sorting network on indices, greedy straight-line allocation, sequence update |  |
| M191 | FIFO lots and the PnL identity | loop over a FIFO queue with a partial head, ledger invariant, induction lemma with products | R60 |
| M192 | ERC-20 supply conservation | class + Valid() + modifies this, Sum-update lemma by induction, map with tuple keys |  |
| M193 | Exactly-once posting from an at-least-once feed | ghost parameter, set comprehension, seen-set loop, ledger fold with a journal, channel model, trading systems |  |
| M194 | Feed handler with gap detection | refinement invariant against a ghost log, map-valued book, prefix extensionality |  |
| M195 | Order throttle and kill switch | counting spec function + snoc lemma, window-roll lemma, latch invariant with nested quantifiers |  |
| M196 | Limit up-limit down bands and pause | timer state machine tracking the run start in an `Option<nat>`, existential witness, earliest-start argument with monotone time, explicit triggers |  |
| M290 | Market order sweep | scan loop with an early return for the partial fill, two conservation invariants (lots of the order, lots of the book), folds that peel the end their sequence changes at, an explicit `nat` local | R59 |

### 17_memory_hierarchy

LRU, CLOCK, PLRU, write-back refinement, invalidation, TLB, DRAM timing and refresh, SECDED.

**Before you start:** E046 (ghost code), E017 and E125–E127. M197 → M202; E126 → M201; E127 → M205 → M206. **Pause:** before M197,
write to a cached word and read it back before it reaches memory. The two memories differ. What agrees?

| ID | Title | New constructs | R |
|---|---|---|---|
| M197 | Write-back simulates write-through | simulation relation, map Keys, quantifier over a subset type, induction over a run, generalizing a lemma, memory hierarchy |  |
| M198 | Non-blocking cache MSHRs | ghost field, data invariant, map comprehension, map key removal, multiset, memory hierarchy |  |
| M199 | Tree-PLRU, 4 ways | datatype update in a function, existential witnesses (one built from w, one concrete counterexample) |  |
| M200 | CLOCK eviction | array `modifies` + `old`, modular index, loop invariants with a frame condition, `decreases`, ghost out-parameter assigned from a compiled counter |  |
| M201 | LRU cache: map plus recency list | seq removal with distinctness/element-set lemmas, map removal, multiple returns with a ghost out-parameter |  |
| M202 | Look-aside cache with leases | inductive invariant over in-flight operations (token == version implies value current), split read/fill steps to expose the race, witness execution |  |
| M203 | Consistent hashing: a join moves only the new arc | sorted insertion into a seq with an element-set proof, predecessor with wraparound, quantified movement postcondition discharged by a lemma in a forall statement |  |
| M204 | ASID-tagged TLB | array of datatypes with `modifies`/`old`, loop invariants with per-entry frame conditions, ghost parameters for the before/after page table |  |
| M205 | Single-bank DRAM timing | ghost trace, summary-register invariant ('latest ACT/PRE time in the trace'), pairwise-from-latest via monotone time, optimality |  |
| M206 | tRRD and tFAW | sliding-window (bounded history) invariant as a seq suffix, append-characterization lemma, max of several constraints, optimality |  |
| M207 | Open-page command sequences | partial replay function with Option, append lemma `Run(o, a + b)` by induction, loop accumulating a command list |  |
| M208 | SECDED memory ECC | bv8 bit extraction, syndrome computation, quantified error patterns, result datatype | R38 |
| M291 | Store buffer forwarding | snoc lemma for a fold that peels the front, sequence extensionality asserts, backward-scan loop with early return, loop invariant over the unscanned prefix `buf[..i]`, existential postcondition, ghost view of an executable state | R35 |

### 18_rdma_and_collectives

Queue-pair state machine, reliable transport, completions, one-sided locks and reads, credits, ring all-reduce, 1F1B.

**Before you start:** E016, E035 and E128–E130. M209 → M214; M217 → M222. **Pause:** before M209, trace one refused and one
accepted change of state. In M218, `OneShardSuffices` and `HierIsFlat` are two sittings.

| ID | Title | New constructs | R |
|---|---|---|---|
| M209 | QP state machine: no send without RTR then RTS | state machine as a fold over seq, induction on trace prefixes with a strengthened statement, existential witness, seq extensionality trace[..k+1][..k] == trace[..k] |  |
| M210 | RC responder: in order, exactly once, one NAK per gap | loop invariants over a ghost spec function of the input prefix, seq extensionality for sent[..e+1], a nakSent flag tied to the reply history, existential invariant |  |
| M211 | Duplicate atomics are replayed, not re-executed | your own invariant over a map cache and two multiset channels, Sum snoc lemma with seq extensionality, :\| on step labels, IsTrace witness |  |
| M212 | Send-queue completions with selective signaling | filter-style ghost spec function on a seq prefix, running-max invariant, nested loop that emits CQEs for [count, a), last-element lemma |  |
| M213 | Spinlock from one-sided CAS | ghost predicate Next with :\| on step labels, match on steps, seq-of-seq update frames (forall d \| d != c ensures ...), ownership-token invariant |  |
| M214 | WRITE completion is not durability | recursive function over pending with a `seq<bool>` mask, {:induction false} snoc lemma for ApplyW, forall over masks, existential witness |  |
| M215 | Fence: SEND after READ sees the read data | state machine with per-WR progress counters, invariant over SQ prefixes, last-writer ghost function, existential witness run |  |
| M216 | Consistent one-sided READ with per-line versions | interleaved state machine with an append-only ghost history, per-element invariant forall j :: line[j].val == hist[line[j].ver][j] (and the same for sampled lines), IsTrace counterexample |  |
| M217 | Ring reduce-scatter | recursive spec function over steps, induction on k with a two-part invariant (the reduced chunk is a window sum; the untouched chunks are original data), linear ring-index helpers |  |
| M218 | Two-level all-reduce equals flat all-reduce | nested finite sums, a sum-swap lemma by induction on G, ColSum over concatenation, a sum congruence lemma |  |
| M219 | All-to-all by pairwise exchange | array2 with nested loops and fresh, step-major invariant forall i, j :: Dist(i, j) < s ==> out[j, i] == inp[i, j], ring-distance witness Dist(i, j), onto lemma with an explicit preimage Back(j, s) |  |
| M220 | 1F1B: per-stage activation bound | seq concatenation and seq comprehension with partial lambdas, count-over-concatenation lemma, induction over the steady-state segment |  |
| M221 | Dateline virtual lanes break the ring cycle | ghost predicate with exists over (src, dst, k), induction on a recursive route with a strengthened lemma, witness routes | R48 |
| M222 | Ring all-reduce = reduce-scatter + all-gather | two-phase induction with separate invariants, range-sum split and reindexing lemmas, linear ring helpers | R49 |

### 19_gpu_kernels

Thread grids: race and barrier freedom, reductions, scans, transpose, histogram, async-copy pipeline.

**Before you start:** E024, E035, E057 and E131–E133. M223 → M225, M228, M231; E131 → M226, M227, M232; M226 → M235, which uses
the same two lemmas about sums. **Pause:** M235 is much longer than its neighbours. Prove what one shuffle does to one lane, and
only then chain the five shuffles.

| ID | Title | New constructs | R |
|---|---|---|---|
| M223 | Interleaved-addressing reduction step is race-free | forall statement over pairs of set elements, case split on comprehension parts, nonlinear helper lemmas (2st == 2su ==> t == u; 2st != 2su + s) |  |
| M224 | Bitonic compare-exchange partners via xor | bv8 xor and `as` conversions, opaque/reveal, an involution lemma Partner(Partner(i, j), j) == i with 0 <= Partner(i, j) < 128, case analysis on two writes per thread |  |
| M225 | Barrier divergence: misplaced and early-exit __syncthreads | {:induction false} induction on the halving stride, lambdas as predicate arguments, divergence witnesses, a two-direction iff with a case split on the partial block |  |
| M226 | Shared-memory tree reduction equals the sum | sum split lemma Sum(a) == Sum(a[..k]) + Sum(a[k..]), pairwise-sum lemma, a generalized induction (Sum(Run(sh, s)[..1]) == Sum(sh[..2s]) for s in {1, 2, ..., 64}), seq slicing extensionality |  |
| M227 | Hillis-Steele inclusive scan | doubling-offset induction, range-split lemma SumR(lo, hi) == SumR(lo, mid) + SumR(mid, hi), the invariant x[t] == SumR(input, max(0, t - d + 1), t + 1), forall statement inside the step |  |
| M228 | Scan-based stream compaction scatters without races | monotonicity of a prefix count by induction on the gap, induction relating a recursive filter to the scan positions, slice-of-slice extensionality (f[..j][..i] == f[..i]) |  |
| M229 | Grid-stride loop processes every element exactly once | multiset-valued recursive functions, multiset counts ms[x], two generalized inductions (per-thread count, per-prefix-of-threads count) with constant-modulus arithmetic |  |
| M230 | Triton grouped tile ordering covers a ragged output once | writing the inverse of an index swizzle (/, %, min with a ragged last group), method postconditions over frozen functions, an existential witness composed from TileToPid and r / 16, r % 16 |  |
| M231 | Tiled shared-memory transpose for any multiple-of-32 size | nonlinear index algebra with a symbolic row length (a * R + b == a2 * R + b2 with 0 <= b, b2 < R ==> a == a2 && b == b2), distributivity and monotonicity helper lemmas, a div/mod witness for coverage |  |
| M232 | Tiled K-loop with zero-padded tail equals the naive dot product | generalized induction over tiles with a clamped bound min(t * TILE, K), an inner induction over k within a tile, masked (zero-padded) loads |  |
| M233 | Double-buffered cp.async pipeline never reads a buffer being overwritten | state-machine datatype with update syntax, writing an inductive invariant (counter bounds + forall k in [consumed, landed): content[k % 2] == k), an explicit counterexample trace |  |
| M234 | Last-block-done reduction needs a threadfence | IsPerm orders, index uniqueness via distinctness, every non-last block's ticket < G - 1, pointwise-equal sums, a counterexample witness |  |
| M235 | Warp-shuffle reduction: every lane holds the sum | lemma, helper lemmas, induction, seq comprehension, opaque/reveal, modular arithmetic, per-lane invariant, warp shuffle, CUDA reduction |  |

### 20_processes_and_scheduling

Process table, schedulers, wait queues, IPC, pipes, capabilities, context switch, futex, work stealing.

**Before you start:** E011 (`modifies`, `old`), E054, E055 (tuples) and E134–E136. M236 → M237, M242. **Pause:** before M236,
split a small process table into the children of the process, the process itself and the rest. Before M242, take two equal minima
and check which one the contract wants.

| ID | Title | New constructs | R |
|---|---|---|---|
| M236 | Exit reparents orphans to init | array of datatypes, modifies and old, in-place loop, frame invariant, counter invariant, whole-table predicate, processes |  |
| M237 | waitpid(-1, WNOHANG) on a slot table | search loop with two running facts (has-a-child flag, no zombie child below i), a three-outcome postcondition on a result datatype, early return, frame via old(procs[..]) |  |
| M238 | Cyclic PID allocation | wraparound loop driven by a scan counter k, a 'first free in scan order' invariant over a frozen position function, modifies + old frame, -1 sentinel |  |
| M239 | Context switch saves and restores registers | array2 row reads and writes, two loops (save, then load) with frame invariants on the other rows, modifies of two objects, reasoning across a call that has only a modifies clause |  |
| M240 | vCPU exits: trap-and-emulate equals native | match/if on exit reasons with the exit-qualification field, datatype update in a code hole, {:induction false} induction over an instruction sequence that generalizes the EPT state |  |
| M241 | Round-robin bounded waiting | {:induction false} induction on a seq of operations with a second helper lemma (zero head steps keep the head), seq slicing q[1..] + [q[0]], match on an op datatype |  |
| M242 | CFS tick and monotone min_vruntime | argmin loop with a tie-breaking invariant, a second loop computing the minimum tied to a recursive spec through slice extensionality (s[..i+1][..i] == s[..i]), max, quantified window invariant |  |
| M243 | Per-CPU run queues: each task in exactly one queue | multiset(seq) sums, seq split hints before a multiset equation, the topic's trace-induction pattern (first appearance), case analysis over parameterized steps |  |
| M244 | Wait queue never loses a wakeup | inductive invariant stronger than safety (pc-dependent conjuncts), trace induction, existential witness by a concrete seq of states |  |
| M245 | Synchronous IPC endpoint (rendezvous) | seq-as-queue membership after q[1..] and q + [t], a distinctness invariant, datatype with seq payloads, trace induction |  |
| M246 | Pipe: in order, EOF, EPIPE | ghost history fields, seq prefix `<=`, slicing buf[..m] / buf[m..], min, a non-inductive Safety strengthened by `delivered + buf == written` |  |
| M247 | Capability derivation never amplifies authority | fuel-indexed recursive function, induction on fuel for a local-to-global lemma, set subset `<=` and intersection, map freshness, trace induction | R55 |
| M292 | Seqlock readers never accept a torn snapshot | optimistic read validated by a version counter, inductive invariant with parity and a stale snapshot (s1 <= seqno), ghost history with seq membership, whole-slice extensionality, trace induction, existential witness by an explicit run | R58 |

### 21_file_systems

Path walk, directory trees, link counts, bitmaps and fsck, extents, journaling, crash-safe rename.

**Before you start:** E015 (maps), E017 and E137–E139. M248 → M251; E139 → M249, M261, M262; M260 → M261. **Pause:** in M251,
prove the two lemmas about `Mkdir` first, then the two about `Rmdir`.

| ID | Title | New constructs | R |
|---|---|---|---|
| M248 | Iterative path walk | loop invariant relating an iterative state to a recursive spec on the remaining suffix (`Walk(fs, ROOT, p) == Walk(fs, cur, p[i..])`), slice identity `p[i..][1..] == p[i+1..]`, early return on a failed lookup |  |
| M249 | Path concatenation and .. at the root | induction on a seq with concatenation (`(p + q)[1..] == p[1..] + q`), Option chaining in a postcondition, induction on k with `seq(k, f)` comprehensions |  |
| M250 | Symlinks: ELOOP is a budget, not a cycle detector | lemma induction on fuel with a step of 2 (mirroring two expansions), a one-expansion helper lemma with a seq-literal identity (`[t] + [n][1..] == [t]`), case split on the fuel threshold, error-result datatype |  |
| M251 | mkdir and rmdir keep a connected tree | induction lemma, decreases, exists witness, ranking map, such-that, forall statement, seq append, map update, datatypes, file systems |  |
| M252 | Link counts equal directory entries | set comprehension of pairs, cardinality of `S + {x}` / `S - {x}` with x not in / in S, set extensionality for the files whose link sets do not change |  |
| M253 | ext4 orphan chain | ghost method parameter and ghost loop index tying a pointer walk to a ghost sequence, termination by `decreases \|c\| - k`, seq slicing in a structural invariant |  |
| M254 | Inode generations and stale handles | class with arrays and ghost state, your own `Valid()` (key clause: an issued handle of a free slot has gen < gen[slot], one of a used slot has gen <= gen[slot]), search loop with a decreases clause |  |
| M255 | Bitmap agrees with block lists | invariant with an `exists` on one side of an iff, forall statements with `:\|` elimination, a disjointness argument (a block cleared by Truncate has no other owner) |  |
| M256 | fsck pass 5: rebuild and compare the bitmap | nested loops over a seq of seqs building a fresh array, an `exists` over processed inodes in the outer invariant plus a slice `tbl[i][..j]` in the inner one, a comparison loop |  |
| M257 | Extent map insert with merge | recursive function with requires, {:induction false}, induction lemma, pointwise forall postcondition, exists requires, early return, Option, datatypes, extents, file systems |  |
| M258 | Clone and delete keep refcounts exact | counting functions over a seq of seqs, induction lemma for removing an element from the middle (`Refs(files[..i] + files[i+1..], b) + CountIn(files[i], b) == Refs(files, b)`), per-block delta update of a count vector |  |
| M259 | Physical journal replay is idempotent | last-writer characterisation by induction (with a prefix-split lemma), sequence extensionality to turn pointwise equality into `==` on seqs, an existential proved by an explicit witness |  |
| M260 | Two-block journaled transaction | seq extensionality, decreases, ghost loop, per-phase invariants, exists witness, crash model, journaling, file systems |  |
| M261 | Ordered mode never exposes stale data | safety property quantified over all crash points and the recovery function, write-ordering argument (data before the metadata commit), existential counterexample crash point |  |
| M262 | Crash-safe rename | seq induction, {:induction false}, decreases, concatenation and prefix identities, {:fuel} on a helper lemma, crash point split, intent journal, crash model, file systems |  |

### 22_robot_planning_and_supervisory_control

Grid path checking, configuration space, multi-agent plans, STRIPS, shields and safety games, reachability, log-odds, ROS 2 queue, RRT, velocity profile.

**Before you start:** E056 (two-dimensional arrays), E140, E141. M263 → M264, M267; M270 → M271; M268 → M274. **Pause:** before
M267, write a plan that fails at its second action and a plan that runs but misses the goal.

| ID | Title | New constructs | R |
|---|---|---|---|
| M263 | Occupancy-grid path checker | array2 indexing with bounds guards, a loop with two prefix invariants (free cells, adjacent pairs), early return, reads clause on a ghost predicate |  |
| M264 | Configuration space of a square robot | array2, new array2, nested loops, rectangle invariants, witness assert, ghost predicate with reads, configuration space, robotics |  |
| M265 | Manhattan heuristic is admissible on a 4-grid | datatype Cell, function-typed parameter, {:induction false}, induction on p[1..], lemma call, exists witness, A* heuristic, robotics |  |
| M266 | First conflict between two agents' plans | loop up to the horizon max(\|a\|, \|b\|) with a no-conflict-so-far invariant, a forall statement reducing every u >= horizon to horizon - 1, nat-quantified postconditions |  |
| M267 | STRIPS plan validator | set difference/union/subset, a loop with a 'remaining validity' invariant (Valid(s0, plan, goal) <==> Valid(s, plan[i..], goal)), prefix slices with Final(s0, plan[..i]) == s and a Final-snoc helper, diagnostic out-parameter |  |
| M268 | A heartbeat watchdog bounds unsupervised travel | strengthening the induction hypothesis (the bound grows with Min(now - lastHB, T)), recursion on evs[..\|evs\|-1], match on events |  |
| M269 | Simplex monitor: recoverable set by braking | designing a recursive spec function (stopping distance and stop time), {:induction false} upper-bound and attainment lemmas, forall-n introduction, an index-shift lemma for Iter | R68 |
| M270 | Interval reachability for a 2-D integer linear plant | composing six scalar soundness facts per step (the empty composition runs out of resources), induction over time steps, a safety corollary from an over-approximation |  |
| M271 | ReLU policy output stays within actuator limits | seq dot-product induction, forall statement over output neurons, layer composition, ReLU monotonicity |  |
| M272 | Clamped log-odds occupancy updates | fold with an accumulator, {:induction false}, induction on a sequence, decreases on a lemma, two sequences in lockstep, exists witness, log-odds occupancy grid, mapping, robotics |  |
| M273 | Voxel-grid downsampling | a compiled seen-set alongside a seq accumulator, a membership invariant with exists, an explicit index proof after append, a final forall statement for the exists postcondition |  |
| M274 | ROS 2 KEEP_LAST(depth) subscription queue | {:induction false} induction on evs[..\|evs\|-1], index-mapping helpers for snoc and drop-oldest on concatenations, a membership-subset assert, match on events |  |

### 23_discrete_event_and_physics_simulation

Event queues and causal handlers, timing wheel, snapshot replay and rollback, conservative parallel simulation, Life, sandpile, lattice gas, integer integrators, broad phase.

**Before you start:** E024, E035 and E142–E144. E056 and M022 (topic 02) → M278. **Pause:** before M275, follow two events where
the first one schedules an earlier event. What goes wrong with the clock?

| ID | Title | New constructs | R |
|---|---|---|---|
| M275 | Causal handlers keep the simulation clock monotone | discovering a generalized induction (a clock lower bound as an extra parameter), higher-order function parameter, multiset membership to transport a bound, counterexample witness with a lambda | R64 |
| M276 | Replaying a single-server queue log: Lindley's recursion in closed form | max-plus induction with :\| witness extraction, case split on which argument of Max wins, accumulator loop |  |
| M277 | Replay seek: restore a periodic snapshot and re-simulate | fold over an input log, snoc lemma for a front-recursive fold, map lookup with a computed key, ghost parameters that keep the full log out of executable code, loop invariant tying a state to a fold |  |
| M278 | Double-buffered Life on a torus with ping-pong buffers | array2 nested loops reading one buffer and writing another, aliasing precondition src != dst, swapping references `cur, nxt := nxt, cur`, ghost iteration Gen |  |
| M279 | Torus Life commutes with translation | nested sequence comprehensions, extensionality on a sequence of sequences, index lemma, lifting a lemma with forall statements, induction on generations, cellular automaton, translation symmetry |  |
| M280 | A falling-sand gravity tick conserves grains | prefix induction with a boundary carry term, slice extensionality, lifting a per-column fact to a sum over columns |  |
| M281 | Sandpile toppling terminates: a concave potential | ghost potential in a decreases clause, assign-such-that `var v :\| ...`, weighted-sum update lemma, sink boundary via W(-1) = W(n) = 0 | R66 |
| M282 | No tunneling: a speed bound below the wall thickness | discrete intermediate-value induction on xs[1..], existential witness lifting by index shift, sequence-literal counterexample |  |
| M283 | Integer position Verlet is bit-exactly time-reversible | a commuting lemma (Run(f, Fwd(f, s), n) == Run(f, s, n + 1)), induction through a time flip, function-typed parameter, non-injectivity witness | R65 |
| M284 | Semi-implicit Euler keeps a shadow energy; explicit Euler blows up | induction on steps, conserved quantity, completing the square, exists witness, nonlinear arithmetic, physics simulation |  |
| M285 | Uniform-grid neighbour query is complete when the cell size covers the radius | Euclidean division facts with a symbolic divisor, a nonlinear monotonicity helper lemma, set comprehension over map buckets, counterexample instance |  |
| M286 | Sweep-and-prune along x finds every overlapping pair | generalizing a lemma, nested recursion, early stop justified by sortedness, set of pairs, exists witness, collision detection, broad phase | R63 |
| M293 | A collision impulse conserves momentum and never creates energy | nonlinear helper lemmas, floor division by a variable, exact division, conditional lemma call, witness as out-parameters, physics simulation | R62 |

## Hard

### 01_specs_lemmas_proof_engineering

**Before you start:** M001, M006 → H001, H002, H004; M005, M006 → H003; H003, H004, M008 → H006; M003, M009, H004 → H007.
**Pause:** H007 has five parts. `Insert` alone makes a good first sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| H001 | Sum is invariant under permutation | lemma library for sequences, induction driven by a multiset hypothesis, :\| to name the index of s[0] in t, multiset of a seq with one element removed, extensionality splits |  |
| H002 | A sort spec pins down its output | spec completeness (uniqueness) lemma, minimum-element argument, multiset length and removal, induction on \|a\| with two sequences |  |
| H003 | Ackermann is monotone in both arguments | lemma termination measures (decreases m, n and decreases b - a), interdependent lemma chain, lemma applied at a computed argument (Ack(m, n - 1)), {:induction false} |  |
| H004 | Pascal's triangle: generalize before you induct | generalizing a lemma so the induction goes through, calc over a recursive sum, lemma library over a two-argument recursive function, {:induction false}, nat-subtraction edge cases (k == 0, k == n) |  |
| H005 | Worklist reachability: a cardinality measure | frozen cardinality measure, lemma library over finite sets (subset ==> smaller cardinality), :\| with an explicit witness, closure invariant on processed nodes, invariant quantified over all sets (leastness), ghost snapshot of the state at the start of an iteration |  |
| H006 | Fast-doubling Fibonacci: isolating nonlinear steps | out of resource, variables-only helper lemma, {:isolate_assertions}, lemma at chosen arguments, recursion on n / 2 |  |
| H007 | A bag behind an opaque abstraction | opaque at scale (one characterization lemma as the whole interface, reveal confined to one lemma), multiset extensionality via pointwise multiplicities (forall y ensures A[y] == B[y]), multiset multiplicity update, loop invariant over an opaque abstraction |  |

### 02_arrays_search_sort_partition

**Before you start:** M028 → H010 → H011, H016; H012 → H013, H014; M011 (topic 01) → H014; M029, H009 → H015.

| ID | Title | New constructs | R |
|---|---|---|---|
| H008 | Dutch national flag | four-zone invariant, datatype enumeration, swaps with a multiset invariant, decreases b - w | R19 |
| H009 | Insertion sort | nested loops, 'sorted except at j' inner invariant, sorted + permutation | R14 |
| H010 | Merge sort | recursion on seq halves, method-level decreases, multiset split of s[..k] + s[k..] | R20 |
| H011 | External merge sort over runs | `seq<seq<int>>` as disk runs, a Flatten append lemma (seq equality, not just multiset), a loop stepping by 2 with an odd leftover run, an outer loop decreasing the number of runs, chunking with slices s[i..e] |  |
| H012 | Quicksort | recursion on array ranges with range-multiset + frame contracts, Lomuto partition, ghost slice snapshots, permutation-preserves-bounds lemma | R21 |
| H013 | Quickselect | a loop narrowing a window around a target index, 'fenced window' invariants (everything left of lo <= everything from lo on; everything before hi <= everything from hi on), the values-come-from-the-window argument after an opaque call (ghost snapshot + :\| witness), loop decreases hi - lo with early return |  |
| H014 | Heapsort | implicit binary tree by index arithmetic, sift-down with a 'heap except at k' invariant (plus the grandparent bridge), opaque ghost predicates + reveal in lemmas, explicit {:trigger} against matching loops, root-is-max lemma by induction along parents, extraction loop with an opaque sorted-suffix + cross-partition invariant, permutation-preserves-bound after an opaque call | R22 |
| H015 | Counting sort | multiset multiplicity as an array of counts, a multiplicity-shaped nested-loop invariant (forall x :: multiset(r)[x] == if 0 <= x < v then c[x] else if x == v then t else 0), out-of-range values have multiplicity 0, multiset extensionality, a length from multiset equality (\|multiset(s)\| == \|s\|), copying a seq into a fresh array |  |
| H016 | LSD radix sort on 4-bit keys | stability as an order-preserving filter, sorting by a digit key (SortedBy), digit decomposition x == 4 * (x / 4) + x % 4, ghost functions that exec code cannot call, a chain of induction lemmas over snoc-defined filters, splitting a proof to stay under the resource limit |  |
| H017 | Binary heap insert | array method with modifies, a 'heap except at k' loop invariant, {:trigger} against matching loops, multiset of a slice |  |

### 03_functional_data_structures

**Before you start:** E084 → H018; E082, E083 → H021; E084, H019 → H022; M035 → H024.

| ID | Title | New constructs | R |
|---|---|---|---|
| H018 | Leftist heap: merge and the logarithmic right spine | merge along right spines, transitivity of heap order across a multiset union (forall assert in a function body), induction using the leftist inequality, Pow2 monotonicity helper lemma |  |
| H019 | Binary search tree | Contents abstraction, BST invariant, tuple-returning RemoveMin, in-order index case split |  |
| H020 | Join-based set operations on BSTs | tuple result (Tree, bool, Tree) with destructuring `var (a, f, b) := Split(t2, k)`, set-comprehension contents specs, concatenating two ordered trees without a middle key, divide and conquer on two trees |  |
| H021 | Treap: delete by join, and unique representation | two orders in one invariant (BST on keys, heap on priorities), rotations, merging two treaps by priority, a canonical-form (uniqueness) theorem by induction, structural equality derived from equal abstractions |  |
| H022 | AVL insert with rotations | cached-height invariant, single and double rotations, a rebalance function with a carefully stated contract, height-change postcondition |  |
| H023 | Red-black insert (Okasaki) | Okasaki's 4-case balance via nested patterns on a tuple, an intermediate 'infrared' invariant (a red-red violation allowed only at the root), black-height preservation, blackening the root, a strengthened induction for the height bound |  |
| H024 | Binomial heap | nested datatype through seq with a rank-indexed shape invariant, linking equal-rank trees, carry propagation (binary increment) as insertion, merge with a carry, mutual lemmas over `seq<BTree>`, geometric sum over the kids |  |

### 04_objects_and_dynamic_frames

**Before you start:** M044, M045 → H026 → H027, H028; M048 → H029; M047 → H030; E087 → H031.

| ID | Title | New constructs | R |
|---|---|---|---|
| H025 | Circular buffer queue | your own Valid, modular ring indices without %, ghost Contents abstraction |  |
| H026 | Linked queue with a tail pointer and O(1) concat | ghost spine `seq<Node>` owned by the container, invariants tying head/tail to the spine, moving nodes between two Reprs |  |
| H027 | Doubly linked list with removal by handle | bidirectional link invariant, ghost index parameter, old-heap link facts, index-shift reasoning over Nodes[..i] + Nodes[i + 1..] |  |
| H028 | In-place list reversal | loop that mutates the heap, loop invariants over two node segments, framing of the untouched suffix, seq lemma about Rev |  |
| H029 | Mutable binary search tree with object nodes | recursive ownership tree (child Repr inside parent Repr, siblings disjoint), your own recursive Valid, iterative pointer descent with frame invariants |  |
| H030 | Hash table with chaining refines a map | abstraction to a ghost map, array of value-type buckets, rehash into a fresh array (Repr change), nested loop invariants over processed buckets |  |
| H031 | Mark phase of a mark-sweep collector | object graph with cycles, worklist loop over heap objects, field-granular frames (modifies ``heap`marked``), ghost path witnesses, completeness by a closure lemma, older parameters |  |

### 05_number_theory_and_arithmetic

**Before you start:** M060 → H033, H034, H036, H037; M065 → H036; M020 (topic 02) → H037. **Pause:** in H037, finish `Add` before
`Sub`.

| ID | Title | New constructs | R |
|---|---|---|---|
| H032 | Prime factorization by trial division | loop with lexicographic `decreases m, m - d`, invariants Product(fs) * m == n and 'm has no divisor in [2, d)', 'the smallest divisor is prime' lemma, divisor transfer through a quotient, a seq-append product lemma |  |
| H033 | Uniqueness of prime factorization | Euclid's lemma for primes from a Bezout certificate (gcd(p, \|a\|) is 1 or p), lemma with an out-parameter (`lemma ... returns (j: nat)`) as a constructive witness, induction peeling the largest factor, sortedness to compare last elements, cancellation of a positive factor, mutual lemmas with lexicographic decreases |  |
| H034 | Sieve of Eratosthenes | frozen-algorithm correctness, generalizing a recursion into an invariant predicate, a characterization lemma for Cross by induction on \|marks\| - j, 'a non-prime p adds nothing' via its smaller factor, the sqrt-cutoff argument at exit |  |
| H035 | Chinese remainder for k pairwise-coprime moduli | fold over moduli with invariant 'x solves the prefix modulo M == Prod(ms[..i])', obtaining a Bezout certificate for (M, ms[i]) from ExtGcd (g == 1 because g \| 1), coprimality of a product by induction, transferring residues from M to a factor of M |  |
| H036 | Montgomery reduction (REDC) | Montgomery reduction, exact division, conditional subtraction, lemma call before an assignment, method call precondition, certificate from a remainder, helper lemmas |  |
| H037 | Bignum addition and subtraction | carry invariant `Value(r) + carry * Pow(B, i) == Value(a[..min(i, \|a\|)]) + Value(b[..min(i, \|b\|)])` (missing digits read as 0), borrow invariant, a prefix-extension lemma, a value bound showing the final borrow is 0, seq extensionality, variables-only carry algebra lemmas |  |
| H038 | Bignum schoolbook multiplication | unnormalized digit vector (entries may exceed B), a seq-update value lemma, nested loop invariant over (i, j), carry normalization with an unbounded carry, Pow(B, x + y) == Pow(B, x) * Pow(B, y), showing the final carry is 0 from a value bound |  |

### 06_graphs_and_dynamic_programming

**Before you start:** M068, M070, M072 → H040; M075 → H041; M020 (topic 02) → H041, H042; H042 → H043, H044; H005 (topic 01) and
H013 (topic 02) → H045; M072 → H046. **Pause:** in H040, first show that every label belongs to a real walk. That no walk is
shorter is the second half.

| ID | Title | New constructs | R |
|---|---|---|---|
| H039 | Maximum subarray | Kadane's two-layer invariant (best ending here / best so far), optimality over all slices, witness indices | R24 |
| H040 | BFS shortest distances | FIFO queue in a fixed-size array with head/tail, a ghost discovered set with a cardinality bound, ghost witness walks, a layered queue invariant, termination measure n - head, a final walk-induction lemma | R26 |
| H041 | Union-find with ranks and path compression | ghost abstraction (root map) of a pointer forest in arrays, a termination measure from a ghost bound (MaxRank - rank[r]), a lemma that rank increases toward the root, path compression that preserves the invariant, ghost seq update with `seq(n, i requires ... => ...)` | R28 |
| H042 | Longest common subsequence | array2 DP table equal to a recursive spec, nested-loop invariants (rows above, row prefix), `{:trigger T[p, q]}` against matching loops, loop modifies frames |  |
| H043 | Matrix-chain order | interval DP filled by increasing length (not row-major) in an array2, a length-indexed table invariant, an inner min loop running downward to match a recursive helper, `{:trigger T[p, q]}` on table invariants |  |
| H044 | Edit distance with an optimal script | semantic optimality over a datatype of scripts, a lower-bound lemma by induction on the script with match, an array2 table filled backward (downto) over suffixes, a recursive traceback that builds the witness script, suffix-slice extensionality | R25 |
| H045 | Dijkstra on a dense graph | greedy invariant over a settled set (bool array plus ghost set), ghost witness paths, splitting a path at its first exit from a set, cardinality to show that an unsettled vertex exists, relaxation loop | R27 |
| H046 | Topological sort with a cycle certificate | remaining-set bookkeeping (a removed flag seq plus ghost set R), a source scan with a 'no predecessor' invariant, a backward walk built by prepending, pigeonhole to extract a cycle, early exit with a failure certificate, a named predicate to break a matching loop |  |

### 07_strings_parsing_encodings

**Before you start:** M089 → H048; M080, M087 → H049; M085 → H050; M086 → H051; M090 → H053. M020 (topic 02) → H047, H049, H053.

| ID | Title | New constructs | R |
|---|---|---|---|
| H047 | Balanced parentheses: counter = grammar | string, ghost grammar predicate, depth additivity, strong induction, ghost loop, forall statement, frozen code with an invariant slot, lemma hook |  |
| H048 | Precedence parser and minimal-parenthesis printer | mutually recursive lemmas on the same value with lexicographic decreases e, rank; a generalised induction hypothesis ('continue as if e had just been parsed'); left-associativity through tail functions |  |
| H049 | LZ77: decompress inverts compress | overlapping copy semantics, a trigger-friendly position quantifier, induction on \|s\| - i with a growing output prefix, Option-valued decoding |  |
| H050 | Base64 with padding | bit regrouping 3x8 = 4x6 in integer arithmetic, quotient-uniqueness lemmas with literal divisors, padding tails, a canonicity proof, induction in 4-char / 3-byte steps |  |
| H051 | UTF-8 validation by automaton | a byte-level state machine as a spec function, relating automaton states to the decoder's arithmetic range tests, explicit unfolding of a recursive function over a short prefix, strong induction on the buffer, a suffix-form loop invariant |  |
| H052 | Horspool string search | skip soundness (no match in the skipped window), a 'last occurrence' recursive spec with an induction lemma, a map-valued loop invariant (last write wins), frozen code with invariant slots and a lemma hook |  |
| H053 | KMP prefix function | border algebra (a border of a border), an inner fallback loop with decreases j, a maximality invariant over skipped candidates, array writes with a 'prefix of pi correct' invariant that the inner loop must restate, frozen code with lemma hooks |  |

### 08_languages_compilers_automata

**Before you start:** H054 → H055; M093 → H056; M096 → H057; M097, M098 → H058; H042, H043 (topic 06) → H059; E100 → H060.
**Pause:** in H055, first check your compiler on one conditional with three constants.

| ID | Title | New constructs | R |
|---|---|---|---|
| H054 | Expression compiler | datatypes, compiler correctness, a generalized induction hypothesis (any stack), Exec over concatenation | R29 |
| H055 | Compiling conditionals with jumps | datatypes, program counter, jumps, code in context, compiler correctness |  |
| H056 | Type safety with let-bindings | Option, small-step semantics, type checker, type safety, substitution lemma, map update, generalized induction, induction on a step count |  |
| H057 | Verification-condition generator | predicate transformers as lambdas; ghost predicates quantifying over states; induction on (fuel, c); choosing a loop invariant; unfolding Wp one assignment at a time |  |
| H058 | Validating a register allocation | translation validation of a compiler pass; simulation between virtual and physical states through a renaming; a compilable bounded quantifier in a checker; index-shifting lemmas over code[i+1..]; reuse of Live and EvalAgree |  |
| H059 | CYK parser | `array2<set<nat>>` DP table filled by increasing span length; a table invariant against a ghost spec Cell(i, len); set comprehensions over rules and split points; an explicit {:trigger} on a set comprehension |  |
| H060 | Pumping lemma for DFAs | pigeonhole on a finite state space; run decomposition (the RunAppend shape from the warm-up); a loop lemma by induction on k; constructing seq witnesses for a nested exists/forall |  |

### 09_refinement_modules_coinduction

**Before you start:** M108 → H061; M112, M113 → H062; M112 → H063; M112, M115 → H064, H065; M111, M113, M115 → H066. **Pause:** in
H061, say how one allocation changes the set of free blocks. The same sentence serves both implementations.

| ID | Title | New constructs | R |
|---|---|---|---|
| H061 | Block allocator: one spec, two implementations | abstract module, two refinements, method refinement, generic method, bv16 bitmap, forall statement, set cardinality, induction on a count, ghost invariant |  |
| H062 | Merging timestamped event streams | greatest lemma, case split, induction on a position, exists witness, lexicographic decreases, bounded response |  |
| H063 | Safety is a greatest fixpoint | greatest predicate with forall over nondeterministic successors, coinduction principle with a function-valued invariant, gfp vs 'all finite runs' (both directions), generic theorem in an abstract module instantiated by refinement, lambda argument x => Inv(x), existential thread witness |  |
| H064 | Bisimulation is finer than trace equivalence | bisimulation as a greatest predicate with existential successors, witness extraction outside the co-lemma (let-such-that ghost functions), coinduction up to your own relation, induction on finite traces, distinguishing a concrete pair by unfolding a greatest predicate, {:isolate_assertions} |  |
| H065 | Diverging loops by coinduction | greatest predicate as divergence (gfp semantics), greatest lemma with explicit existential witnesses, fuel monotonicity by induction, mixing induction (fuel) with a greatest predicate |  |
| H066 | Lifting step refinement to infinite traces | generic theorem over an abstract module, discharging bodiless lemma obligations in a refinement, greatest lemma with a strengthened precondition (Inv instead of LInit), corecursive MapAbs, from a coinductive trace to a per-cycle fact by induction |  |

### 10_computer_architecture

**Before you start:** M118 → H067; M121 → H069, H070; M123 and E107 (topic 11) → H071; M125 → H072.

| ID | Title | New constructs | R |
|---|---|---|---|
| H067 | Parallel-prefix (Sklansky) adder | associativity of a monoid on circuit signals, divide-and-conquer recursion on seq, scan concatenation lemma, `{:isolate_assertions}` | R34 |
| H068 | Verifying a machine-code loop | inductive assertion method on machine code (an assertion per pc), loop invariant over machine registers, Wrap identity under bounds, induction over steps |  |
| H069 | Four-stage pipeline with load-use stall | stuttering refinement, drain order in Flush, load-use hazard, data memory in the abstraction, existential step count |  |
| H070 | Speculative fetch with any branch predictor | control-hazard squash inside the abstraction, refinement universally quantified over a predictor function, stuttering with a disjunctive step |  |
| H071 | Directory MSI with invalidation messages | transient states, message-set invariants, quantified invariants over N caches, set comprehension of messages |  |
| H072 | TSO store buffers and message passing | FIFO buffer as seq with snoc lemmas, view preservation under internal steps, invariant on buffer contents vs program order |  |

### 11_distributed_protocols

**Before you start:** M127 → almost all; M131 → H074 → H080; M130 → H075, H081; M129 → H077, H079; H073 → H081. **Pause:** before
H073, pick two majorities of three acceptors. What does the shared acceptor tell the proposer? In H076, check your invariant on a
short run before you prove a step.

| ID | Title | New constructs | R |
|---|---|---|---|
| H073 | Paxos picks a safe value | nested quantifiers with witnesses, case split on the highest reported ballot, quorum intersection, instantiating a hypothesis about an earlier vote |  |
| H074 | Chang-Roberts for any ring size | quantified ring invariant over general n, linear ring distance, per-step lemmas, Constants/WF pattern |  |
| H075 | 2PC with timeouts, any n | invariant quantified over 0 <= i < c.n, map domains for recorded votes, timeout steps, Option case splits |  |
| H076 | No false termination detection | counting channel, deficit accounting invariant (sum of explicit terms), acyclicity via ghost ranks, minimal-element argument in a case analysis |  |
| H077 | Chain replication refines a register | labelled refinement with stuttering, seq prefix invariant (<=), message invariant, seq slicing lemmas |  |
| H078 | Raft-lite log matching | invariant over node logs and ghost message snapshots, seq prefix/slice reasoning, history variable leaderLog, consistency-check lemma |  |
| H079 | Sharded KV store refines a map | map union and key removal, ownership-uniqueness invariant, sequence-number dedup invariant, abstraction via :\| |  |
| H080 | Chandy-Lamport snapshot conserves money | FIFO channel model (seq, head receive), ghost message tags, sums over seq with update/append lemmas, ordering invariant inside a channel |  |
| H081 | Single-decree Paxos agreement | multi-message inductive invariant, SafeAt/Blocks definitions over the protocol state, quorum intersection, reuse of the value-selection lemma | R45 |

### 12_network_protocols

**Before you start:** M138 → H082, H083; M127 and E107 (topic 11) → H083; E110 → H085; M139 → H086; M145 → H087. **Pause:** before
H083, write the true packet number next to its 3-bit number, across one wrap.

| ID | Title | New constructs | R |
|---|---|---|---|
| H082 | Alternating-bit protocol over a lossy FIFO | designing a phase-disjunction invariant, block-shaped channel predicates over seq indices (all old-bit then all new-bit), LossyFifo, trace induction from the three obligations |  |
| H083 | Go-Back-N with 3-bit sequence numbers | FIFO pairwise ordering invariant (`dc[j].k < dc[l].k + W` for j < l), sliding lower bound `\|out\| <= k + W`, monotone ack channel, mod-8 decoding, ghost constructor fields, drop preservation |  |
| H084 | Selective repeat: in-order delivery and a bounded buffer | received-set reasoning (acked k ==> k < rb or k in buf), contiguous-delivery function, cardinality of a subset of an interval (user induction), map invariants, per-packet ack invariant |  |
| H085 | Handshake rejects old duplicate SYNs | freshness invariants (numbers in net bounded by ISN counters, one SynAck per server ISN), implication chains over message kinds, absorbing-state reasoning |  |
| H086 | FIN takes a sequence number: graceful close | per-direction stream invariant (prefix, FIN only at \|D\|, ack <= RcvNxt), state-indexed conjuncts linking each endpoint's state to its FIN history, symmetric invariants over a tagged message set |  |
| H087 | Asynchronous distance vector is loop-free (n routers) | message monotonicity invariant (dv >= d[v]), next-hop inequality, induction on hop count, pigeonhole via set cardinality |  |
| H088 | DHCP leases never double-assign an address | state machine, SetNetwork, integer clock, timed invariant, fresh transaction ids, in-flight message invariant, inductive invariant design, trace induction, forall statement, network protocols |  |

### 13_storage_engines_and_indexes

**Before you start:** M154 → H089; M155 → H091; M149, M157 → H093; M158 → H094, H095. **Pause:** before H089, draw a full leaf
under a full parent. Overwriting an old key changes one leaf; a new key can push a separator upwards.

| ID | Title | New constructs | R |
|---|---|---|---|
| H089 | B+-tree insert with splits (fan-out 3) | your own intermediate result datatype (Fit(t) \| Split(l, sep, r)), nested match on recursive results, per-case lemmas, map-update algebra over disjoint unions, balance invariant |  |
| H090 | Extendible hashing: bucket split under a directory | bitstring-indexed directory (map over AllBits), map comprehension repointing, `seq<Bucket>` with fresh id \|buckets\|, partition of a map by a bit, multi-part data invariant, refinement of map update |  |
| H091 | LSM write path and compaction refine a map | datatypes, match in a lemma, induction with {:induction false}, sequence reshaping, stepping-stone asserts, exists witness, map override, refinement, tombstone, LSM tree |  |
| H092 | Log-structured hash store: keydir, recovery, compaction | append-only log as seq, index as derived state, snoc lemmas for a left fold, last-occurrence function, iteration over a map's keys with `:\|`, crash model (volatile index rebuilt from the durable log) |  |
| H093 | Buffer pool with LRU, pins and crash safety | argmin loop, tie-break, sentinel, early return, loop over a record, ghost view as invariant, page table, logical clock, crash model, buffer pool |  |
| H094 | Grace hash join: partition, then join each partition | partition loop building `seq<seq<(int,int)>>` with a snoc lemma for a front-recursive filter, 'matching tuples land in the same partition' lemma, multiset reasoning over a fixed 4-way split, reuse of a per-partition join loop |  |
| H095 | Sort-merge join with duplicate keys | two-pointer loop with group boundaries, three nested loops, sortedness-based skipping lemmas, Join distributing over prefix/suffix splits, Matches restricted to a key group |  |

### 14_transactions_and_recovery

**Before you start:** M161, M162 → H096; M165, M166 → H097; M161 → H098; E118 → H099; M171 → H102. **Pause:** in H096, first
justify the swap of two neighbouring operations that do not conflict.

| ID | Title | New constructs | R |
|---|---|---|---|
| H096 | Acyclic precedence graph implies serializable | equivalence relation on schedules closed under context, repeated adjacent swaps, recursive 'conflicts go forward' characterization, induction on ord |  |
| H097 | Strict 2PL orders conflicts by commit | ghost replay function over prefixes, prefix invariants with h[..n+1][..n] extensionality, ghost predicates with unbounded TxId quantifiers, contradiction with the Valid lock invariant |  |
| H098 | Basic timestamp ordering | datatypes, maps, replay function, induction on a prefix, sequence extensionality, lemma calls, forall statement, assign such that, exists witness, set comprehension, timestamp ordering, Thomas write rule, conflict serializability |  |
| H099 | Optimistic concurrency control | function-typed datatype fields, map restriction and merge, frame lemma by induction from start to p, induction on the history |  |
| H100 | MVCC readers see a consistent snapshot | per-key chains built from a global history, sorted-chain invariant, prefix-of-history lemma, latest-writer characterization of a fold |  |
| H101 | ARIES-lite: redo then undo | page projection of a global replay, redo-from-prefix lemma, reverse-order undo induction, strictness reasoning about a suffix of a page's records |  |
| H102 | Crash during undo: compensation log records | log extended by recovery's own records, 'already compensated' reasoning, redo from any consistent prefix, composition of partial and full undo |  |

### 15_security_and_sandboxing

**Before you start:** M173 → H103, H104, H108; M174 → H103; M175 → H105; M177 → H106; M178 → H107; M179 → H108. **Pause:** before
H104, resolve a path without links and then a path with one link. What is left to walk after the link?

| ID | Title | New constructs | R |
|---|---|---|---|
| H103 | RESOLVE_BENEATH paths cannot escape | induction generalized over cur with a depth slack (\|cur\| - \|root\|), prefix-of-prefix extensionality `p[..k+1][1..] == p[1..][..k]`, forall statement to transfer the prefix hypothesis to p[1..], an existential counterexample |  |
| H104 | RESOLVE_IN_ROOT with symlinks | lexicographic decreases, fuel-bounded recursive spec, done + remaining invariant, early return, generalized induction, fuel monotonicity, map lookup, seq prefix, path resolution, symlinks, sandboxing | R51 |
| H105 | Compile a Landlock ruleset to a trie | recursive datatype nested in a map (termination via `t.kids[k]`), a lemma about Insert for every query, prefix case analysis on p[0] == q[0], Granted snoc, iterative tree walk invariant `acc + Lookup(node, path[i..]) == Lookup(t, path)` |  |
| H106 | Crash-safe patch rollback | crash model, undo log, idempotent recovery, generalized induction, bounded map comprehension, witness with :\|, fold over crash points, sandbox |  |
| H107 | Verified bytecode never gets stuck | your own inductive invariant (pointwise value typing against the frame at pc, ref validity, heap object shape), preservation lemma by case split on the instruction, induction on fuel n, invariant implies not Stuck |  |
| H108 | Noninterference for a security type system | expression lemma by induction, confinement lemma (a High-context command leaves low variables unchanged), relational induction with lexicographic `decreases fuel, c` and a generalized pc, Option destructuring of intermediate states | R53 |

### 16_trading_systems_and_ledgers

**Before you start:** M184 → H109; M192 → H110, H113, H114; M187 → H111; M185 → H112, H114, H115; M194 → H113; E108 (topic 11) →
H114.

| ID | Title | New constructs | R |
|---|---|---|---|
| H109 | Limit order matching | datatypes, while loop, early return, partial fill, sum-split lemma, induction, method contracts, multiset, price-time priority, matching engine, trading systems |  |
| H110 | Pro-rata allocation with FIFO remainder | seq comprehension, nonlinear arithmetic, floor division, lemma calls, proof by contradiction, {:induction false}, sum-update lemma, forall statement, disjunctive invariant, extensionality, trading systems |  |
| H111 | Call auction uncross | datatypes, recursive spec functions, lexicographic argmax, forall statement, triggers, induction with {:induction false}, slices, extensionality, greedy allocation, guarded invariant, call auction, trading systems |  |
| H112 | Order-state reconciliation under reordered reports | witness extraction with :\|, forall statement, generalized induction hypothesis, sequence extensionality, {:induction false}, lexicographic order, channel model, membership transfer, order lifecycle, FIX OrdStatus, trading systems |  |
| H113 | Feed recovery with reorder buffer and snapshot | class invariant against a ghost log, drain loop with a weakened loop invariant, map comprehension to prune the buffer, completeness argument (every seqNo seen is below next or buffered) |  |
| H114 | Escrow refunds under re-entrant interleavings | your own inductive invariant over an interleaving model, sum-update and pointwise-sum lemmas, induction over schedules, existential witness by computation |  |
| H115 | Market maker against an adversarial market | strategy design under a frozen exchange model, exposure-based risk invariant, per-case step lemmas, ledger-from-fills identity, induction over adversarial event sequences |  |

### 17_memory_hierarchy

**Before you start:** M201 → H116; M199 → H117; E126, M197 → H118; M202 → H119, H120; M205, M206 → H121; M197 → H122, H123.
**Pause:** before H116, read one key several times. The most recent keys are not the last few operations. In H121, find the
earliest legal cycle for one bank before you add the rules that all banks share.

| ID | Title | New constructs | R |
|---|---|---|---|
| H116 | LRU refines most-recent-k | two-layer refinement (implementation to recursive Recency(t) to the declarative counting spec), set cardinality of seq elements, index/prefix reasoning, induction on append |  |
| H117 | Tree-PLRU protects the last h accesses | structural recursion on a bit tree, induction on height generalized over the access list, filter/projection lemma, concrete witness |  |
| H118 | Inclusive two-level write-back hierarchy | composed abstraction functions, inclusion invariant, back-invalidation, stutter lemmas for internal evictions, `:\|` victim choice |  |
| H119 | Invalidation protocol over FIFO channels | multi-party protocol invariant over message channels, position facts in FIFO seqs (Inv is last), seq comprehension broadcast, set-of-messages reasoning |  |
| H120 | TLB shootdown on three cores | your own inductive invariant, per-core sequence state, map injectivity, current-or-pending disjunction, two-step race, induction over a run, counterexample run, witness for a negated forall, memory hierarchy | R56 |
| H121 | Four-bank DRAM controller timing | per-bank summary registers, monotone-time pairwise lemma, sliding window of last 4 ACTs, set cardinality (min index, subset cardinality by induction) |  |
| H122 | Refresh within the retention window | counter arithmetic invariant with `/` and `%` by consts, derived ghost count of issued REFs (now / tREFI - owed), round-robin index reasoning, witness index in a lemma |  |
| H123 | FR-FCFS with a starvation cap | strengthened inductive invariant indexed by queue position, seq removal with index shift, policy case analysis, bounded-response as a safety invariant |  |
| H162 | LRU inclusion: one more frame never misses more | simulation relation between two runs of one machine with different capacities, induction on the trace generalized over both start states, NoDup and slice reasoning, snoc lemma, one lemma carrying both the state and the counting claim, counterexample by a run written out step by step | R39 |

### 18_rdma_and_collectives

**Before you start:** E129, M211 and H083 (topic 12) → H124; M213 and H075 (topic 11) → H125; M209, M214 → H126; M220 → H127;
M211, M221 → H128; M221 → H129. **Pause:** before H124, number three packets across the wrap of the counter.

| ID | Title | New constructs | R |
|---|---|---|---|
| H124 | RC transport with 24-bit PSNs over a lossy fabric | ghost true counters refined by 24-bit fields, two multiset channels, wraparound lemma, your own inductive invariant |  |
| H125 | Reader-writer lock from FETCH_ADD and CAS | counting ghost functions over `seq<PC>` and queued verbs, count-under-update lemmas, your own token invariant |  |
| H126 | Crash-atomic log append over RDMA | your own program as data, induction over program prefixes, forall over crash masks, frame lemmas on cells, case split on the tail cell |  |
| H127 | 1F1B timing: dependencies, one op per cycle, makespan | your own closed form, position-in-sequence lemmas for a concatenated Order, case analysis on warm-up/steady/cool-down segments, linear arithmetic with min |  |
| H128 | Lossless dateline ring never gets stuck | your own invariant about routes not yet completed, recursive lemma returning a maximum (highest-rank occupied buffer), existential conclusion, IsTrace witness |  |
| H129 | Deadlock freedom on a 2D torus with dimension-order routing | your own rank over a composite channel type, induction over route segments (X segment, turn, Y segment), walk induction, existential witnesses |  |

### 19_gpu_kernels

**Before you start:** M223 → H130; E131, M227 and M020 (topic 02) → H131; M233 → H134, H135; H075 (topic 11) → H135. **Pause:**
before H134, follow one buffer through two rounds. What tells you who owns it?

| ID | Title | New constructs | R |
|---|---|---|---|
| H130 | Race-free phases are order-independent (GPUVerify reduction) | datatypes with function-typed fields, ghost predicates quantifying over `seq<int>`, let-such-that (:\|) reasoning, induction on order prefixes with a closed-form invariant, frame reasoning |  |
| H131 | Blelloch work-efficient exclusive scan | recursion indexed by tree level, a reindexing sum lemma Sum(a[..2i]) == Sum(Contract(a)[..i]), induction on k, even/odd position case split |  |
| H132 | atomicAdd histogram equals the sequential histogram in any order | lemma, induction, {:induction false}, set comprehension, set cardinality, permutation, sequence slices, forall statement, atomicAdd, CUDA histogram |  |
| H133 | Shared-memory tiled GEMM kernel equals naive GEMM | Access sets over two shared arrays, a race witness, reading other threads' shared writes after a barrier, masked loads, tile-sum induction (M001's lemma lifted to shared tiles), constant-tile index algebra |  |
| H134 | mbarrier parity waits in a 4-stage async-copy pipeline | your own inductive invariant over per-stage phase counters, parity-versus-count reasoning, counting tiles per residue class (constant divisors), state-machine datatype with seq updates |  |
| H135 | Decoupled look-back single-pass scan | state machine, inductive invariant design, datatype match, discriminators, assign-such-that, sequence extensionality, behavior induction, forall statement, CUB decoupled look-back, GPU scan |  |

### 20_processes_and_scheduling

**Before you start:** M236, M243 → H136; M243, M244 → H137; M239, M244 → H138; M247 → H139; M243, M245 → H140; M244 and H125
(topic 18) → H141 → H142.

| ID | Title | New constructs | R |
|---|---|---|---|
| H136 | Process tree: every process reaches init | ghost datatype field, rank invariant, fuel-indexed function, fuel monotonicity lemma, decreases on a rank, {:induction false}, exists witness, your own inductive invariant, induction over a trace, forall statement, state machine, processes |  |
| H137 | Round-robin with time quanta: wait bound in ticks | position-weighted linear invariant over seq indices, distinctness and partition of {0,1,2} into ready/cur/blocked, index-shift lemma after removing the head, integer tick counters, trace induction |  |
| H138 | Trap frames and context switch restore user registers | stack-of-frames invariant (bottom frame == userRegs[t]), nesting depth as \|kstack\|, current-thread vs other-thread case split, seq-of-seq-of-seq updates, trace induction |  |
| H139 | Capability revocation removes exactly the descendants | loop over a shrinking map with :\| choice, ghost depth used to find a leaf (a descendant of maximal depth), stability of Up under leaf deletion, map removal cardinality for termination |  |
| H140 | IPC Call/ReplyRecv with one-shot reply capabilities | Option-valued capability field, a queue plus capability-ownership invariant, a two-phase atomic step (reply, then receive) in one transition, trace induction |  |
| H141 | Futex mutex: mutual exclusion and no lost wakeup | multi-thread pc model with `seq<Pc>`, counting invariant over thread indices (owners <= 1), atomic check-and-sleep step, a nondeterministic choice of the woken thread, quantifier over 3 threads, trace induction |  |
| H142 | Chase-Lev work-stealing deque under SC | interleaved owner/thief pc model with thread-local snapshots, CAS as an atomic conditional step, invariant over stale snapshots (t <= top), the last-element race, multiset bookkeeping, trace induction |  |

### 21_file_systems

**Before you start:** M248, M249 → H143; M248, M251 → H144; M256 → H145; M258 → H146; M259, M260 → H148; M262 → H149. **Pause:**
in H148, first show what recovery reads from a journal that a crash cut short. The state of the disk after the replay is a second
sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| H143 | realpath: resolve and canonicalize through inodes | loop with lexicographic `decreases fuel, \|rest\|`, a name stack popped on "..", a refinement invariant against a non-tail-recursive spec, WF-dependent lemmas |  |
| H144 | Directory rename keeps the tree acyclic | parent-chain loop whose termination comes from a ghost ranking witness (decreases depth[x]), subtree reasoning via existential paths, constructing a new witness by shifting a subtree's depths (map comprehension), exact characterisation of an error result |  |
| H145 | fsck: clone multiply-claimed blocks | nested loops with a growing `seen` set and a pool cursor, a pointwise content-preservation invariant across in-place copies, pairwise-distinctness invariant over a rewritten prefix |  |
| H146 | Copy-on-write write isolation | counting lemmas under a pointwise seq update, an argument that rc == 1 means the only reference, a free block being unreferenced, isolation postcondition over all other files | R57 |
| H147 | LFS segment cleaner | loop over a summary block with a liveness test, a slot cursor bounded by SEG, relocation invariant, maintaining a reverse map (summary) alongside the forward map (imap) |  |
| H148 | Journaled transactions are atomic and durable | crash model over a structured plan, parsing a journal prefix, replay as Apply of a flattened prefix, last-writer idempotence for a crash during checkpoint |  |
| H149 | Soft-updates rename: crashes only leak | your own write order checked against a frozen per-crash-point safety property (soft-updates rules: raise a link count before adding the entry; never free before removing the last pointer), set-cardinality lemmas for map updates, crash-point enumeration with a prefix-step lemma, map extensionality for the final-state equality |  |

### 22_robot_planning_and_supervisory_control

**Before you start:** M263 → H150; M266 → H151; E141 → H152. **Pause:** in H151, first show that the table says exactly where one
robot is, also while it waits at its goal.

| ID | Title | New constructs | R |
|---|---|---|---|
| H150 | RRT whose every edge is collision-free | growing parallel seqs as a tree with an ordering invariant, a nearest-neighbour scan proved equal to a recursive argmin, a collision loop over obstacles using a given lemma, parent-pointer extraction with decreases, a driver loop over an input sample stream related to a ghost fold | R69 |
| H151 | Prioritized MAPF with an exact reservation table | your own abstraction invariant over tuple sets and maps, compiled set/map membership checks, infinite-horizon case analysis (moving vs parked agents), set comprehensions over plan indices, a driver loop |  |
| H152 | Solve a safety game, then shield an agent | greatest-fixpoint iteration on sets (while true, decreases \|W\|), a set comprehension with an inner exists, strict-subset cardinality, a maximality invariant over all controlled invariants, a recursive action-search function, run induction |  |
| H153 | Sensor timestamp pairing: valid, injective, maximal | a two-pointer loop with a sum decreases, cross invariants over unused indices, monotonicity of a ghost 'used' predicate under append, forall proofs for skipped elements using sortedness |  |
| H154 | Integer trapezoidal velocity profile that stops at the goal | seq construction by concatenation (ramp up, plateau, ramp down with one repeated speed), front-recursive Sum with an append lemma, a nonlinear peak-loop invariant, a remainder loop instead of / and %, index reasoning across concatenation boundaries |  |

### 23_discrete_event_and_physics_simulation

**Before you start:** M276 → H155; M275 → H156; M277 and E107 (topic 11) → H157; M278 → H158; M280 → H159; M281 → H160; M286 →
H161. **Pause:** in H159, check momentum for one collision in one cell first.

| ID | Title | New constructs | R |
|---|---|---|---|
| H155 | An event-driven single-server queue simulator agrees with Lindley's recursion | discrete-event state machine with an earliest-event-first guard, inductive invariant discovery, relating a simulator to a recursive analytic model |  |
| H156 | Conservative parallel DES (Chandy-Misra-Bryant) never receives a straggler | multi-component state machine with FIFO channels as seqs, invariant across sender and receiver state, safe-time reasoning, Step datatype for Next |  |
| H157 | Rollback netcode: re-simulating after a misprediction reproduces the authoritative state | fold over paired input logs, ring buffer indexed by frame % 8 within a bounded window, a recursive re-simulation function with a correctness lemma, state-machine invariant over predicted vs confirmed inputs | R67 |
| H158 | In-place Life with two line buffers equals the double-buffered step | in-place array2 update with frame reasoning (rows below i are untouched), line-buffer invariants, opaque cell rule to control resource use, 8-neighbour count from mixed sources (buffers and live rows) |  |
| H159 | The HPP lattice gas conserves mass and momentum exactly | double sums over a 2-D torus, cyclic-shift invariance of a sum, congruence of sums under a per-cell invariant, linearity of Total, function-typed quantity parameter |  |
| H160 | The Abelian sandpile: every stabilization topples the same sites equally often | closed form of a fold (configuration depends only on toppling counts), least-action induction over a legal log, contradiction with stability, prefix legality | R66 |
| H161 | Sweep-line broad phase over endpoint events is sound and complete | inductive invariant design, sweep line, sorted events, positions in a sequence, multiset of pairs, induction over a fold, tie-breaking, exists witness, collision detection, broad phase |  |

## Answers

These answer the questions of [the tour in sessions](#the-tour-in-sessions).

1. By 7. The sum includes its upper end, so the new term is 7 and not 6.
2. It is larger by 2. `old` in the contract refers to the start of each call, so each call adds one.
3. `Pow2(n) * Pow2(n)`. Doubling is wrong: for `n = 0` it gives 2, but `Pow2(0)` is 1.
4. `Length(a) + 1 + Length(b)`. The element 0 is still a list node.
5. Cells 0 and 3. Cells 1 and 2 receive the copy.
6. No. `Pow2(0)` is 1, so 12 would have to be odd.
7. `Idx(9)`. The trigger is `Idx(i)`, so mentioning `Idx(8)` gives only `Good(8)`.
8. The contract says that no earlier entry is negative, and entry 1 is `-2`.
9. 9. It follows one pointer. Following two would lead back to 4.
10. Only for `k = 0`, which compares nothing. For `k = 1` the first elements `n + 1` and `n + 2` already differ.
