# Dafny catalog

Part of the v3 build spec (`plan/BUILD_SPEC.md`). Entries are designs, not built problems.
IDs are the planned final IDs (BUILD_SPEC §3.2); the tree wins if they disagree.

| | Easy | Medium | Hard |
|---|---|---|---|
| total after v3 | 145 | 286 | 161 |

## Contents

- [Old → new IDs](#old--new-ids)
- [Easy: tour](#easy-tour)
- [Topics](#topics) (one file per topic)
- [Integration changes](#integration-changes)
- [Change log](#change-log)

## Old → new IDs

Input for `plan/migrate-dafny.json` (BUILD_SPEC §6.1).

| Old | New | Tier | Topic folder | Title |
|---|---|---|---|---|
| E01 | E001 | easy | (easy, flat) | Absolute value |
| E02 | E002 | easy | (easy, flat) | Max of two |
| E03 | E003 | easy | (easy, flat) | Min as a function |
| E04 | E004 | easy | (easy, flat) | Leap year |
| E05 | E005 | easy | (easy, flat) | Sum of a range |
| E06 | E006 | easy | (easy, flat) | Sum 0..n by loop |
| E07 | E007 | easy | (easy, flat) | Factorial by for-loop |
| E08 | E008 | easy | (easy, flat) | All positive |
| E09 | E009 | easy | (easy, flat) | Adjacent equal pair |
| E10 | E010 | easy | (easy, flat) | Array sum |
| E11 | E011 | easy | (easy, flat) | Increment all |
| E12 | E012 | easy | (easy, flat) | Rotate left |
| E13 | E013 | easy | (easy, flat) | Set filter and symmetric difference |
| E14 | E014 | easy | (easy, flat) | Swap |
| E15 | E015 | easy | (easy, flat) | Histogram increment |
| E16 | E016 | easy | (easy, flat) | A square witness |
| E17 | E017 | easy | (easy, flat) | Sum of odd numbers |
| E18 | E018 | easy | (easy, flat) | Product of powers |
| E19 | E019 | easy | (easy, flat) | Shape area |
| E20 | E020 | easy | (easy, flat) | Positive integers |
| E21 | E021 | easy | (easy, flat) | Distance on nat |
| E22 | E022 | easy | (easy, flat) | Division with remainder |
| E23 | E023 | easy | (easy, flat) | Generic replace |
| E24 | E024 | easy | (easy, flat) | All powers positive |
| E25 | E025 | easy | (easy, flat) | Max element value |
| E26 | E026 | easy | (easy, flat) | Pick from a set |
| E27 | E027 | easy | (easy, flat) | Uppercase string |
| E28 | E028 | easy | (easy, flat) | Find with Option |
| E29 | E029 | easy | (easy, flat) | Integer list length |
| E30 | E030 | easy | (easy, flat) | Length of append |
| E31 | E031 | easy | (easy, flat) | Move money |
| E32 | E032 | easy | (easy, flat) | Call a lemma |
| E33 | E033 | easy | (easy, flat) | Array of squares |
| E34 | E034 | easy | (easy, flat) | Double in place |
| E35 | E035 | easy | (easy, flat) | Integer range |
| E36 | E036 | easy | (easy, flat) | Mean of two |
| E37 | E037 | easy | (easy, flat) | Blit |
| E38 | E038 | easy | (easy, flat) | Compose |
| E39 | E039 | easy | (easy, flat) | Count digits |
| E40 | E040 | easy | (easy, flat) | Slice of a slice |
| E41 | E041 | easy | (easy, flat) | Set image and map comprehension |
| E42 | E042 | easy | (easy, flat) | Even plus even |
| E43 | E043 | easy | (easy, flat) | Recursive maximum |
| E44 | E044 | easy | (easy, flat) | Horner's rule |
| E45 | E045 | easy | (easy, flat) | Strip factors of two |
| M14 | M001 | medium | 01_specs_lemmas_proof_engineering | Sum of a concatenation |
| M15 | M002 | medium | 01_specs_lemmas_proof_engineering | Assert by |
| M16 | M003 | medium | 01_specs_lemmas_proof_engineering | Lemma for every element |
| M20 | M004 | medium | 01_specs_lemmas_proof_engineering | Mutual recursion |
| M19 | M005 | medium | 01_specs_lemmas_proof_engineering | Ackermann |
| M17 | M009 | medium | 01_specs_lemmas_proof_engineering | Opaque function |
| M18 | M010 | medium | 01_specs_lemmas_proof_engineering | Triggers |
| M32 | M012 | medium | 01_specs_lemmas_proof_engineering | Function by method |
| M28 | M013 | medium | 01_specs_lemmas_proof_engineering | Result and :- |
| M01 | M014 | medium | 02_arrays_search_sort_partition | Linear search |
| M04 | M015 | medium | 02_arrays_search_sort_partition | Is sorted |
| M02 | M016 | medium | 02_arrays_search_sort_partition | Count occurrences |
| M45 | M017 | medium | 02_arrays_search_sort_partition | All distinct |
| M39 | M018 | medium | 02_arrays_search_sort_partition | Elements to set |
| M03 | M019 | medium | 02_arrays_search_sort_partition | Reverse in place |
| M13 | M020 | medium | 02_arrays_search_sort_partition | Prefix sums |
| M37 | M021 | medium | 02_arrays_search_sort_partition | Filter into a fresh array |
| M33 | M022 | medium | 02_arrays_search_sort_partition | Matrix transpose |
| M05 | M023 | medium | 02_arrays_search_sort_partition | Binary search |
| M36 | M026 | medium | 02_arrays_search_sort_partition | Two-sum on a sorted array |
| M11 | M027 | medium | 02_arrays_search_sort_partition | Dedup a sorted sequence |
| M10 | M028 | medium | 02_arrays_search_sort_partition | Merge two sorted sequences |
| M38 | M029 | medium | 02_arrays_search_sort_partition | Partition evens first |
| M21 | M031 | medium | 03_functional_data_structures | Generic list append |
| M22 | M032 | medium | 03_functional_data_structures | List reverse involution |
| M34 | M033 | medium | 03_functional_data_structures | Map and filter |
| M23 | M034 | medium | 03_functional_data_structures | Tree mirror |
| M24 | M042 | medium | 04_objects_and_dynamic_frames | Counter class |
| M27 | M043 | medium | 04_objects_and_dynamic_frames | Two-state lemma |
| M25 | M044 | medium | 04_objects_and_dynamic_frames | Growable stack |
| M26 | M052 | medium | 04_objects_and_dynamic_frames | Shapes trait |
| M06 | M054 | medium | 05_number_theory_and_arithmetic | Fibonacci |
| M08 | M055 | medium | 05_number_theory_and_arithmetic | Integer square root |
| M07 | M056 | medium | 05_number_theory_and_arithmetic | Fast exponentiation |
| M43 | M057 | medium | 05_number_theory_and_arithmetic | Sum of cubes |
| M29 | M058 | medium | 05_number_theory_and_arithmetic | Byte newtype |
| M30 | M059 | medium | 05_number_theory_and_arithmetic | Bit tricks |
| M09 | M061 | medium | 05_number_theory_and_arithmetic | GCD by Euclid |
| M44 | M069 | medium | 06_graphs_and_dynamic_programming | Reachability |
| M12 | M079 | medium | 07_strings_parsing_encodings | Palindrome check |
| M40 | M082 | medium | 07_strings_parsing_encodings | Word frequency |
| M35 | M083 | medium | 07_strings_parsing_encodings | Run-length encoding |
| M42 | M084 | medium | 07_strings_parsing_encodings | Binary round trip |
| M31 | M104 | medium | 09_refinement_modules_coinduction | Modules |
| M41 | M107 | medium | 09_refinement_modules_coinduction | Functional queue |
| H03 | H008 | hard | 02_arrays_search_sort_partition | Dutch national flag |
| H01 | H009 | hard | 02_arrays_search_sort_partition | Insertion sort |
| H02 | H010 | hard | 02_arrays_search_sort_partition | Merge sort |
| H09 | H012 | hard | 02_arrays_search_sort_partition | Quicksort |
| H06 | H017 | hard | 02_arrays_search_sort_partition | Binary heap insert |
| H05 | H019 | hard | 03_functional_data_structures | Binary search tree |
| H04 | H025 | hard | 04_objects_and_dynamic_frames | Circular buffer queue |
| H08 | H039 | hard | 06_graphs_and_dynamic_programming | Maximum subarray |
| H10 | H042 | hard | 06_graphs_and_dynamic_programming | Longest common subsequence |
| H07 | H054 | hard | 08_languages_compilers_automata | Expression compiler |

## Easy: tour

E001–E045 are the old E01–E45, unchanged and in the same order (see `SYLLABUS.md`).
The tour additions below follow. Each introduces one construct the topics need.

**Coverage notes:**

- Probe files: /private/tmp/claude-501/-Users-psixyzt-code-learn-fv-mini-ex/ddbeac06-29d7-4ce7-87d4-522fbd965e93/scratchpad/catalog/dafny_tour/ (p0NN_*.dfy = solutions or construct probes, *_neg*.dfy = must-fail variants, s0NN*.dfy = stubs checked to type-check and fail). The 30 entries are E046-E075 in teaching order: ghost/proof engineering (E046-E052), collection and data syntax (E053-E064), objects (E065-E068), modules (E069-E070), bit-vectors (E071), inductive/coinductive (E072-E075).
- ID COLLISION: the topic catalogs already assign E046-E085 to topic warm-ups (01: E046-E048, ... 17: E083-E085). BUILD_SPEC §3/§7 puts the tour first, so every topic warm-up must be renumbered to start at E076, and the 'old -> new IDs' table in plan/catalog/dafny.md must be regenerated.
- DESIGN §8 Dafny easy items: all are covered by E01-E45 (per SYLLABUS's coverage table). The additions add no new easy-checklist item, only topic prerequisites.
- DESIGN §8 Dafny medium items covered at easy level by these additions (the old mediums remain as applications, and their cards should stop marking these as new): classes/constructor/modifies this (E064 vs M24/M042), opaque + reveal (E049 vs M17/M008), {:trigger} (E051 vs M18/M009), lexicographic decreases (E052 vs M19/M005), mutual recursion (E062 vs M20/M004), assert ... by (E050 vs M15/M002), failure-compatible Result and :- (E060 vs M28/M012), bv8 (E070 vs M30/M059), module/import (E068/E069 vs M31), plus the class Valid() predicate (E066, a part of the M25 item).
- DESIGN §8 Dafny medium items STILL uncovered by E01-E45 + E046-E074 (they stay with the mediums/hards): shared R problems on arrays (R04-R13, R15-R18; medium by design); `ghost var Repr: set<object>` dynamic frames with fresh(Repr - old(Repr)) (M25/H04); `ghost var Contents: seq<T>` abstraction (M25/H04); generic `datatype List<T>`/`Tree<T>` with lemmas (E28/E29 give a generic Option and an int list only; M21-M23); `trait` + `extends` (M26/M043); `twostate` lemmas / `old` in lemmas (M27/M044); `newtype` with a range (M29/M058); `function ... by method` (M32/M011). All §8 hard ideas are hard by design (H01-H10).
- Topic constructs deliberately NOT in the tour, because a topic's own warm-up already introduces them: {:fuel}/unfolding depth (01 warm-up 'Unfolding depth'), lemma call inside a function body `L(x); e` (01 'Lemma call inside an expression'), `hide *; reveal F, G` (01 'Hide and reveal statements'), seq prefix `<=`/`<` (07 'Starts with'), map key removal `m - {k}` (17 'Flush one dirty line'), seq update `s[i := v]` (13 'Bloom filter insert'), modifies a set of objects + aggregate forall over objects (04 'Increment every cell in a set'), reads-clause framing (04 'The reads clause is the frame'). All of these compile at the pin (p080_misc.dfy).
- Topic constructs still without an easy introduction anywhere (tour or warm-up); the topic's first medium must carry them on its card: {:isolate_assertions} (01, 07, 09, 10; compiles, p080, but no deterministic 1-3 min need for it was found); {:autocontracts} (04, one problem); `older` parameters and twostate lemmas (04); `unchanged(...)` and `label L:` / `old@L(e)` (04; compile, p080, but labels are never forced, since old() with a split invariant always works); loop `modifies` clauses (04, H10); set comprehensions over objects (04); bodyless method with only a modifies clause (20; compiles with no warning, p080); `const` declarations + subset types over a const (11, 12, 16, 17; trivial, compiles, p080); `:|` with several variables (05); iset/imap (09, p078) and replaceable/replaces (09, p079); explicit `decreases t, 1` / `decreases ts, 0` for mutual lemmas (03; not needed for the plain tree/forest shape, so 03 must show the shape that needs it); newtype with range for bytes (05, 07; old M29/M058).
- Checker-enforcement caveat: in E050 (assert-by vs a top-level reveal), E054 (destructuring vs direct slicing) and E059 (break vs a short-circuit guard), the checker cannot force the taught construct; the guide's probes and H3 carry it. In E063 the `<!S>` variance must be frozen, because a stub without it fails resolution and stubs must type-check. Resolution errors (E046 calling a ghost predicate, E061 reading a ghost field, E063 missing variance) cannot be `// ?` probes in guide.dfy, since they break the whole file; describe them in the entry text and the cheatsheet's 'Reading the verifier output' table instead.
- Traps measured at the pin, for cards and NOTE lines: bit-vector `|` binds tighter than `<<` (E070); a lemma's default decreases is its first parameter, so codatatype lemmas indexed by k need `decreases k` (E072, E073); `insufficient reads clause` is a verification error, not a resolution error, so stubs may omit reads (E066); spec clauses may appear in any order, so a hole can be a single clause after END SPEC (E052, E067).

| ID | Title | Construct |
|---|---|---|
| E046 | Ghost predicate vs compiled code | ghost predicate / ghost function, ghost vs compiled contexts (resolution error when compiled code calls ghost), witness assert |
| E047 | Ghost parameter as a promise | ghost method parameter (erased at run time, usable in invariants/decreases), ghost out-parameter `returns (r: int, ghost g: nat)` shown on the card |
| E048 | Lemma that returns its witness | lemma with out-parameters (`lemma L(..) returns (k: T)`), binding a lemma result |
| E049 | Opaque function | `opaque function`, `reveal F();` statement |
| E050 | Reveal inside assert-by | `assert P by { ... }` (proof scoped to one assertion; facts inside do not leak) |
| E051 | Explicit trigger | `{:trigger t}` on a quantifier; instantiation happens only when a matching term is present |
| E052 | Lexicographic decreases | lexicographic tuple `decreases a, b`, default decreases = parameters in order |
| E053 | Multiset multiplicity | multiset multiplicity `m[x]`, multiplicity update `m[x := n]` |
| E054 | Split and rotate with a tuple | tuple types and literals `(a, b)`, tuple destructuring `var (a, b) := e;` in statements and in expressions |
| E055 | Kleene conjunction | match on a tuple scrutinee `match (a, b)`, wildcard `_` and overlapping cases (first match wins) |
| E056 | Multiplication table | `array2<T>`, `new T[m, n]((i, j) => e)`, `Length0`/`Length1`, `t[i, j]` |
| E057 | Inversion pairs | set comprehension with two bound variables and a tuple term |
| E058 | Disjoint map union | map union `m1 + m2` (right-biased override), disjointness `!!`, `.Keys` |
| E059 | First negative with break | `break` in a while loop; after the loop the verifier knows 'guard false or broke' |
| E060 | Two digits with :- | failure-compatible datatype (IsFailure/PropagateFailure/Extract), `:-` elision in a function expression |
| E061 | Deposit with a ghost history | ghost constructor field in a datatype (erased; compiled code may update but not read it) |
| E062 | Leaves of a rose tree | datatype nested through `seq<...>`, mutual recursion across a tree and its forest, default termination via 'element of a seq field is smaller than the datatype' |
| E063 | A DFA as a record of functions | function-typed datatype fields, lambdas stored in a datatype, the variance annotation `<!S>` required when S appears left of an arrow, `const` with a datatype value |
| E064 | A cell object | `class`, field, `constructor`, `new C(args)`, `modifies this`, `old(field)` |
| E065 | Next value or own value | nullable class type `C?` vs non-null `C`, `null`, the 'target object might be null' obligation |
| E066 | Class invariant Valid() | `ghost predicate Valid() reads this` class invariant, `reads this` on functions over fields |
| E067 | Modify one field only | field-granular frame expressions ``c`f`` in modifies (and reads) |
| E068 | Use only what is exported | `module`, `import X = M`, export set `export provides ... reveals ...` (signature-only vs full definition) |
| E069 | Refine an abstract max | `abstract module`, bodiless function in an abstract module, `module B refines A`, abstract import `import S : Spec` and its concrete instantiation `import S = Impl` |
| E070 | Two bytes into a halfword | bit-vector types bv8/bv16, `as` conversions between widths and to int, `<<`, `>>`, `\|`; `!` and `^` on the card |
| E071 | Even by rules | `least predicate` (inductive definition), `least lemma` (induction on derivations, implicit prefix predicate Ev#[k]) |
| E072 | Stream of evens | `codatatype`, corecursive (guarded, non-terminating) function, inductive lemma over an index into a stream |
| E073 | Increment equals shift, up to depth k | prefix equality `s ==#[k] t` on codatatypes, k: nat |
| E074 | Every element at least m | `greatest predicate` (coinductive definition), `greatest lemma` (coinduction; recursive calls need no decreases) |

#### E046 · Ghost predicate vs compiled code

`ghost_predicate_even` · easy · 1-3 min

- **Spec:** Frozen: `ghost predicate IsEven(n: int) { exists k :: n == 2 * k }` and `method Even(n: int) returns (b: bool) ensures b <==> IsEven(n)`. Implement Even in compiled code. It may not call IsEven: the resolver rejects a ghost predicate in a compiled assignment. Prove the existential direction with a witness assertion.
- **Constructs:** ghost predicate / ghost function, ghost vs compiled contexts (resolution error when compiled code calls ghost), witness assert
- **Notes:** Probe p046: `b := n % 2 == 0;` alone FAILS (postcondition); it needs `if b { assert n == 2 * (n / 2); }`. `b := IsEven(n);` is a resolution error, so that line goes in the guide as text or a comment, never as a probe that breaks the file. E42's card already mentions `ghost predicate` in a gloss; this is the first problem built on the ghost/compiled split. Warms topics 02, 03, 07, 09-12, 14, 17-20 (every Init/Next/Inv/abstraction function is ghost).

#### E047 · Ghost parameter as a promise

`ghost_parameter_index` · easy · 2-3 min

- **Spec:** Frozen: `method FindIndex(s: seq<int>, x: int, ghost w: nat) returns (i: nat) requires w < |s| && s[w] == x ensures i < |s| && s[i] == x ensures forall k :: 0 <= k < i ==> s[k] != x`, plus a frozen test method that calls `FindIndex([5, 7, 9], 9, 2)` and asserts the result is 2. Implement it with a while loop. Its termination measure and bound mention only the ghost parameter: `invariant i <= w`, `decreases w - i`.
- **Constructs:** ghost method parameter (erased at run time, usable in invariants/decreases), ghost out-parameter `returns (r: int, ghost g: nat)` shown on the card
- **Notes:** Probe p047 verifies, including a ghost out-parameter method. Trap: compiled code may not branch on w. Warms 04, 06 (ghost out-params), 16 (constructors with ghost params), 17, 21.

#### E048 · Lemma that returns its witness

`lemma_out_parameter` · easy · 1-2 min

- **Spec:** Frozen: `lemma Third(n: int) returns (k: int) requires n % 3 == 0 ensures n == 3 * k` and `lemma MultipleOfThree(n: int) requires n % 3 == 0 ensures exists j :: n == 3 * j`. Prove Third by assigning its out-parameter. Prove MultipleOfThree by calling it, `var k := Third(n);`, so the witness enters the context.
- **Constructs:** lemma with out-parameters (`lemma L(..) returns (k: T)`), binding a lemma result
- **Notes:** Probe p048: an empty MultipleOfThree FAILS (no witness for the exists). It verifies with the call. This contrasts with E42's `:|`: a lemma with returns produces witnesses, and `:|` consumes them. Warms 05, 06, 18 (lemmas that return witnesses).

#### E049 · Opaque function

`opaque_function_reveal` · easy · 1-2 min

- **Spec:** Frozen: `opaque function Clamp(x: int): int { if x < 0 then 0 else if x > 10 then 10 else x }` and `lemma ClampRange(x: int) ensures 0 <= Clamp(x) <= 10`. Prove the lemma; the body is invisible until `reveal Clamp();`.
- **Constructs:** `opaque function`, `reveal F();` statement
- **Notes:** Probe p049: an empty body fails with 2 errors, and `reveal Clamp();` verifies. This is the same construct as old M17 (new M008): M008 stays as the medium application, and its card should stop marking opaque as new. Topic 04's warm-up E056 says opaque is 'known from 01'; with this entry it comes from the tour instead. Warms 01, 02 (opaque ghost predicates), 04, 07, 10, 19.

#### E050 · Reveal inside assert-by

`assert_by_local_reveal` · easy · 1-2 min

- **Spec:** Frozen: the opaque Clamp from the previous problem and `lemma ClampSum() ensures Clamp(5) + Clamp(20) == 15`. Prove it with two `assert Clamp(c) == v by { reveal Clamp(); }` steps, so the definition stays hidden outside each by-block.
- **Constructs:** `assert P by { ... }` (proof scoped to one assertion; facts inside do not leak)
- **Notes:** Probe p050: after `assert Clamp(5) == 5 by { reveal Clamp(); }`, a plain `assert Clamp(20) == 10;` FAILS. That is the guide's ✗-unknown probe, and it shows that nothing leaks. The checker cannot force the by-form, because a top-level reveal also passes; H3 uses the by-form. Overlaps old M15 (new M002 'Assert by'): retag M002 as an application. Used in every topic.

#### E051 · Explicit trigger

`explicit_trigger` · easy · 1-3 min

- **Spec:** Frozen: `function Idx(i: int): int { i }`, a bodiless `ghost predicate Good(i: int)`, and `lemma UseIt() requires forall i {:trigger Idx(i)} :: Good(i) ensures Good(7)`. Make the quantifier fire by mentioning a term that matches its trigger, e.g. `assert Idx(7) == 7;`.
- **Constructs:** `{:trigger t}` on a quantifier; instantiation happens only when a matching term is present
- **Notes:** Probe p051: an empty body FAILS (postcondition), and the assert of Idx(7) verifies. A bodiless ghost predicate gives no warning at 4.11 (s051 resolves and verifies clean). Overlaps old M18 (new M009). Warms 01, 02, 06, 08, 16 and H06/H10.

#### E052 · Lexicographic decreases

`lexicographic_decreases` · easy · 1-2 min

- **Spec:** Frozen: `function Moves(col: nat, row: nat): nat ensures Moves(col, row) == 10 * row + col`. The body (outside the spec) is given: `if col > 0 then 1 + Moves(col - 1, row) else if row > 0 then 1 + Moves(9, row - 1) else 0`. Add the missing termination measure `decreases row, col`; the default measure, `col, row` in parameter order, fails at the call `Moves(9, row - 1)`.
- **Constructs:** lexicographic tuple `decreases a, b`, default decreases = parameters in order
- **Notes:** Probe p052: without the clause, 'cannot prove termination; try supplying a decreases clause'. With `decreases row, col` it verifies, including the ensures. The hole is a missing clause, so the spec region must end before the decreases line (clause order is free in Dafny 4.11: s068 confirms ensures-before-modifies). Overlaps old M19 Ackermann (new M005). Warms 01, 03 (`decreases t, 1`), 05, 21 (`decreases fuel, |p|`).

#### E053 · Multiset multiplicity

`multiset_multiplicity` · easy · 1-2 min

- **Spec:** Implement `function AddCopies(m: multiset<int>, x: int, k: nat): multiset<int>` with frozen `ensures AddCopies(m, x, k)[x] == m[x] + k` and `ensures forall y :: y != x ==> AddCopies(m, x, k)[y] == m[y]`. The intended body is the multiplicity update `m[x := m[x] + k]`. The stub returns `m`.
- **Constructs:** multiset multiplicity `m[x]`, multiplicity update `m[x := n]`
- **Notes:** Probe p054 verifies. The card can also show `multiset(s + [3])[3] == multiset(s)[3] + 1`, which is automatic (probe p054 `Probe`). Warms 01 and 02 (counting arguments in sort/partition).

#### E054 · Split and rotate with a tuple

`tuple_destructuring` · easy · 2-3 min

- **Spec:** Implement `function SplitAt(s: seq<int>, k: nat): (seq<int>, seq<int>) requires k <= |s|` with frozen `ensures var (l, r) := SplitAt(s, k); l + r == s && |l| == k`. Then implement `method Rotate(s: seq<int>, k: nat) returns (t: seq<int>) requires k <= |s| ensures t == s[k..] + s[..k]`, destructuring the call with `var (l, r) := SplitAt(s, k);`.
- **Constructs:** tuple types and literals `(a, b)`, tuple destructuring `var (a, b) := e;` in statements and in expressions
- **Notes:** Probe p054b verifies; stub s054b `([], [])` fails. Rotate can be written without the call, and the checker cannot force destructuring; H3 shows it. Warms 03 (`var (a, f, b) := e;`) and 13.

#### E055 · Kleene conjunction

`match_on_pair` · easy · 1-2 min

- **Spec:** Frozen: `datatype Tri = F | U | T` and `function And3(a: Tri, b: Tri): Tri` with ensures: (1) `(a == F || b == F) ==> And3(a, b) == F`; (2) `(a == T && b == T) ==> And3(a, b) == T`; (3) `(a == U && b != F) || (b == U && a != F) ==> And3(a, b) == U`. Implement it with one `match (a, b)` using wildcard patterns: `case (F, _) => F case (_, F) => F case (T, T) => T case _ => U`.
- **Constructs:** match on a tuple scrutinee `match (a, b)`, wildcard `_` and overlapping cases (first match wins)
- **Notes:** Probe p056 verifies; the stub `U` fails (1). Warms 03 (tuple scrutinees, nested patterns) and 20 (`match (s, e)`).

#### E056 · Multiplication table

`array2_initializer` · easy · 1-2 min

- **Spec:** Frozen: `method Table(m: nat, n: nat) returns (t: array2<int>) ensures fresh(t) && t.Length0 == m && t.Length1 == n ensures forall i, j :: 0 <= i < m && 0 <= j < n ==> t[i, j] == i * j`. Implement it in one line with the two-argument initializer `new int[m, n]((i, j) => i * j)`.
- **Constructs:** `array2<T>`, `new T[m, n]((i, j) => e)`, `Length0`/`Length1`, `t[i, j]`
- **Notes:** Probe p058 verifies at the strict limit. The tour has no array2 before this; old M33 (new M021 matrix transpose) and H10 assume it. Warms 02, 06 (DP tables), 08 (array2 with set-valued cells), 18, 20.

#### E057 · Inversion pairs

`set_of_pairs` · easy · 1-2 min

- **Spec:** Implement `function Inversions(s: seq<int>): set<(int, int)>` with frozen `ensures forall i, j :: (i, j) in Inversions(s) <==> 0 <= i < j < |s| && s[i] > s[j]`, as a set comprehension over two bound variables with a tuple term: `set i, j | 0 <= i < j < |s| && s[i] > s[j] :: (i, j)`.
- **Constructs:** set comprehension with two bound variables and a tuple term
- **Notes:** Probe p059 verifies; the stub `{}` fails. E41 had only a one-variable image. Warms 03, 11, 14 (conflict and precedence pairs), 21 (pairs and their cardinality).

#### E058 · Disjoint map union

`disjoint_map_union` · easy · 1-2 min

- **Spec:** Implement `function Merge(m1: map<int, int>, m2: map<int, int>): map<int, int> requires m1.Keys !! m2.Keys` with frozen ensures: `Merge(m1, m2).Keys == m1.Keys + m2.Keys`, `forall k :: k in m1 ==> Merge(m1, m2)[k] == m1[k]` and `forall k :: k in m2 ==> Merge(m1, m2)[k] == m2[k]`. The body is the map union `m1 + m2`.
- **Constructs:** map union `m1 + m2` (right-biased override), disjointness `!!`, `.Keys`
- **Notes:** Probe p060: the same body WITHOUT the `!!` requires fails the m1 clause, because `+` lets m2 win. That is the guide probe. The stub `m1` fails. Key removal `m - {k}` is left to topic 17's warm-up (currently E083 'Flush one dirty line'). Warms 03, 11, 13, 17.

#### E059 · First negative with break

`loop_break` · easy · 1-3 min

- **Spec:** Frozen: `method FirstNeg(s: seq<int>) returns (i: nat) ensures i <= |s| ensures i < |s| ==> s[i] < 0 ensures forall k :: 0 <= k < i ==> s[k] >= 0`. Implement it as `while i < |s|` whose body leaves with `break` when `s[i] < 0`, with invariants `i <= |s|` and `forall k :: 0 <= k < i ==> s[k] >= 0`.
- **Constructs:** `break` in a while loop; after the loop the verifier knows 'guard false or broke'
- **Notes:** Probe p061 verifies. A short-circuit guard `i < |s| && s[i] >= 0` also works, so the checker cannot force break. The card's NOTE: invariants are not re-checked at a break. Warms 16 (while with break).

#### E060 · Two digits with :-

`failure_compatible_result` · easy · 2-3 min

- **Spec:** Frozen: `datatype Result<T> = Ok(value: T) | Err(msg: string)` with members `IsFailure()`, `PropagateFailure<U>()` and `Extract()`, and `function Digit(c: char): Result<int>`. Implement `function TwoDigits(a: char, b: char): Result<int>` with frozen ensures: both digits Ok ==> `TwoDigits(a, b) == Ok(10 * Digit(a).value + Digit(b).value)`; `Digit(a).Err? ==> TwoDigits(a, b) == Err(Digit(a).msg)`; `Digit(a).Ok? && Digit(b).Err? ==> TwoDigits(a, b) == Err(Digit(b).msg)`. Write it with `var x :- Digit(a); var y :- Digit(b); Ok(10 * x + y)`.
- **Constructs:** failure-compatible datatype (IsFailure/PropagateFailure/Extract), `:-` elision in a function expression
- **Notes:** Probe p062b verifies, and the stub `Err("TODO")` fails 3 postconditions. A first draft whose ensures were only implications from Ok? was passed by the Err stub, so keep the three equality clauses. `:-` also works in methods (probe p062 `TwoDigitsM`). There is no Std.Wrappers: the file declares its own Result. Overlaps old M28 (new M012). Warms 01 and 07 (parsers).

#### E061 · Deposit with a ghost history

`ghost_datatype_field` · easy · 1-2 min

- **Spec:** Frozen: `datatype Acct = Acct(bal: int, ghost deposits: seq<nat>)` and `method Deposit(a: Acct, x: nat) returns (b: Acct) ensures b.bal == a.bal + x ensures b.deposits == a.deposits + [x]`. Implement it in compiled code with one datatype update that sets both fields: `a.(bal := a.bal + x, deposits := a.deposits + [x])`.
- **Constructs:** ghost constructor field in a datatype (erased; compiled code may update but not read it)
- **Notes:** Probe p063 verifies: a compiled update of a ghost field is allowed. Reading it in compiled code, `n := |a.deposits|;`, is a resolution error ('a ghost field is allowed only in specification contexts'), so it goes in the guide as text, not as a probe. Warms 11, 12 (ghost constructor fields), 17 (states with ghost traces), 20.

#### E062 · Leaves of a rose tree

`rose_tree_leaves` · easy · 2-3 min

- **Spec:** Frozen: `datatype Rose = Node(val: int, kids: seq<Rose>)`, mutually recursive `Size(t) = 1 + SizeAll(t.kids)` and `SizeAll(ts)` (sum over the seq), and a test lemma asserting `Leaves(Node(1, [Node(2, []), Node(3, [Node(4, [])])])) == 2`. Implement the mutually recursive pair `function Leaves(t: Rose): nat ensures 1 <= Leaves(t) <= Size(t)` (1 if no kids, else LeavesAll(t.kids)) and `function LeavesAll(ts: seq<Rose>): nat ensures LeavesAll(ts) <= SizeAll(ts) ensures ts != [] ==> LeavesAll(ts) >= 1`.
- **Constructs:** datatype nested through `seq<...>`, mutual recursion across a tree and its forest, default termination via 'element of a seq field is smaller than the datatype'
- **Notes:** Probe p064b verifies with no decreases clauses. Termination was automatic for both mutual functions and for mutual lemmas (p064: the lemmas' termination checks passed). The explicit `decreases t, 1` / `decreases ts, 0` of topic 03 is not needed for this shape; topic 03 should introduce it where it is needed. Warms 03 (nested datatypes, mutual lemmas) and 08.

#### E063 · A DFA as a record of functions

`dfa_function_fields` · easy · 1-3 min

- **Spec:** Frozen: `datatype DFA<!S> = DFA(start: S, step: (S, char) -> S, accept: S -> bool)`, `function Run<S>(d: DFA<S>, s: S, w: string): S` (a left fold of d.step over w, `decreases |w|`), `predicate Accepts<S>(d, w) { d.accept(Run(d, d.start, w)) }`, and `lemma Test() ensures Accepts(EvenAs, "aba") && Accepts(EvenAs, "") && !Accepts(EvenAs, "ab") && !Accepts(EvenAs, "bab")`. Define `const EvenAs: DFA<bool>` (accepts strings with an even number of 'a') with lambdas for step and accept.
- **Constructs:** function-typed datatype fields, lambdas stored in a datatype, the variance annotation `<!S>` required when S appears left of an arrow, `const` with a datatype value
- **Notes:** Probe p066_neg: `datatype DFA<S>` with an arrow field is a resolution ERROR ('used left of an arrow ... try -S or !S'). The stub must type-check, so `<!S>` is frozen and taught by the card and the guide text, and the hole is the const (stub s064 `DFA(false, (s, c) => s, s => false) // TODO` fails). Warms 08 (`<!S>`, (S, char) -> S), 14 (DB -> DB fields), 19 (datatypes with function-typed fields).

#### E064 · A cell object

`cell_class` · easy · 1-2 min

- **Spec:** Frozen: `class Cell { var val: int; constructor (v: int) ensures val == v; method Add(x: int) modifies this ensures val == old(val) + x }` and a test method `var c := new Cell(3); c.Add(4); assert c.val == 7;`. Write the constructor and Add bodies.
- **Constructs:** `class`, field, `constructor`, `new C(args)`, `modifies this`, `old(field)`
- **Notes:** Probe p067 verifies; the stub s065 with empty bodies type-checks and fails 2 postconditions. This is the same construct as old M24 Counter class (new M042): consider dropping M042 or rescoping it to `fresh` plus a second object. Warms 04, 15, 16, 21, and topic 04's warm-up E055, which assumes a Cell class.

#### E065 · Next value or own value

`nullable_reference` · easy · 1-2 min

- **Spec:** Frozen: `class Node { var val: int; var next: Node? }` and `method NextVal(n: Node) returns (v: int) ensures n.next != null ==> v == n.next.val ensures n.next == null ==> v == n.val`. Implement it, testing for null before dereferencing.
- **Constructs:** nullable class type `C?` vs non-null `C`, `null`, the 'target object might be null' obligation
- **Notes:** Probe p068_neg: `v := n.next.val;` without a test gives 'target object might be null'. That is the guide probe. Warms 04 (linked nodes `Node?`).

#### E066 · Class invariant Valid()

`class_valid_predicate` · easy · 2-3 min

- **Spec:** Frozen: `class Range` with fields `lo, hi: int`; `constructor (a: int, b: int) requires a <= b ensures Valid() && lo == a && hi == b`; `method Widen(d: nat) requires Valid() modifies this ensures Valid() && lo == old(lo) - d && hi == old(hi) + d`; and `function Width(): nat requires Valid() reads this { hi - lo }`. Write `ghost predicate Valid()`, which is outside the spec and stubbed as `{ true }` without a reads clause. It needs `reads this` and the body `lo <= hi`. Also write the constructor and Widen bodies.
- **Constructs:** `ghost predicate Valid() reads this` class invariant, `reads this` on functions over fields
- **Notes:** Probe p069_neg: a Valid() that reads fields without `reads this` gives 'insufficient reads clause'. That is a VERIFICATION error at 4.11, not a resolution error, so a stub without the reads clause still type-checks. Stub s067 fails 4 obligations, including Width's nat constraint, so `true` cannot trivialize Valid. Repr/fresh(Repr) stays with M25/H04. Warms 04, 16 (Valid() reads this), 21.

#### E067 · Modify one field only

`field_frame` · easy · 1-2 min

- **Spec:** Frozen: `class Cell { var val: int; var tag: int }`, `method SetVal(c: Cell, v: int) ensures c.val == v` (its modifies clause is outside the spec, stubbed as `modifies c`), and a client `method Client(c: Cell) modifies c ensures c.val == 5 && c.tag == old(c.tag) { SetVal(c, 5); }`. Narrow SetVal's frame to `modifies c`val` so the client can conclude that tag is unchanged.
- **Constructs:** field-granular frame expressions ``c`f`` in modifies (and reads)
- **Notes:** Probe p070_neg: with `modifies c`, the Client postcondition FAILS. With ``modifies c`val`` it verifies, and ``reads c`tag`` on a function also verifies. Adding `ensures c.tag == old(c.tag)` to SetVal is an accepted alternative. Warms 04 (``c`val``, ``heap`children``).

#### E068 · Use only what is exported

`module_export_set` · easy · 2-3 min

- **Spec:** Frozen: `module Counter { export provides Next, NextGrows reveals Zero  function Zero(): int { 0 }  function Next(x: int): int { x + 1 }  lemma NextGrows(x: int) ensures Next(x) > x {} }` and `module Client { import C = Counter  lemma TwoSteps() ensures C.Next(C.Next(C.Zero())) > 0 }`. Prove TwoSteps without Next's body, which is hidden by `provides`: call `C.NextGrows` twice.
- **Constructs:** `module`, `import X = M`, export set `export provides ... reveals ...` (signature-only vs full definition)
- **Notes:** Probe p071_neg: an empty TwoSteps FAILS because Next is only provided. Two NextGrows calls verify. The guide probe `assert C.Next(0) == 1;` is unknown. Old M31 (Modules, 10-12 min) remains the combined medium. Warms 02 (one oracle problem frozen behind an export set) and 09 (export sets, `import A`E`).

#### E069 · Refine an abstract max

`abstract_module_refines` · easy · 2-3 min

- **Spec:** Frozen: `abstract module Spec { function Max(a: int, b: int): int ensures Max(a, b) >= a && Max(a, b) >= b ensures Max(a, b) == a || Max(a, b) == b  lemma MaxComm(a: int, b: int) ensures Max(a, b) == Max(b, a) {} }`, `abstract module UsesSpec { import S : Spec  lemma L() ensures S.Max(3, 5) == 5 {} }` and `module UsesImpl refines UsesSpec { import S = Impl }`. Write `module Impl refines Spec` giving Max a body that meets the inherited contract.
- **Constructs:** `abstract module`, bodiless function in an abstract module, `module B refines A`, abstract import `import S : Spec` and its concrete instantiation `import S = Impl`
- **Notes:** Probe p072 verifies; MaxComm and L are proved from the contract alone. Probe p072_neg: an Impl body `a` fails the inherited postcondition. `replaceable module` / `replaces` also compiles at 4.11 (probe p079) but is left to topic 09. Warms 09.

#### E070 · Two bytes into a halfword

`bitvector_widening` · easy · 2-3 min

- **Spec:** Implement `function Widen(hi: bv8, lo: bv8): bv16` with frozen `ensures Widen(hi, lo) as int == 256 * (hi as int) + lo as int`, plus a frozen `function High(w: bv16): bv8 { (w >> 8) as bv8 }` and a frozen test lemma `RoundTrip(hi, lo) ensures High(Widen(hi, lo)) == hi` (empty body). Body: `((hi as bv16) << 8) | (lo as bv16)`.
- **Constructs:** bit-vector types bv8/bv16, `as` conversions between widths and to int, `<<`, `>>`, `|`; `!` and `^` on the card
- **Notes:** TRAP for the card's NOTE: without parentheses, `(hi as bv16) << 8 | lo as bv16` parses as `x << (8 | lo as bv16)`, which gives 'shift amount must not exceed the width' and 'might not fit in bv5'. Mixing widths (`hi << 8 | lo` with no `as`) is a resolution error (expected bv16, got bv8), so the stub must already have the right types (`0 // TODO`). Probe p073 also verifies `!x == x ^ 0xFF` and a rotate. Overlaps old M30 (new M059, bv8 only). Warms 05, 09, 10, 19.

#### E071 · Even by rules

`least_predicate` · easy · 2-3 min

- **Spec:** Frozen: `least predicate Ev(n: nat) { n == 0 || (n >= 2 && Ev(n - 2)) }` and `least lemma {:induction false} EvIsEven(n: nat) requires Ev(n) ensures n % 2 == 0`. Prove the least lemma by the recursive call `if n != 0 { EvIsEven(n - 2); }`. Inside a least lemma this is induction on the derivation of Ev.
- **Constructs:** `least predicate` (inductive definition), `least lemma` (induction on derivations, implicit prefix predicate Ev#[k])
- **Notes:** Probe p074_neg: an empty body fails. Probe p074_neg2: `Ev(4)` for a literal is proved automatically, so concrete membership is not a hole. Overlaps old M44 Reachability, which stays as the medium. Warms 06 (M44) and 11 (happens-before closure).

#### E072 · Stream of evens

`codatatype_stream` · easy · 2-3 min

- **Spec:** Frozen: `codatatype Stream = Cons(head: int, tail: Stream)`, `function Nth(s: Stream, k: nat): int` (k-th element), and `lemma {:induction false} NthEvens(n: int, k: nat) ensures Nth(Evens(n), k) == 2 * (n + k)`. Implement the corecursive `function Evens(n: int): Stream` (stub `Cons(0, Evens(n + 1))`) as `Cons(2 * n, Evens(n + 1))`. Prove the lemma by induction on k: `decreases k` and `if k > 0 { NthEvens(n + 1, k - 1); }`.
- **Constructs:** `codatatype`, corecursive (guarded, non-terminating) function, inductive lemma over an index into a stream
- **Notes:** TRAP: a lemma's default decreases is its first parameter (n: int). The recursive call then gives 'cannot prove termination' plus 'must be bounded below by 0', so `decreases k` is required (probes p075/p076 failed without it). Leave the decreases line to the learner, outside the spec region. Probe p075_guard verifies at the strict limit. Warms 09 (Stream, Colist).

#### E073 · Increment equals shift, up to depth k

`prefix_equality` · easy · 2-3 min

- **Spec:** Frozen: Stream and `From(n) = Cons(n, From(n + 1))` as before, `function Inc(s: Stream): Stream { Cons(s.head + 1, Inc(s.tail)) }`, and `lemma {:induction false} IncFromK(n: int, k: nat) ensures Inc(From(n)) ==#[k] From(n + 1)`. Prove it by induction on k (`decreases k`, `if k > 0 { IncFromK(n + 1, k - 1); }`).
- **Constructs:** prefix equality `s ==#[k] t` on codatatypes, k: nat
- **Notes:** Probe p076_neg: an empty body fails. Probe p076 verifies, and so does `greatest lemma {:induction false} IncFrom(n) ensures Inc(From(n)) == From(n + 1) { IncFrom(n + 1); }`. That greatest lemma is a good Part W entry: it shows the same proof without the explicit k. The `decreases k` trap is the same as in the previous problem. Warms 09.

#### E074 · Every element at least m

`greatest_predicate` · easy · 1-3 min

- **Spec:** Frozen: Stream and From as before, `greatest predicate AllAtLeast(s: Stream, m: int) { s.head >= m && AllAtLeast(s.tail, m) }`, and `greatest lemma {:induction false} FromAtLeast(n: int, m: int) requires n >= m ensures AllAtLeast(From(n), m)`. Prove it by the co-recursive call `FromAtLeast(n + 1, m);`.
- **Constructs:** `greatest predicate` (coinductive definition), `greatest lemma` (coinduction; recursive calls need no decreases)
- **Notes:** Probe p077_neg: an empty body fails. Probe p077 verifies. The contrast with the least lemma above is the lesson: no termination measure, because the call is guarded by the predicate's unfolding. iset/imap (probe p078) and replaceable modules (p079) are left to topic 09's own problems. Warms 09.

**Features checked (tour):**

| Feature | OK | Evidence |
|---|---|---|
| ghost predicate; compiled method cannot call it | yes | p046_ghost.dfy verified (1 verified). p046_neg.dfy `b := IsEven(n);` gives a resolution error. p046_noassert.dfy (no witness assert) gives 1 postcondition error. |
| ghost method parameter and ghost out-parameter | yes | p047_ghostparam.dfy: `method FindIndex(s: seq<int>, x: int, ghost w: nat) returns (i: nat)` with `decreases w - i`; `method Out(n: nat) returns (r: nat, ghost steps: nat)`; 4 verified |
| lemma with out-parameter (lemma ... returns) | yes | p048_lemmaret.dfy `lemma Third(n: int) returns (k: int)` + `var k := Third(n);` 4 verified. p048_neg.dfy (no call): exists postcondition fails. |
| opaque function + reveal F(); | yes | p049_opaque.dfy verified; p049_neg.dfy has 2 errors without reveal |
| assert P by { reveal F(); } does not leak | yes | p050_assertby.dfy verified; p050_neg.dfy: a later `assert Clamp(20) == 10;` gives 'assertion might not hold' |
| {:trigger} on a quantifier in requires | yes | p051_trigger.dfy `requires forall i {:trigger Idx(i)} :: Good(i)` + `assert Idx(7) == 7;` verified; p051_neg.dfy (empty) postcondition fails |
| lexicographic decreases row, col | yes | p052_lex.dfy verified. p052_neg.dfy (no clause): 'cannot prove termination; try supplying a decreases clause'. |
| calc with mixed relations (< then ==) and a lemma hint | yes | p053c_calc.dfy `calc { Pow2(n); < { Pow2Pos(n); } Pow2(n) + Pow2(n); == Pow2(n + 1); }` verified. p053_neg/p053b_neg showed that nonlinear goals like x*x < (x+1)*(x+1) and a*c <= b*d are automatic, so no tour entry was built on them. |
| multiset multiplicity m[x] and update m[x := k] | yes | p054_multiset.dfy `m[x := m[x] + k]` with ensures on [x]/[y], 3 verified |
| tuple return, `var (l, r) := e;` in statement and ensures | yes | p054b_tuple.dfy `ensures var (l, r) := SplitAt(s, k); l + r == s && \|l\| == k` + `var (l, r) := SplitAt(s, k);` 3 verified; stub s054b fails |
| match on tuple scrutinee with wildcards | yes | p056_tuplematch.dfy `match (a, b) case (F, _) => F case (_, F) => F case (T, T) => T case _ => U` verified |
| seq comprehension with partial lambda | yes | p057_partial.dfy `seq(\|a\|, i requires 0 <= i < \|a\| => a[i] + b[i])` verified. p057_neg.dfy (total lambda): 'index out of range'. |
| array2 with two-argument initializer | yes | p058_array2.dfy `t := new int[m, n]((i, j) => i * j);` with fresh/Length0/Length1 ensures, 2 verified |
| set comprehension over two variables with tuple term | yes | p059_pairs.dfy `set i, j \| 0 <= i < j < \|s\| && s[i] > s[j] :: (i, j)` verified with iff ensures |
| map union + and disjointness !! | yes | p060_mapunion.dfy `requires m1.Keys !! m2.Keys` body `m1 + m2` verified; p060_neg.dfy (no !!) m1-value postcondition fails |
| while with break | yes | p061_break.dfy `if s[i] < 0 { break; }` 2 verified |
| failure-compatible Result and :- in function and method | yes | p062b_fail.dfy (3 equality ensures) verified; p062_fail.dfy TwoDigitsM method with :- verified; stub s062 `Err("TODO")` fails 3 postconditions |
| ghost datatype constructor field | yes | p063_ghostfield.dfy compiled update `a.(bal := ..., deposits := ...)` verified. p063_neg.dfy compiled read: 'a ghost field is allowed only in specification contexts' (resolution). |
| datatype nested through seq, mutual recursion, default termination | yes | p064b_rose.dfy Leaves/LeavesAll with ensures + concrete test lemma, 5 verified, no decreases clauses |
| function-typed datatype fields and variance <!S> | yes | p064c_dfa.dfy / p066_variance.dfy `datatype DFA<!S> = DFA(start: S, step: (S, char) -> S, accept: S -> bool)` verified. p066_neg.dfy `<S>`: 'formal type parameter S is not used according to its variance specification ... try -S or !S'. |
| class, constructor, modifies this, new | yes | p067_class.dfy 4 verified; stub s065 (empty bodies) type-checks, 2 postcondition errors |
| nullable class type Node? and null check | yes | p068_null.dfy verified; p068_neg.dfy 'target object might be null' |
| ghost predicate Valid() reads this | yes | p069_valid.dfy 5 verified. p069_neg.dfy (no reads): 'insufficient reads clause to read field' reported by the verifier, not the resolver. s067 stub resolves and fails. |
| field-granular frame modifies c`val / reads c`tag | yes | p070_field.dfy 5 verified; p070_neg.dfy (modifies c) Client postcondition fails |
| spec clause order (ensures before modifies) | yes | s068_order.dfy `ensures c.val == v` then `modifies c` verified |
| module export provides/reveals + import alias | yes | p071_export.dfy `export provides Next, NextGrows reveals Zero`, `import C = Counter` verified; p071_neg.dfy (empty proof) fails |
| abstract module, refines, import S : Spec, import S = Impl | yes | p072_refine.dfy 4 verified; p072_neg.dfy wrong body fails the inherited postcondition |
| replaceable module / replaces | yes | p079_replaceable.dfy `replaceable module Clock {...}` + `module RealClock replaces Clock {...}` 3 verified |
| bv8/bv16 widening, <<, >>, \|, !, ^, as int | yes | p073_bv.dfy `((hi as bv16) << 8) \| (lo as bv16)` with `as int` ensures, round trip, `!x == x ^ 0xFF`: 5 verified. Without parentheses: 'shift amount must not exceed the width of the result (16)'. |
| least predicate + least lemma {:induction false} | yes | p074_least.dfy 5 verified; p074_neg.dfy (empty) fails; p074_neg2.dfy Ev(4) automatic |
| codatatype + corecursive function + inductive lemma with decreases k | yes | p075_guard.dfy Evens/NthEvens verified. Without `decreases k`: 'cannot prove termination' + 'decreases expression at index 0 must be bounded below by 0'. |
| prefix equality ==#[k] and greatest lemma on equality | yes | p076_prefix.dfy `ensures Inc(From(n)) ==#[k] From(n + 1)` + `greatest lemma IncFrom` 4 verified; p076_neg.dfy fails |
| greatest predicate + greatest lemma | yes | p077_greatest.dfy verified; p077_neg.dfy fails |
| iset / imap comprehensions | yes | p078_iset.dfy `iset x: int \| x % 2 == 0`, `imap x: int :: x * x` 4 verified |
| misc: {:isolate_assertions}, hide */reveal F, G, {:fuel F, 3}, twostate lemma, label + old@L, unchanged, const + subset type, multi-var :\|, loop modifies, bodyless method with modifies, newtype, function by method | yes | p080_misc.dfy 24 verified, no warnings: `lemma {:isolate_assertions} Iso()`, `hide *; reveal G, F;`, `lemma {:fuel F, 3}`, `twostate lemma Grew(c: C)`, `label Mid: ... old@Mid(c.v)`, `ensures unchanged(b)`, `const N: nat := 3` + `type Node = i: int \| 0 <= i < N`, `var a: nat, b: nat :\| ...`, `while ... modifies a`, `method Opaque(a: array<int>) modifies a` (no body), `newtype byte`, `function ByMethod(n: nat): nat { n } by method { return n; }` |
| all positive probes at the strict limit 5,000,000 | yes | loop over p0*.dfy (excluding *neg*) with --resource-limit 5000000 --cores 2: every probe used above verified with 0 errors. The only failures were p046_noassert (intentional negative) and p064_rose (an abandoned Mirror lemma, not used). |

## Topics

| # | Topic | Easy | Medium | Hard | File |
|---|---|---|---|---|---|
| 01 | Specs, lemmas, proof engineering | 3 | 13 | 7 | [01_specs_lemmas_proof_engineering.md](dafny/01_specs_lemmas_proof_engineering.md) |
| 02 | Arrays: search, sort, partition | 3 | 17 | 10 | [02_arrays_search_sort_partition.md](dafny/02_arrays_search_sort_partition.md) |
| 03 | Functional data structures | 4 | 11 | 7 | [03_functional_data_structures.md](dafny/03_functional_data_structures.md) |
| 04 | Objects and dynamic frames | 3 | 12 | 7 | [04_objects_and_dynamic_frames.md](dafny/04_objects_and_dynamic_frames.md) |
| 05 | Number theory and arithmetic | 3 | 14 | 7 | [05_number_theory_and_arithmetic.md](dafny/05_number_theory_and_arithmetic.md) |
| 06 | Graphs and dynamic programming | 4 | 11 | 8 | [06_graphs_and_dynamic_programming.md](dafny/06_graphs_and_dynamic_programming.md) |
| 07 | Strings, parsing, encodings | 3 | 14 | 7 | [07_strings_parsing_encodings.md](dafny/07_strings_parsing_encodings.md) |
| 08 | Languages, compilers, automata | 3 | 13 | 7 | [08_languages_compilers_automata.md](dafny/08_languages_compilers_automata.md) |
| 09 | Refinement, modules, coinduction | 3 | 13 | 6 | [09_refinement_modules_coinduction.md](dafny/09_refinement_modules_coinduction.md) |
| 10 | Computer architecture | 3 | 11 | 6 | [10_computer_architecture.md](dafny/10_computer_architecture.md) |
| 11 | Distributed protocols | 3 | 11 | 9 | [11_distributed_protocols.md](dafny/11_distributed_protocols.md) |
| 12 | Network protocols | 2 | 11 | 7 | [12_network_protocols.md](dafny/12_network_protocols.md) |
| 13 | Storage engines and indexes | 3 | 12 | 7 | [13_storage_engines_and_indexes.md](dafny/13_storage_engines_and_indexes.md) |
| 14 | Transactions and recovery | 4 | 11 | 7 | [14_transactions_and_recovery.md](dafny/14_transactions_and_recovery.md) |
| 15 | Security and sandboxing | 3 | 12 | 6 | [15_security_and_sandboxing.md](dafny/15_security_and_sandboxing.md) |
| 16 | Trading systems and ledgers | 3 | 14 | 7 | [16_trading_systems_and_ledgers.md](dafny/16_trading_systems_and_ledgers.md) |
| 17 | Memory hierarchy and caching | 3 | 13 | 9 | [17_memory_hierarchy.md](dafny/17_memory_hierarchy.md) |
| 18 | RDMA, InfiniBand and collectives | 3 | 14 | 6 | [18_rdma_and_collectives.md](dafny/18_rdma_and_collectives.md) |
| 19 | GPU kernels (modeled) | 3 | 13 | 6 | [19_gpu_kernels.md](dafny/19_gpu_kernels.md) |
| 20 | Processes and scheduling (OS) | 3 | 13 | 7 | [20_processes_and_scheduling.md](dafny/20_processes_and_scheduling.md) |
| 21 | File systems | 3 | 15 | 7 | [21_file_systems.md](dafny/21_file_systems.md) |
| 22 | Robot planning and supervisory control | 2 | 12 | 5 | [22_robot_planning_and_supervisory_control.md](dafny/22_robot_planning_and_supervisory_control.md) |
| 23 | Discrete-event and physics simulation | 3 | 13 | 7 | [23_discrete_event_and_physics_simulation.md](dafny/23_discrete_event_and_physics_simulation.md) |

## Integration changes

Cross-topic edits from the per-language integration pass, already applied above.

- removed `10/inclusive_two_level_cache`: Duplicate of 17/inclusive_two_level_writeback: both are an inclusive L1/L2 write-back hierarchy with back-invalidation, View/Inv, Load/Store/FlushAll obligations. Topic 17 (memory hierarchy) is the better fit.
- removed `10/write_back_cache_refines_memory`: Near-duplicate of 17/write_back_simulates_write_through (and 17/flush_dirty_line). Each proves that a write-back cache's View (memory overlaid with dirty lines) is preserved by Load/Store/Evict and that FlushAll gives mem == View. Topic 17 keeps the cache-refinement lesson; topic 10 keeps coherence (MSI/MESI/directory).
- removed `10/dram_open_page_scheduler`: Duplicates 17/dram_bank_timing (single-bank tRCD/tRAS/tRP Legal trace plus open-row replay) combined with 17/open_row_batch (open-page policy, hit/miss/conflict count tied to row runs). DRAM command scheduling belongs in 17, which already covers it at medium and hard (dram_four_bank_controller).
- removed `17/store_buffer_forwarding`: Duplicate of Part A of 10/tso_store_buffer_message_passing: Lookup(sb, m, a) == Mem(Apply(m, sb), a) (youngest-store forwarding) and Drain preserves Apply. The TSO hard in 10 keeps it; its Part A can take this entry's iterative backward-scan Load method so nothing is lost.
- removed `15/capability_revocation_tree`: Duplicates 20/capability_mint_no_amplification together with 20/capability_revocation_cdt: the same seL4-style CDT with Mint (rights * mask), Revoke that removes exactly the descendants and keeps everything else, and the no-amplification invariant. Topic 20's scope lists capabilities and 15's does not, so the pair stays in 20.
- removed `22/grid_wavefront_planner`: Near-duplicate of 06/H040 (BFS shortest distances) plus 06/M070 (shortest-path certificate) and 06/E093 (a closed set traps every walk). The BFS labelling from g is H040's queue and discovered-set invariant. The descent through dist-1 neighbours is M070's Witness lemma written as a method. The None branch is H040's completeness (FinalLowerBound) or E093's closure argument. Moving it to a grid with array2 and Adj4 changes the representation, not the proof. 22/occupancy_path_checker still covers the grid ValidPath spec. (robotics/simulation pass)
- removed `22/astar_consistent_heuristic`: Near-duplicate of 06/H045 (Dijkstra on a dense graph). A consistent heuristic makes A* exactly Dijkstra on the reduced costs W[u][v] + h[v] - h[u]. The proof reuses H045's settled-set invariant, FirstExit split, WeightSplit and witness paths. The only new parts are the early stop at goal and modelling 0 as no edge. If A* must appear, the new lesson is the reweighting telescope, which fits a medium better (see gaps). (robotics/simulation pass)
- removed `22/mission_mode_transition`: Same construct as 16/E125 (order status transition) and 20/E135 (process state transitions): write the body of a Next function over a mode x event datatype match so that it meets frozen ensures. The battery guard placed before the match is too small a difference to count as a third such easy. This leaves topic 22 with 2 easies; fill the slot from the gaps (convex geofence or e-stop latch). (robotics/simulation pass)
- removed `23/stable_event_queue_insert`: Near-duplicate of 16/M184 (price-time priority insert): a stable insert into a seq sorted by a key, placed behind every equal key and ahead of every larger one, with a sortedness and decomposition or multiset spec. 02/E081 (insertion point by linear scan) covers the scan too. 23/causal_event_loop already gives Insert and InsertAll frozen, with their lemmas proved, so nothing depends on this entry. (robotics/simulation pass)
- moved `03/binary_heap_insert` to 02: H06 is an array-embedded max-heap sifted up in place (a[0..n), parent (i-1)/2). It is not a functional data structure. BUILD_SPEC's topic table puts H06 in 02 ('array heaps'), next to 02/heapsort, which uses the same Parent/Heap shape.
- moved `14/crash_safe_rename_sequence` to 21: A journaled directory rename (dir map, intent record, Recover) is file-system crash safety. BUILD_SPEC's scope for 21 names 'crash-safe rename' explicitly. In 21 it sits with journal_two_block_commit, ordered_mode_no_stale_data and soft_updates_rename (soft updates as the alternative to journaling).
- moved `10/secded_ecc` to 17: SECDED DRAM ECC is a memory-hierarchy topic in the other tracks (Lean 21_memory_hierarchy, Verus 17_memory_hierarchy). Putting it in Dafny 17 keeps it a candidate shared [Rnn] problem. Topic 10 still has enough bit-level work (sign extend, byte lanes, ALU flags, decode).
- retiered `12/bgp_as_path_invariant` easy -> medium: The learner must find an inductive invariant over a set network: best paths valid, plus every in-flight Adv carrying a valid path from its sender, with the frozen lemmas' empty bodies discharged automatically over ValidPath quantifiers. That is invariant discovery, not one construct applied once (DESIGN §2 easy is 1–8 lines and 1–3 min).
- retiered `18/ring_allreduce` hard -> medium: This is the hard that is really a medium. Its RS half is exactly 18/ring_reduce_scatter, so the only new content is the all-gather phase (an overwrite rotation with a simple window invariant). Make it a medium with ring_reduce_scatter's lemma GIVEN, or it re-asks the same proof.
- retiered `19/warp_shuffle_reduction` hard -> medium: Five fixed halving steps on 32 lanes, with only lane 0 constrained. The proof is the same stride-halving window invariant as 19/tree_reduction_sum (medium); the one new idea is the shuffle's out-of-range rule. That is medium work, not a 40–200 line hard.
- retiered `03/leftist_heap` medium -> hard: Four functions under a global HeapOrd plus Leftist plus multiset Elems invariants, and an inductive Pow2 RankBound. That is a classic verified data structure of 40–80 lines that needs milestones. It is more than the 5–40 line medium budget, and in difficulty it matches 03's other heaps (binomial_heap is hard).
- retiered `11/paxos_value_selection` medium -> hard: The SafeAt proof for Picked is the core of single-decree Paxos: quorum intersection, a case split on the highest reported ballot against bb, and the inherited SafeAt of earlier votes. Done honestly it takes 30–60+ min and 40+ lines, so it does not fit the medium band. It can also serve as the main milestone of 11/paxos_single_decree.
- retiered `23/timing_wheel_tick` easy -> medium: This does not fit easy (1-8 lines, 1-3 min). Inv(Tick(s)) and the two exactness ensures need modular reasoning: a timer in slot (now+1)%W with now < due <= now+W has due == now+1 or due == now+1+W, and the second case is excluded. They also need set reasoning about Pending, a union over 8 seq slots, before and after one slot is filtered. With the slot comprehension, slot rewrite and a mod helper lemma it is a 10-15 min medium. This leaves topic 23 with 2 easies; fill from the gaps (for example the elastic-collision momentum check). (robotics/simulation pass)
- retiered `23/timing_wheel_tick` medium -> easy: the audit found that the 2-line body verifies against all four ensures with no proof text, so it is an easy (audit)

**Gaps the integration pass reported** (not yet filled; the topic pilots decide):

- The §8 Dafny checklist is fully covered. Every existing E/M/H problem is retained and mapped (M01–M45, H01–H10), so each checklist item keeps its original problem. No new entry is required to cover §8.
- No problem uses a Dafny iterator (iterator ... yields, with yield requires/ensures, Valid()/_new frames). It is a distinctive language feature that the new catalog never exercises.
- No problem uses labeled old states (label L: ... old@L(e)) or the unchanged(...) frame expression. They would fit naturally in 04_objects_and_dynamic_frames, e.g. a two-phase mutator that cites an intermediate heap.
- No problem uses a fuel annotation ({:fuel f1, f2} on a function or a {:fuel} hint at the call site). It is the Dafny counterpart of Verus reveal_with_fuel, and it would sit well in 01 next to unfolding_depth, which currently teaches only the manual alternative.
- No problem teaches proof-performance tools (assert {:split_here}, {:isolate_assertions}, {:focus}, measure-complexity) beyond 01/fast_doubling_fibonacci's informal 'diagnose resource exhaustion'. Making those attributes that problem's named construct would close the gap.
- No problem uses datatype or class member functions and static members (a datatype with methods/const members, or static function/method in a class). They are used incidentally at most and never taught as a construct.
- (robotics/simulation pass) Robotics: grid ray traversal (Bresenham or Amanatides-Woo DDA). Prove that the integer traversal from cell a to cell b is a connected cell walk that ends at b and stays within the segment's band. This is the ray-cast that log_odds_clamped_fusion and occupancy mapping need for miss updates, and nothing in topics 01-21 covers it.
- (robotics/simulation pass) Robotics: tf-style frame tree. Use integer SE(2) transforms (90-degree rotations plus translation) with Compose and Inverse. Prove associativity and Inverse(T) o T == Id, and prove that the lookup along a frame-tree path satisfies Lookup(a, c) == Compose(Lookup(b, c), Lookup(a, b)). Coordinate-frame consistency is the most common robotics software invariant and is missing.
- (robotics/simulation pass) Robotics: a discrete PI/PID controller with integrator anti-windup clamp and output saturation. For any error sequence the integrator stays in [Imin, Imax] and the command stays in actuator limits. A witness shows that without the clamp the integrator grows without bound.
- (robotics/simulation pass) Robotics/supervisory: behavior-tree tick semantics (Sequence and Fallback with Success/Failure/Running, with memory), as in BehaviorTree.CPP and Nav2. For example: a Fallback whose last child is a safe action never returns Failure, and a reactive Sequence re-checks its guard on every tick.
- (robotics/simulation pass) Robotics/supervisory: a past-time LTL (or discrete-time bounded STL) runtime monitor. An incremental monitor with O(|formula|) state agrees with the trace semantics on every prefix. This is the standard way to check robot safety requirements online, and it complements the shield and simplex entries.
- (robotics/simulation pass) Robotics: an easy convex-polygon geofence. Point-in-convex-polygon by integer cross-product signs, exact against a frozen half-plane definition. Alternatively an easy e-stop latch: once pressed, the command is 0 until an explicit reset, for every event stream.
- (robotics/simulation pass) Robotics: A* reduced costs as a medium, the useful part of the removed A* hard. Prove that Weight'(p) == Weight(p) + h(t) - h(s) on every path when W'(u,v) = W[u][v] + h[v] - h[u]. Consistency makes W' nonnegative, so shortest paths coincide with Dijkstra's (06/H045).
- (robotics/simulation pass) Simulation: an n-body or particle step with antisymmetric pairwise integer forces F(i,j) == -F(j,i). Total momentum is conserved, by double-sum antisymmetry. This is the physics conservation law the HPP and falling-sand entries do not cover. A small easy variant is a 1-D elastic collision with integer masses that conserves momentum.
- (robotics/simulation pass) Simulation: an explicit 1-D diffusion stencil (scaled-integer heat equation). Under the CFL-style coefficient condition the update obeys the discrete maximum principle (min <= u' <= max). A witness shows oscillation or overshoot beyond the condition. Numerical stability is the core lesson of PDE simulation and is absent.
- (robotics/simulation pass) Simulation: a seeded deterministic PRNG for reproducible runs. For example, an LCG on a small modulus has full period under Hull-Dobell (checkable for fixed constants), or xorshift on bv32 is a bijection so its state never collapses to 0.
- (robotics/simulation pass) Simulation/DES: optimistic PDES (Time Warp). GVT is the min over LP clocks and in-transit message timestamps. Prove GVT never decreases and no rollback ever goes below GVT, so fossil collection is safe. This is the counterpart to the conservative CMB hard.
- (robotics/simulation pass) Simulation/DES: Little's law over a finite queue log. The sum of sojourn times equals the area under N(t), computed from arrivals and departures. It pairs with the Lindley entries and is a pure counting identity.

**Integration notes:**

- BUILD_SPEC §3 rule 7 (a medium protocol problem freezes Inv; only a hard lets the learner design it) is broken by many mediums whose card says 'the learner writes Inv' or 'proves Safe(tr)'. Breakdown: 10/register_renaming_free_list, 10/msi_coherence_three_caches, 10/mesi_abstraction_function, 10/store_buffering_litmus, 10/simt_reconvergence_stack; 11/epoch_lock_server_invariant, 11/channel_models_token_passing, 11/two_phase_commit_three, 11/chang_roberts_ring_three, 11/lamport_clock_condition, 11/g_counter_replicas, 11/raft_one_leader_per_term, 11/quorum_register_reads_see_writes; 13/buffer_pool_page_table_invariant; 14/strict_2pl_no_dirty_reads, 14/wal_rule_invariant; 17/write_back_simulates_write_through (Rel), 17/lease_guarded_fill, 17/mshr_merge; 18/atomic_replay_cache, 18/per_line_versions_consistent_read; 19/double_buffer_cp_async; 20/per_cpu_runqueues_exactly_once, 20/lost_wakeup_wait_queue, 20/synchronous_ipc_endpoint, 20/pipe_in_order_eof_epipe, 20/capability_mint_no_amplification; 09/railroad_crossing_always_safe. For each, either freeze Inv in the spec (the medium form), or retier to hard with a hole Inv and milestones. Good models are 12/credit_conservation_fifo and 12/dv_loop_free_four_nodes (frozen Inv) and 18/cas_spinlock_one_sided (Inv given in the SKELETON).
- Near-duplicates kept because the lessons differ; authors should cross-reference them and avoid repeating proof content. (a) 01/worklist_reachability and 04/gc_mark_phase: worklist least-closed-set reachability, map graph versus object heap with older/reads frames. (b) 04/hash_table_chaining, 13/hash_index_buckets and 09/sharded_map_functor: three k % n bucket refinements of a map. 13's should stress the multimap/secondary-index aspect and Filter order. (c) 04/circular_buffer (H04) and 09/ring_buffer_free_running_indices: two ring queues, head+count class versus free-running counters behind an abstract module. (d) 12/rfc1982_serial_numbers, 12/quic_packet_number_decode and 18/psn24_classify: three wrap-around serial-number problems. Keep each to its distinct claim (non-transitivity, closest decode, half-space classify). (e) 12/sr_ring_buffer_receiver and 16/feed_recovery_reorder_buffer: contiguous reorder-buffer drain. (f) 15/resolve_in_root_symlinks, 21/symlink_budget_and_loops and 21/realpath_canonical: three fuel-bounded symlink resolvers, so a shared resolver shape is worth reusing. (g) The lemma 'a strict rank on every edge means no cycle' appears in 06/topological_order_check (TopoNoCycle), 14/wait_die_acyclic (NoCycle, reused as RankedAcyclic by 14's hards) and 18/ring_dateline_virtual_lanes/torus. 14 could take 06's lemma as GIVEN. (h) 01/sum_under_permutation and 19/atomic_histogram_any_order: a fold that is invariant under permutation.
- If 10/tso_store_buffer_message_passing keeps the store-buffer content removed from 17, its Part A should add 17/store_buffer_forwarding's executable backward-scan Load method. Then the implementation exercise survives along with the lemma.
- After the edits, topic 10 has 3 easy / 10 medium / 6 hard and topic 17 has 3 easy / 12 medium / 8 hard. Topic 02 has 3 easy / 17 medium / 10 hard (it absorbs H06), the largest in the track but mostly legacy problems. Topic 03 has 4 easy / 10 medium / 7 hard, topic 11 has 3 easy / 11 medium / 9 hard, topic 12 has 2 easy / 11 medium / 7 hard, and topic 14 has 4 easy / 10 medium / 7 hard. Topic 21 has 3 easy / 15 medium / 8 hard and is the heaviest medium tier; 21/mkdir_rmdir_tree_invariant (preserving Reachable through Walk under Rmdir) is borderline hard if a rebalance is wanted.
- Card text to fix before building. 04/linked_list_iterator contains a stray authoring aside ('... modifies this ensures Valid() && list == old(list)... no: list unchanged follows from ghost const ...'). 04/mutable_bst contains the garbled clause 'BANNED recursion is not checkable'; restate it as the frozen Contains having no decreases clause, with the card banning calls to TNode methods.
- Other overlaps with existing INDEX problems are acceptable warm-ups and not duplicates. 02/insertion_point_linear_scan is close to M01. 02/min_index_of_suffix is close to E25. 05/composite_witness is close to E16/E42. 01/lemma_call_in_expression extends E32 (a call in an expression instead of in a method). 05/fibonacci (M06) and 01/function_by_method (M32) both compute Fib iteratively, which is legacy and kept.
- (robotics/simulation pass) Files read: /Users/psixyzt/code/learn/fv-mini-ex/DESIGN.md sections 2, 9 and 11, /Users/psixyzt/code/learn/fv-mini-ex/dafny/INDEX.md, and the title tables of all 21 files in /Users/psixyzt/code/learn/fv-mini-ex/plan/catalog/dafny/. I also read the full entries in topics 06, 09, 11, 12, 16, 17, 19 and 20 that came close. No repo files were modified.
- (robotics/simulation pass) Tier counts after the edits: 22 has 2 easy / 12 medium / 5 hard, and 23 has 2 easy / 13 medium / 7 hard. That is in line with the other topics (3-4 easy, 12-17 medium, 7-9 hard). Each topic should pick up one easy from the gaps.
- (robotics/simulation pass) 22/interval_reachability_2d and 22/relu_policy_actuator_bound overlap in lesson: both prove interval-abstraction soundness through a sign-split Scale plus Add, then state a bound corollary. They are kept because the inductions differ: reachability inducts over time steps (the tube), and the ReLU entry inducts over vector length (Dot) and composes layer transformers. To make the difference real, the ReLU entry should give ScaleSound and the interval helpers frozen and proved, so its work is DotSound over seqs, ReLU monotonicity and composition. A closed-loop corollary (the net feeding the plant tube) would tie the two together. Both are also related to 08/M094 (sign analysis sound); the cards should cite it.
- (robotics/simulation pass) 22/action_shield's ensures has the same shape as Shield's ensures in 22/safety_game_shield, as a special case. That is acceptable for an easy warm-up, but the hard's card should say its Shield part repeats the easy, and its time estimate should count only Solve and ShieldedRun.
- (robotics/simulation pass) Topic 22's title, 'robot planning and supervisory control', does not cover log_odds_clamped_fusion, voxel_grid_downsample, timestamp_sync_maximal or ros2_keep_last_queue, which are perception and middleware. Topic 23 is not a better home, so no moves are proposed. Rename 22 to something like 'robot planning, perception and supervisory control', or put a scope line on its first card.
- (robotics/simulation pass) 23 has five cellular-automaton entries: three Life entries, HPP and falling sand. Each teaches something different: the ping-pong frame and buffer alternation, translation equivariance via Wrap arithmetic, the in-place line-buffer invariant, conservation via torus-shift sum invariance, and conservation via a boundary-flux telescoping induction. Keep them all, but the cards must say what each adds. life_in_place_line_buffers uses dead-border Life while the others use the torus; this looks intentional, and the card should say so explicitly.
- (robotics/simulation pass) Stepping-stone pairs inside 23 that are acceptable, not duplicates, as long as each card names its partner: replay_seek_from_snapshots before rollback_netcode_resimulation (the hard reuses the Sim-append and snapshot lemma); lindley_departures_closed_form before event_driven_queue_matches_lindley; sandpile_toppling_terminates before abelian_sandpile_least_action; aabb_overlap_witness, then sorted_sweep_and_prune, then sweep_line_broad_phase (the hard's new lesson is the active-set invariant over endpoint events). Three broad-phase entries plus spatial_hash_neighbor_query is the most I would allow for collision detection.
- (robotics/simulation pass) Borderline tiers to check by probe: 22/simplex_braking_monitor needs about 5 short lemmas (Dist closed form, Iter shift, standstill after v/2+1 steps) and may run past 20 min; 22/rrt_axis_aligned_tree and 22/timestamp_sync_maximal sit at the low end of hard (about 40-60 min); 23/hpp_lattice_gas_conservation stays hard, because linearity of the back-recursive double sum plus row and column rotation invariance under Wrap is real lemma engineering, even though Collide conservation is an automatic 16-case split.
- (robotics/simulation pass) The checks found no conflicts with topics 09 (M115, H062, H063: safety_game_shield's greatest fixpoint is computed, not proved coinductively), 11 (M132 Lamport clocks against conservative PDES), 12 (M142 and M144), 16 (M194 and H113), 17 (M200), 19 (M233 against the double-buffered Life) or 20 (M241, M246, H137). None of the existing INDEX.md problems collide.

## Change log

| Date | Entry | Change | Reason |
|---|---|---|---|
| 2026-12-02 | all | catalog generated | catalog run (draft → review → integration) |
| 2026-12-02 | topics 22–23 | added | robotics and simulation catalog run (draft → review → integration), then an adversarial audit |
| 2026-12-02 | E056 | dropped | duplicate: E035 already teaches the partial lambda `i requires P => e` in `seq(n, f)` (its solution uses it); E035's conversion gets an R entry for it |
| 2026-12-02 | E047 | reshaped: the sequence becomes `f: nat -> int` | with a seq, a loop bounded by the length terminates without the ghost index, so the checker could not force the ghost parameter |
| 2026-12-02 | E052 | reshaped: `Moves`'s body frozen in a second spec region | otherwise a learner can rewrite it non-recursively and skip the termination measure |
| 2026-12-02 | E062 | reshaped: datatype gains a compiled `count` field; Deposit also returns the deposit count `n` | forces the 'compiled code may not read a ghost field' half of the construct |
| 2026-12-02 | E067 | reshaped: the constructor body is frozen; the learner writes Valid and Widen | guide_sync cannot name a constructor hole in a SKELETON; Valid is still pinned by the constructor's ensures |
| 2026-12-02 | E070 | reshaped: `module Impl refines Spec {` and Max's signature frozen; the hole is Max's body | measured: without the frozen header a plain module (no refines) verifies and Max's contract is never checked |
| 2026-12-03 | E076 | reshaped | Dropped {:induction false} from the spec lemma Pow2Plus4. Dafny's automatic induction does not prove it (no trigger for the induction hypothesis about Pow2(n + 4); explicit {:induction n} warns 'Could not find a trigger for the induction hypothesis'), so the e |
| 2026-12-03 | M007 | reshaped | Reshaped: the editable proof line inside RA's body is gone. The frozen body now calls a learner-owned lemma `Rot(a, b, c);` before the rotation, and the learner writes Rot's ensures (the fact the termination check misses). An editable expression line would all |
| 2026-12-03 | H002 | reshaped | Part 1 is the catalog spec unchanged: ghost predicate Sorted (all pairs), lemma SortedUnique(a, b) requires Sorted(a) && Sorted(b) && multiset(a) == multiset(b) ensures a == b. It has no {:induction false}: an empty body fails, and a body without the recursive |
| 2026-12-03 | H005 | reshaped | Frozen measure changed from `decreases \|g.Keys - R\|, \|work\|` to `decreases \|g.Keys\| - \|R\|, \|work\|`. Reason, measured: with \|g.Keys - R\| no cardinality lemma is needed, because one line (`assert g.Keys - R == (g.Keys - R0) - nw;`) verifies. Dafny's  |
| 2026-12-03 | M034 (existing) | spec change approved by the user (end of Phase 1) | Mirror's frozen spec gains a second clause, `ensures t.Node? ==> Mirror(t) == Node(Mirror(t.right), t.val, Mirror(t.left))`. With the existing Leaf clause, both defining equations are now frozen, so only the real mirror satisfies the spec. The three {:induction false} lemmas are  |
| 2026-12-03 | M016 (existing) | spec change approved by the user (end of Phase 1) | dafny M016: spec function Count is now a `ghost function` (spec region in problem.dfy and solution.dfy, refrozen to 78f3eeb235a953b9; BANNED unchanged). The cheatsheet Traps now say that a compiled copy of Count also verifies. |
| 2026-12-03 | M020 (existing) | spec change approved by the user (end of Phase 1) | Sum became a `ghost function` (spec regions byte-identical in problem/solution, refrozen). Fix pass: GOAL now says "computed in ONE pass with a running total", and the cheatsheet has a new Traps bullet recording the measured weakness that no spec can close (a compiled copy of Sum |
| 2026-12-03 | M021 (existing) | spec change approved by the user (end of Phase 1) | M021: Pos is now a `ghost function` in the spec region (problem.dfy and solution.dfy byte-identical, refrozen). The guide's Evens is ghost too, and R1/R5 now take the count as a parameter. The GOAL now says the spec cannot force the route: a sequence built first and then copied a |
| 2026-12-03 | M054 (existing) | spec change approved by the user (end of Phase 1) | Spec: `function Fib` became `ghost function Fib`, byte-identical in problem.dfy and solution.dfy, and refrozen. Fix pass: GOAL (both files) and the cheatsheet now say Dafny cannot check running time and an exponential recursion also verifies, so the loop is the exercise (same wor |
| 2026-12-03 | M056 (existing) | spec change approved by the user (end of Phase 1) | M056: spec function Pow is now a `ghost function` (spec regions refrozen and byte-identical in problem.dfy and solution.dfy), so `r := Pow(b, e);` no longer compiles; GOAL, SKELETON checkpoint, H2, guide.dfy and cheatsheet Traps row updated for the ghost-call error. |
| 2026-12-03 | H019 (existing) | spec change approved by the user (end of Phase 1) | dafny H019: `Contents` and `Inorder` are now `ghost function`s (spec regions 1 and 5; problem.dfy and solution.dfy identical there). This applies catalog note r15b, extended to Inorder after review because a compiled Inorder plus the auto-proved InorderContents lemma reopened the |
| 2026-12-03 | M023 (existing) | spec change approved by the user (end of Phase 1) | M023: header now has `BANNED: :\|`. GOAL explains the ban, and the cheatsheet has a note on it. The spec regions are unchanged and byte-identical, and the spec was re-frozen per ID. Fix pass: tools/check.py strip_comments now skips Dafny/Rust/Lean char literals (`'x'`, `'\''`, `' |
| 2026-12-03 | M026 (existing) | spec change approved by the user (end of Phase 1) | M026 two_sum_sorted: added `// BANNED: :\|` to the header of problem.dfy and solution.dfy, plus a GOAL clause saying why. The spec region is unchanged (hash 69471c019f22493b) and specs.json M026 now has banned [":\|"]. The cheatsheet has a new Traps bullet. |
| 2026-12-03 | M059 (existing) | spec change approved by the user (end of Phase 1) | Added `BANNED: LowestSetBit` to the card in problem.dfy and solution.dfy; spec regions unchanged and byte-identical. Fix pass: no ban added for IsPowerOfTwo. Its open copy-the-ensures shortcut is now written down in the GOAL, in SKELETON step 4 plus a measured checkpoint, and in  |
| 2026-12-03 | M058 (existing) | spec change approved by the user (end of Phase 1) | SumSat spec region now defines `ghost function Sum(s: seq<u8>): int` (prefix-recursive, splits off the last element) and the ensures is `t as int == if Sum(s) > 255 then 255 else Sum(s)` (the saturated sum), replacing `forall i :: 0 <= i < \|s\| ==> s[i] <= t`. Refrozen per-ID: o |
| 2026-12-03 | M038 | reshaped | Spec as in the catalog entry: PTree, compiled Pow2, ghost Perfect and ToSeq, and Get/Set with the listed requires and ensures. OffPathShared is in Set's spec region: it requires Perfect(t, d), and at a Node it checks `u.Node? && if i < Pow2(d - 1) then u.r ==  |
| 2026-12-03 | M039 | reshaped | Spec kept as catalogued: Seg = Leaf(v) \| Node(l, r, size, sum), compiled readers Size/Total, ghost ToSeq, ghost front-recursive Sum, ghost predicate Valid (checked against Size/Total of the children), Query(t, lo, hi) with requires Valid(t) && lo <= hi <= \|T |
| 2026-12-03 | M040 | reshaped | M040: the spec is as catalogued: Tree, Size, Braun, Interleave (frozen `decreases \|a\| + \|b\|`), ToSeq, Cons with frozen `decreases t`, and Get. Get's index is `i: nat`. Stubs: `t // TODO` for Cons and `0 // TODO` for Get. There are two spec regions (Cons wi |
| 2026-12-03 | M041 | reshaped | Measured: with the catalog spec as written (Member, Insert, Client), each function is closed by one `assert w == [w[0]] + w[1..];`. Insert's set equality then follows member by member with no further step. The catalog's 'hard part is Insert's set equality' and |
| 2026-12-03 | H021 | reshaped | IsTreap: the priority half is now LOCAL (each child that is a Node has prio > its parent's: `l.Node? ==> p < l.prio`, the topic's LocalHeap style). The key half stays global (every key in the subtree, through Pairs). Measured reason: with the catalog's all-glo |
| 2026-12-03 | H022 | reshaped | Dropped Contains(t, x). It is the same search as H019's Contains and teaches nothing new. Insert is now the only spec region, with the catalog's exact contract: BST, Balanced, Contents + {x}, and H(t) <= H(Insert) <= H(t) + 1. |
| 2026-12-03 | H023 | reshaped | Split Okasaki's single 4-case Balance into BalanceL/BalanceR (Okasaki's lbalance/rbalance, his exercise 3.10). Measured: one 4-case Balance with the needed asserts uses about 5.4M resource units, which is over the 5M strict limit; it still passes at the 10M le |
| 2026-12-03 | H024 | reshaped | ElemsH(h) dropped: Heap = seq<BTree>, so the heap's multiset is ElemsAll(h). The Insert, Merge and FindMin ensures use ElemsAll. |
| 2026-12-03 | E081 | reshaped | Spec precondition: the catalog's inline `requires forall p, q :: 0 <= p < q < a.Length ==> a[p] <= a[q]` became `requires Sorted(a[..])`, with `predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < \|s\| ==> s[i] <= s[j] }` in the same spec region. This  |
| 2026-12-03 | H011 | reshaped | Spec: Flatten is a `ghost function` (the catalog had `function`). This is the topic's modeling rule that spec functions code could use as a shortcut are ghost. Measured: with a non-ghost Flatten, `r :\| Sorted(r) && multiset(r) == multiset(Flatten(rs))` and `r |
| 2026-12-03 | E088 | reshaped | Reshaped: the catalog plan (Cell{val, tag}, Reset with the learner writing `modifies c`val`, Client with `modifies c`val`) duplicates the existing tour problem E068 'Modify one field only'. E068 uses the same class and the same gap, has the same answer, and it |
| 2026-12-03 | M046 | reshaped | Fields renamed to match the topic convention and M044's order: ghost var Contents: set<int>; var data: array<int>; var size: nat (the card had elems and n). |
| 2026-12-03 | M049 | reshaped | Sum is defined from the front (Sum(s) == s[0] + Sum(s[1..])), not by its last element, and SumAll's loop invariant is s + Sum(it.Remaining) == Sum(l.Contents). The old@label extensionality assert is gone, so old@label is no longer a construct. The 'remaining v |
| 2026-12-03 | M053 | reshaped | Spec hole closed: the catalog spec let Pair ignore its children. With Pair.Valid() a learner hole and Total ghost, Valid = `this in Repr`, Repr := {this} and Add = `Total := Total + x` verified the catalog contract and the Client (measured: 16 verified, 0 erro |
| 2026-12-03 | H027 | reshaped | Time 60-120 min -> 45-90 min. Remove needs only the two neighbour facts. Dafny proves the links of N[..i] + N[i + 1..] in all three cases by itself, so no forall statement is needed. |
| 2026-12-03 | H030 | reshaped | The ghost map is named Contents (the card called it M), to follow the topic convention. Field order is buckets, Contents, Repr, as in M044/M045. Valid's body starts `this in Repr && buckets in Repr && buckets.Length > 0 && …`. Its conjuncts (no-dup, soundness, |
| 2026-12-03 | H031 | reshaped | Names follow the topic conventions (E088): class Node { var next: seq<Node>; var marked: bool } replaces Obj/children. next is a sequence of successors, not a single Node?, so the graph has real fan-out and cycles. |
| 2026-12-03 | M066 | reshaped | Spec unchanged from the catalog: two spec regions, the shared ghost IsPrime plus lemma SqrtCutoff (d-free requires), and method IsPrimeTD(n: nat) returns (b: bool) ensures b <==> IsPrime(n). GIVEN: the mod toolkit (MulLe, DivModUnique, ModAddMul, ModMul) under |
| 2026-12-03 | H032 | reshaped | Milestones are now ZeroRemTrans(a, b, c) (the catalog's 'ModTrans helper', promoted to a milestone), SmallestIsPrime and QuotientKeeps (both as in the catalog). That is three milestones. |
| 2026-12-03 | H033 | reshaped | Milestones reshaped from the catalog's four to three: DivisorOfPrime(g: int, p: int) requires g > 0 && IsPrime(p) && Divides(g, p) ensures g == 1 \|\| g == p (this generalizes PrimeDividesPrime), EuclidPrime(p: nat, a: nat, b: nat) (nat instead of int), and Pr |
| 2026-12-03 | H036 | reshaped | Spec regions: Redc, MontMul and RCancel are exactly the catalog text. Divides has its own spec region at the top, as in H033, because the GIVEN EuclidLemma needs it. |
| 2026-12-03 | H037 | reshaped | Spec as catalogued, except that each method's single ensures is split into two lines (length and Digits; value). The meaning is unchanged. Pow (`function Pow(b: nat, e: nat): nat { if e == 0 then 1 else b * Pow(b, e - 1) }`) sits in the shared-definitions spec |
| 2026-12-03 | H038 | reshaped | Milestone 3 (the inner-loop invariant) is not a lemma: it moved to the SKELETON (role and shape) and H2 (formula). Milestones are now ValueUpdate, ValueZeros, PowAdd and the method Normalize (4), each {:induction false} where recursive, each failing with an em |
| 2026-12-03 | E092 | reshaped | Reshaped: the catalog spec (method AdjMatrix(n, E: set<(nat, nat)>) returns array2<bool> via new bool[n, n]((i, j) => (i, j) in E)) duplicates E057 'Multiplication table' (two-argument array2 initializer, Length0/Length1, fresh; its W1 is the partial-lambda va |
| 2026-12-03 | M074 | reshaped | Names follow the topic conventions. The matrix is `M: seq<seq<bool>>` under the frozen `SquareB(M)`. `Chain(adj, p)` became the ghost predicate `IsChain(M, p)` (with `requires SquareB(M)`, quantifier-based like IsWalk). The ghost witness table is `P`, because  |
| 2026-12-03 | M076 | reshaped | The catalog's 'in range' became two frozen ghost predicates: Rect(blocked) (at least one row, and every row as long as row 0) and InGrid(blocked, i, j) := Rect(blocked) && i < \|blocked\| && j < \|blocked[0]\|. Paths requires InGrid, and MemoOK states InGrid(b |
| 2026-12-03 | H046 | reshaped | The matrix parameter is renamed from `adj` to `M`, the topic's variable name for a matrix. The spec otherwise matches the card: SquareB, Distinct, CycleIn, ok ==> order facts, !ok ==> exists p :: CycleIn(M, p). |
| 2026-12-03 | E096 | reshaped | E096 reshaped: the learner no longer writes StartsWith's body. Catalog spec `ensures StartsWith(p, s) <==> p <= s` is met by the compiled one-token body `p <= s` (violates the topic's 'no compilable shortcut' rule). Now StartsWith is a frozen character-by-char |
| 2026-12-03 | M070 | reshaped | Tight's existential is wrapped in a named frozen `ghost predicate HasParent(g, dist, v)` (requires \|dist\| == \|g\| && v < \|g\|), and Tight is `forall v :: 0 <= v < \|g\| && v != s && dist[v] >= 0 ==> HasParent(g, dist, v)`. Measured: with the exists written |
| 2026-12-03 | H043 | reshaped | Spec as catalogued: Min, mutually recursive ghost Cost/Best with the frozen measures (j - i, j - i) and (j - i, j - k0), and method ChainCost(d) returns (c: nat), requires \|d\| >= 2, ensures c == Cost(d, 0, \|d\| - 1). Not a shared row, so no [Rnn] tag. |
| 2026-12-03 | H044 | reshaped | Spec as on the card, plus the R25 tag: datatype Op = Keep \| Sub(c: int) \| Ins(c: int) \| Del; ghost predicate Edits (relational, first op peeled off); ghost function Cost; EditDistance ensures Edits(ops, a, b) && Cost(ops) == d and forall ops' :: Edits(ops', |
| 2026-12-03 | M093 | reshaped | The single lemma `Check(e) == Some(t) <==> HasTy(e, t)` is split into two lemmas: `CheckSound(e, t)` (requires Check(e) == Some(t), ensures HasTy(e, t)) and `CheckComplete(e, t)` (requires HasTy(e, t), ensures Check(e) == Some(t)). Reason, measured: with the < |
| 2026-12-03 | M095 | reshaped | Exec is built on a frozen one-instruction `Step(i, st): Option<seq<int>>`, and `Exec` matches on `Step(code[0], st)`. Reason: with Exec matching directly on code[0], there is no way to name the state after the first instruction. `.value` on Step does name it,  |
| 2026-12-03 | M096 | reshaped | Mono's termination measure is not frozen. The spec region ends at the ensures, and the learner writes `decreases f, c` on a line between `// END SPEC` and `{`. That is the catalog's 'lexicographic decreases on a lemma' construct, now an actual step. Measured:  |
| 2026-12-03 | M098 | reshaped | The single three-part lemma is split into three holes: the body of DCE(code, out); lemma {:induction false} DCEShape, which ensures NoDead(DCE(code, out), out) && IsSubseq(DCE(code, out), code); and lemma DCECorrect(code, out, s), which ensures Agree(Run(DCE(c |
| 2026-12-03 | M099 | reshaped | The frozen spec spells the character classes as one predicate, InClass(k, c): KNum is 0-9, KIdent is a-z, KSpace is ' ', and the four operator kinds are false. It adds IsRun(k) (KNum, KIdent or KSpace). Lexable, ValidTok and Munch are written with these two. V |
| 2026-12-03 | M100 | reshaped | Time is now 10-15 min (catalog said 8-12). There are four holes: IsEmpty, Witness, EmptySound and WitnessOk, each in its own spec region with its own SKELETON. |
| 2026-12-03 | M103 | reshaped | The generalized lemma is now frozen in the spec as `lemma {:induction false} DRunPaths(n, Q, w, q2) ensures q2 in DRun(n, Q, w) <==> exists q :: q in Q && Path(n, q, w, q2) decreases \|w\|`. Before, the learner wrote it. Measured at 10M: a helper with the same |
| 2026-12-03 | H055 | reshaped | Milestones reshaped. Code in context is now an index predicate, `ghost predicate At(code, pc, c)`: c sits inside code from position pc. It is given outside the spec. The milestones built on it are AtOne (At(code, pc, [x]) gives code[pc] == x) and AtSplit (At o |
| 2026-12-03 | H058 | reshaped | Check now returns Option<nat> (None = clash-free, Some(i) = instruction i clobbers a live variable) instead of bool. Measured: with a bool Check, a compiled copy of NoClash's quantifier (`forall i, v \| 0 <= i < \|code\| && v in Live(code[i + 1..], out) ... :: |
| 2026-12-03 | H059 | reshaped | Spec kept as in the catalog: Rule = Bin(lhs, l, r) \| Term(lhs, c), Grammar(n, start, rules), WF, ghost Derives decreases \|w\|, method Cyk requires WF(g) && \|w\| >= 1 ensures accepts <==> Derives(g, g.start, w). Not a shared row (no [Rnn]). |
| 2026-12-03 | M087 | reshaped | Codewords are strings: the code is seq<string>, not seq<seq<bool>>, to follow the topic convention that every problem is a pure string/seq<char> statement. PrefixFree, InRange, Enc and Unique are otherwise as cataloged: non-empty codewords, distinct indices i  |
| 2026-12-03 | M090 | reshaped | Lemma BorderOfBorder (IsBorder(t, j) && k <= j ==> (IsBorder(t, k) <==> IsBorder(t[..j], k))) replaced by lemma Extend(s, i, k): requires 0 < k <= i < \|s\|; ensures IsBorder(s[..i + 1], k) <==> IsBorder(s[..i], k - 1) && s[k - 1] == s[i]. Measured: BorderOfBo |
| 2026-12-03 | H047 | reshaped | Frozen spec as in the catalog: ghost Dyck (S -> empty \| ( S ) S, with an exists over the split index), ghost Depth (recursion from the back; characters other than parentheses count 0), and ghost Ok. Two holes in spec regions: the lemma {:induction false} Coun |
| 2026-12-03 | H050 | reshaped | Spec reshaped but means the same thing. Encode is split into frozen helpers: Enc3 (one full 3-byte group), Enc2 and Enc1 (the padded tails). Decode is split into Dec4 (a 4-symbol group, read as s[..4]) and DecPad (the last group, 'xx==' with b % 16 == 0 or 'xx |
| 2026-12-03 | H051 | reshaped | Spec: IsScalar and EncodeCp are left out (nothing here uses them). DecodeOne is M086's body unchanged plus one function postcondition, `ensures DecodeOne(b).Some? ==> 1 <= DecodeOne(b).value.1 <= \|b\|`. That postcondition makes DecodeAll's recursion and DfaAg |
| 2026-12-03 | H052 | reshaped | Time is 30-60 min, not the catalog's 45-90. On the pinned Dafny, Skip needs one LastBeforeOk call: no forall statement and no assert t[k..k + \|p\|][j] == t[i + \|p\| - 1] (r09b needed both). The learner writes about 10 lines: 2 proof lines and 4 invariants. |
| 2026-12-03 | H053 | reshaped | Init hook dropped: the frozen body sets pi[0] := 0 and calls only Fallback and Final. The outer invariant holds on entry at i = 1 with no step (measured), so Init had nothing to prove. |
| 2026-12-03 | M176 | reshaped | The lemmas are named AddLayerRestricts and LayerOrderIrrelevant. Both are written with requires/ensures (requires Allows(ls + [l], ..) ensures Allows(ls, ..); requires multiset(a) == multiset(b) ensures Allows(a, ..) == Allows(b, ..)) instead of a single ensur |
| 2026-12-03 | M178 | reshaped | LocalOk, Goes and InitFrame are COMPILED frozen predicates/consts that the learner calls; only WellTyped is ghost. This departs from the topic's 'ghost spec, compiled code' convention on purpose: the per-instruction rule table is the verifier's own code, and m |
| 2026-12-03 | M181 | reshaped | Access triples are a datatype Acc(subj: nat, obj: nat, mode: Mode) with Mode = Read \| Write, not the tuple (nat, nat, Mode). Field names read better than .0/.1/.2, and the constructor names R/W would sit next to Level's Right. |
| 2026-12-03 | M183 | reshaped | Schedule is one seq<Ev> with Ev = Victim \| Rebind(name, ino), not a seq<bool> plus a separate attacker-move sequence. The attacker is still universally quantified over every interleaving and every move, and the induction runs over a single sequence. |
| 2026-12-03 | H103 | reshaped | Spec lemmas (1) and (2) merged into one frozen lemma BeneathContained(root, p): requires Beneath(p), ensures Resolve(root, p) == Jail(root, root, p), and root <= Resolve(root, p) && \|Resolve(root, p)\| == \|root\| + Depth(p). This avoids two spec regions whos |
| 2026-12-03 | H104 | reshaped | Header tagged [R51]. The shared row's 'with no links it equals the plain jail resolver' clause is now the spec lemma NoLinksIsJail (requires NoLinks(fs), ensures InRoot(fs, root, root, p, fuel) == Ok(Jail(root, root, p))), with M173's Jail/JailStep copied verb |
| 2026-12-03 | H105 | reshaped | Build is now frozen as a front fold, the way landlock_add_rule is called: AddRules(t, rules) inserts rules[0] and recurses on rules[1..], and Build(rules) = AddRules(Node({}, map[]), rules). Insert's signature (with decreases \|p\|) is frozen and its body is t |
| 2026-12-03 | H106 | reshaped | Time cut from 60-120 min to 45-90 min. The milestones plus guide entries W1-W3 (the set-of-flags versions of Key, the rollback-outside helper and PartialAgrees) make the upper band dishonest. |
| 2026-12-03 | H108 | reshaped | Header tagged [R53] (shared row 'Noninterference for a security type system'); the spec follows the row's language-neutral statement: VSI typing, typed at Low pc and low-equivalent starts give low-equivalent ends, termination-insensitive. |
| 2026-12-03 | E103 | reshaped | E103: the catalog's `ghost const Odds/Evens/Square` became zero-argument `ghost function Odds()/Evens()/Square()`. The tooling (guide_sync, SKELETON, hole detection) recognises a hole only as a `{ body }` after END SPEC, and a ghost function keeps the M020 sha |
| 2026-12-03 | E104 | reshaped | Reshaped because the catalog version duplicates tour problem E073 (Stream of evens). E073 already teaches codatatype, guarded corecursion and destructors, and in the catalog version both frozen lemmas verify by themselves once Alternate is right, so the learne |
| 2026-12-03 | M105 | reshaped | Empty() renamed Init() and models a real process start: fds 0, 1, 2 (stdin, stdout, stderr) open, next = 3. EmptyValid is replaced by InitSpec: Valid(Init()) && forall x: nat :: IsOpen(Init(), x) <==> x < 3. The catalog's Empty stub Table({}, 0) was already co |
| 2026-12-03 | M106 | reshaped | Frozen datatype is Dev(lo: bv8, wraps: int), not wraps: nat. With nat, Ok has no job: Ok := true verifies and the hole is empty. With int, Ok must rule out a negative wraps, or Read's nat result fails with 'value does not satisfy the subset constraints of nat' |
| 2026-12-03 | M108 | reshaped | M108: Remove now comes before Put in MapSpec, so Put can be written as [(k, v)] + Remove(m, k) and reuse Remove's ensures. Order of holes: Inv, Empty, Get, Remove, Put, Size. |
| 2026-12-03 | M110 | reshaped | H is now a bodiless parameter of the functor, `function H(k: int): nat ensures H(k) < 4`, instead of the frozen `{ k % 4 }`. The instances give the bodies: ShardedBox uses `k % 4` and Sharded16 uses `k / 4 % 4`. With the same hash at both levels, Sharded16 wou |
| 2026-12-03 | M115 | reshaped | Gate gets a fourth phase: Open \| Flashing (warning lights) \| Lowering \| Closed, stepped by a frozen Advance(g). While 1 <= d <= 3 the gate advances one phase per cycle. This makes the strengthening take two rounds (a conjunct at d = 1, then one at d = 2) in |
| 2026-12-03 | H061 | reshaped | I renamed the interface from Allocator to AllocatorSpec, following the topic convention <Thing>Spec. |
| 2026-12-03 | H062 | reshaped | Stream is the topic's generic `codatatype Stream<T> = Cons(head: T, tail: Stream<T>)` with E104's `Nth`, not the catalog's int-only `Stream`. Merge, Sorted, Incr and Bound are typed over `Stream<int>`. |
| 2026-12-03 | H065 | reshaped | Added a fourth spec lemma, Adequate: a {:induction false} greatest lemma, (forall f: nat :: Eval(c, x, f).None?) ==> Diverges(c, x). With Exclusive it shows that Diverges holds exactly when no fuel is enough, so the problem now has a general coinduction proof  |
| 2026-12-04 | E108 | reshaped | Inv is now `opaque ghost predicate Inv`, and the given lemmas reveal it. With a transparent Inv, the calls to InitInv and InvSafe were redundant: Inv contains Safety as a conjunct, and Init implies Inv with no step (measured). Making Inv opaque makes all three |
| 2026-12-04 | E110 | reshaped | The lemma now returns the witness: `lemma QuorumsIntersect(q1, q2) returns (n: Node) ensures n in q1 && n in q2`, not `ensures exists n :: ...`. Measured: with the exists form, the single line `SubsetCard(q1 + q2, {0, 1, 2});` proves it, so `:\|` was never nee |
| 2026-12-04 | M127 | reshaped | Inv is now frozen, following BUILD_SPEC §3.7 for medium problems (dafny.md change-log item 531 flagged this entry as breaking that rule). The catalog had the learner write Inv's body. Probe p01 shows that with that Inv every lemma verifies with an empty body,  |
| 2026-12-04 | M128 | reshaped | Inv is now frozen (BUILD_SPEC §3.7 and the topic conventions), not written by the learner: Inv(s) = WF(s) && CountTrue(s.held) + \|s.net\| == 1, with a comment on each conjunct. It stays a plain conjunction, not the exists-over-a-witness shape, because the rec |
| 2026-12-04 | M129 | reshaped | M129: 'Inv given and proved' means InitInv and InvStep are frozen with their proofs inside the first spec region (the M127 solution). Safety and InvSafe are left out because refinement does not use them. |
| 2026-12-04 | M130 | reshaped | Shared row R43: the header is tagged [R43], and the spec follows the row's language-neutral spec. There is a CoordAbort step: an undecided coordinator may abort at any time. A No voter aborts on its own inside PartVote. Safety is: all decisions agree (particip |
| 2026-12-04 | M132 | reshaped | Inv is now frozen, following the topic convention for mediums. The learner no longer writes Inv's conjuncts. Inv is a plain conjunction with a comment on each conjunct: WF; each logged event's ts <= its node's clock; each message names a logged event and carri |
| 2026-12-04 | M133 | reshaped | Safety was reshaped from the catalog's S1 (Sum(v[i]) <= Sum(Truth) for each replica) to 'no answer ever exceeds the true total'. The frozen spec gains a ghost field answers: set<nat> and a Query(i) step that records Sum(v[i]). With the BUILD_SPEC §3.7 frozen I |
| 2026-12-04 | M134 | reshaped | Inv is frozen (topic convention / BUILD_SPEC 3.7) as `exists iss: map<Tag, Elem> :: Issued(s, iss)`. The catalog's frozen ghost field `issued: map<Tag, Elem>` (written by Add) is gone: the issued-tag map is now the witness of Inv. The learner extends it at the |
| 2026-12-04 | M135 | reshaped | Shared row R42: header tagged [R42]. The statement matches the row: for Q1, Q2 inside Range(n), \|Q1\| + \|Q2\| > n implies Q1 * Q2 != {}, with the majority corollary 2\|Q\| > n. |
| 2026-12-04 | M136 | reshaped | Inv is frozen (BUILD_SPEC §3.7 and the topic conventions), so the learner no longer writes Inv. It has three commented conjuncts: WF; the vote-once conjunct (every Vote(v, c, t) in net has t in voted[v] and voted[v][t] == c); and every leader l has exists q: s |
| 2026-12-04 | M137 | reshaped | Inv is frozen (BUILD_SPEC 3.7 and topic convention). It is a plain conjunction of 7 conjuncts, one per line, each with a role comment: WF; Ack(a, k) ==> rep[a] >= k; every wq[k] is a majority that acked k; maxDone is 0 or completed; every floor is 0 or complet |
| 2026-12-04 | H074 | reshaped | Added Chang-Roberts' announcement round. Msg is now Cand(id, dst) \| Won(id, dst); State gains elected: seq<Option> (own datatype Option = None \| Some(v: nat)); there is a fourth step, Learn(m) (record Some(m.id), pass Won on); Elect also sends Won(its id) to |
| 2026-12-04 | H075 | reshaped | Frozen goal is now BehaviorSafe(c, b): IsBehavior(c, b) ==> Safety at every index. Under BUILD_SPEC §3.7 a hard problem's Inv sits outside the spec (`true // TODO`), so no spec lemma can mention Inv. |
| 2026-12-04 | H078 | reshaped | Dropped the ghost snapshot field from AE. With the snapshot, every obligation verified with an empty body once Inv was right, and InvStep needed only the split to stay under the resource limit. Instead, Inv now ties each AE to its term's leaderLog: prevTerm is |
| 2026-12-04 | M152 | reshaped | Froze const NB: nat := 4 and a compiled hash function P(k: int): nat { k % NB } (the topic's P(k) = k % 4), so code can compute the bucket; BucketsOk is written as P(b[i][j].0) == i and Lookup's Filter clause as out == Filter(b[P(k)], k). |
| 2026-12-04 | M153 | reshaped | Exact's exists is a named ghost predicate Hashed(keys, j) := exists n, i :: 0 <= n < \|keys\| && 0 <= i < K && H(i, keys[n]) == j, so Exact(bits, keys) = \|bits\| == M && forall j < M :: bits[j] <==> Hashed(keys, j). M, K and H are copied verbatim from E114. |
| 2026-12-04 | M157 | reshaped | View is total: its lookup is guarded (q in pt && pt[q] < \|frames\| && frames[pt[q]].Holds?, else disk[q]) instead of `requires WF`. The frozen lemma statements are then well-formed whatever the learner's Inv is, so the stub's errors are plain postcondition fa |
| 2026-12-04 | M158 | reshaped | Relations are seq<Row> with the topic's frozen datatype Row(key: int, val: int), not seq<(int, int)>, per the topic modeling rules; output is seq<(int, int, int)> = (r.key, r.val, s.val). |
| 2026-12-04 | M160 | reshaped | Rows are the topic's frozen `Row(key: int, val: int)`, not `seq<(int, int)>`. The group is `key` and the aggregated value is `val`. |
| 2026-12-04 | H090 | reshaped | Bucket(depth, prefix, items) became Bucket(prefix, items). Local depth is \|prefix\|, and Inv's prefix conjunct is `st.buckets[st.dir[s]].prefix <= s` (Dafny's sequence-prefix test), which says the same as depth <= gd && prefix == s[..depth]. |
| 2026-12-04 | H093 | reshaped | Victim is a method with a for loop, not a compiled function. Its frozen ensures is IsVictim(fs, v), built from the ghost predicates AllPinned, NoFreeBefore and LeastRecent. Writing it as one conjunct per line gives readable related locations. Exactly one v sat |
| 2026-12-04 | E118 | reshaped | E118 lock_grant_check: the blocker postcondition now asks for the FIRST conflicting entry in list order. The `!ok` ensures adds `(forall j :: 0 <= j < i && holders[j].0 != t ==> Compatible(holders[j].1, m))` inside the exists, and the clause is parenthesised a |
| 2026-12-04 | M163 | reshaped | Op is M161's data-only datatype, copied verbatim. 'Unique ids' come from distinct written values (Classic = [Read(1,0), Write(2,0,2), Write(1,0,1), Write(3,0,3)]: key x = 0, txns 1..3) rather than an op-id field. |
| 2026-12-04 | M166 | reshaped | The catalog's hole `lemma {:induction false} NoCycle(W, ts, p) requires Inv(W) && IsPath(W, p) ensures p[0] != p[\|p\|-1]` is now the third obligation of BUILD_SPEC §3.7: `lemma InvSafe(ts, W) requires Inv(ts, W) ensures NoDeadlock(W)`, where the frozen `ghost |
| 2026-12-04 | M167 | reshaped | The max-witness clause now picks the visible version with the largest commit timestamp (forall j :: 0 <= j < \|c\| && Visible(c, start, j) ==> c[j].cts.v <= c[i].cts.v). The catalog had the largest position (j <= i). The new clause is the frozen SI rule ("the  |
| 2026-12-04 | M168 | reshaped | Chain is frozen in its neighbours-only form (c[i-1].cts < c[i].cts) rather than all-pairs. With all-pairs, sortedness alone does the work (catalog probe p8). With this form the learner must write and prove the 'newest is max' lemma by induction on c[..\|c\|-1] |
| 2026-12-04 | M170 | reshaped | The signature changes to `method Recover(s: State) returns (d: map<nat, int>) requires s.flushed <= \|s.log\| ensures d == CommittedState(Crash(s).disk, Crash(s).log)`. The catalog had Recover(D0, L). The new form follows the topic crash model (BUILD_SPEC §13, |
| 2026-12-04 | M171 | reshaped | Rec = Upd(p, delta) (an increment) replaces Upd(p, after). With after-images, redo is idempotent even without the pageLSN test, so the problem would not show what pageLSN does. With increments, both theorems are false without `pg.n <= i` (measured: removing th |
| 2026-12-04 | H096 | reshaped | Swap and SwapEquiv are dropped from the spec. Milestone 1 is replaced by the EquivContext milestone plus a learner helper, TwoOps: Equiv([x, a], [a, x]), proved by one Apply-equation assert inside a forall db. |
| 2026-12-04 | H098 | reshaped | RankedAcyclic is no longer a proved helper the file provides. It is now a MILESTONE hole, and the learner proves it with a helper of their own after END SPEC (the solution's is Climb: c[0] < c[m] for each position m of a cycle, by induction on m). This brings  |
| 2026-12-04 | H099 | reshaped | Added a compiled method RunOcc(d0, h) returns (ok, db) to the spec: a validating replay with ensures ok == Validated(d0, h) and db == OccState(d0, h, \|h\|). The catalog had only the lemma. The method holds the loop and trigger material and backs a REVIEW RULE |
| 2026-12-04 | H100 | reshaped | Commits are Txn(cts, ws: map<nat, int>); the store is built by a ghost AddCommit/Store (Chain gives [] for a missing key), and the visible version is picked by a ghost fold Latest(ch, s) rather than a per-key 'latest' definition |
| 2026-12-04 | H101 | reshaped | No D0 parameter: pages start at 0 (all-zero disk), so Val(L, p) and CVal(L, C, p) are per-page folds by definition and the PageProjection milestone disappears. |
| 2026-12-04 | E124 | reshaped | The test lemmas are split into one per rule: SizeRule, GridRule, CollarRule, LimitRule. Each has accepted cases at its boundaries and rejected cases one step past them. Dafny reports only the first wrong ensures of a lemma (measured), so with one lemma per rul |
| 2026-12-04 | M184 | reshaped | No reshape: frozen spec is the catalog's (Order(id, owner, px: int, qty: nat, ts: nat), Before, pairwise BidSorted, InsertBid with BidSorted + newest-ts requires, BidSorted + multiset ensures). |
| 2026-12-04 | M188 | reshaped | Signature kept: method Sweep(asks, T: nat, L: int, mode: STP) returns (fills, cancelled, rest, aggrCancelled), requires AskSorted(asks). Frozen names: E123/M184 Order verbatim, datatype STP = CancelResting \| CancelAggressor, the ask relation AskBefore(a, b) : |
| 2026-12-04 | M193 | reshaped | Reshaped to the topic's frozen channel model (the conventions require it for the first channel problem): the catalog's Txn(id, from, to, amt) + Copies(rx) + Dedup/DedupSpec became a ghost log: seq<Txn> and a feed of Msg(seqNo, op), with three frozen predicates |
| 2026-12-04 | M194 | reshaped | Header time is 15-20 min (catalog: 10-15). Per the topic convention, header times now include reading time, and the GOAL here is long (feed model, channel model, fidelity). |
| 2026-12-04 | H110 | reshaped | Spec: the catalog's spec, made concrete. A frozen head-first compiled `function Sum(s: seq<nat>): nat` and `method ProRata(F: nat, q: seq<nat>) returns (a: seq<nat>)`. It requires `Sum(q) > 0 && F <= Sum(q)` and ensures \|a\| == \|q\|, Sum(a) == F, the floor/s |
| 2026-12-04 | H112 | reshaped | Data model reshaped to follow the topic convention 'Lifecycle (M185, H112): copy E125 exactly'. The catalog's Report(execSeq, cumQty, Live\|Done) is replaced by E125's frozen Status/Ord/Ev/Working/Terminal/Step, plus frozen Run(o, es), Reports(o, es) (report i |
| 2026-12-04 | H115 | reshaped | Resumed run: the folder was already complete from the paused run wf_b9365af9-4b2 (written, reviewed, fixed and learner-tested). This pass re-checked it and changed only guide names. |
| 2026-12-04 | E105 | reshaped | Renamed ReadReg / WriteReg / WriteRegSpec to Rd / Wr / WrSpec. This matches the topic Modeling rules ("frozen Rd/Wr functions") and the names M120 and H069 already use. |
| 2026-12-04 | E106 | reshaped | E106: the int clause is now stated as Signed32(SignExtend(imm)) == Signed12(imm). Signed12 and Signed32 are frozen ghost functions in the spec region: the pattern's unsigned value, minus 2^N when the top bit is set. This is the topic convention for signed read |
| 2026-12-04 | M117 | reshaped | Added the 'signed branches' half. A frozen `datatype Cond = EQ \| NE \| LT \| GE \| GT \| LE \| LO \| HS \| HI \| LS` (ARM's integer condition codes) and a frozen ghost `Holds(cc, a, b)` (signed comparisons through Signed, unsigned ones through `as int`). A se |
| 2026-12-04 | M118 | reshaped | Ripple now recurses on the prefix: the (w-1)-bit adder on a[..w-1], b[..w-1], plus one full adder on top fed by that block's carry out. The catalog had recursion on a[1..]. Measured: with front recursion, RippleCorrect is proved by the recursive call alone, fo |
| 2026-12-04 | M120 | reshaped | XLEN is no longer the literal 2^32. The ISA now takes a parameter xlen with ValidXlen(xlen) = xlen == 32 \|\| xlen == 64 (one proof covers RV32 and RV64), and words wrap mod Pow2(xlen). Reason: with the literal XLEN, Z3 decides v % 2^32 by itself and StepInv v |
| 2026-12-04 | M121 | reshaped | Register file follows the topic convention: 32 registers with the frozen names Rd/Wr (\|rf\| == 32), not the catalog's 8 registers. Register numbers use a subset type Reg = r: nat \| r < 32, so no WF predicate is needed for prog. |
| 2026-12-04 | M122 | reshaped | FreeNonEmpty (exists p :: p in s.free) became FreeCount, which ensures \|s.free\| == NP - NA and also exists p :: p in s.free. Measured: with FreeNonEmpty alone, the conjunct `s.free != {}` is inductive, because Exec always returns rd's old register to free. I |
| 2026-12-04 | M123 | reshaped | The separate LoadOk/StoreOk/EvictOk lemmas became one InvStep(s, op) over a frozen `datatype Op = LoadOp(c) \| StoreOp(c, v) \| EvictOp(c)` and `ghost function Next(s, op)`. That matches BUILD_SPEC §3.7's three obligations. The value clause moved to its own fr |
| 2026-12-04 | M125 | reshaped | Inv is the learner's hole, as topic 10's Modeling rules say (signature frozen, body `true // TODO`). SCInitInv, SCNextInv and SCSafety are frozen with empty bodies `{}`, following the topic's 'tests are frozen lemmas' convention. Reason: once Inv is right they |
| 2026-12-04 | H068 | reshaped | ISA restated from the built M120, but fixed at xlen = 32: `const XLEN := 2^32` and `opaque function Wrap(v) = v % XLEN`, replacing M120's xlen parameter and opaque Pow2. Reason: Pow2(32) and Pow2(64) cannot be evaluated from literals at the pin, and a Pow2 low |
| 2026-12-05 | M195 | reshaped | Accepted(rs, ok) recurses on ok only (requires \|ok\| <= \|rs\|, peels off ok's last flag) instead of slicing both rs and ok. With the rs-slicing version, Gate's proof was fragile: 4 of 16 Z3 seeds timed out. Removing Accepted alone made it stable (16/16 at ab |
| 2026-12-05 | H109 | reshaped | ProcessBuy returns rem explicitly: returns (fills, rem, bids', asks'). The catalog signature left rem out, although its ensures use it. |
| 2026-12-05 | H113 | reshaped | Snapshot: the catalog's precondition next - 1 <= s became a no-op guard `if next <= s` (topic rule: a forbidden event is a no-op, not a precondition). Added the frozen `ensures s < next`, so a do-nothing Snapshot is ruled out. The guard next - 1 <= s also veri |
| 2026-12-05 | H115 | reshaped | Safe no longer contains the worst-case exposure clauses (pos + Lv(bid) + Lv(bidOld) <= L and its ask mirror). They moved into the learner-designed Inv, which is a MILESTONE hole outside the spec (BUILD_SPEC 3.7, hard protocol rule). Safe keeps the position bou |
| 2026-12-05 | E111 | reshaped | The state datatype is named `State` (not `S`), to match topic 11 (E109). The ensures is unchanged: `IsTrace(t) && t[\|t\| - 1].c.st == Established && t[\|t\| - 1].sv.st == Established`. |
| 2026-12-05 | M138 | reshaped | Time 2-3 min -> 5-8 min. 2-3 min is outside the medium band (5-20 min). Reading the 4-AS model and finding the network conjunct takes a learner about 5-8 min. |
| 2026-12-05 | M139 | reshaped | Main is no longer {:induction false}. Measured: with plain `lemma Main` and an empty body, automatic induction does not prove it (Safety is not inductive and Start is fixed), so the stub still fails with 5 postcondition errors and the attribute is not needed.  |
| 2026-12-05 | M144 | reshaped | SumOut is head-recursive (Out(arr, i) + SumOut(arr, i + 1, j), decreases j - i), not peeled at j. The catalog's right-end induction, with tok(j) in the generalized lemma, works for the correct statement. But the likely wrong helpers (keeping B, dropping tok(j) |
| 2026-12-05 | M145 | reshaped | M145 Safety reshaped: the catalog's only property, every u with d[u] < INF has Hop(s, u, 3) == 0, verifies with an EMPTY InvSafe body at the pin. Dafny unfolds Hop at the literal 3, and the solver rules out a 4-node chain whose d falls at every step without re |
| 2026-12-05 | M146 | reshaped | Time 12-18 min -> 10-15 min. The solution is 3 literals plus 1 witness, then a loop with 5 invariants and 2 witnesses per pass. The topic pilot learner ran faster than its estimates. |
| 2026-12-05 | M148 | reshaped | Time 12-18 min -> 10-15 min. Measured: once the reuse branch and the two loop invariants are in place, Dafny proves Valid(t') with no further step. What remains is the code, the invariants, and a reuse branch the learner has to work out. |
| 2026-12-05 | H085 | reshaped | Retimed 90-120 min -> 60-90 min. With the right Inv, InvInit, InvNext and InvSafe all verify with EMPTY bodies, so the work is designing a 7-conjunct Inv by counterexamples to induction, plus the trace induction. |
| 2026-12-05 | H087 | reshaped | n routers are a `Constants(n, cost)` field (c.n >= 1 in WF, nodes are nats < c.n, cost table c.cost). The catalog had a 'frozen constant parameter'. This follows H074's general-n pattern. Adj(c, a, b) is total (bounds + cost[a][b] > 0), so the table needs no s |
| 2026-12-05 | E132 | reshaped | Fixed size per the topic's Modeling rules: the spec region adds `const BLOCK: nat := 128`. The requires becomes `\|sh\| == BLOCK && 0 <= s && 2 * s <= BLOCK` instead of only `0 <= s && 2 * s <= \|sh\|`. The ensures use BLOCK: `\|RedStep(sh, s)\| == BLOCK` and  |
| 2026-12-05 | M224 | reshaped | Partner is no longer opaque. The two int<->bv8 conversions are opaque functions instead, ToBv(t) = t as bv8 (requires 0 <= t < 256) and ToInt(x) = x as int, and Partner(t, j) = ToInt(ToBv(t) ^ j) is transparent. Why: with the catalog's opaque Partner, the int- |
| 2026-12-05 | M225 | reshaped | (a) and (b) are generalized from the fixed stride 64 to every start stride: GoodNonDivergent(s) holds for all s, and BadDiverges(s) requires 1 <= s < BLOCK. At the literal 64, BadTrace(127, 64) == [] and GoodTrace(t, 64) can be settled by unfolding the literal |
| 2026-12-05 | M229 | reshaped | G is frozen as the literal `const G: int := 512` (comment: GRID * BLOCK). BLOCK := 128 and GRID := 4 stay in the spec as documentation constants. Measured: with `const G := GRID * BLOCK`, the prefix-count helper AllCount runs out of resource at 10M unless it a |
| 2026-12-05 | M235 | reshaped | Reshaped from __shfl_down_sync with a lane-0 claim to the __shfl_xor_sync butterfly with an every-lane claim. New title: 'Warp-shuffle reduction: every lane holds the sum'. Reason: with shfl_down and lane 0, M226's live-prefix total invariant works unchanged.  |
| 2026-12-05 | H131 | reshaped | Frozen ScanOK has no `decreases k` in its signature, as the catalog planned. Measured: the recursive call ScanOK(Contract(a), k - 1) then fails with 'cannot prove termination', because the default measure (a, k) does not shrink when the call passes Contract(a) |
| 2026-12-05 | E131 | reshaped | The spec is no longer one inline ensures formula. It is three frozen ghost predicates: InRegion(mr, b) (one byte is inside the region), Covers(mr, addr, len) == forall b: nat :: addr <= b < addr + len ==> InRegion(mr, b), and RemoteOk(mr, rkey, addr, len, op). |
| 2026-12-05 | M214 | reshaped | Uses the topic's State / Init / Step / NextStep / Next shape (as M211 and M213 do): datatype Step = Write(addr, val) \| Flush. Write updates visible, appends W(a, v) to pending and is ACKed in the same step. Flush applies all pending writes and empties pending |
| 2026-12-05 | M217 | reshaped | The main lemma takes the node as a parameter: ReduceScatter(data, N, i) with requires 0 <= i < N, not one lemma with `forall i` in its ensures. With the forall form the empty stub hit 'out of resource'. The per-node form fails with one clean postcondition erro |
| 2026-12-05 | M219 | reshaped | Time is 12-18 min, not 15-20. The whole proof is 3 loop invariants plus one witness assert (about 20 solution lines). |
| 2026-12-05 | M222 | reshaped | Time 60-90 min -> 15-20 min. The catalog's estimate is outside the medium band (5-20 min). To fit the band, the reduce-scatter invariant (catalog milestone 2, RSInv) is now a GIVEN, already-proved lemma `Reduced` outside the spec regions, copied verbatim from  |
| 2026-12-05 | H127 | reshaped | Reshaped because the catalog version was trivial for the verifier. With the closed-form Start written in, all four catalog obligations verified with EMPTY bodies: (1) stage order, (2) dependency edges, (3) makespan bound and (4) the tightness test gave '13 ver |
| 2026-12-21 | M263 | reshaped | Topic convention fixed (pilot): Free is a `ghost predicate Free(occ: array2<bool>, x: Cell) reads occ` (in bounds and !occ[x.r, x.c]); Adj4 is a compiled `predicate` with no reads (same row and columns one apart, or same column and rows one apart, written with |
| 2026-12-21 | M264 | reshaped | M264: the footprint scan is now a second hole with its own frozen spec, `method CheckFoot(occ, k: nat, x: Cell) returns (ok: bool)`, which requires `0 <= x.r && x.r + k <= occ.Length0 && 0 <= x.c && x.c + k <= occ.Length1` and ensures `ok <==> FootFree(occ, k, |
| 2026-12-21 | M265 | reshaped | Reshaped the heuristic. The catalog's version (cost(z) >= 1, heuristic H) makes the Consistent lemma useless: Admissible verifies with only the recursive call, because Z3 does the one-step Manhattan arithmetic by itself (measured). The built spec has cost(z) > |
| 2026-12-21 | M266 | reshaped | Result type: the catalog's `returns (t: int)` with -1 as the 'no conflict' value became `returns (r: Option<nat>)` with a problem-local `datatype Option<T> = None \| Some(value: T)`. The ensures are `r.None? ==> forall u: nat :: !ConflictAt(a, b, u)` and `r.So |
| 2026-12-21 | M267 | reshaped | The out-parameters (ok: bool, bad: int with -1 as a sentinel) are replaced by a result datatype, `datatype Verdict = Pass \| StepFails(k: nat) \| GoalUnmet`. The ensures are now `v.Pass? <==> Valid(s0, plan, goal)`; `v.StepFails? ==> v.k < \|plan\| && Executab |
| 2026-12-21 | M269 | reshaped | Header tagged [R68]. The catalog's OkIff and MonitorSafe stay. To match R68's language-neutral spec (and Lean M390 (c)), two things are added: MonitorSafe gets a second ensures for minimal interference, `BrakeSafe(Step(s, a), wall) ==> Monitor(s, a, wall) == a |
| 2026-12-21 | M270 | reshaped | The plant is one parameter, `datatype Plant = Plant(m11, m12, m21, m22, b1, b2, U: I)`, passed to StepX/StepB/Tube/Traj. The catalog had a separate M2(a11..a22), b1, b2 and U. Soundness is proved for any integer plant; the double integrator appears as an examp |
| 2026-12-21 | M271 | reshaped | Scale is now `opaque`, and the spec gives `lemma ScaleSound(c, v, b) requires In(v, b) ensures In(c * v, Scale(c, b))`, already proved with `reveal Scale();` inside the first spec region. Reason: the catalog's DotSound with only the recursive call is 'Verifica |
| 2026-12-21 | M272 | reshaped | Fold carries a frozen `decreases \|us\|`. Without it Fold fails termination: Dafny's default measure starts with the accumulator l, and l can grow. The catalog spec omitted this. |
| 2026-12-21 | M273 | reshaped | Spec reshaped: added a frozen `ghost predicate Covers(out: seq<Pt>, v: Pt, s: int) requires s > 0 { exists k :: 0 <= k < \|out\| && Key(out[k], s) == v }` (comment: `// Some point of out lies in voxel v.`). The third ensures is now `forall i :: 0 <= i < \|pts\ |
| 2026-12-21 | M274 | reshaped | Renamed the step function StepE to Step(d, s, e). This follows the topic's dynamics shape that M268 fixed: Step plus a Run fold that peels off the last event. |
| 2026-12-21 | H150 | reshaped | Shared row R69: header tagged [R69]; Extract matches the row's language-neutral claim (the parent walk from any node is a path from the root whose consecutive pairs are all checked edges, hence collision-free). |
| 2026-12-21 | H151 | reshaped | Reshaped the frozen obligations. CheckExact is now stated over a frozen ghost fold Build(plans) (Add applied plan by plan, starting from a frozen const Empty): Check(Build(plans), p) <==> forall i :: 0 <= i < \|plans\| ==> NoConflict(p, plans[i]). The frozen c |
| 2026-12-21 | H152 | reshaped | Time 40-75 min -> 40-60 min: apart from the invariants, every proof obligation is discharged automatically. |
| 2026-12-21 | H153 | reshaped | Incr is fixed in its consecutive form, `forall k :: 0 <= k < \|s\| - 1 ==> s[k] < s[k + 1]`. I measured the all-pairs form `forall i, j :: i < j ==> s[i] < s[j]`: with it Z3 proves the skip facts by itself and SkipA/SkipB teach nothing. With the consecutive fo |
| 2026-12-21 | H154 | reshaped | Spec kept as in the catalog: front-recursive Sum(vs: seq<nat>), ghost Shape(vs, kp, kq) (descent written vs[k + 1] + 1 == vs[k] \|\| (kq < k && vs[k + 1] == vs[k]); at most one repeat as forall i, j :: kq < i < j < \|vs\| - 1 && vs[i + 1] == vs[i] ==> vs[j + 1 |
| 2026-12-21 | M236 | reshaped | Added a compiled `predicate IsChild(s: Slot, p: int) { s.Used? && s.parent == p }` to the frozen spec. Code and specs both call it, so the loop guard needs no separate Used? test. |
| 2026-12-21 | M238 | reshaped | Time is 10-15 min instead of the catalog's 12-18 min. The solution needs only one loop invariant (the lesson conjunct) and no frame invariant, so 12-18 overstates it. Set the catalog row to 10-15. |
| 2026-12-21 | M239 | reshaped | RoundTrip has one more ensures: row a ends equal to old(regs) (forall k :: saved[a, k] == old(regs[k])). With only the catalog's ensures (regs[..] == old(regs[..]) and the other rows unchanged), an empty RoundTrip body already verifies, which breaks tier hones |
| 2026-12-21 | M240 | reshaped | Added a frozen test lemma Emulates(g, ept, port, gpa) in its own spec region with body {}, like E136's Nesting. It has one ensures per exiting instruction (Cpuid, Out, Hlt, Load): VStep(..).0 == Native(..). Dafny proves it automatically once HandleExit is righ |
| 2026-12-21 | M241 | reshaped | Run and HeadSteps now peel off the LAST event (Run(q, ops) = Apply1(Run(q, ops[..\|ops\|-1]), ops[\|ops\|-1])), not the first. With the head-first fold the catalog planned, BoundedWait is already inductive, because q and i are parameters. That leaves one routi |
| 2026-12-21 | M243 | reshaped | Datatype renamed RQ -> St, and the safety predicate is named Safety (its body is the catalog's ExactlyOnce), to match the topic's frozen St/Init/Next/Safety/IsTrace/Safe shape. No NCPU constant: \|qs\| == 3 appears in All, Safety and Init. |
| 2026-12-21 | M244 | reshaped | Inv is written by the learner, outside the spec (stub body `true // TODO`, with its own SKELETON). This follows the topic Modeling rule and the catalog entry (conjuncts given in words, the lesson conjunct only in H3). It does not follow BUILD_SPEC §3.7's 'medi |
| 2026-12-21 | M245 | reshaped | Retimed from 15-20 to 12-18 min (the learner work is Inv's two conjuncts, a step lemma with one assert, the trace induction and a forall statement). |
| 2026-12-21 | H136 | reshaped | State reshaped from map<int, Proc(parent, status, ghost born)> to the topic's slot-table types: St(procs: seq<Slot>, ghost born: seq<nat>, clock: nat). INIT, Status, Slot, IsChild and NoDangling are copied verbatim from M236. born is a parallel ghost seq becau |
| 2026-12-21 | H137 | reshaped | Invariant reshaped. The catalog's Idx(ready, t) form plus ShiftHead is replaced by a bound quantified over positions: forall i :: waited[ready[i]] + left + i*Q <= (NT-1)*Q. Dafny knows the index shift in ready[1..] + [x] by itself, so milestone 1 (ShiftHead) i |
| 2026-12-21 | H138 | reshaped | Measured: with the catalog's Inv, every step lemma (Trap, Iret, Switch, KernelWork, UserWork, the combined StepInv over the existential Next, and Inv ==> Safety) verifies with an empty body. So the catalog's four milestones were holes with nothing to write. |
| 2026-12-21 | H139 | reshaped | Revoke is now a frozen `ghost method Revoke(cs, c) returns (cs': CSpace, del: seq<int>)`, not a compiled method. Its loop guard (is a descendant left?) and its leaf choice are ghost. A compiled loop guarded by a ghost predicate is rejected: measured, "assignme |
| 2026-12-21 | H140 | reshaped | Reshaped: the reply capability lives in the server's three capability slots, caps: seq<Cap> with datatype Cap = NullCap \| ReplyCap(tcb: int), instead of one replyCap: Option<nat>. Slot CALLER = 0 is seL4's caller slot; slots 1 and 2 are save slots. Two server |
| 2026-12-21 | H141 | reshaped | H141: NoLostWakeup strengthened. The catalog's first disjunct 'val == 2' becomes 'val == 2 && (Any(s, CS) \|\| Any(s, U0))', so an owner's atomic_dec will actually see 2. 'val == 2' alone does not say anyone will ever unlock. The strengthened statement holds i |
| 2026-12-21 | H142 | reshaped | Model frozen as planned (one owner, one thief, SC, atomic Push, Le et al. pop P1-P4, steal S1-S4, ghost next/taken, Safety = NoDup + ids < next + idle conservation). Push kept; the fallback 'drop push' was not needed. |
| 2026-12-21 | E127 | reshaped | E127: the catalog's clause mem'[a] == dirty[a] is dropped. mem' is now pinned by mem'.Keys == mem.Keys, 'mem' agrees with mem off a', and the Overlay equation, so the learner works out the written-back value from the invisibility clause. The catalog's version  |
| 2026-12-21 | M197 | reshaped | M197: InitRel, Sim and RelView are frozen inside the spec with EMPTY bodies (the M124 pattern), so the only proof hole for Part 1 is the body of Rel; GOAL and Traps say so. |
| 2026-12-21 | M198 | reshaped | Memory uses the topic's frozen names: `mem: map<Addr, int>` with `Full(mem)`, `const N: int := 16`, `type Addr`. Lines are word-sized, so a line is an Addr. Added `const MSHRS: int := 4`, typed int like M197's CAP. |
| 2026-12-21 | M199 | reshaped | Added a frozen lemma AccessAway(p, w): ensures Victim(Access(p, w)) / 2 != w / 2 (right after an access the victim is in the other half). The catalog's set (AccessLocal + sweeps + ProtectsLastTwo) does not pin Access down: an Access whose root bit sometimes st |
| 2026-12-21 | M200 | reshaped | Frame count renamed from `const N := 8` to `const FRAMES: int := 8`. In this topic N is frozen as the 16 addresses (M197), and the typed-int form follows the topic's const convention. |
| 2026-12-21 | M202 | reshaped | State: the catalog had `S(db, ver: map<int,nat>, cache: map<int,int>, pend: map<int, Pend(k, v, tok)>)`. It is now `Sys(db, ver, cache: map<Addr,int>, net: set<CMsg>)` with `CMsg = SetReq(c: Client, a: Addr, v: int, tok: int)`. A pending fill is now a client-t |
| 2026-12-21 | M203 | reshaped | Join now also returns hi, m's ring successor, which is the old owner of the arc that moves. New ensures: `hi in Elems(nodes)` and `(b == m ==> a == hi)` inside the movement forall. This is the node a joining server streams its keys from. The spec pins hi, and  |
| 2026-12-21 | M204 | reshaped | Added a fourth method, Fill(tlb, ghost pt, asid, vpn, pfn, victim) returns (j). It writes Entry(true, asid, vpn, pfn) into the slot of an entry that already answers (asid, vpn), or else into victim, and changes nothing else. Without it, the no-two-valid-entrie |
| 2026-12-21 | M205 | reshaped | Legal is now recursive: Legal(tr) = Legal(prefix) && Fits(prefix, last). Fits(tr, x) checks x against EVERY earlier command (StateOK via OpenAfter, a strictly later cycle, and the tRCD/tRAS/tRP rules as leading-&& lines), so the constraint is still all pairs.  |
| 2026-12-21 | M206 | reshaped | ActsOK writes each rule as an addition, `acts[i + 1] >= acts[i] + tRRD` and `acts[i + 4] >= acts[i] + tFAW` (no subtraction), on leading-&& lines, one rule per line. In this form the natural body and Valid verify within 5M with no slice asserts and no AppendOK |
| 2026-12-21 | M207 | reshaped | State shape: Run(d, cmds): Option<Dram> over a datatype record Dram(open: Rows, log: seq<(BankId, Row)>). The read log is carried in the state. The catalog had Option<(seq<Option<int>>, seq<(int,int)>)>. Step(d, c): Option<Dram> is a frozen single-command step |
| 2026-12-21 | H116 | reshaped | Frozen state is `datatype Cache = Cache(cap: int, data: map<int,int>, order: seq<int>, ghost trace: seq<int>, ghost latest: map<int,int>)`. `cap` is a field, so any cap > 0 works. Frozen spec functions: compiled `Elems(s)`, ghost `LastUse(t, k)` with its ensur |
| 2026-12-21 | H117 | reshaped | Time 60-100 min -> 45-90 min. With the milestones in place, the measured solution is about 45 lines of proof. |
| 2026-12-21 | H118 | reshaped | Time 60-100 min -> 45-90 min. Once the code is right, every ensures verifies with no proof step. The work is the invariant, the code and the modular structure. |
| 2026-12-21 | H119 | reshaped | Server field `val` is renamed `value`, because `val` is already Option's destructor (`cache[c].val`). The server-message type is `Msg`, not SMsg, to match the Modeling rules' `seq<Msg>`. Its `Inv` constructor is renamed `Inval`, because `Inv` is the invariant. |
| 2026-12-21 | H120 | reshaped | Tagged [R56] (shared row: TLB shootdown keeps translations safe). Added the row's 'a local-only invalidate admits a use-after-unmap' clause as a second frozen learner lemma, LocalUnmapIsUnsafe(p). It needs a run of the buggy kernel NextLocal from Boot({p}) tha |
| 2026-12-21 | H121 | reshaped | Legal(tr) is BanksLegal(tr) && RankOK(ActTimes(tr)). ActTimes is the frozen list of ACT cycles from any bank. ActsIn(acts, w) is the set of positions in that list (not trace indices) with w <= acts[k] < w + tFAW. RankOK holds the pairwise tRRD line plus forall |
| 2026-12-21 | H122 | reshaped | REF now takes a cycle, following the Modeling rule of at most one command per cycle. Every step advances now. The catalog's Tick became the command NOP. Owed REFs accrue through a frozen Due(now) (1 when now + 1 is a multiple of tREFI). The bound (ROWS + MaxOw |
| 2026-12-21 | H123 | reshaped | Renamed the starvation threshold CAP = 6 to STARVE = 6, because the topic conventions freeze CAP as the cache capacity (`const CAP: int := 4`). |
| 2026-12-21 | E140 | reshaped | Frozen model fixed as the topic's crash-model convention: `type Blk = int`, `type Disk = seq<Blk>`, `datatype Write = Write(addr: nat, val: Blk)`, `ghost predicate InBounds(d, ws)` (forall i: nat :: i < \|ws\| ==> ws[i].addr < \|d\|), front-recursive `function |
| 2026-12-21 | M248 | reshaped | Catalog Notes trap removed: the slice-identity assert `p[i..][1..] == p[i+1..]` is NOT needed at Dafny 4.11. Walk(fs, cur, p[i..]) unfolds one name on a suffix by itself (measured; this agrees with ANNOTATION_EFFECTS 'Common moves'). Guide R2 shows this with ✓ |
| 2026-12-21 | M250 | reshaped | Inode is Dir(entries) \| File(size) \| Symlink(target). I dropped the parent field and the '.' and '..' handling in Resolve: neither instance uses them, so they were frozen text the learner has to read for no gain. Resolve keeps the guard order `cur in fs` the |
| 2026-12-21 | M251 | reshaped | The two walk lemmas are frozen in the spec (statements in spec regions, proofs are holes): MkdirKeepsWalks(fs, d, n, f, cur, p, i) has two ensures, the old walk survives, and i == d ==> Walk(Mkdir(..), cur, p + [n]) == Some(f), so the p + [n] path witness come |
| 2026-12-21 | M252 | reshaped | Reshaped proof structure: the intended proof uses one learner-written helper lemma per operation (LinkLinks / UnlinkLinks: `ensures Links(Op(fs,..), j) == if j == i then Links(fs, j) +/- {(d, n)} else Links(fs, j)`, with only the op's requires, empty body), an |
| 2026-12-21 | M253 | reshaped | Part (2) RemoveFromChain was dropped because it is trivial for the verifier. Probe p1.dfy: UnlinkKeepsChain (Chain(Unlink(o, prev, c[k]), c[..k] + c[k+1..]), where Unlink also clears the removed inode's link, as ext4_orphan_del does) verified with an EMPTY bod |
| 2026-12-21 | M254 | reshaped | Handle is a datatype `Handle(ino: Ino, gen: nat)`, not a `(nat, nat)` tuple, so `Issued: set<Handle>`. Live reads `used[h.ino] && gen[h.ino] == h.gen` and guards itself with `h.ino < used.Length && h.ino < gen.Length`. |
| 2026-12-21 | M255 | reshaped | Constructs: dropped `:\|` elimination. It was measured unnecessary: once the bridge is there, Dafny skolemizes the known `exists` by itself, and deleting `var j :\| ...` still verifies. The constructs taught are now: (1) a bridge forall statement with an empty |
| 2026-12-21 | M258 | reshaped | Added a fourth hole, FreeBlockUnused (Inv ⇒ safety: under Inv no file points at a free block). It is proved with RemoveRefs at one file plus a helper the learner writes, Counted(l, k): CountIn(l, l[k]) > 0. Automatic induction proves the helper with an empty b |
| 2026-12-21 | M259 | reshaped | The draft left the helper lemmas to the learner ('prefix-split lemma', 'LastWriteFix'). They are now two frozen spec lemmas with holes, each with its own SKELETON. LastWriteFront: LastWrite(ws, a, x) == LastWrite(ws[1..], a, if ws[0].addr == a then ws[0].val e |
| 2026-12-21 | M260 | reshaped | Three holes, each a frozen spec lemma with its own SKELETON: ApplySnoc (front-recursive induction; the learner adds `decreases ws` after END SPEC), AtomicDurable (ghost loop), NoJournalBreaks (witness). In the catalog, the prefix-step lemma was only a construc |
| 2026-12-21 | M261 | reshaped | New learner hole: the prefix-step lemma is now a frozen spec lemma in the problem itself. It reads `lemma {:induction false} CrashStep(d, ws, k) requires InBounds(d, ws) && k < \|ws\| ensures Crash(d, ws, k + 1) == Crash(d, ws, k)[ws[k].addr := ws[k].val]`, an |
| 2026-12-21 | M262 | reshaped | Moved onto the topic's frozen block crash model (Disk = seq<Blk>, Write, InBounds, Apply, Crash(d, ws, k) = Apply(d, ws[..k])), used word for word. The catalog's logical Disk(dir, journal) record with Partial/Run redefined `Disk` and the crash function, which  |
| 2026-12-21 | H144 | reshaped | TreeWF's unique-naming clause is now within one directory (forall d, n1, n2: two names in d never name the same child directory) instead of M251's 4-binder (d1,n1,d2,n2) form. Together with the parents clause it still means each directory is named by at most o |
| 2026-12-21 | H145 | reshaped | Milestones reshaped. The catalog's PoolFresh / ContentsKept / Distinct lemmas are replaced by: a Scan datatype (tbl2, data2, seen, p) with a learner-written ghost predicate Inv(tbl, data, pool, s, i, k) (hole: true // TODO); method ScanInode (one inode, the in |
| 2026-12-21 | H146 | reshaped | Header tagged [R57] (shared row: CoW refines eager copy). The Dafny version covers the write half. The fork/clone half is M258's Clone. |
| 2026-12-21 | H147 | reshaped | H147: the inode map is renamed `imap` -> `files` (type `Files = seq<seq<nat>>`). `imap` is a Dafny keyword (infinite-map comprehension), and `IsPtr(imap, i, k)` is a parse error ('invalid Ident ... map comprehension'). The outputs are named files2/disk2/sum2. |
| 2026-12-21 | H148 | reshaped | Spec is as in the catalog: Blk = Data \| JRec(home, v) \| JCommit \| JEmpty, Write(addr, val: Blk), the topic's InBounds/Apply/Crash copied word for word, home region [0, H) with const H := 4, journal from H, all JEmpty at the start. Plan(txs) = records, then  |
| 2026-12-21 | H149 | reshaped | The inode-table block is now ITab(inodes: map<Ino, Meta>) with datatype Meta = Meta(nlink: nat, blocks: set<nat>). The catalog had ITab(nlink: map<Ino, nat>, owns: map<Ino, set<nat>>). The change drops the owns.Keys == nlink.Keys clause, and it avoids a name c |
| 2026-12-21 | M275 | reshaped | The simulator is now a state machine: datatype Sim(queue, log), Step(s, h) for one loop pass, Run(s, h, fuel): Sim. It replaces the cons-recursive Run(q, h, fuel): seq<int>. Reason: the catalog's claim that Monotone 'is not inductive' is false for the cons-rec |
| 2026-12-21 | M276 | reshaped | ClosedForm's second ensures is now `exists j: nat :: j <= k && BusyFrom(a, j, k)`, with a new frozen ghost predicate `BusyFrom(a, j, k) := (j == 0 \|\| Dep(a, j - 1) <= a[j]) && Dep(a, k) == a[j] + (k - j + 1) * S`. The catalog only said in words that the busy |
| 2026-12-21 | M279 | reshaped | The one-row shift Down(g) became the general torus shift Shift(g, h, w, dr, dc) with 0 <= dr < h and 0 <= dc < w. With Down, a one-line 'assert forall r :: ... [r] == ... [r]' body verified once the cell rule was named NextCell, so the catalog form was nearly  |
| 2026-12-21 | M282 | reshaped | Added a third target, ClampSafe, with frozen Clamp(v, vmax) and Path(x, vs, vmax): for any requested velocities, an object whose velocity is clamped to 0 <= vmax <= hi - lo + 1 is sampled in the wall if it ends behind it. The learner states and proves their ow |
| 2026-12-21 | M284 | reshaped | Added a fourth lemma, ExplicitBlowsUp(k, s, B): requires k >= 1 && s != PV(0, 0), ensures exists n: nat :: E(k, ExpN(k, s, n)) > B. It makes the title's 'blows up' a theorem and is the opposite of Bounded. The learner writes a helper lower bound for Pow (Pow(b |
| 2026-12-21 | M286 | reshaped | SweepFrom, SweepRows and SAP return seq<(int, int)> (the list of reported pairs) instead of a set. SAPExact now ensures (set p \| p in SAP(bs)) == AllPairs(bs) and NoDup(SAP(bs)). This covers R63's 'no duplicates', which a set satisfies vacuously. In the set v |
| 2026-12-21 | H155 | reshaped | The catalog had no frozen top-level theorem, only milestones. Added SimMatchesLindley(a, t) in the spec: for every run t (Trace: Init, then Next between neighbours), every state is Safe and the clock is non-decreasing over all pairs of states. |
| 2026-12-21 | H157 | reshaped | The frozen target is one lemma, RollbackSafe(step, s0, b): every state of every run b (IsBehavior: Init, then Next) satisfies Safety. The card listed only per-action obligations; these are now milestones. |
| 2026-12-21 | H158 | reshaped | GRow is gone. One total ghost function At(g, i, j), which is 0 outside the grid, replaces Bit(row, j) and GRow. Bit(b: bool) is only the compiled 0/1 conversion. Cells, Rect and Grid are frozen beside it. |
| 2026-12-21 | H159 | reshaped | Milestone CellLaws dropped: it verifies with an empty body, so it is no hole. Dafny proves q(Collide(c)) == q(c) by itself at each CollideTotal call; the guide's R1 and a trap cover it. Four milestones remain. |
| 2026-12-21 | H161 | reshaped | Reports are a multiset, not a set: St(active: set<int>, out: multiset<(int, int)>), and SweepExact ensures Sweep(bs, ev, \|ev\|).out == multiset(AllPairs(bs)). This is stronger than the catalog: every overlapping pair is reported exactly once. |
| 2026-12-22 | M287 | added | Shared row R31 (`NEW:` in shared.md): `07_strings_parsing_encodings/leb128_round_trip`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M288 | added | Shared row R32 (`NEW:` in shared.md): `07_strings_parsing_encodings/bpe_merge_pass`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M289 | added | Shared row R36 (`NEW:` in shared.md): `10_computer_architecture/write_back_cache_refines_memory`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M290 | added | Shared row R59 (`NEW:` in shared.md): `16_trading_systems_and_ledgers/market_order_sweep`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M291 | added | Shared row R35 (`NEW:` in shared.md): `17_memory_hierarchy/store_buffer_forwarding`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M292 | added | Shared row R58 (`NEW:` in shared.md): `20_processes_and_scheduling/seqlock_reader_model`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M293 | added | Shared row R62 (`NEW:` in shared.md): `23_discrete_event_and_physics_simulation/impulse_collision_conservation`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | H162 | added | Shared row R39 (`NEW:` in shared.md): `17_memory_hierarchy/lru_inclusion_property`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M293 | reshaped | RoundingUpGains no longer proves `exists p1, .., ed :: RoundUpGains(..)`. It is now `lemma {:isolate_assertions} RoundingUpGains() returns (p1, p2, m1, m2, en, ed, j)` with four ensures: Params, Closing > 0, RoundedUp(j, ..), and a strict Ke2 increase. Reason: |
| 2026-12-22 | E057–E145 | renumbered | Densify pass (BUILD_SPEC §3.2): E056 was dropped, so E057–E145 became E056–E144. Log rows above and the integration notes use the old numbers. |
| 2026-12-23 | H067 | spec extended | Shared row R34, so that all three languages state it: SkIsScan (network = sequential scan) is now a frozen lemma; associativity of the combine operator is a frozen check. |
| 2026-12-23 | M182 | spec extended | Shared row R54, so that all three languages state it: added a frozen early-exit compare trace and the lemma that it leaks. |
| 2026-12-23 | M191 | spec extended | Shared row R60, so that all three languages state it: added BuyKeepsLedger: a buy keeps the ledger identity. |
| 2026-12-23 | H150 | spec extended | Shared row R69, so that all three languages state it: Extract's contract now says the path is the parent walk (ParentWalk, a ghost list of node ids). |
| 2026-12-23 | H157 | spec extended | Shared row R67, so that all three languages state it: added PredictedRight: when every prediction was right, cur is authoritative also before confirmation. |
