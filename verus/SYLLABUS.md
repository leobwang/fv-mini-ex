# Verus syllabus

What each problem of the Verus track introduces, in order. The track has 604 problems: 151 easy, 288 medium and 165 hard, in 23 topics.
It uses Verus 0.2026.09.27.3cf1832 and its standard library, `vstd`.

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
including the rules for triggers, casts and fuel, and [`ANNOTATION_EFFECTS.md`](ANNOTATION_EFFECTS.md) shows what each annotation changes for the verifier.

## How to work through this track

### Short route

A few easy problems lead to the first medium. Pick the row that you like better, and come back for the rest of the tour.

| Route | First useful proof | Then | First medium |
|---|---|---|---|
| Loops (6 to 11 minutes of easy problems) | E001: a function that meets its contract without overflow | E011 (first loop) → E012 (`Vec`) → E013 (loop over a `Vec`) | M029, a linear search |
| Lemmas (5 to 9 minutes) | E007: a proof that calls a lemma twice | E008 (a recursive definition) → E010 (first induction) | M004, the sum of a concatenation |

### The tour in sessions

Each row is one sitting of at most 25 minutes, by the problems' own estimates. The `/` marks a good place to stop halfway.
Afterwards, answer the question with the files closed, and say what would go wrong with a tempting wrong answer. If you cannot,
open the problem named in the question again. The [answers](#answers) are at the end of this file.

| Session | Problems | What it teaches | Question |
|---|---|---|---|
| 1 | E001–E004 / E005–E008 | contracts, overflow, spec functions; lemmas, recursive definitions | E004: what does `average(u64::MAX, u64::MAX - 1)` return? |
| 2 | E009–E012 / E013–E016 | unfolding, induction, first loop, `Vec`; `for` loops, `forall`, `exists`, nonlinear arithmetic | E011: does `rem_loop(8, 4)` return 0 or 4? |
| 3 | E017–E020 / E021–E024 | proofs inside code, `Seq`, `Option`; `Set`, `Map`, structs and enums, `&mut` | E022: what does `lookup2(2, 3, 2, 5, 2)` return? |
| 4 | E025–E027 / E028–E032 | changing a `Vec`, ghost variables, triggers; witnesses, bit vectors, library lemmas, slices | E030: `17 == 5 * 2 + 7`. Why can `divmod(17, 5)` not return `(2, 7)`? |
| 5 | E033–E036 / E037–E040 | generics, proof by computation, methods; signed division, recursion, spec closures, ghost arguments | E036: do the intervals `[1, 3]` and `[3, 6]` have a number in common? |
| 6 | E041–E044 / E045–E048 | `Vec` operations, bytes, wrapping, casts; sorted data, `u128`, checked arithmetic, `?` | E047: what does `area_plus(u64::MAX, 1, 1)` return, and which operation decides it? |
| 7 | E049–E052 / E053–E056 | library facts about bits, truncation, shifts, `calc!`; multisets, sub-slices, mutable slices | E054: how long is the result of `interior` on the shortest slice that it accepts? |
| 8 | E057–E060 / E061–E063 | swapping, fixed-size arrays, sizes of sets; `HashMap`, `Result`, equality of enums | E061: `k` is not in the map, and you call `bump(m, k)` twice. What is stored under `k`? |
| 9 | E064–E066 / E067–E070 | type invariants, traits with laws, iterators; predicates as arguments, `broadcast`, termination proofs | E067: every entry of an integer sequence is greater than 0. What is the largest `c` for which "every entry is at least `c`" is certain? |
| 10 | E071–E073 / E074–E076 | tracked permissions, heap cells, ghost resources; threads and atomics | E074: the thread for `3 * 3` ends before the other one. What does `par_square(2, 3)` return? |

- **E025, E032 and E055** ask for more than the problems before them. For E025 and E032, look at the invariant of E013 again. E055
  has the same two-part invariant as E025: a finished part and an untouched part.
- **E011** has two separate worries: the loop must end, and the answer must not change. Match each error message to one of them.

### Notes in the topic sections

A topic section can start with a line of advice. "M037 → M041" means: do M037 before M041. Without a topic number, a problem
belongs to the same topic or to the tour. "Pause" names a big step, or a good place to stop inside a long problem. The advice is
optional, since every cheatsheet explains what its problem needs.

## Easy

### Tour (E001–E076)

| ID | Title | New constructs | R |
|---|---|---|---|
| E001 | Absolute value | `verus!`, `fn`, `requires`/`ensures`, overflow | R01 |
| E002 | Max of two | `\|\|` in `ensures`, if-else expression | R02 |
| E003 | Clamp | `pub open spec fn`, calling spec fns in ensures |  |
| E004 | Average without overflow | `int`, `as int`, spec arithmetic is unbounded |  |
| E005 | Saturating add | `u64::MAX`, overflow-safe comparison |  |
| E006 | Sign | `match` + guards, `==>` |  |
| E007 | Cube is positive | `proof fn`, calling a lemma |  |
| E008 | Powers of two | recursive `spec fn`, `decreases`, `(n - 1) as nat` |  |
| E009 | Unfold pow2 by hand | `assert`, fuel 1: one unfolding of a recursive `spec fn` at a time |  |
| E010 | pow2 beats n | induction in a `proof fn` (recursive call) |  |
| E011 | Remainder by subtraction | `while` + `invariant` + `decreases` |  |
| E012 | Last element | `Vec`, `v.len()`, `v[i]`, `v@`, `v@[i]` |  |
| E013 | All below a bound | `for i in 0..n` with an invariant, `forall\|i: int\|` |  |
| E014 | Has a negative | `exists\|i: int\|`, witnesses |  |
| E015 | Range vector | `Vec::new()`, `push` in a loop |  |
| E016 | Square of a u32 | `by (nonlinear_arith)` |  |
| E017 | Triangular closed form | `proof { }` block in exec code |  |
| E018 | A power of two above n | `assert(..) by { }`, proving `exists` |  |
| E019 | Prepend by copying | `Seq`: `seq![]`, `+`, `.subrange` in invariants |  |
| E020 | Checked double subtraction | `Option<T>` return, `is`, `->` |  |
| E021 | Distinct among three | `Set`: `set![]`, `.len()`, `.contains` |  |
| E022 | Two-entry lookup | `Map`: `map![]`, `.dom()`, `m[k]` |  |
| E023 | Accumulator commands | `struct`/`enum` + `match` in spec |  |
| E024 | Swap two cells | `&mut` params, `old(x)`, `final(x)` |  |
| E025 | Clamp all in place | `v.set(i, x)`, `old(v)` in loop invariants |  |
| E026 | Next power of two | `let ghost mut`, ghost updates in `proof { }` |  |
| E027 | Make the trigger fire | `#[trigger]`, trigger terms |  |
| E028 | Choose a witness | `choose\|x\|` |  |
| E029 | Bit tricks as arithmetic | `by (bit_vector)` |  |
| E030 | Division with remainder | calling a vstd lemma (`vstd::arithmetic::div_mod`), tuple return |  |
| E031 | Swap keeps the multiset | `broadcast use`, `to_multiset` |  |
| E032 | All equal slice | `&[T]` slices, two-variable `forall`, `<==>` |  |
| E033 | Generic swap | generics `<T: Copy>` |  |
| E034 | Sum after push | `.drop_last()`/`.last()`, `=~=` inside arguments |  |
| E035 | Evaluate by computation | `by (compute)` |  |
| E036 | Interval intersection | `impl` blocks, `&self` methods, spec methods |  |
| E037 | Floor division of signed ints | exec `/` truncates, spec `/` floors |  |
| E038 | Powers of three, recursively | recursive exec `fn` + `decreases` |  |
| E039 | Double every element | spec closures, `.map_values` |  |
| E040 | Ghost argument | `Ghost(x): Ghost<T>` parameter |  |
| E041 | Rotate last to front | `pop`, `insert`, `unwrap` specs |  |
| E042 | ASCII upper case | `u8`, byte literals `b'a'` |  |
| E043 | Wrapping hash step | `wrapping_mul`/`wrapping_add` |  |
| E044 | Narrowing casts | exec `as u8` known only when the value fits |  |
| E045 | Ends of a sorted Vec | spec predicate in `requires`, `Seq::contains` |  |
| E046 | Wide product | u128/i128 types, widening `as u128` casts (builds on E016 nonlinear_arith) |  |
| E047 | Checked area | std `checked_add`/`checked_mul` vstd specs (u32/u64/u128/i64) |  |
| E048 | Question mark on Option | `?` early return on Option in exec fns |  |
| E049 | Lowest set bit | vstd spec of `u64::trailing_zeros` (bit r set, minimality, r < width) |  |
| E050 | Truncating cast | `#[verifier::truncate]` on exec casts (contrast with E044) |  |
| E051 | Shift is division | `vstd::arithmetic::power2` (pow2, lemma2_to64) and `vstd::bits` shift lemmas |  |
| E052 | Calc chain | `calc!` (`vstd::calc_macro`, `use vstd::calc_macro::*;`), relation chains (==), (<), (<=) |  |
| E053 | Multiset by hand | `vstd::multiset::Multiset` API: empty, insert, singleton, add, count, contains, len |  |
| E054 | Middle of a slice | sub-slices `&s[a..b]` (and `vstd::slice::slice_subrange`), `v.as_slice()` |  |
| E055 | Zero a mutable slice | &mut [T] parameters, index assignment s[i] = x |  |
| E056 | Concatenate | specs of the `Vec` bulk operations `clone` and `extend_from_slice` |  |
| E057 | Swap two Vecs | `std::mem::swap` / `core::mem::swap` on &mut values |  |
| E058 | Fixed-size arrays | `[T; N]` arrays: `a@` view, `a[i]`, `a.len()`, array literals `[0u8; 16]` |  |
| E059 | Pigeonhole bound | `Set<int>`, `vstd::set_lib`, lemma_len_subset, set_int_range |  |
| E060 | Distinct entries are few | `Seq::no_duplicates`, `s.unique_seq_to_set()` (to_set().len() == len), `Seq::to_set` |  |
| E061 | HashMap counter | std `HashMap` with its `m@: Map<K, V>` view (`vstd::std_specs::hash`) |  |
| E062 | Result and errors | `Result<T, E>` returns: `Ok`/`Err`, `r is Ok`, `r->Ok_0`, `?` on Result, `matches` |  |
| E063 | Exec equality on enums | `#[derive(PartialEq, Eq, Structural)]` so exec `==` on enums and structs means spec `==`; Copy enums stored in Vec |  |
| E064 | Struct with a type invariant | `#[verifier::type_invariant]` + `use_type_invariant`, private fields in a `mod`, `pub closed spec fn` observers |  |
| E065 | Trait with laws | traits with abstract `spec fn` and `proof fn` (law) members, `impl Trait for S`, generic proof fns over `M: Trait` |  |
| E066 | Loop over an iterator | `for x in it: v.iter()` iterator loops, the ghost loop index `it.index@` |  |
| E067 | Higher-order spec predicate | `spec_fn(A) -> B` types as spec fn parameters; passing spec closures as arguments |  |
| E068 | Your own broadcast lemma | `broadcast proof fn` with `#[trigger]`, `broadcast group`, using your own group |  |
| E069 | Termination via a proof | `decreases .. via f` + `#[via_fn]` proof fns for termination |  |
| E070 | Memoized evaluation | `#[verifier::memoize]`, `by (compute_only)` vs `by (compute)` |  |
| E071 | Tracked map of tokens | tracked values: `tracked` params and `let tracked`, `Map::tracked_empty` / tracked_insert / tracked_remove / tracked_borrow |  |
| E072 | Heap cell with a permission | `vstd::simple_pptr::{PPtr, PointsTo}`: new, read, write, borrow, into_inner; `Tracked<&mut T>` params |  |
| E073 | Ghost variable pair | ghost resources: `vstd::resource::ghost_var::{GhostVarAuth, GhostVar}`: new, agree, update, id |  |
| E074 | Join a spawned thread | `vstd::thread::spawn` with a closure `ensures`, `JoinHandle::join` returning Result |  |
| E075 | Atomic invariant | `vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant!}` over `vstd::atomic::{PAtomicU64, PermissionU64}` |  |
| E076 | Atomics with ghost state | atomic_with_ghost!, struct_with_invariants!, `vstd::atomic_ghost::AtomicU64`, GhostVar |  |

### Warm-ups (E077–E151)

**Pause:** E108, E127, E141, E143 and E147 are longer than the warm-ups before them. In E108, get the one-byte and two-byte cases
right first. In E147, bound the two products before you subtract them.

#### 01_specs_and_proof_engineering

| ID | Title | New constructs | R |
|---|---|---|---|
| E077 | Fuel | reveal_with_fuel |  |
| E078 | Your first broadcast lemma | broadcast proof fn, #[trigger] in ensures, broadcast use of a single own lemma |  |
| E079 | A calc chain | calc! (`vstd::calc_macro`), mixed relations, step justification blocks |  |

#### 02_machine_arithmetic_and_overflow

| ID | Title | New constructs | R |
|---|---|---|---|
| E080 | Magnitude of any i64 | `i64::MIN` asymmetry, signed-to-unsigned cast only when nonnegative, -(x + 1) trick |  |
| E081 | Checked multiply-add | vstd specs of std checked_mul / checked_add, `?` on Option |  |
| E082 | Widening multiply into high and low words | u128 widening casts, u128 overflow obligation, splitting by / and % with the literal 2^64 |  |
| E083 | Wraparound-safe timer comparison | modeling a w-bit hardware counter as true time mod 2^w with Ghost parameters, wrapping_sub as a modular difference |  |

#### 03_vec_and_slice_algorithms

| ID | Title | New constructs | R |
|---|---|---|---|
| E084 | Swap two slice entries | index assignment `s[i] = x` on `&mut [T]`, slice view `s@`, the `final(s)@` update chain |  |
| E085 | Split a slice into halves | range slicing `&s[a..b]`, `&s[..m]` and `&s[m..]`; `s.split_at(m)`; Seq `+` on slice views |  |
| E086 | Multiset of a split | `vstd::seq_lib::lemma_multiset_commutative`; rewriting `s` as `s.subrange(0, k) + s.subrange(k, n)` with an `=~=` assert |  |

#### 04_structs_view_type_invariants

| ID | Title | New constructs | R |
|---|---|---|---|
| E087 | Read a struct through its view | impl View, self@ with a tuple view, overflow-safe comparison |  |
| E088 | Use a type invariant | use_type_invariant(self) |  |
| E089 | Write the type invariant | #[verifier::type_invariant], invariant checked at every construction |  |

#### 05_traits_generics_closures_iterators

| ID | Title | New constructs | R |
|---|---|---|---|
| E090 | Closure with a contract | closure literal `\|x: u64\| -> (r: u64) requires .. ensures .. { .. }`, f.requires / f.ensures |  |
| E091 | Generic min through Ord::cmp | `vstd::std_specs::cmp::OrdSpec`, obeys_cmp_spec, cmp_spec, match on `core::cmp::Ordering` |  |
| E092 | Loop over v.iter() with its ghost index | `for x in it: v.iter()`, it.index@, `*x == v@[it.index@]` inside the body |  |

#### 06_heap_data_structures

| ID | Title | New constructs | R |
|---|---|---|---|
| E093 | Heap root is the minimum | induction along the parent chain (recursive proof fn call on parent(i)), heap index function, decreases on an int index |  |
| E094 | Allocate, write and read through a PPtr | `vstd::simple_pptr::{PPtr, PointsTo}`, `PPtr::new` returning (ptr, Tracked(perm)), p.borrow(Tracked(&perm)), p.write(Tracked(&mut perm), v), returning a Tracked value |  |
| E095 | Add to a HashMap entry | std HashMap, entry API, or_insert, &mut V, view m@ |  |

#### 07_ghost_and_tracked_resources

| ID | Title | New constructs | R |
|---|---|---|---|
| E096 | Move a permission between keys | tracked Map: tracked_remove, tracked_insert; tracked &mut parameters; *final(m) |  |
| E097 | Bump a PCell through its permission | `vstd::cell::pcell::{PCell, PointsTo}`, Tracked(&perm)/Tracked(&mut perm) arguments, cell.read/write, *perm.value() |  |
| E098 | A points-to agrees with its authority | `vstd::resource::map::{GhostMapAuth, GhostPointsTo}`, calling a resource lemma (agree), Loc ids |  |

#### 08_concurrency

| ID | Title | New constructs | R |
|---|---|---|---|
| E099 | Hand back a thread's promise | `vstd::thread::spawn`, closure ensures, `JoinHandle::predicate`, join |  |
| E100 | Aligned bump offset | `vstd::atomic_ghost::AtomicU64`, struct_with_invariants!, atomic_with_ghost! (load) |  |
| E101 | Consistent snapshot under an RwLock | `vstd::rwlock::{RwLock, RwLockPredicate}`, acquire_read, `ReadHandle::borrow`, release_read |  |
| E102 | Ghost view: agree, then update | `vstd::resource::ghost_var::{GhostVarAuth, GhostVar}`, agree, update |  |

#### 09_graphs_and_dynamic_programming

| ID | Title | New constructs | R |
|---|---|---|---|
| E103 | Neighbour lookup in adjacency lists | nested Vec view g@[u]@[k], deep_view, bridge assert to instantiate a two-variable wf forall and a contains witness |  |
| E104 | Reachability by an explicit walk | reachable as an exists over walks, supplying the walk witness seq![a, b, c] so the walk_from_to trigger fires |  |
| E105 | Forward edges never return | induction over a walk with decreases p.len() and p.drop_last(), naming the index as int to fire the edge trigger |  |

#### 10_bits_bytes_encodings

| ID | Title | New constructs | R |
|---|---|---|---|
| E106 | Set one bit | bit(x, i) spec convention, per-bit forall postcondition, by (bit_vector) with requires, exec shift-amount check |  |
| E107 | Lowest set bit | `u64::trailing_zeros` and its vstd spec (std methods that carry specs) |  |
| E108 | UTF-8 encode one scalar | case split on code-point ranges against a frozen standard, exact `as u8` casts, `Vec::push` building a Seq |  |

#### 11_hardware_arithmetic_and_isa_models

| ID | Title | New constructs | R |
|---|---|---|---|
| E109 | Full adder from gates | exec bool gates ^, &&, \|\|; the b2n bit-to-number convention; tuple return |  |
| E110 | 32-bit Kogge-Stone in one bit_vector call | assert(..) by (bit_vector) requires ..; wires passed as hypotheses; let-bound names are opaque inside bit_vector |  |
| E111 | Sign-extend the I-type immediate | the topic's signed(x: u32) -> int convention; u32/i32 casts are known only inside bit_vector; conditional bv facts that carry range bounds |  |

#### 12_kernel_memory_management

| ID | Title | New constructs | R |
|---|---|---|---|
| E112 | Split a virtual address | by (bit_vector) on shifts/masks; u64 literals in bit_vector |  |
| E113 | Build a page-table entry | by (bit_vector) requires ... (bit_vector forgets the context) |  |
| E114 | Bump frame allocator | `Ghost<Set<nat>>` field, ghost update in proof { } inside a &mut self method |  |

#### 13_storage_engines

| ID | Title | New constructs | R |
|---|---|---|---|
| E115 | Little-endian page header field | u8 to u16 widening casts, % 256 and / 256 as u8 narrowing, frame clause with forall over other bytes |  |
| E116 | Route a key in a fan-out-3 node | if-else chains, <==> postconditions, the half-open separator convention |  |
| E117 | A tombstone hides the older value | enum with payload, nested match on `Option<Entry>`, matches/is in ensures, #[derive(PartialEq, Eq, Structural)] |  |
| E118 | Detect a torn page by sector stamps | extensional equality =~= with a case split on mask[0], Ghost parameters carrying the crash scenario, the frozen torn-write model |  |

#### 14_packet_processing_and_networking

| ID | Title | New constructs | R |
|---|---|---|---|
| E119 | End-around carry | widening to u32 to avoid overflow, narrowing `as u16` known only when the value fits |  |
| E120 | Serial-number comparison | wrapping_sub and its mod-2^32 spec |  |
| E121 | Bounds-checked big-endian read | slices, Option with ->Some_0, overflow-safe bounds check (off <= len - 2 after len >= 2) |  |

#### 15_security_sandboxing_crypto_arithmetic

| ID | Title | New constructs | R |
|---|---|---|---|
| E122 | Constant-time select | by (bit_vector) on a mask identity, banned branching keywords, constant-time select idiom |  |
| E123 | SFI address masking | bit_vector with requires, sandbox region invariant (in-region, and identity on in-region addresses) |  |
| E124 | Split a wide limb at bit 51 | u128 bit_vector with requires, & and >> instead of % and /, radix-2^51 limbs |  |

#### 16_ml_llm_systems

| ID | Title | New constructs | R |
|---|---|---|---|
| E125 | KV blocks for a sequence | overflow-safe ceiling division, / and % by a literal |  |
| E126 | Sliding-window causal mask | usize subtraction underflow, && short-circuit guarding a subtraction |  |
| E127 | Accepted draft prefix | while loop whose two-part exit condition becomes a maximality postcondition |  |

#### 17_memory_hierarchy

| ID | Title | New constructs | R |
|---|---|---|---|
| E128 | Same cache line by XOR | by (bit_vector) linking XOR to division by a power of two |  |
| E129 | Direct-mapped hit check | computed Vec index from an address (u64 -> usize cast of a value known < 64), spec fns of the address in ensures |  |
| E130 | Tree-PLRU protects the two most recent ways | by (bit_vector) over (unfolded) spec fns, proving an exists with a concrete witness |  |
| E131 | FIFO's Belady anomaly | by (compute_only) on a recursive Seq simulation |  |

#### 18_rdma_and_interconnects

| ID | Title | New constructs | R |
|---|---|---|---|
| E132 | Access inside a memory region | overflow-safe comparison in u64, `as int` in ensures |  |
| E133 | PSN addition by masking | by (bit_vector) with requires, spec wrapping `add` |  |
| E134 | Spend a send credit | &mut self, old/final on struct fields |  |

#### 19_gpu_kernels

| ID | Title | New constructs | R |
|---|---|---|---|
| E135 | Masked load with a fill value | bounds-guarded indexing, if-expression in ensures |  |
| E136 | Lane and warp id by bit operations | by (bit_vector) |  |
| E137 | Who owns accumulator element (r, c) | tuple return, inverting an index map (literal / and % are automatic) |  |
| E138 | A misaligned warp request touches a fifth sector | exists with an explicit witness (x = max(base, 32*s)) |  |

#### 20_trading_systems

| ID | Title | New constructs | R |
|---|---|---|---|
| E139 | Does the order cross? | match on an enum in exec and spec code, the domain vocabulary (side, best bid/ask, limit) |  |
| E140 | Tick and lot validation | `%` with a variable divisor (the exec division-by-zero goal is discharged by requires), a conjunction of venue rules |  |
| E141 | Iceberg refresh goes to the back | `Vec::remove`(0) + push specs (re-queueing), with a three-way case split as straight-line code |  |

#### 21_kernel_services

| ID | Title | New constructs | R |
|---|---|---|---|
| E142 | access_ok without wraparound | overflow-safe comparison (rearranged to `len <= T && addr <= T - len`), spec const |  |
| E143 | fget rejects bad descriptors | i32 -> usize cast after a sign check, Result with the frozen Errno enum |  |
| E144 | SIGKILL and SIGSTOP cannot be blocked | by (bit_vector) with a requires clause tying r to the exec expression |  |

#### 22_robot_control_software

| ID | Title | New constructs | R |
|---|---|---|---|
| E145 | Turning in 90-degree steps | exec match returning an enum, tuple-valued spec fns |  |
| E146 | Signed tick delta of a wrapping encoder | wrapping_sub on u16, true counts as `Ghost<int>` parameters |  |
| E147 | Orientation test in i64 without overflow | i32 -> i64 widening, a by (nonlinear_arith) product bound with requires (applied twice) |  |

#### 23_simulation_engine_kernels

| ID | Title | New constructs | R |
|---|---|---|---|
| E148 | xorshift32: exec step equals the spec | u32 shift/xor ops agree in exec and spec, by (bit_vector) |  |
| E149 | Fixed timestep: how many physics steps this frame | u64 / and % by a constant, ghost field update, clamp | R61 |
| E150 | Calendar queue: tick pops exactly the due events | bucketed event queue, `Vec<Vec<Ev>>`, push through a nested index, `std::mem::swap` to take a slot, const modulus, wf predicate |  |
| E151 | AABB overlap needs a witness | exists in an ensures, supplying a witness (max of the mins) in a proof block |  |

## Medium

### 01_specs_and_proof_engineering

Opaque and closed specs, induction over `Seq`, broadcast groups, triggers, fuel, `by (compute)`, proofs under the rlimit.

**Before you start:** E009, E010 (unfolding, induction), E027, E028 (triggers, witnesses). Start with M004, which is one lemma;
M001 has four parts and a loop. M006, M007 → M008 → M013; M004, M005 → M012; M004 → M285; E027, E028 → M011.

| ID | Title | New constructs | R |
|---|---|---|---|
| M001 | Opaque sortedness | #[verifier::opaque], reveal in proof blocks, assert(..) by { reveal(..) }, loop invariant over an opaque predicate |  |
| M002 | Closed spec behind a module | mod, pub closed spec fn, exported lemmas, induction with own decreases, as int |  |
| M003 | Pointwise lemma over a Seq | assert forall .. implies .. by, per-element lemma call, induction for the strict lemma, map_values indexing |  |
| M004 | Sum distributes over concat | induction on Seq (decreases b.len()), =~= inside function arguments |  |
| M005 | Reverse is an involution | recursive Seq spec, your own helper lemma (rev(seq![x] + t) == rev(t).push(x)), induction, =~= |  |
| M006 | Even/odd mutual recursion | mutually recursive spec fns, simultaneous induction (both facts in one lemma), loop invariant over a recursive predicate, banned operator |  |
| M007 | Ackermann grows | lexicographic decreases in proof fns, nested induction, unfolding with asserts |  |
| M008 | Digits: termination by a lemma | decreases when via, #[via_fn], nonlinear_arith, induction |  |
| M009 | First zero with loop/break | loop, break, invariant_except_break, invariant, loop ensures, decreases |  |
| M010 | Loop isolation | #[verifier::loop_isolation(false)], nonlinear overflow bound with by (nonlinear_arith) requires |  |
| M011 | Cover relations: witnesses for ∀∃ | choose for witnesses, assert forall with a trigger on the wrapped predicate, explicit witness index (i - a.len() + b.len()), getting ground trigger terms |  |
| M012 | Counting three ways | induction on Seq, vstd lemmas as methods, broadcast use, =~= to rebuild a push, transport through the multiset |  |
| M013 | Modular product under the rlimit | lemma_fundamental_div_mod, lemma_mod_multiples_vanish, small `by (nonlinear_arith) requires ..` steps, reading `Resource limit (rlimit) exceeded` |  |
| M285 | Quorum intersection | induction on a Set (`decreases b.len()`, `b.choose()`, `b.remove(x)`), =~= on sets, set cardinality, `vstd::set_lib::lemma_len_subset`, naming the witness of an exists | R42 |

### 02_machine_arithmetic_and_overflow

Checked and wrapping arithmetic, wide products, division by constants, integer roots, Barrett, Montgomery.

**Before you start:** E016 (`nonlinear_arith`), E030 (division), E046, E047 and E080–E083. M014, M015, M018, M019, M021 → M025;
M019 → M021 → M022, M024, M026. **Pause:** in M014, write down two facts for a fixed `i`: what `s` is equal to, and how large it
can be. The second one makes the next addition safe.

| ID | Title | New constructs | R |
|---|---|---|---|
| M014 | Sum 0..n by a loop | while + invariant 2\*s == i\*(i+1), by (nonlinear_arith) step, overflow bound restated in the invariant | R03 |
| M015 | Powers-of-two table | lemma call from exec via proof { }, by (compute) for pow2(62), conditional invariant i < n ==> p == pow2(i) |  |
| M016 | Digit sum | recursion on n / 10, done + todo == total invariant, own bounding lemma digit_sum(n) <= n |  |
| M017 | Fibonacci, iterative | recursive spec, monotonicity lemma, overflow | R10 |
| M018 | Checked sum of a Vec | Option result, prefix-sum invariant with subrange and =~=, prefix <= whole monotonicity lemma |  |
| M019 | Integer square root | widening to u64, by (nonlinear_arith) with requires, contradiction-style bound r < 2^16, decreases 0x1_0000 - r | R12 |
| M020 | Integer log2 | sandwich invariant pow2(r)\*m <= n < pow2(r)\*(m+1), nonlinear steps with explicit requires, let ghost |  |
| M021 | Ceiling and round-half-even division | variable-divisor div_mod lemma, nonlinear_arith, overflow-safe rounding, characterization specs |  |
| M022 | Euclidean division for i64 | u64 magnitudes (reusing the easy magnitude trick), unsigned / and % on magnitudes, sign case split with -(uq + 1) corrections, Euclidean uniqueness lemma for a negative divisor by nonlinear_arith, building an i64 from a u64 up to 2^63 without a reinterpreting cast |  |
| M023 | Q15 rounding doubling multiply-high (SQRDMULH) | Q15 fixed point, saturation as a single special case, signed arithmetic shift bridged by a by (bit_vector) bracket, tight nonlinear product bound |  |
| M024 | 64×64→128 multiply from 32-bit halves | splitting a word by % and / 2^32, partial-product bound lemma (x\*y <= 0xFFFF_FFFE_0000_0001), column carry propagation, one nonlinear_arith expansion of a\*b |  |
| M025 | Multi-limb addition with carry (mpn_add_n) | carry chain with wrapping_add and carry detection (s < x), value-of-prefix invariant with subrange and =~=, unfolding base_pow(i + 1) == 2^64 * base_pow(i) with nonlinear_arith |  |
| M026 | Division by a constant via multiply and shift | `vstd::arithmetic::power2` (lemma_pow2_adds, lemma2_to64), `vstd::bits::lemma_u64_shr_is_div` for a variable shift, Ghost divisor, nonlinear_arith with exactly the right hypotheses, by (compute) for the instances |  |
| M027 | GCD by Euclid | loop invariant gcd(x, y) == gcd(a, b), divisibility lemma by induction following the spec recursion, vstd div_mod lemmas | R13 |
| M028 | Fast modular exponentiation | squaring loop, congruence invariant (r * base^k) % m == b^e % m, mul_mod_noop lemmas, own pow lemmas | R11 |

### 03_vec_and_slice_algorithms

Sorts, searches, merges and sieves on `Vec` and slices.

**Before you start:** E011–E013, E019, E025, E034. Do M037 even if you skip others: problems in 19 other topics refer to it,
mostly for what a loop forgets and for `=~=` on slices of a sequence. M030, M032, M037 → M040; M037 → M041, M046; M042 → M043.

| ID | Title | New constructs | R |
|---|---|---|---|
| M029 | Linear search | `Option<usize>` result, while + invariant, early return, forall | R04 |
| M030 | Last occurrence | backward scan, usize vs int, underflow on `i - 1` |  |
| M031 | Max element | for loop, forall + exists postcondition, ghost witness index | R05 |
| M032 | Is sorted | <==>, pairwise invariant from adjacent checks, counterexample terms | R08 |
| M033 | Count occurrences | recursive spec on Seq, subrange invariant, =~= inside a spec call | R06 |
| M034 | Palindrome check | two indices, <==>, assert forall with the mirror index, explicit #[trigger] | R17 |
| M035 | Reverse in place | &mut Vec, two-index swap loop, old(v)/final(v), untouched-middle invariant | R07 |
| M036 | Rotate by k | % indexing, usize vs int, `vstd::arithmetic::div_mod` lemmas |  |
| M037 | Prefix sums | recursive sum spec, subrange, =~=, overflow bound invariant | R18 |
| M038 | Filter evens | `Seq::filter` (opaque), reveal(`Seq::filter`), subrange invariant |  |
| M039 | Remove a value in place | read/write two pointers on `&mut [u64]`; `s[w] = y`; an invariant relating the written prefix to the spec of the read prefix; the unread suffix unchanged |  |
| M040 | All distinct | nested loops, two-index invariant, inner loop restating outer facts, early return |  |
| M041 | Longest plateau | optimality spec (exists + forall), ghost witness, current-run invariant |  |
| M042 | Binary search | half-open window invariant, overflow-safe midpoint, restating requires in the loop | R09 |
| M043 | Lower bound in a sorted slice | partition-point invariant (no early exit), `&[u64]` slice parameter, overflow-safe midpoint, the sorted requires restated in the loop |  |
| M044 | Common element of sorted Vecs | two pointers, pair-exclusion invariant, two-witness exists |  |
| M045 | Merge two sorted Vecs | sorted + to_multiset, subrange push rewriting, broadcast use group_to_multiset_ensures | R15 |
| M046 | Dedup a sorted Vec | strictly increasing output, `Seq::contains`, group_seq_properties | R16 |
| M047 | Minimum to front | to_multiset, permutation, swap, index of minimum |  |
| M048 | Insert into sorted Vec | `Vec::insert` and its `Seq::insert` view, index shifting, multiset insert |  |

### 04_structs_view_type_invariants

`View`, `type_invariant`, well-formed structs: stacks, ring buffer, sorted map, gap buffer, interval set.

**Before you start:** E036, E064 and E087–E089. E087 → almost everything; M049 → M051, M053, M055, M060; M050 → M055; M051 → M053,
M058; M037 (topic 03) → M058. **Pause:** in M052, leave `boost_all` for the end. Before M057, write down the rows of a 2×3 matrix
that is stored as one list.

| ID | Title | New constructs | R |
|---|---|---|---|
| M049 | Stack with a Seq view | impl View, closed spec fn view, &mut self, final(self), Option in ensures |  |
| M050 | Running statistics | well_formed struct invariant (Style W), Ghost field, &mut self, recursive sum spec, =~= inside arguments |  |
| M051 | Wall clock behind a module | your own type invariant, mod privacy with a pub struct and private fields, nat view, field assignments re-checked one at a time |  |
| M052 | Mutating a type-invariant struct | type invariant mutation rules, `Vec::push`/set rejected on fields, IndexMut checked before the store, whole-struct `std::mem::swap`, destructure and rebuild, loop over a local Vec |  |
| M053 | Min-stack with a prefix-min column | your own well_formed, auxiliary representation state, forall + exists in a postcondition, witness maintenance under push |  |
| M054 | Epoch-stamped array with O(1) clear | view through a validity filter, your own well_formed, `Seq::new` extensional equality |  |
| M055 | Sorted-Vec map: lookup | Map view via `Map::new`, choose plus uniqueness from strict sortedness, to_set membership |  |
| M056 | Compressed sparse row graph | spec fn well_formed, impl View, `Seq<Seq>` view, `Seq::new`, subrange, copy loop, assert forall, =~= |  |
| M057 | Row-major matrix | type invariant, by (nonlinear_arith) index bound, nested Seq view, assert forall + =~= on nested sequences |  |
| M058 | Canonical polynomial | canonical-form type invariant, use_type_invariant on two values, witness for inequality, trimming loop before construction |  |
| M059 | Interval set: membership and validation | `ISet<int>` view, named membership predicate for triggers, runtime validation before construction, use_type_invariant |  |
| M060 | Two-stack queue over a verified stack | layered abstraction (reasoning only through an inner type's view), `Seq::reverse`, transfer loop invariant, module privacy |  |

### 05_traits_generics_closures_iterators

Trait specs and laws, closure contracts, custom equality and order, iterators.

**Before you start:** E033, E065–E067 and E090–E092. M061 → M062 → M063, M064; M061 → M066, M074; E091 → M065, M070; E090 →
M068–M071; E092 → M073 → M074; M066 → M072. M037 (topic 03) → M064–M068, M072; M042 (topic 03) → M070.

| ID | Title | New constructs | R |
|---|---|---|---|
| M061 | Counter trait | trait with spec fn, method contracts inherited by impls, &mut self old/final, generic client using only trait contracts |  |
| M062 | Default method verified once | default method body in a trait, verification against abstract spec fns, loop with subrange invariant, impl inheriting the default |  |
| M063 | Newest version via a total-order trait | proof fn laws in a trait, calling `T::le_trans` / `T::le_total` from proof blocks in a generic loop, implementing laws for a concrete type |  |
| M064 | Chunked reduction over a monoid | generic induction lemma over trait laws, =~= on concatenation, lemma call in a proof block, subrange loop, newtype law impls, by (bit_vector) |  |
| M065 | Lookup with a custom equality | `vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl}`, obeys_eq_spec, eq_spec versus spec ==, generic search loop |  |
| M066 | Invoice total over trait objects | `Box<dyn Trait>`, dynamic dispatch of spec and exec methods, checked_add, monotone-prefix helper lemma, nonlinear overflow bound for qty * unit_cents |  |
| M067 | Higher-order all-satisfy | closure parameters, f.requires / f.ensures, loop invariant restating closure preconditions, closure literal with contract |  |
| M068 | Fold with a caller-supplied invariant | `Ghost<spec_fn>` parameter, quantified closure obligations with triggers, loop invariant re-stating requires, assert forall .. implies .. by in the client |  |
| M069 | Compose a fee and a tax closure | returning impl Fn, move closures capturing closures, existential intermediate in ensures, nested-forall closure preconditions, loop invariants carrying closure facts |  |
| M070 | Binary search with a comparator closure | closure over &T returning `core::cmp::Ordering`, `Ghost<spec_fn>` tie between closure and spec key, match on Ordering, overflow-safe midpoint |  |
| M071 | Memoize a closure | closure stored in a struct field, (self.f)(x), struct invariant quantifying self.f.ensures, &mut self with old/final |  |
| M072 | Mark-to-market with zip | std iterator adapter zip in a for loop, `*p.0 == qty@[it.index@]` / `*p.1 == px@[it.index@]`, prefix invariant via subrange, nonlinear overflow bound |  |
| M073 | Drive a std iterator by hand | `vstd::std_specs::iter::IteratorSpec`, prophetic remaining(), obeys_prophetic_iter_laws, decrease()->Some_0 as termination measure, loop + match it.next(), `(*final(it))` in ensures |  |
| M074 | A page-range iterator for for-loops | `vstd::std_specs::iter::IteratorSpecImpl` (obeys_prophetic_iter_laws, remaining, will_return_none, decrease, peek), user type in a std for loop, total next without requires |  |

### 06_heap_data_structures

`Box` lists and trees, `PPtr` lists, arenas, hash maps, binary heap.

**Before you start:** E022, E023, E061 and E093–E095. M076 → M077, M084; E093 → M079; E094 → M081, M082; E095 → M083, M084. M033
(topic 03) → M083; M029 (topic 03) → M085; M037 (topic 03) → M080, M083, M084, M085. **Pause:** M075 is a big step after the
warm-ups. For a list of two nodes, write down after each round what the cursor still reaches and what the `Vec` holds.

| ID | Title | New constructs | R |
|---|---|---|---|
| M075 | Boxed linked list | enum with Box, recursive spec view, recursive exec fn with decreases self, unreached(), loop with a &List cursor + loop ensures + decreases cur.to_seq().len() |  |
| M076 | Increment every node in place | &mut recursion through `Option<Box<_>>` (match l { Some(node) => .. &mut node.next }), old/final on a &mut list, decreases on the old view length, pointwise index-shift reasoning |  |
| M077 | In-order traversal of a BST is sorted | Box tree, Set and Seq views, induction on a tree, helper lemma, three-part Seq split, &mut Vec accumulator |  |
| M078 | BST rotation preserves order | nested by-value destructuring of Box fields, ghost copies of moved subtrees, assert forall over Set membership to re-establish bst, Seq concat associativity with =~= |  |
| M079 | Binary heap push by sift-up | to_multiset with group_to_multiset_ensures, a weakened loop invariant ('heap except at k' plus the grandparent bridge clause), loop + break with a loop ensures, swap helper with a multiset contract |  |
| M080 | Walk an arena-index linked list | index-as-pointer linked structure in a Vec, `Ghost<Seq<usize>>` logical order, a ghost position counter in the loop invariant (cur == order[pos], or NIL when pos == \|order\|), decreases \|order\| - pos, why a pointer walk terminates |  |
| M081 | Three-node PPtr list | `vstd::simple_pptr`, PPtr links between nodes, following a link, take/put, into_inner, by-value Tracked permission |  |
| M082 | PPtr stack with a tracked permission map | `Tracked<Map<nat, PointsTo>>` field, self.perms.borrow_mut().tracked_insert / tracked_remove, ghost field update in proof { self.ptrs@ = .. }, assert forall over a #[trigger] wf_node(i) helper, `Seq::new` view with =~= |  |
| M083 | Histogram in a HashMap | std HashMap view, map domain as a loop invariant, `Seq::contains` witness, induction lemma, recursive count spec |  |
| M084 | Separate-chaining hash table | nested `Vec<Vec<_>>` with IndexMut (self.buckets[b].push(e), self.buckets[b].set(i, e)), home-bucket invariant used to conclude global absence from one bucket's scan, exists over two indices with triggers, frame reasoning for untouched buckets |  |
| M085 | Open-addressing lookup with linear probing | wrap-around index computation (h + d) % cap with an overflow bound, invariant 'no earlier probe holds k', choose of a witness slot and its probe distance, contradiction by case split dk < d / dk > d, exists postcondition with a witness assert |  |

### 07_ghost_and_tracked_resources

`Ghost`/`Tracked`, permissions, `PCell`, ghost maps, fractions, own resource algebras, epoch reclamation.

**Before you start:** E071–E073 and E096–E098. M086 → M087 → almost everything; M095 → M097 → M098; E098 → M093, M094, M095. M002
(topic 01) prepares M086.

| ID | Title | New constructs | R |
|---|---|---|---|
| M086 | Tracked permission token | tracked struct, `Tracked<T>`, `Ghost<T>`, let tracked, Tracked(&k) re-borrowing, Tracked(k) patterns |  |
| M087 | Coins that cannot be forged or copied | module privacy for unforgeable tracked tokens, closed spec accessors, splitting/joining tracked values inside &mut fields (borrow_mut), exec/ghost consistency invariant |  |
| M088 | Lazy initialization with an uninit permission | `pcell_maybe_uninit::{PCell, PointsTo}`, is_init/is_uninit, put/take/borrow, exec flag mirrored to permission state |  |
| M089 | DMA buffer handoff | `Tracked<Option<PointsTo>>` field, tracked_take / Some(p) moves, ownership transfer to a device model, Ghost bookkeeping field |  |
| M090 | Slot arena with per-slot permissions | `Vec<PCell>` + tracked Map of permissions, tracked_remove/put/tracked_insert round trip, `Map::new`(dom, f) view, =~= on views |  |
| M091 | Carve a raw region into pages | PointsToRaw split/join, `Set::range`, tracked Seq, recursive proof fn with a tracked result, decreases |  |
| M092 | Device bring-up typestate with a ghost variable | `vstd::resource::ghost_var::{GhostVarAuth, GhostVar}`, agree/update through a Tracked field, wf ties exec registers to the auth, typestate |  |
| M093 | Per-key ownership of a table | GhostMapAuth/GhostPointsTo/`GhostSubmap::split_points_to`, update with auth, key in-bounds via agree, frame reasoning |  |
| M094 | Name registry with duplicable receipts | persistent (duplicable) ghost fragments: persist/duplicate/agree, linear scan with invariant, receipts that prove presence |  |
| M095 | Recycled IDs stay unique | `vstd::resource::set::{GhostSetAuth, GhostSingleton}`, insert/delete_singleton/agree/disjoint, free-list invariant, Option result |  |
| M096 | Fractional read shares of a config | FracGhost split_to/combine/agree/update inside a Tracked field, spec real fractions, full permission needed for update, exec field mirrored by a fractional ghost |  |
| M097 | Semaphore permits as a resource algebra | `vstd::resource::pcm` Resource and PCM, `algebra::ResourceAlgebra`, Resource split/join/validate/extract, Loc, ensures false |  |
| M098 | Design a write-once register algebra | defining op/valid/unit, ResourceAlgebra/PCM laws, frame-preserving update, idempotent (duplicable) elements, validate_2 |  |

### 08_concurrency

Locks and atomics with invariants, reference counts, and models of Peterson, ticket lock, SPSC ring, Treiber stack, 2PC, Paxos.

**Before you start:** E073–E076 and E099–E102. E074 → M100; E100 → M103; M086 (topic 07) → M099, M101, M103; M097, M098 (topic 07)
→ M103, M104. M105 needs no threads, so you can start there. **Pause:** in M106, prove alone what one update does to a count. The
three theorems come after it.

| ID | Title | New constructs | R |
|---|---|---|---|
| M099 | Linearizable transfer under one big lock | RwLock acquire_write/release_write, tracked value inside the lock, GhostVar agree/update, overflow bound from the lock predicate |  |
| M100 | Fork two half-sums | `Vec::split_off` spec, ghost snapshot before a move, closure ensures over moved data, `JoinHandle::predicate` in a fn postcondition |  |
| M101 | Striped ID allocator on a raw atomic | `vstd::atomic::{PAtomicU64, PermissionU64}`, `vstd::invariant::{AtomicInvariant, InvariantPredicate}`, open_atomic_invariant!, Arc + spawn |  |
| M102 | Two threads, one counter, ghost contributions | Owicki-Gries auxiliary (contribution) variables, GhostVar agree/update inside atomic_with_ghost!, fetch_add, Tracked closure results through join |  |
| M103 | High-water mark with lower-bound tokens | custom PCM Resource (update, split, validate_2), atomic_with_ghost! fetch_max with update prev -> next, monotone ghost state |  |
| M104 | Reference-count ghost algebra | `vstd::resource::algebra::ResourceAlgebra` + `pcm::PCM` impl, `Resource::update`/split/join/validate_2, auth-fragment counting |  |
| M105 | Peterson's algorithm: find the invariant | spec transition system, inductive strengthening, Seq update, #[trigger] on s.pc[i] |  |
| M106 | Reader-writer lock on one atomic word | counting invariant, recursive count spec, induction lemmas about `Seq::update`, spec model |  |
| M107 | Sense-reversing barrier: nobody leaves early | episode ghost counter, counting over local senses, `Seq::update` count lemma, spec model |  |
| M108 | ABA: a bad interleaving as a proof | existential witness for a trace, explicit Map/Seq states, step-by-step assert, counterexample as a theorem |  |
| M286 | Two-phase commit is atomic | message-set network, Step enum, frozen inductive invariant, from a set's size to its members (`vstd::set_lib::lemma_subset_equality`), assert forall .. implies .. by, trace induction | R43 |
| M287 | OR-set: a concurrent add wins | CRDT as a spec transition system, nested Seq/struct/Set updates, `Set::filter` and union, freshness invariant, induction that starts in the middle of a trace, exists witness inside a set | R44 |
| M288 | Seqlock: accepted reads are published, and why the even check matters | ghost log of results, carrying the witness of `Seq::contains` across a push (choose, then assert at the same index), trace induction, counterexample trace as an exists proof | R58 |

### 09_graphs_and_dynamic_programming

Adjacency lists, BFS, Dijkstra, union-find, topological order, knapsack, edit distance, interval DP.

**Before you start:** E103–E105. M109 → M110, M111, M112, M114, M118; M116 → M118, M119. M037 (topic 03) → M113, M115–M120; M010
(topic 01) → M111, M120. **Pause:** before M109, add a second edge from a vertex to the same target, and write down every row.

| ID | Title | New constructs | R |
|---|---|---|---|
| M109 | Adjacency lists from an edge list | nested mutation g[u].push(v), vec of empty rows built by push, drop_last =~= unfolding of a recursive spec, per-row forall invariant |  |
| M110 | In-degree of every vertex | nested loops over ragged rows, two nested recursive count specs, per-bucket invariant with one bucket changing, overflow bound by lemma |  |
| M111 | Check a topological order | position array vec![n; n] with n as the 'not yet seen' sentinel, duplicate and coverage detection, double loop over all edges, <==> with explicit counterexample witnesses on each false branch |  |
| M112 | Expand one BFS frontier | &mut `Vec<bool>` marked set, nested loop frontier x ragged row, exists-witness invariant (index pair), no_duplicates of a pushed Vec via 'every entry already marked' |  |
| M113 | Quick-find union | relabelling loop with &mut Vec, saving id[a]/id[b] before the loop, two-variable forall postcondition over old/final |  |
| M114 | Count paths in a DAG, bottom-up | table filled in decreasing u (reverse topological order), inner fold over an adjacency list matching a mutually recursive spec, mod arithmetic keeping u64 sums < 2P |  |
| M115 | Longest path in a DAG, memoized | top-down recursive exec fn with decreases g.len() - u, &mut memo threaded through recursion, memo-soundness invariant, bound lemma lp(u) <= n - u for the + 1 |  |
| M116 | Minimum number of coins | 1D table with INF sentinel mirroring an Option-valued spec, inner min over coins, bound invariant dp[c] != INF ==> dp[c] <= c |  |
| M117 | Maximum subarray sum (Kadane) | DP proved against the real optimum (exists witness + forall bound) rather than a recurrence, ghost witness indices, suffix-sum lemma sum(i..k+1) == sum(i..k) + a[k], i64 bound lemma | R24 |
| M118 | Subset-sum table | 2D table built by pushing completed rows, nested-view invariant t@[k]@[s], row construction reading the previous row by index |  |
| M119 | Longest palindromic subsequence (interval DP) | interval DP iterated by length, rows indexed by length with row len of size n - len + 1, dependency two rows back, index arithmetic i + len - 1 with usize |  |
| M120 | All-pairs shortest paths (Floyd-Warshall) | three-index recurrence, matrix of rows rebuilt per round (rolling 2D table), INF-aware saturating min-plus step, triple-nested invariants over deep_view |  |

### 10_bits_bytes_encodings

Bitmaps, varints, base64, UTF-8, run-length encoding, checksums, bit writers.

**Before you start:** E029 (`bit_vector`) and E106–E108. M121 → M122, M126, M128, M130, M131; M123 → M131. M037 (topic 03) → M126,
M130, M131. **Pause:** M125 has three parts. Stop after `encode_le`.

| ID | Title | New constructs | R |
|---|---|---|---|
| M121 | Register bit fields | variable-width masks, bit_vector with several requires, add/sub inside bit_vector, underflow of (1 << w) - 1 |  |
| M122 | Bitmap over words | word/offset split i / 64 and i % 64, `Vec::set`, assert forall over a `Seq::new` view, =~=, bit_vector per word |  |
| M123 | Bits to number | `Vec<bool>`, Horner loop, pow2 bound invariant, by (compute) for 2^64, overflow |  |
| M124 | Byte histogram | vec![0; 256], bytes as indices, per-bucket invariant, `Vec::set`, overflow bound h[b] <= i |  |
| M125 | Little-endian n-byte codec | le_val front recursion, pow256 bound lemma, induction on a nat, by (nonlinear_arith) with requires, exact as u8 after % 256, backward Horner loop, by (compute) |  |
| M126 | Marshal an array of records | big-endian field layout, enum tag decode with rejection, loop over a flat buffer with 7*i offsets, ghost flatten invariant ser_all(out@) == s@.subrange(0, 7i), subrange concatenation with =~=, exists witness for rejection |  |
| M127 | LEB128 encode | loop invariant out@ + leb(rest) == leb(x), Seq associativity, bit_vector (or arithmetic) for the 7-bit group and continuation bit, inductive length-bound lemma |  |
| M128 | Base64 group codec | frozen RFC 4648 spec, alphabet inverse helper, Option decoder with ?, exact rejection, 24-bit packing, by (bit_vector) with requires, as u8 bounds |  |
| M129 | Run-length encoding | Vec of pairs, `Seq::new` repeat, pending-run invariant, drop_last unfold, subrange push, u8 count cap | R23 |
| M130 | Adler-32 | unreduced spec sums, reduced running state (% 65521) in invariants, drop_last unfold of coupled sums, shift-and-or packing by (bit_vector) |  |
| M131 | CRC-32, bit by bit | nested loop invariants, front-peeled remaining-work invariant crc_bits(cur, 8 - k) == crc_byte(c, b), drop_last prefix invariant, by (compute) on a frozen standard check value |  |

### 11_hardware_arithmetic_and_isa_models

Adders, multipliers, dividers, flags, RISC-V immediates and memory access, interpreter, pipeline.

**Before you start:** E029, E106 (topic 10) and E109–E111. M132 → M133–M138; E110 → M134–M136, M138–M144; M134 → M136; M140 →
M143. **Pause:** before M132, add two one-bit numbers with an incoming carry, and then think about width 0.

| ID | Title | New constructs | R |
|---|---|---|---|
| M132 | Ripple-carry adder at any width | induction over `Seq<bool>` via drop_first; pow2 unfolding; spec tuples; drop_first of a pushed-front result (=~=) | R33 |
| M133 | Group generate and propagate | induction on Seq with concatenation; (a1 + a2).drop_first() =~= a1.drop_first() + a2; carry-lookahead algebra (block carry-out = G \| P*cin, block merge) |  |
| M134 | Bit-serial adder as a clocked circuit | the cycle-function model run(s, k) and its unfolding lemma run(s, k+1) == cycle(run(s, k)); induction over cycles; a bit_vector step lemma with a variable shift, widened to u64; the mask/mod bridge |  |
| M135 | Carry-save accumulation | 3:2 compressor, by (bit_vector) on let names, wrap congruence, loop refining a spec fold, proof block in exec |  |
| M136 | Shift-and-add multiplier | nonlinear invariant acc + mcand * mplier == a * b (by (nonlinear_arith)); bit_vector bridges x & 1 == x % 2, x >> 1 == x / 2, x << 1 == 2x; exec loop invariant st == run(init, i); u64 overflow bounds |  |
| M137 | Booth radix-2 signed multiplier | invariant over run(init, k) by induction, pow2 positivity, vstd lemma_mod_breakdown, nonlinear_arith over let names, by (compute) |  |
| M138 | Restoring divider | invariant q\*d + r == n >> (32 - i) with r < d (and the separate d == 0 shape); bit_vector fact n >> (k-1) == 2\*(n >> k) + ((n >> (k-1)) & 1); vstd lemma_fundamental_div_mod_converse; bound q < 2^i |  |
| M139 | Arithmetic shift right is floor division | case split on the sign bit; bit_vector facts x < 2^31 ==> sra == x >> k and x >= 2^31 ==> sra == !((!x) >> k); !x == 2^32 - 1 - x; lemma_u32_shr_is_div; floor of a negative quotient via lemma_fundamental_div_mod_converse |  |
| M140 | NZCV flags and condition codes | signed() bridging by case split on sign bits; bit_vector facts for the V formula; enum match over condition codes; Ghost parameters |  |
| M141 | RISC-V B- and J-type immediates | multi-field bit_vector facts with requires (the B-type scramble round trip); bridging bit fields to int weights; signed() |  |
| M142 | RV32M DIV and REM corner cases | sign/magnitude reduction to u32 / and % (or exec i32 / with the overflow case excluded); truncation vs floor; signed() and wrap() bridging through negation by wrapping_sub; case analysis over the ISA's corner-case table |  |
| M143 | RV32I ALU step with x0 hardwired | #[verifier::type_invariant] + use_type_invariant on a fixed-array register file; SLT by casts or sign-flip bridged with bit_vector; shift-amount masking (b & 31 < 32 needs a bv fact); match over an instruction enum |  |
| M144 | Little-endian loads and stores with traps | byte assembly by shift/or bridged to the int spec (bit_vector on u32); Seq update frame reasoning; Result return for precise traps; alignment via % 4; overflow-safe range checks |  |

### 12_kernel_memory_management

Page-table walk, mapping and splitting, W^X, frame, buddy and slab allocators, TLB shootdown, copy-on-write.

**Before you start:** E029, E040, E106 (topic 10) and E112–E114. M145 → M146, M147, M149, M150; E113 → M147, M148; E114 → M153,
M155, M156. **Pause:** before M145, walk by hand to a 4 KiB page and to a 2 MiB page. Which levels take part in the permissions?
In M147, first show what changes in one entry, then that other addresses keep their translation.

| ID | Title | New constructs | R |
|---|---|---|---|
| M145 | Translate a virtual address | bit_vector index bridge, u64->usize indexing bounded by wf, Option, effective-permission AND across levels |  |
| M146 | Write-protect 512 GiB with one bit | bit clear e & !2, field preservation by bit_vector, x86 AND semantics of RW across levels, frame reasoning for a non-leaf write |  |
| M147 | Map a page into an existing PT | PTE by bit_vector, `Vec::set`, frame fact, IMap view refinement, tree uniqueness lemma, same-page bit_vector |  |
| M148 | Split a 2 MiB page | push loop with a per-entry table invariant, bit_vector on (h & !0x80) \| (i << 12) under the 2 MiB alignment requires, offset split arithmetic |  |
| M149 | W^X hardening pass | for loop with `Vec::set`, old(t) in invariants with #[trigger], per-entry bit_vector, case split; effective-permission reasoning |  |
| M150 | Share the kernel half | 512-iteration loop with a two-range invariant, writes into a fresh frame are invisible to existing walks, upper half <-> l4i >= 256 (bit_vector or div), Ghost lvl |  |
| M151 | Find an unmapped area | sorted-interval invariant, 'no valid start below cur' invariant, interval overlap reasoning, overflow-safe a + n |  |
| M152 | Usable frames from the E820 map | nested loops with exists/forall invariants, interval containment vs intersection, multiplication-by-4096 overflow bound, ghost witness |  |
| M153 | Bitmap frame allocator | word-scan loop with an 'earlier words full' invariant, (!w).trailing_zeros(), set/clear-bit bit_vector lemmas with a variable shift, the all-ones lemma via forall in a bit_vector requires |  |
| M154 | Buddy and parent of a block | `vstd::bits::lemma_u64_shl_is_mul` + lemma_u64_pow2_no_overflow (shift <-> pow2), lemma_u64_low_bits_mask_is_mod (mask <-> mod), bit_vector with variable shifts and sub()/add() |  |
| M155 | Slab on one page | wf with `Seq::no_duplicates` + ghost Set, push loop in new, Vec pop/push with ghost updates, by (nonlinear_arith) for slot*size bounds and range disjointness |  |
| M156 | Frame reference counts | recursive count spec on Seq, inductive helper lemmas for count over push and remove and count == 0 <==> !contains, overflow check, `Vec::set` |  |

### 13_storage_engines

Slotted pages, secondary indexes, B+-tree, LSM, Bloom filter, buffer pool, redo, torn writes.

**Before you start:** E025, E044 and E115–E118. M157 → M158, M160, M161; E115 → M158, M163; E117 → M162; M037 (topic 03) → M159,
M161, M165, M166; M042 (topic 03) → M162.

| ID | Title | New constructs | R |
|---|---|---|---|
| M157 | Read a record through the slot directory | le16 decode in usize, instantiating a wf forall with a trigger assert, a byte copy loop with a subrange invariant, index-bound reasoning from wf |  |
| M158 | Insert a record into a slotted page | le16 encode (write_u16 shape), a copy loop writing below free_end, frame reasoning that old records lie at or above free_end, restating wf with the new free_end |  |
| M159 | Index range scan returns the table-scan rows | lower-bound binary search on key, a recursive filter spec, a lemma that scan distributes over concatenation (induction on Seq), lemmas that a sorted prefix below lo and a suffix at or above hi contribute nothing, a scan-membership lemma joined to consistency |  |
| M160 | Keep a secondary index consistent on delete | two &mut Vec parameters, finding the (key, rid) entry by search with an exists witness from consistency, the `Vec::remove` spec, <==> over pairs, strict sortedness preserved by removal |  |
| M161 | Search a two-level B+-tree of fan-out 3 | routing over seps (the route3 convention), scan of one leaf, proof that the other leaves cannot hold k (bounds from wf), nested Vec views, exists witness for Some |  |
| M162 | Point lookup across LSM levels | outer loop over levels with invariant lsm_get(levels, k, 0) == lsm_get(levels, k, i), an inner binary search returning `Option<index>` with a not-found exclusion, the Entry match, unfolding a recursive spec indexed from the front |  |
| M163 | Bloom filter has no false negatives | by (bit_vector) set-bit and keep-other-bits lemmas, `Ghost<Set>` field (finite Set), assert forall .. implies .. by to maintain wf across a `Vec::set`, word/bit index split i/64 and i%64 | R41 |
| M164 | Directory doubling in extendible hashing | by (bit_vector) mask lemma with variable shifts and as u32 casts, a copy loop building dir + dir, assert forall over all u32 hashes calling the lemma |  |
| M165 | Flush dirty frames, then a crash loses nothing | a loop over frames writing back dirty ones, an invariant relating the processed prefix to the logical view, distinct-pid reasoning so one write-back does not disturb another resident page, a recursive overlay spec |  |
| M166 | Redo replay with the pageLSN test | a loop over the log with invariant pages@ == redo_spec(old, log@.subrange(0, i)), subrange/drop_last =~= unfolding, conditional `Vec::set` of a tuple, the pageLSN skip |  |

### 14_packet_processing_and_networking

Checksums, header parsing, packet filters, longest prefix, sliding windows, NAT, fragmentation, token bucket.

**Before you start:** E032, E054 (slices) and E119–E121. M167 → M168, M170, M171; E119 → M168; E121 → M169, M170; M037 (topic 03)
→ M168, M171, M176, M177. **Pause:** before M167, group three bytes into two words. Where does the padding byte go?

| ID | Title | New constructs | R |
|---|---|---|---|
| M167 | Internet checksum of a buffer | step-2 while loop with decreases, recursive spec over a word count, odd-length case, u16 `!` related to `0xFFFF - x` by bit_vector |  |
| M168 | Why the checksum verifies | induction on Seq via drop_last, % by a literal constant, assert forall for the all-zero case, `Seq::update` vs drop_last, combining lemmas into a theorem |  |
| M169 | Ethernet/IPv4/UDP flow key | Option of a struct, exact-equality ensures, helper fn contracts, bounds tests before reads, data-dependent offsets, / and % bit fields, be32 |  |
| M170 | TCP options are well formed | recursive spec on a suffix (subrange), cursor loop that jumps by a data-dependent length, invariant `wf_opts(o@) == wf_opts(o@.subrange(i, n))`, decreases |  |
| M171 | QUIC variable-length integer | Option of a tuple, matches, 2-bit length prefix, pow2 lemmas, overflow bound invariant |  |
| M172 | Segment acceptability and trim | wrapping_sub in two directions, mod-2^32 forall spec with #[trigger], tuple return, case split per RFC table, min via if |  |
| M173 | First-match packet filter | Seq of structs in spec, Option field wildcard, exists/forall first-index spec, loop invariant 'no earlier rule matched', early return with witness |  |
| M174 | Longest-prefix match | `vstd::bits::lemma_u32_shr_is_div` and pow2 (exec `>>` vs spec division), len == 0 special case (no shift by 32), argmax-with-tie-break loop invariant over a filtered set, `Option<usize>` |  |
| M175 | Removing a shadowed rule | induction over Seq with drop_first, `Seq::remove` index shifting (=~=), semantic equivalence lifted by assert forall, helper lemmas (covers ==> (matches b ==> matches a); removing a rule that does not match p preserves eval at p) |  |
| M176 | Learning switch never reflects | table well-formedness predicate (distinct keys), lookup spec over a Vec of pairs, find-then-set-or-push, `Seq::update` lemma under distinct keys, enum result with case spec |  |
| M177 | Deficit round robin turn | conservation invariant with a recursive subrange sum, 'next packet does not fit' exit condition, overflow bound from deficit < maxp <= quantum, ghost parameter |  |
| M178 | Conntrack admits replies only after a handshake | trace induction with take/drop_last, strengthened invariant relating state to a seen-prefix predicate, existential witnesses carried through induction |  |

### 15_security_sandboxing_crypto_arithmetic

Constant-time code, 2^255−19 limb arithmetic, DER parsing, path resolution, Landlock, seccomp, noninterference.

**Before you start:** E029, E058, E106 (topic 10) and E122–E124. E124 → M182; M186 → M188; M037 (topic 03) → M187; E089 (topic 04)
→ M190. **Pause:** before M179, write down the two possible outputs. Which operations does the secret type allow?

| ID | Title | New constructs | R |
|---|---|---|---|
| M179 | Constant-time conditional swap | wrapping_sub mask from a bit, XOR-swap under a mask with bit_vector, &mut arrays with old/final and =~=, syntactic constant-time discipline |  |
| M180 | Constant-time compare, specified by its trace | secret types behind module privacy, ghost leakage log, OR-of-XOR accumulator invariant with bit_vector, subrange equality invariant, =~= on logs | R54 |
| M181 | Oblivious table lookup | secret index type (memory access pattern as leakage), mask-and-OR accumulation, loop invariant with a case split on idx@ < i, bit_vector select facts (MAX & x == x, 0 & x == 0, x \| 0 == x) |  |
| M182 | Field subtraction with bias and weak reduction | radix-2^51 limbs, bias by 16p against u64 underflow, & and >> split lemma by (bit_vector), carry chain with 2^255 = 19 (mod p), linear val with inline literal weights |  |
| M183 | X25519 scalar clamping | &mut [u8; 32] with a@, recursive LE value spec, two induction lemmas (le < 256^len; le split at the last byte), by (compute) for 256^31, bit_vector for the byte masks |  |
| M184 | Heartbeat echo that trusts no length field | attacker length field vs actual record length, overflow-safe check (n > rec.len() - 19 after rec.len() >= 19), copy loop with a subrange invariant, Seq concatenation and `Seq::new` with =~= |  |
| M185 | Canonical DER length | bounds checks on an attacker-controlled offset, case analysis on the first byte, completeness proof by assert forall over n, Seq subrange equality |  |
| M186 | RESOLVE_BENEATH path normalisation | `Vec<Vec<u8>>` stack with push(clone)/pop and deep_view, exec component classification (== on `Vec<u8>`), fold invariant on take(i), lemma linking the fold to the declarative depth condition |  |
| M187 | Resolve a byte path inside the root | byte scan with a partial-component buffer, invariant relating split(path.take(i)) to (stack, current), clamped '..', root-prefix (never-escapes) lemma | R50 |
| M188 | Landlock rule check | nested loops (rules × components) with an exec component-prefix check, OR-accumulator invariant over a fold, bitmask subset test, Vec of structs holding `Vec<Vec<u8>>` |  |
| M189 | Landlock policies only restrict | induction over rule sequences, Seq prefix transitivity via =~= on subranges, bit_vector OR-monotonicity and base case, insert-at-index reasoning | R52 |
| M190 | Capsicum rights only shrink | #[verifier::type_invariant], use_type_invariant, Ghost field, bit_vector subset preservation, &mut self with final | R55 |

### 16_ml_llm_systems

Paged KV cache and prefix cache, BPE, sampling, int8 quantization, batching, mixture-of-experts dispatch, speculative decoding.

**Before you start:** E016, E030 and E125–E127. M191 → M198, M199, M200; E126 → M193; E125, E127 → M195; E127 → M199; M197 → M203;
M037 (topic 03) → M192, M195, M198, M199; M124 (topic 10) → M202.

| ID | Title | New constructs | R |
|---|---|---|---|
| M191 | Paged KV slot address | vstd div_mod lemmas, by (nonlinear_arith) with requires, no_duplicates as injectivity, u32/u64/int index casts |  |
| M192 | KV block pool | `Ghost<Set<nat>>` field, explicit struct invariant with &mut self, `Seq::no_duplicates`, set cardinality |  |
| M193 | Rolling-buffer KV cache | % indexing with a variable window, ghost history Seq, assert forall over the window, div_mod + nonlinear_arith distinctness lemma |  |
| M194 | Packed varlen position ids | nested while loops, index bound inside an invariant forall, trigger on a spec fn term, induction lemma, choose, u32 subtraction |  |
| M195 | FCFS admission under token and block budgets | two recursive sum specs over Seq, maximality postcondition, u64 accumulators with an overflow-bound lemma, reuse of blocks() |  |
| M196 | One BPE merge pass | recursive spec on subranges, remaining-work loop invariant, map_values + flatten, induction following the spec | R32 |
| M197 | Symmetric int8 quantization | signed exec division truncates toward zero, rounding by an offset, lemma_fundamental_div_mod, nonlinear_arith, clamp before a narrowing cast |  |
| M198 | Top-k token selection | `Vec<bool>` 'taken' mask, nested loops, separation invariant 'selected >= unselected', no_duplicates, `Seq::contains` |  |
| M199 | Nucleus (top-p) cutoff | fixed-point threshold by cross-multiplication, minimality postcondition, nonlinear overflow bound on den * sum, two-pass loop (total, then scan) |  |
| M200 | Grammar-constrained greedy step | masked argmax with Option, flat 2-D indexing with variable stride (nonlinear bound), `Option<(usize, u32)>` tuple return with matches |  |
| M201 | Greedy speculative decoding round | spec_fn ghost parameter as an abstract model, recursive spec over a growing context, induction lemma relating a draft prefix to the greedy rollout, Seq push/subrange |  |
| M202 | MoE expert capacity slots | per-expert counter Vec (vec![0; ne]), count spec over prefixes, count-monotonicity induction, drop sentinel |  |
| M203 | Group-wise absmax int8 quantization | absmax spec over a group, ceiling division plus the 'scale covers absmax' lemma, nested loops with index 32g + j, reuse of the rounding helper, nonlinear_arith |  |

### 17_memory_hierarchy

Address maps, LRU, write-back caches, MSI, MSHRs, SECDED, DRAM timing and scheduling.

**Before you start:** E044, E051 and E128–E131. E128 → M205; E129 → M207; E130 → M212; E134 (topic 18) → M208; M055 (topic 04) →
M209. **Pause:** before M204, take an offset that is one too large for its field. Which direction of the round trip breaks?

| ID | Title | New constructs | R |
|---|---|---|---|
| M204 | Tag, index, offset round trip | `vstd::bits` lemma_u64_shr_is_div / lemma_u64_low_bits_mask_is_mod / lemma_u64_shl_is_mul / lemma_u64_pow2_no_overflow, pow2 from `vstd::arithmetic::power2`, lemma_pow2_adds, lemma_breakdown / lemma_fundamental_div_mod |  |
| M205 | HBM address map with XOR channel hashing | struct-valued spec fns, by (bit_vector) with struct fields unpacked into locals, (x + y) as u64 inside bit_vector, two-sided bijection |  |
| M206 | LRU recency list in a Vec | struct well_formed, &mut self and final(self), search loop, in-place shift loop with old(v), `Vec::set`, `Seq::remove`, no_duplicates |  |
| M207 | Write-back direct-mapped cache refines memory | abstract view spec fn over parallel Vecs, refinement ensures, struct invariant with a cross-structure clause, =~= on `Seq::new` | R36 |
| M208 | Inclusive L2 with back-invalidation | cross-level inclusion invariant over two Vecs, Option match, frame conditions with forall, slot-index arithmetic 2s/2s+1 |  |
| M209 | MSHR file merges misses | Map view built from parallel Vecs, distinctness invariant, enum result tied to frozen cases, `Vec::remove` with index shifting |  |
| M210 | Store buffer forwarding | recursive spec over a Seq of tuples, induction lemma for apply on a pushed store, backward scan with a 'no younger match' invariant, `Vec::remove`(0) | R35 |
| M211 | MSI snooping on a shared bus | loop over a Vec of states with a per-index invariant, ghost value as data-value invariant, `Vec::set`, struct invariant across two Vecs |  |
| M212 | SECDED Hamming(8,4) | your own spec fn bodies under frozen theorems, enum results, by (bit_vector) over unfolded spec fns, u8 shifts and XOR | R38 |
| M213 | DRAM bank timing checker | `Ghost<Seq<(Cmd, u64)>>` log, recursive 'most recent' spec fns returning Option, invariant equating cached fields with spec fns of the log, iff-style result spec |  |
| M214 | tRRD and tFAW with a ring of four | ring buffer indexed (head + k) % 4 tied to the tail of a ghost Seq, constant-modulus index reasoning, iff result |  |
| M215 | Round-robin refresh meets tREFW | ghost per-bin timestamps, modular round-robin invariant with constant multiples, deadline (safety) bound instead of liveness |  |
| M216 | FR-FCFS with a row-hit cap | recursive first-match spec + search loop with forall/exists ensures, induction over an event trace, fairness as a frozen counting spec fn |  |

### 18_rdma_and_interconnects

Region checks, PSN arithmetic, completion queues, credits, one-sided reads, KV-cache offload, mesh routing, ring all-reduce.

**Before you start:** E029, E043 and E132–E134. M217 → M218, M220, M221, M222; M222 → M224 → M227; M219 → M221; E133 → M218,
M222–M225; E134 → M219, M220, M224; M223 → M228. **Pause:** before M217, compare a write that ends exactly at the end of the
region with one that ends a byte later. Before M228, route one packet by hand.

| ID | Title | New constructs | R |
|---|---|---|---|
| M217 | One-sided WRITE stays in its region | `Vec::set` copy loop, frame invariants (bytes before/after unchanged), =~= on subrange concatenation, overflow-safe bounds, enum status |  |
| M218 | R_Key decode and stale-key rejection | by (bit_vector) for >>/& vs / and %, u8 wrapping_add paired with a ghost nat generation, flag bits (ibverbs values), struct wf maintained by &mut self |  |
| M219 | End-to-end credits from lossy ACKs | #[verifier::type_invariant], use_type_invariant, Ghost fields and Ghost params, closed spec accessors, max over stale messages |  |
| M220 | QP states and flush on error | match on a pair of enums, Copy enum field of &mut self, bool result specified with ==, whole-struct frame *final(self) == *old(self), struct well-formedness, matches!, `Seq::map_values` with a struct closure, Vec built by push to an exact Seq equality |  |
| M221 | Selective signaling: a full send queue holds a signaled request | ghost Set of signaled indices, your own invariant (safe() alone is not inductive), exists witness in a struct invariant, iff-specified forced signaling |  |
| M222 | Poll a CQ by its owner bit | bit_vector index split (ci & 7, (ci >> 3) & 1), wrapping u32 consumer index vs a ghost nat, quantified ring-content invariant, Seq push in a ghost history |  |
| M223 | Segment a WRITE into MTU packets | loop pushing Copy structs with a running offset, PSN increment by mask (bit_vector), shape invariants over `Seq<Pkt>` with exact opcode placement |  |
| M224 | Cumulative ACK with 24-bit PSNs | ghost nat mirror of a 24-bit counter, wrapping_sub, & mask by (bit_vector) with requires, witness assert for a forall on the left of ==>, Ghost field update, &mut self |  |
| M225 | Masked fetch-and-add on 16-bit fields | by (bit_vector) per lane with requires, spec wrapping add, assert forall over a finite lane index, &mut u64 |  |
| M226 | Data before flag on one RC queue pair | recursive spec over a Seq prefix, induction with a strengthened statement (k even/odd), `Map::insert`, =~= on take/drop_last |  |
| M227 | Header-only version check tears | spec-level state machine, exists proved by an explicit witness, concrete behavior as seq! of structs, struct update syntax, Option is/->, trigger of an exists |  |
| M228 | XY routing on a 4x4 mesh | Vec of structs built by two loops, two-sided cursor invariant, path-shape invariants over Seq, strictly increasing rank kept by an all-below-the-next bound, restating the first loop's exit fact |  |

### 19_gpu_kernels

Index coverage, masked loads, accumulator overflow, bank conflicts and swizzles, scans, async-copy pipeline.

**Before you start:** E014, E027, E030 and E135–E138. M229 → M230, M231, M234, M236; M230 → M238; E135 → M232; E136 → M237; E137 →
M238; M037 (topic 03) → M230–M233, M235, M238, M239.

| ID | Title | New constructs | R |
|---|---|---|---|
| M229 | Each element owned by exactly one thread | exists with a witness and #[trigger], vstd mul lemmas (inequality, distributive, commutative), vstd div_mod lemmas (fundamental, converse, div_plus_one, div_is_ordered) |  |
| M230 | vectorAdd launch writes each output once | frozen write-counting buffer (closed accessors, open wf), nested loop invariants in the gaps of a frozen kernel body, restated requires in an inner loop, masked tail, overflow of blk * 128 + t |  |
| M231 | Grid-stride loop visits its residue class | loop with a variable step, % by a variable (vstd div_mod lemmas), completeness invariant with `Seq::contains`, overflow-safe stepping |  |
| M232 | Masked 2D tile load stays in bounds | 2D row-major flattening with a variable row stride, nonlinear in-bounds proof (r\*k + c < m\*k), mask conjunction, nested loops |  |
| M233 | int8 dot product never overflows int32 | i8 -> i32 casts, nonlinear product bound before the multiply, accumulator invariant \|acc\| <= i*16129, induction on a constant `Seq::new` for the witness |  |
| M234 | Split-K partials add up to the full dot | recursive proof fn (induction, decreases), range-split lemma, generalizing the induction count in a helper, min clamping, vstd lemmas (distributive, fundamental_div_mod) |  |
| M235 | Bank-conflict checker with broadcast | <==> result spec, per-bank table (`Vec<bool>` used + `Vec<u32>` first word) with an exists-based invariant, early return with a witness pair |  |
| M236 | Odd strides are conflict-free | GPU shared-memory banks, vstd div_mod lemma (mul_mod_noop_right), by (bit_vector) with requires, int to u32 bridge, assert forall, refuting a forall with a witness |  |
| M237 | XOR-swizzled shared-memory tile | by (bit_vector) for the XOR facts, bridging % 8 and & 7, combining bit facts with linear int arithmetic |  |
| M238 | Store the mma accumulator fragment | lane-major loop invariant stated through the inverse layout, frozen write counter, `Vec<Vec<i32>>` indexing |  |
| M239 | Warp shuffle-down reduction | =~= on subranges, induction over powers of two (o in {1,2,4,8,16} as a disjunction), recursion on o / 2 |  |

### 20_trading_systems

ITCH-style decoding, feed arbitration, seqlock top of book, risk gates, tick rounding, fees, position ledger.

**Before you start:** E023, E034 and E139–E141. M240 → M241; E139 → M245; E141 → M242, M249; M037 (topic 03) → M247, M248.

| ID | Title | New constructs | R |
|---|---|---|---|
| M240 | Bounds-checked ITCH Add Order decode | slice bounds checks without usize overflow, u32 big-endian assembly (constant multiplication or bit_vector), Option of a struct, subrange indexing (buf@.subrange(off, ..)[k] == buf@[off + k]) |  |
| M241 | Encode/decode identity for Add Order | bit_vector round trip in both directions (shift-extracted bytes vs arithmetic assembly), =~= on `Seq<u8>`, Vec push loop or 14 pushes, proof fns about frozen spec fns |  |
| M242 | A/B feed arbitration with immediate gap declaration | ghost Set fields updated in proof blocks, `vstd::set_lib::set_int_range`, assert forall .. implies .. by with choose witnesses on `Seq::contains`, &mut self struct with a frozen wf |  |
| M243 | Round a limit price to ticks, by side | exec / and % by a variable, lemma_fundamental_div_mod, lemma_mod_multiples_basic, lemma_mul_is_commutative, lemma_mul_is_distributive_add_other_way, exec product overflow, rounding by side |  |
| M244 | Fat-finger gate: size, price band, notional | Result with an error enum, spec absolute distance, nonlinear_arith proofs that each product fits in u64, matching exec machine arithmetic to an int spec |  |
| M245 | Worst-case exposure reserve | #[verifier::type_invariant], use_type_invariant(&*self), pub closed spec observers, &mut self, mixed i64/u64 arithmetic via i128 widening |  |
| M246 | Microprice lies between bid and ask | u128 accumulation (the numerator reaches about 2^65), nonlinear_arith, lemma_div_is_ordered, lemma_div_multiples_vanish, a narrowing cast proved to fit |  |
| M247 | Fee accrual with remainder carry | accumulator invariant (charged * 10_000 + carry == exact, carry < 10_000), recursive sum specs with drop_last, division by a literal (automatic) vs bps\*notional (nonlinear), u128 accumulators |  |
| M248 | Fill against one price level, time priority | loop producing two Vecs, recursive sum spec + push/subrange lemma, min, case split on a partial vs full last fill | R59 |
| M249 | Price ladder with a cached best bid | `Vec::set`, an `Option<usize>` cache, a downward rescan loop with an invariant, struct wf, usize/int index arithmetic |  |

### 21_kernel_services

User-pointer copies, fd tables, virtqueues, IOMMU, ELF loading, scheduler bitmaps, hypervisor isolation.

**Before you start:** E020, E062 (`Option`, `Result`) and E142–E144. M250 → M251, M252, M253, M257, M259, M260, M261; M253 → M261;
E142 → M255; M037 (topic 03) → M250.

| ID | Title | New constructs | R |
|---|---|---|---|
| M250 | copy_from_user with faults | loop with early break on fault, Option from the frozen getter, overflow-safe access_ok reuse, two-component tuple result |  |
| M251 | strncpy_from_user | three-way outcome spec, exists witness for the EFAULT case, scan loop with a nonzero-prefix invariant, u64 address arithmetic without overflow |  |
| M252 | mmap argument validation | Result with frozen error precedence, by (bit_vector) bridging the mask round-up `(len + 4095) & !4095` to the int ceiling, overflow-safe round-up and range check |  |
| M253 | F_DUPFD: lowest free descriptor | search loop with an 'all occupied before i' invariant, &mut Vec with old/final, errno precedence, not-found ==> none free |  |
| M254 | preempt_count across nested interrupts | by (bit_vector) field lemmas with requires, recursive balance spec over `Seq<bool>`, loop invariant carrying the field equalities |  |
| M255 | APIC in-service priority stack | Vec push/pop with a pairwise forall predicate, by (bit_vector) for 2 <= v >> 4 <= 15, induction lemma (class(s[i]) >= i + 2) |  |
| M256 | O(1) scheduler priority bitmap | trailing_zeros spec, by (bit_vector) set/clear-bit lemmas with forall, nested Vec mutation (qs[p].push, remove(0)), struct well_formed predicate |  |
| M257 | Consuming an adversarial avail ring | u16 wrapping_sub/wrapping_add, % 8 slot indexing, Ghost nat counter linked to a free-running u16 index, validation loop, Result |  |
| M258 | virtio descriptor chain validation | recursive spec over an index function, bounded loop (loop detection by counting to QSZ), overflow-safe range check, phase flag (seen_write) in the invariant |  |
| M259 | IOMMU: DMA reaches only mapped pages | page number and offset by / and %, bound test before an index, ghost call counter on &mut `Ghost<nat>`, loop over pages with a per-byte invariant, witness byte for a reject |  |
| M260 | ELF PT_LOAD header checks | overflow-safe sums and rounding, % congruence, pairwise property from adjacent checks (transitivity), flag bits |  |
| M261 | KVM memslot insertion and gfn -> hva | overflow-safe validation of untrusted u64 fields (npages*4096 bounded before multiplying), overlap-check loop whose invariant extends a pairwise predicate to a push, linear search with exists witness and not-found invariant, &mut Vec |  |

### 22_robot_control_software

Fixed-point PI control, joint limits, emergency stop, wheel odometry, LiDAR parsing, ROS 2 queue, tf2 lookup, integer geometry, reservations, shields, RRT, OctoMap raytrace.

**Before you start:** E016 and E145–E147. E145 → M271; E147 → M273. **Pause:** in M273, stop after `leg_inside`. The mission check
is a second sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| M262 | Differential-drive odometry from wrapping encoders | wrapping u16 counters, `Ghost<Seq<int>>` true counts, telescoping invariant, signed i64 accumulator bound |  |
| M263 | Emergency-stop latch over an input trace | latch state vs exists/forall trace spec, run-length counter, triggers on a named spec fn, iff invariants |  |
| M264 | Fixed-point PI controller over a trace: saturation, slew and anti-windup | struct wf with &mut self, nonlinear bounds for runtime-gain products, truncating division matched to tdiv, recursive state spec tied to a loop invariant |  |
| M265 | Joint position, velocity and acceleration limiter | Vec loop with a per-index forall invariant, exists witness for the infeasible joint, three-way interval intersection, `Option<Vec>` |  |
| M266 | Braking-distance shield for a static obstacle | exec forward simulation of the braking trajectory (a loop computing stop_dist), recursive spec unrolling in a loop invariant, nonlinear bound stop_dist(v) <= v*v for overflow | R68 |
| M267 | LD06 LiDAR packet into LaserScan bins | little-endian u16 fields in a slice, circular angle difference, nonlinear product bound, in-place Vec fold against a per-bin recursive spec |  |
| M268 | ROS 2 KEEP_LAST(depth) queue with a lost-message count | struct with Ghost fields as a delivery ledger, wrap-around indices without %, `Seq::new` view, =~= against a subrange of the ghost history, a counter tied to ghost indices |  |
| M269 | World point to voxel index with floor semantics | exec signed `/` truncation vs spec floor, vstd lemma_fundamental_div_mod(_converse), 3-D linearization with nonlinear bounds, decoding by div/mod by NX and NX*NY |  |
| M270 | Bresenham raytrace picks the nearest cells | incremental error term, nonlinear_arith product steps, loop-built Vec, i64 widening |  |
| M271 | Grid robot executes motion primitives without entering an obstacle | usize underflow at x = 0 heading West, flat index y*W + x with a nonlinear bound, simulation loop invariant over the output trace |  |
| M272 | Ray-casting polygon geofence | recursive count spec over edges, sign-dependent cross-multiplication, i64 product bounds, parity loop invariant, (k+1) % n wrap |  |
| M273 | Convex geofence: checking waypoints suffices | quantified ensures over rational points, affine-in-the-point cross identity, nested loops (legs x edges), triggers on a forall with three bound variables |  |
| M274 | Multi-robot reservation table: no vertex or swap conflicts | your own pairwise invariant over a Vec of Vecs, nested search loops with exact exists/forall result, conflict symmetry via choose, push-preserves-pairwise reasoning |  |

### 23_simulation_engine_kernels

Bounded fixed-point integration, bit-reversible Verlet, collision impulses, diffusion, random draws, broad phase and spatial hashing, Life, sandpile, particle pools, rollback, event queues.

**Before you start:** E016, E030 and E148–E151. E149 → M276; E151 → M277; E148 → M280; M019, M021, M022 (topic 02) → M277.
**Pause:** before M277, take two particles exactly half a box apart: two images are equally near. M279 has four parts; stop after
`small_impulse_no_gain`.

| ID | Title | New constructs | R |
|---|---|---|---|
| M275 | Bounded particle: no overflow over any number of steps | exec >> 4 bridged to spec /16 by bit_vector, overflow proof from a preserved invariant, reflection bound (VMAX/16 <= 2*ARENA), loop invariant state == run(p0, acc@.take(i)) |  |
| M276 | Render interpolation between two physics states | nonlinear_arith bounds on a product, i64 widening, arithmetic >> bridged by bit_vector, sign case split for betweenness |  |
| M277 | Periodic box: wrap and minimum image | exec % on signed ints is a truncating remainder vs spec Euclidean %, vstd div_mod lemmas, existential witness with a trigger, per-k nonlinear optimality argument |  |
| M278 | Bit-reversible Verlet integration | wrapping_add and wrapping_sub in specs, recursion that peels the first step, last-step lemma by induction, spec_fn parameter, explicit unfolding, exists witness, Verlet integration | R65 |
| M279 | Collision impulse never creates energy | staged by (nonlinear_arith), division by a variable (div_mod lemmas), cancelling a positive factor, i128 intermediates, exec / vs spec / | R62 |
| M280 | Unbiased bounded draw by rejection | Lemire's threshold trick (0u32.wrapping_sub(n) % n), vstd div_mod lemmas, existential witness for the accepting index, bounded retry loop instead of an unbounded rejection loop |  |
| M281 | All overlapping pairs, brute force | nested loops with a lexicographic coverage invariant (pairs (a, c) with a < i, or a == i and c < j), <==> spec over a Seq of tuples, no_duplicates from strictly increasing pushes |  |
| M282 | Game of Life step into a second buffer | flat row-major indexing with nonlinear bounds, a guarded neighbour read helper, a two-level loop invariant over written cells, index distinctness (r2\*w + c2 != r\*w + c) with an explicit trigger |  |
| M283 | Flux-form diffusion conserves mass exactly | periodic neighbour index without %, per-entry exec == spec loop, telescoping-sum lemma with a wrap-around term, overflow bounds on the update |  |
| M284 | Event queue: equal times pop in scheduling order | binary search for an upper bound in a descending Vec, lexicographic key with a tie-break counter, counting spec with an induction lemma, `Vec::insert`/pop, &mut struct with old/final |  |

## Hard

### 01_specs_and_proof_engineering

**Before you start:** M007 → H001; M005, M006 → H002; M006, M007 → H003, H004, H006; M004 → H004; M002, E078 → H005; M008, E078 →
H006; M005, E070 → H007.

| ID | Title | New constructs | R |
|---|---|---|---|
| H001 | Ackermann monotonicity | lexicographic decreases, nested induction using earlier lemmas inside later ones, lemma dependency ordering, unfolding nested calls with asserts |  |
| H002 | Mirror a rose tree | mutually recursive enums with Box, mutually recursive spec fns with structural decreases, mutually recursive proof fns, generalising lemmas about app, explicit unfolding asserts on constructor terms |  |
| H003 | Subsequence is a partial order | exists over spec_fn witnesses, choose of a function, closure witnesses (composition, `if i < k { i } else { i + 1 }`), triggers on f(i), induction over a witness function |  |
| H004 | Sum is permutation-invariant | `vstd::seq_lib` group_to_multiset_ensures, `Seq::remove`, choose of an index from contains, induction with a decreasing measure on one sequence, subrange decomposition with =~=, a small lemma library |  |
| H005 | A broadcast lemma library behind a closed count | pub broadcast proof fn, pub broadcast group, trigger selection for library lemmas, closed spec abstraction barrier, split spec regions (ensures editable, parameters frozen) |  |
| H006 | Bubble sort as a terminating spec | decreases with a spec-fn measure + via, termination proof by a counting lemma, induction that follows a via-terminated recursion (lemma `decreases inv(s)`), multiset of update |  |
| H007 | Collatz below 1000 by reflection | proof by reflection (your own checker spec fn + a soundness lemma + one by (compute_only)), compute recursion-depth limits, a divide-and-conquer spec recursion, assert forall bridging |  |

### 02_machine_arithmetic_and_overflow

**Before you start:** M021 → all but H009; M014, M018, M025 → H008; M019 → H009, H010.

| ID | Title | New constructs | R |
|---|---|---|---|
| H008 | Multiply-accumulate a limb vector by a word (mpn_addmul_1) | u128 multiply-accumulate with the never-overflows bound, in-place &mut Vec update with old/final, prefix-value invariant over two sequences, nonlinear invariant step |  |
| H009 | Newton integer square root for every u64 | integer AM-GM by nonlinear_arith, floor-division brackets with a variable divisor, decreasing loop measure, overflow bound for r + n/r |  |
| H010 | Modular multiplication for any 64-bit modulus without wider types | overflow-safe modular addition, lemma_fundamental_div_mod_converse, lemma_small_mod, mod noop lemmas, nonlinear_arith case split, halving-counter loop, additive congruence invariant |  |
| H011 | Barrett reduction for a 64-bit word | floor-division brackets for a variable divisor and for 2^64, nonlinear_arith chains with exact hypotheses, u128 intermediate and exact narrowing, remainder uniqueness via lemma_fundamental_div_mod_converse |  |
| H012 | Inverse mod 2^32 by Newton–Hensel lifting | wrapping_mul / wrapping_sub specs as exact mod-2^32 values, Hensel lifting lemma in int, lemma_mod_mod to drop from mod 2^48 to mod 2^32, a bit_vector base case |  |
| H013 | Montgomery reduction and multiplication (R = 2^64) | Montgomery REDC, reduce-then-narrow cast, wrapping_mul spec, chained mod lemmas, associativity, overflow budget, exact division by a literal, congruence transfer |  |

### 03_vec_and_slice_algorithms

**Before you start:** M043 → H015; M039 → H019, H020; M037 → H020. M045 has the merge that H018 needs. **Pause:** before H014,
take `[1, 2, 4, 7]` and the target 6, and move one end. Which pairs does that one move rule out, and why?

| ID | Title | New constructs | R |
|---|---|---|---|
| H014 | Two-sum on a sorted Vec | two pointers, multi-trigger, pair-exclusion invariant, overflow-safe comparison |  |
| H015 | Lower-bound search within a probe budget | `Tracked<&mut T>` budget, module privacy, closed spec fn, halving recursion, induction lemma, partition-point window |  |
| H016 | Dutch national flag | 3-way partition, swap, to_multiset, four-region invariant | R19 |
| H017 | Insertion sort | in-place sort, adjacent swaps, to_multiset, nested loops | R14 |
| H018 | Merge sort | exec recursion with decreases, subrange, merge, multiset of a split | R20 |
| H019 | Quicksort on a slice | Lomuto partition with a pivot index; recursion on disjoint subslices via `split_at_mut`; ghost snapshots of subslice views; transferring a bound through multiset equality; sorted concatenation | R21 |
| H020 | K-way merge of sorted runs | `Vec<Vec<u64>>` views; cursor vector `pos: Vec<usize>` updated by `pos[m] = pos[m] + 1`; a multiset fold over a family of runs; a frame lemma and a lemma for advancing one cursor; a ghost termination measure; argmin over run heads |  |
| H021 | Sieve of Eratosthenes | nested loops, divides via exists + choose, nonlinear_arith, ghost loop counter, snapshot of r before set |  |
| H161 | Heapsort on a slice | max-heap on a prefix of a slice, sift-down with an end bound and a frame clause, `#[verifier::opaque]` with local `reveal`, step lemma about `Seq::update`, a bound carried by an ensures quantified over u64, extraction loop with a cross invariant (prefix <= sorted suffix), countdown loop, to_multiset, hand-written slice swap | R22 |

### 04_structs_view_type_invariants

**Before you start:** M049, M050, M055 → H024; M051, M052 → H025; M052 → H026; M059 and M037 (topic 03) → H027. **Pause:** before
H023, make two different edits and undo them. What must the log store that the text no longer shows?

| ID | Title | New constructs | R |
|---|---|---|---|
| H022 | Ring buffer queue | your own well_formed, `Seq::new` view, wrap-around indices without %, &mut self |  |
| H023 | Editor with an undo log | `Ghost<Seq<Seq<u8>>>` history, invariant over the whole history, `Vec<enum>` log with match, quantifier maintenance under push/drop_last |  |
| H024 | Sorted-Vec map: insert and remove | Map view under `Vec::insert`/`Vec::remove` index shifting, choose uniqueness, =~= on maps, lower-bound search |  |
| H025 | Gap buffer text editor | type invariant over indices only (IndexMut writes allowed), assignment order under per-write invariant checks, subrange-concatenation view, copy loops |  |
| H026 | Sparse set (Briggs-Torczon) | #[verifier::type_invariant], garbage-tolerant invariant, IndexMut on unconstrained cells, swap-and-rebuild of tied fields, Set view via to_set, unique_seq_to_set, pigeonhole with lemma_len_subset, choose witnesses, lemma_push_to_set_commute, mod privacy |  |
| H027 | Interval set: insert with coalescing | functional rebuild under a type invariant, three-phase scan with region invariants, ISet extensional equality, merging touching intervals |  |

### 05_traits_generics_closures_iterators

**Before you start:** M063 → H028; M070 → H029; M061, M062 → H030–H033; M061, M063 → H034. **Pause:** before H028, insert two
different values that are equal in the order. What may a successful search claim?

| ID | Title | New constructs | R |
|---|---|---|---|
| H028 | Generic sorted container | generic struct over a law-carrying trait, wf predicate, closed View, `Vec::insert`/remove, to_multiset with subrange split, law calls inside assert forall, binary search over an abstract order |  |
| H029 | Sort price levels with a comparator closure | comparator closure with relational contract, laws as quantified requires on a Ghost spec_fn, multi-trigger instantiation, in-place swaps on &mut `Vec<T>`, to_multiset permutation |  |
| H030 | Cache safe under any eviction policy | generic struct parameterized by a policy trait, Ghost pattern params in trait methods, &mut field method calls on self.pol, parametric safety (holds for every lawful policy), no-duplicate-keys invariant, Option tuples in Vec |  |
| H031 | Composable binary codecs | blanket generic impl over trait-bounded parameters, static trait spec fns (no self), proof obligations composed from component proofs, Seq associativity and subrange-shift reasoning, &mut Vec out-parameter with ghost snapshot |  |
| H032 | Iterator adapters with a ghost view | user-designed iterator abstraction with non-prophetic ghost view, associated types and Item-equality bounds, generic structs over trait + closure + `Ghost<spec_fn>`, `Seq::filter` (opaque) reasoning, loops inside next with decreases on the inner view |  |
| H033 | A generic runner for transition systems | associated State type, proof fn members as inductive-invariant obligations, generic exec loop using `S::next_inv`, choice decoding (choice % 3, choice / 3), stutter steps |  |
| H034 | Simplifier correct for every lawful algebra | generic spec fn parameterized by a trait with an associated type, proof by structural induction generic in the algebra, exec recursion over Box enum with decreases e, trait laws as rewrite justifications |  |

### 06_heap_data_structures

**Before you start:** H036 → H037; M079 → H038; M080 → H039; E094, M082 → H040; M085, M076 and M050, H024 (topic 04) → H041; M076
→ H162.

| ID | Title | New constructs | R |
|---|---|---|---|
| H035 | Linked stack | `Option<Box<Node>>`, take(), moving out of a Box (*node), recursive view, recursive exec push_all with decreases, while loop with a two-list reversal invariant, `Seq::reverse` lemmas, cached-length invariant |  |
| H036 | BST map | Box tree consumed and rebuilt by value, Map view with union_prefer_right, =~= map extensionality, quantifier triggers on dom().contains, unreached(), decreases self, remove_min helper |  |
| H037 | Order-statistic tree: select and rank | augmented Box tree (a cached subtree size kept by the invariant), index arithmetic across left ++ [key] ++ right, turning inorder positions into key comparisons via a contains/keys lemma, rebuilding nodes while maintaining an augmented field, u64 bounds on sizes |  |
| H038 | Binary heap: pop-min and heapify | sift-down with two children and the smaller-child choice, an invariant parameterised by a lower bound lo (down_from(s, lo, k)), outer heapify loop invariant heap_from(v@, i), multiset accounting for swap + pop, overflow-safe child indices 2k+1/2k+2, reuse of lemma_root_min in an assert forall |  |
| H039 | Arena doubly linked list with O(1) unlink | index-linked doubly linked structure with a ghost order Seq, field updates through Vec IndexMut (self.nodes[x].next = y), `Seq::remove` position reasoning, distinctness to rule out aliasing between the prev and next updates, ghost position argument, frame reasoning for untouched arena slots |  |
| H040 | Linked queue with head and tail PPtrs | `vstd::simple_pptr`, two pointers into one chain, take/put through &mut PointsTo, tracked_borrow_mut, tracked_map_keys_in_place, `Map::new` over `Set::range`, shifted assert forall |  |
| H041 | Open-addressing hash map insert | ghost Map field as the abstraction, invariant preservation when a None slot becomes Some (other keys' probe chains only gain occupancy), coverage of all slots by d -> (h + d) % cap for d < cap (vstd div_mod lemmas), uniqueness preservation, overwrite vs fresh-insert case split |  |
| H162 | Expression compiler to a stack machine | Box enum AST, exec recursion over `&Expr` with `decreases e`, emitting into a `&mut Vec`, claim quantified over a `spec_fn` environment and a start stack, generalizing the empty-stack claim, append lemma for a front-peeling recursive spec, ghost snapshot of the output Vec, `=~=` inside a spec-fn argument | R29 |

### 07_ghost_and_tracked_resources

**Before you start:** M086, M087 → almost all; M090 → H042; M089 → H043, H044, H045; M093 → H046; M097, M098 → H047. **Pause:**
before H042, fill, empty and refill one slot by hand. Track its permission, its generation and the old handle.

| ID | Title | New constructs | R |
|---|---|---|---|
| H042 | Generational arena with stale-handle safety | `Vec<PCell>` + tracked permission map, free-list invariant (distinct, exactly the reusable uninit slots), u32 generation counters, ghost issued set, Option results, Map views |  |
| H043 | Bump allocator over a raw region with marks | PointsToRaw split/join, `vstd::modes::tracked_swap`, Tracked field borrow_mut and reassignment, `Option<(usize, Tracked<_>)>` results, `vstd::arithmetic::div_mod` lemmas, by (nonlinear_arith), overflow-free bounds |  |
| H044 | Zero-copy buffer handoff through submission and completion queues | tracked Seq aligned with exec Vec (tracked_push/tracked_pop_front vs push/remove(0)), tracked Map for the device stage, ghost bookkeeping map, frozen device model, multi-stage ownership invariant |  |
| H045 | RefCell borrow flags with permissions and reader tokens | `Tracked<Option<PointsTo>>` moved in and out, GhostMapAuth reader tokens with fresh keys (insert/delete_points_to/agree), dom().len() counting, exec flags tied to resource state |  |
| H046 | Sharded table with submap ownership | GhostSubmap split/combine/update/agree, loop invariant over exec Vec + auth + submap simultaneously, restrict/remove_keys, frame reasoning |  |
| H047 | Monotonic log sequence numbers as a resource algebra | designing an authoritative/fragment RA, law proofs, the unit and invalid elements under a frozen carrier, frame-preserving update (advance auth; raise frag before splitting), Resource extract/update/split/validate_2 inside an exec struct |  |
| H048 | Epoch-based reclamation, sequential model | ghost-map guard tokens with epochs, tracked permission map with frees, exec min over a Vec, invariant linking freed nodes to all active guards, delete_points_to on unpin |  |

### 08_concurrency

**Before you start:** M102 → H050–H053; M099, M101 → H052; E100, M104 → H053; M105 → H054.

| ID | Title | New constructs | R |
|---|---|---|---|
| H049 | Ticket lock model: exclusion and FIFO entry | spec transition system with N threads, your own inductive invariant, ghost history sequences, prefix with =~=, induction over a trace, induction over an interval of a trace |  |
| H050 | N threads, one counter | ghost Map of GhostVarAuth in an atomic invariant, sum-over-map lemmas, recursive tracked agree, spawn loop with `JoinHandle::predicate`, tracked map built in a loop |  |
| H051 | Spinlock over a cell: no lost updates | compare_exchange in atomic_with_ghost!, a permission and ghost authorities stored in a lock, tracked_swap, user tokens as evidence that the lock is free, your own lock invariant, loop over owned tracked values |  |
| H052 | Fine-grained bank: a concurrent audit sees the total | one RwLock per object, AtomicInvariant opened in a ghost-only block, two locks held at once, GhostVar reservations, finding an invariant, ghost step as a proof fn |  |
| H053 | Arc-style refcount: the last dropper reclaims | custom auth/fragment PCM with receipts, fetch_sub_wrapping with update prev -> next, Resource validate_2/join/update/split inside an atomic ghost block, tracked_swap of the payload perm |  |
| H054 | SPSC ring buffer: no slot race, FIFO | stale snapshots, ownership of slot ranges, quantified buffer-content invariant, % by a literal, trace induction |  |
| H055 | Treiber stack without address reuse | heap as Map, recursive list representation, frame lemma, immutability of published nodes, linearization points at CAS, trace induction |  |
| H056 | Lamport's bakery for three threads | pairwise ordering invariant, lexicographic order on (ticket, id), ghost 'passed' sets, trace induction |  |
| H163 | Single-decree Paxos: agreement | message-set protocol model, your own inductive invariant, quorum intersection as a returned witness, "no other value can be chosen below b" as a stable property, triggers on messages in a set, trace induction | R45 |

### 09_graphs_and_dynamic_programming

**Before you start:** H057 → H058, H059; H058, M112 → H060; M113 → H061; M110, M111 → H063; M037 (topic 03) → H057–H060, H063.

| ID | Title | New constructs | R |
|---|---|---|---|
| H057 | LCS length by DP | recursive spec on prefixes with decreases i + j, rolling rows replaced whole, table invariant over a row, bound lemma lcs <= i for the + 1 |  |
| H058 | 0/1 knapsack in one array | in-place DP with a descending inner loop, mixed-level split invariant, value bound lemma knap(i, c) <= i * 1_000_000_000 (literal multiplier, linear) |  |
| H059 | Edit distance with an edit script | full 2D table (rows pushed), traceback loop from (n, m) to (0, 0) prepending ops with `Vec::insert`(0, op), suffix invariant over apply, cost accounting against the table, Copy enum in Vec | R25 |
| H060 | BFS shortest distances | layered or queue BFS, potential certificate dist[w] <= dist[u] + 1 on processed edges, walk induction, choose witnesses, ghost visited Set + set_lib for termination | R26 |
| H061 | Union-find with path compression | your own struct invariant over a parent forest, recursive &mut self method with decreases on Ghost fields, ghost rank/rep updates with `Seq::new`, trigger management on parent[x], single-write link spec that rules out a quick-find representation | R28 |
| H062 | Dijkstra with a linear minimum scan, O(n^2 + m) | settled flags with min-scan selection, settled <= unsettled invariant, edge constraint for settled vertices, weighted walk witnesses via choose, ghost counter bound dist <= cnt * 1_000_000 (linear), weighted potential lemma, ghost settled Set for termination | R27 |
| H063 | Kahn's algorithm with a cycle certificate | in-degree array tracking edges from not-yet-removed vertices (two-level count spec), queue of zero in-degree vertices, removed/queued flags giving distinctness and coverage, positive count ==> exists predecessor lemma, ghost Set termination |  |

### 10_bits_bytes_encodings

**Before you start:** M121 → H065–H069; M127 → H066; E108 → H067; M128 → H068; M131 → H069; M130 → H070. **Pause:** in H068,
finish `decode_last_group` before the whole decoder.

| ID | Title | New constructs | R |
|---|---|---|---|
| H064 | Popcount (Kernighan) | by (bit_vector), sub, induction on x / 2, decreases, clear-lowest-bit loop |  |
| H065 | LSB-first bit writer | accumulator struct invariant (nacc < 8, high bits of acc zero), bits crossing byte boundaries, bytes_bits push lemma, bit_vector for acc \| (b << nacc), zero padding on flush |  |
| H066 | LEB128 decode, canonical | prefix-free codec reasoning, soundness + completeness spec, accumulator x \| (d << 7i) by bit_vector, ghost value of a digit prefix, 10-byte bound | R31 |
| H067 | UTF-8 decode with validation | lead-byte classification, validity as the image of the encoder, reverse bridges (bytes ==> re-encoding), completeness over a quantified code point with assert forall | R30 |
| H068 | Base64 with padding | group-wise loop over subranges, length arithmetic 4 * ceil(n / 3), padding cases, canonical rejection (nonzero pad bits, misplaced '=', bad length), injectivity of an encoder |  |
| H069 | Table-driven CRC-32 | GF(2) linearity by bit_vector, induction over a fuel-1 recursion, table-building loop with a per-entry invariant, table lookup indexed by a masked byte |  |
| H070 | Adler-32 with deferred modulo | NMAX overflow argument by nonlinear_arith, concatenation lemmas for sum_bytes / wsum / sum_b, mod congruence across chunks, loops over subranges |  |

### 11_hardware_arithmetic_and_isa_models

**Before you start:** M132 → H071, H076; M138 → H072 → H073; M134, M136 → H074; M141, M143 → H075; M136 → H076; M134, M138, M143 →
H077.

| ID | Title | New constructs | R |
|---|---|---|---|
| H071 | Kogge-Stone adder at any width | span invariant over prefix-network levels; induction on k with pow2 offsets; carry = generate of the prefix group; `Seq::new` extensionality (=~=); the CLA merge rule | R34 |
| H072 | Non-restoring divider | datapath cycle/run model, signed partial remainder, invariant through a corrected value, bit_vector with u64 shift names, nonlinear_arith, lemma2_to64, division theorem without / or %, exec i64 loop refines run |  |
| H073 | Digit-by-digit square-root unit | nonlinear invariant root^2 + rem == top(n, i) with rem <= 2*root (by (nonlinear_arith)); bit_vector bridge for two-bit extraction and append; no-overflow bounds (rem < 2^18, root < 2^16); exec loop refining run |  |
| H074 | Multicycle RV32M unit with a start/done handshake | your own inductive invariant; per-op datapath invariants as a match on op; cycle counter tied to bits consumed; handshake safety; MULHU from the high half of a 64-bit accumulator |  |
| H075 | RV32I interpreter refines the ISA spec | decode by match on opcode/funct3/funct7; I/B/U/J immediates bridged to int specs; pc arithmetic mod 2^32 via wrap(); JALR target (rs1 + imm) & !1; link register pc + 4; precise traps; register-file invariant |  |
| H076 | Verify libgcc's __mulsi3 on the ISA model | program verification over machine semantics; run composition run(s, a + b) == run(run(s, a), b); HALT fixed point to absorb data-dependent step counts; modular nonlinear loop invariant (a0 + a2\*a1) % 2^32 == (A\*B) % 2^32; bit-length measure a1 < 2^j |  |
| H077 | Pipelined datapath with forwarding refines the ISA | refinement by flushing (Burch-Dill), your own invariant over Option latches, bypassed values in the invariant, load-use stall as a stutter step, x0 hardwired, induction over two runs | R37 |

### 12_kernel_memory_management

**Before you start:** M147, M151 and H048 (topic 07) → H078; M146, M148 → H079; M145 → H080; M148, M150 → H081; M153, M154 and
H024 (topic 04) → H082; M153 → H083; M156 → H084.

| ID | Title | New constructs | R |
|---|---|---|---|
| H078 | TLB shootdown and deferred free | your own inductive invariant, Seq of Maps, per-CPU quantifiers with triggers, generation counters, Map/Set reasoning | R56 |
| H079 | Map a page, allocating tables | exec walk with table allocation from a free list, Ghost lvl updates (lvl.insert(n, l)), IMap refinement, zeroed-table lemma, tree/isolation preservation |  |
| H080 | Unmap and reclaim empty tables | all-zero check loop, removing a table from the ghost level map, tree uniqueness to show unreachability, set conservation |  |
| H081 | Collapse 512 pages into 2 MiB | checking loop establishing a contiguity/uniformity predicate, huge-entry construction by bit_vector, converse of split equivalence, zeroing an unreachable frame, IMap equality |  |
| H082 | Buddy allocator | free list `Vec<(u64, u64)>` with `Vec::remove`/push, ghost Map of allocated blocks, % pow2(k) through a given table lemma, 1u64 << k as pow2(k), split loop, coalescing loop with break, choose witnesses re-indexed after remove/push, assert forall over pairs, Map =~= |  |
| H083 | Slab cache with double-free detection | u16 bitmaps with bit_vector, `u16::trailing_zeros`, address decomposition a = page\*4096 + 256\*j, page lookup by a/4096, set <-> bitmap correspondence lemma, Err-based double-free detection |  |
| H084 | Copy-on-write fork | count over two Vecs with update lemmas, writable ==> exclusive invariant, allocation from a free list, ghost abstract contents, loop invariant for fork | R57 |

### 13_storage_engines

**Before you start:** M157, M158 → H085; M161 → H086, H087; M162 → H088; M165 and H023 (topic 04) → H089; M166 → H090, H091; H078
(topic 12) → H092. **Pause:** before H085, delete the middle one of three records by hand and compact the page. Offsets change;
what stays the same?

| ID | Title | New constructs | R |
|---|---|---|---|
| H085 | Slotted page delete and compaction | le16 writes into a fresh page buffer, a slot loop with a moving write cursor, a recursive live_bytes sum over a prefix, frame lemmas for byte ranges below the cursor, nested copy loops |  |
| H086 | B+-tree search at any height | recursive exec fn with decreases self, lexicographic spec recursion over a `Vec<Box<Node>>` (decreases self, 0int, nkids(self) - i), bound-propagation lemma by structural induction, Seq concatenation membership | R40 |
| H087 | B+-tree insert with leaf split (height 2, fan-out 3) | B+-tree insert, leaf split, Map view by recursion, induction lemmas on drop_last, Seq and Map extensionality, nested Vec set/insert/split_off, ghost snapshot, Ghost parameter, separator bounds |  |
| H088 | LSM compaction merge with tombstones | two-pointer merge with three cases (newer key smaller, older key smaller, equal: newer wins), `Map::union_prefer_right`, `Map::restrict` with `Set::filter`, run_map lemmas over push, strict-sortedness invariant against the next unread keys |  |
| H089 | Buffer pool refines a page map | your own struct invariant (wf) with a Ghost Map, pin counters with u32 overflow preconditions, write-back on eviction, distinct-residence invariant, frame-preservation clauses, refinement to an abstract Map |  |
| H090 | The WAL rule makes redo recovery correct | plain spec state machine with a frozen recovery-in-crash step, your own inductive invariant (the on-disk page is the page as of its own pageLSN, which is at most flushed), induction over a recursive redo spec, `Seq::take`/push =~= reasoning |  |
| H091 | Redo is idempotent under a crash during recovery | redo log, pageLSN test, crash during recovery, induction over a recursive Seq spec, composition over concatenation, per-page frame lemma, assert forall, take/skip, =~= |  |
| H092 | Shadow-paging commit survives torn writes | plain spec state machine with a frozen torn-write crash step and an atomic one-sector commit record, your own inductive invariant over Map and Seq state, struct update syntax, Option matches in spec |  |

### 14_packet_processing_and_networking

**Before you start:** M168 → H093; M170 → H094 → H097, H099; M121 (topic 10) → H095; E120 → H096; M173, M176 → H098; M051 (topic
04) → H100.

| ID | Title | New constructs | R |
|---|---|---|---|
| H093 | NAT rewrite with incremental checksum | ghost-only data forcing an incremental algorithm, residues mod 0xFFFF over a Seq fold, `Seq::update` sum lemma, the +0/-0 corner, bit_vector for `!`, chaining two updates through an intermediate valid state |  |
| H094 | DHCP options encode/decode round trip | spec encoder/decoder pair, nested Vec views (map_values with data@), Seq concatenation and subrange algebra, cursor loop with data-dependent jumps, both round-trip directions |  |
| H095 | IPsec anti-replay window | u64 bitmap with variable shifts under by (bit_vector), ghost Set as abstract state, forall-over-bits invariant, three-case update (ahead of window with shift or reset, in window, too old), type invariant with a frozen constructor |  |
| H096 | Selective-repeat receiver with wraparound | ghost absolute counter vs wrapping u32, Ghost struct fields, half-space unwrapping from an exists in requires, choose, ring slots by % 8, instantiating a forall by its trigger term, lemmas over before/after snapshots, loop with break and loop ensures, decreases on a ghost measure |  |
| H097 | IPv4 fragmentation and reassembly | struct with a Vec field and a map_values view, `Seq::flatten` and lemma_flatten_push, extend_from_slice, offsets in 8-byte units with a u16 bound, take and subrange =~=, decoder loop with a match invariant, induction over a suffix from a running length, three holes linked by spec predicates |  |
| H098 | NAPT translation table | #[verifier::type_invariant] + use_type_invariant, two-way injectivity, Map view of a Vec, linear-scan lookups with not-found ==> absent invariants, counter-based allocation proof |  |
| H099 | DNS name decompression | lexicographic decreases on both a spec fn and a while loop, bit_vector or arithmetic for the 0xC0 tag and 14-bit offset, a spec/exec correspondence across jumps, output-length bound with early exit |  |
| H100 | Token bucket conformance | ghost log as abstract history, quantified interval invariant that you find, nonlinear_arith to split rate*(now - t1), min-cap case split, recursive sum over a pushed Seq, type invariant with frozen constructor | R46 |

### 15_security_sandboxing_crypto_arithmetic

**Before you start:** E124, M182 → H101, H102; M021, M025 (topic 02) → H101; M037 (topic 03) → H104; M185 → H105. **Pause:**
before H103, resolve a path without links and then a path with one link. What is left to walk after the link?

| ID | Title | New constructs | R |
|---|---|---|---|
| H101 | Field multiplication in radix 2^51 | u128 wide products, nonlinear bounds, row-by-row polynomial expansion with nonlinear_arith, congruence folding 2^255 ≡ 19, u128 carry chain with bit_vector splits |  |
| H102 | Canonical field representative | carry chain computing a quotient, two-sided bounds val(h) < 2p, branch-free conditional subtraction, bit_vector splits, exact equality with % p |  |
| H103 | Symlink resolution that never escapes the root | worklist loop with lexicographic decreases (hops, rest length), remaining-computation loop invariant (spec(state) == spec(initial)), Map-backed model behind a frozen exec lookup, prefix-preservation lemma over a nested recursion | R51 |
| H104 | Seccomp classic-BPF filter verifier | exec checker loop over an enum Vec with overflow-safe jump arithmetic, interpreter spec with fuel, soundness theorem (checked ==> never faults and halts within len steps), induction on len - pc with fuel >= len - pc |  |
| H105 | DER SEQUENCE children stay inside their parent | header parsing inside a parent window (the bound is end, not buf.len()), consumed-prefix loop invariant, prefix-freeness and uniqueness of DER headers, exists/forall completeness proof |  |
| H106 | Noninterference for a while-free language | exec recursion over Box ASTs with decreases, structural induction proofs, a confinement lemma (implicit flows), two-run relational statement, spec_fn memories with pointwise update | R53 |

### 16_ml_llm_systems

**Before you start:** M192 → H107, H108; M192, M195 → H110; M196 → H111; M191, M202 → H112.

| ID | Title | New constructs | R |
|---|---|---|---|
| H107 | Paged KV-cache block manager | your own struct invariant, ghost ownership Map, flat 2-D table with literal stride, conservation via a ghost sum over S, loop returning blocks to the pool, frame clauses |  |
| H108 | Fork and copy-on-write blocks | spec-level state machine, struct of Map/Set/Seq fields, `Map::new` over a domain, inductive invariant design, counterexample to induction, assert forall implies, `Seq::contains` witness and choose, lemma with a forall ensures, set nonempty and extensionality, trigger mention, induction over a behavior |  |
| H109 | Prefix cache: never trust the hash | `vstd::hash_map::HashMapWithView`, recursive spec over a parent chain with a termination guard, content comparison loop, frame lemma for appended blocks, exists in a postcondition |  |
| H110 | Continuous batching with preemption | `Vec<struct>` queues (set, pop, insert, remove, push), struct invariant across &mut self helpers, conservation over a drop_last sum with an update lemma, no_duplicates through multisets, map_values extensionality, ghost snapshots and a ghost counter, loop with break and ensures, two maximality postconditions |  |
| H111 | BPE encode round trip | building a `Vec<Vec<u8>>` by clone + extend_from_slice, fold spec over merges by recursion on rank, nested-view spec (map_values of views), induction over merges reusing the merge-pass lemma, ids-in-range invariant |  |
| H112 | MoE dispatch and combine | trait with an abstract spec fn, generic X: Experts, capacity buffer with a variable stride, nonlinear bound by a literal, nonlinear disjointness and division, assert forall with a lemma per index, `Vec::set` frame, loop isolation of callee ensures |  |

### 17_memory_hierarchy

**Before you start:** M204 → H113; E131 → H114; M206 → H115; M207 → H116; M212 → H117; M211 and H108 (topic 16) → H119.

| ID | Title | New constructs | R |
|---|---|---|---|
| H113 | General bit-field address mapper | loops over Vec with prefix-sum offsets, pow2 bounds as loop invariants, `vstd::bits` shift/mask lemmas, lemma_breakdown, lemma_pow2_adds, induction on the number of fields |  |
| H114 | LRU has no Belady anomaly | induction over traces, generalized start state, recursive Seq spec fns, Seq extensionality, counting monotonicity | R39 |
| H115 | Age-counter LRU refines the recency list | abstraction function with choose, exists witnesses in assert forall, injectivity pins a chosen value, two-state lemma with *old(self), &mut Vec loop with old/new invariant, search loop with early return, `Seq::remove` |  |
| H116 | Two-way write-back cache with flush | your own well_formed, associativity (distinct-tags invariant), victim selection, flush loop over sets with a prefix invariant, view lemmas |  |
| H117 | SECDED (72,64) decoder | XOR fold over `Seq<bool>`, induction lemma on update, bit_vector facts about XOR of distinct small values, exec loop with subrange invariant, Seq extensionality |  |
| H118 | DRAM rank controller and the tFAW window | per-bank state as spec fns of a filtered log, composing per-bank and rank invariants, counting spec fn over a sorted Seq, contradiction from five indices |  |
| H119 | Directory MSI with in-flight invalidations | spec-level protocol state machine, struct with Seq/Set/Option fields, `Set<Msg>` network with loss and reordering, `Set::map`, your own inductive invariant, counterexample to induction, message clauses, data-value invariant with a ghost last, opaque invariant with reveal, induction over a behavior |  |

### 18_rdma_and_interconnects

**Before you start:** M217 → H120, H126; M224 and M192, H108 (topic 16) → H121 → H125; E132 → H122; H108 (topic 16) → H123; M192,
H107 (topic 16) → H124; M227 → H125. **Pause:** before H123, write the true credit count next to its 12-bit value, across one
wrap.

| ID | Title | New constructs | R |
|---|---|---|---|
| H120 | MTT translation: DMA touches only registered pages | page-boundary splitting loop, / and % by literal 4096, recursive spec flattening segments to addresses, push/concat lemma, overflow-safe bounds |  |
| H121 | Go-Back-N delivers an ordered prefix and never acknowledges a missing WRITE | plain spec-fn state machine (no state_machine! macro), your own inductive invariant, Seq quantifiers over channel contents, drop_first/remove/push lemmas, case split per action |  |
| H122 | Duplicate atomics answered from the responder cache | exec struct with ghost history, recursive spec exec_all over a prefix, ring cache indexed by psn % 4, FA via wrapping add, CAS compare, `Vec::set` |  |
| H123 | Link-level credits with 12-bit FCTBS/FCCL | spec state machine with ghost unbounded mirrors, positional FIFO invariant (suffix sums behind each Fc packet), recursive Seq sum + push/drop/remove lemmas, 12-bit modular window lemma | R47 |
| H124 | KV-cache offload never reads a block in flight | exec struct with enum-per-block state, your own wf with slot-ownership injectivity, free-slot search loop over `Vec<bool>`, ghost Seq content tags, `Vec::set` on enum entries |  |
| H125 | FaRM per-line versions make one READ consistent | interleaving spec state machine, ghost true-version mirrors, truncated-counter window argument, your own invariant over observed entries |  |
| H126 | Dateline virtual channels break the ring cycle | closed-form route via `Seq::new` and %, exists in the CDG edge definition, your own rank function, induction along a path, explicit counterexample witness | R48 |
| H164 | Ring all-reduce for every n | nested `Seq::new` step functions, your own window sum, induction on the step count with a quantified hypothesis, triggers at computed ring indices, window sum as a difference of prefix sums, two-phase composition, wraparound without `%` | R49 |

### 19_gpu_kernels

**Before you start:** M229, M230 → H127 → H132; M229, M233 → H128; M230, M232, M233 → H129; M234 → H130; E136, M239 → H131; H078
(topic 12) → H133.

| ID | Title | New constructs | R |
|---|---|---|---|
| H127 | 2D ragged tiling covers the matrix once | row-major flattening with a variable width n, k / n and k % n via vstd lemmas, four-level loop invariants over a non-prefix written set, frozen write counters, ragged edges in both dimensions |  |
| H128 | Grouped program ordering is a bijection | vstd div_mod lemmas at a product divisor (fundamental, converse), a min as an if inside products, nonlinear_arith with requires, let names in nonlinear asserts, product order (lemma_mul_is_commutative), explicit inverse function, injectivity from a left inverse, exists witness from a lemma's ensures, full vs ragged last group |  |
| H129 | Masked int8 K-loop for a 4x4 output tile | frozen per-step contract plus frozen outer loop that pin the tiled structure, masked zero-fill, nested loops (i, jn, j), asymmetric int8 product bounds (-16256 <= p <= 16384), prefix-bound invariant, nonlinear_arith |  |
| H130 | Warp inclusive scan by shuffle-up | window-sum invariant with max(0, l - 2d + 1), induction on doubling d, window concatenation lemma, `Seq::new` closures, case split l >= d |  |
| H131 | XOR butterfly all-reduce | by (bit_vector) lane facts for l ^ o, strided residue-class sums, induction with index r + k*o, recursion on o / 2 over powers of two, u32 <-> int lane casts |  |
| H132 | Stream compaction scatter is race-free | frozen scatter kernel body, `Seq::filter` with reveal, recursive count spec, induction on drop_last and on a prefix end, write-once counter split at a scanned offset, loop_isolation(false) |  |
| H133 | Three-stage cp.async pipeline is safe | spec-level state machine (enum + struct, struct update syntax), program counter decoded by / and % by a literal, phase-dependent invariant conjuncts, ring-window forall with a % trigger, your own inductive invariant, Step enum of labels, induction over the positions of a run, assert forall, concrete counterexample trace |  |

### 20_trading_systems

**Before you start:** M240, M241 → H134; M242 → H135; H078 (topic 12) and H146 (topic 21) → H136; M245 → H137; M247 → H139; M037
(topic 03) → H137, H138, H139. **Pause:** H134 is much longer than the mediums. Get `parse` right for one message and what follows
it, then for two.

| ID | Title | New constructs | R |
|---|---|---|---|
| H134 | MoldUDP64 packet: parse, sequence numbers, round trip | recursive spec parser on `Seq<u8>` with decreases, a framing lemma over concatenation, induction on `Seq<Msg>`, an exec loop over an offset with a 'parsed prefix ++ parse(rest)' invariant, implicit sequence numbering, bit_vector or constant-multiply per field (u16, u32, u64) |  |
| H135 | A/B arbitration with a reorder window | `Vec<Option<_>>` ring indexed by seq % 8 (constant modulus, linear), ghost Map + Set, a helper exec fn with its own contract used inside two loops, a window invariant that you write |  |
| H136 | Seqlock top of book: no torn quote | hand-written spec state machine (struct-update syntax, step enum), inductive invariant discovery, a quantified invariant over word indices, =~= on `Seq<int>`, ghost history |  |
| H137 | Risk gate under cancel/fill races | per-order slots with an enum state, a recursive sum over `Seq<Slot>` + update lemma, cached counters tied to spec sums, nondeterministic event order via unconstrained handler calls, i64/i128 exposure arithmetic |  |
| H138 | Pro-rata fill allocation with FIFO residual | u128 products (f * w_i up to about 2^70), nonlinear div/mod lemmas, a two-pass loop (bases, then residual), recursive sums over prefixes, a counting argument (residual <= number of nonzero fractions) |  |
| H139 | FIFO position ledger: the books balance | a FIFO consumption loop with a partial front lot, recursive sums of nonlinear per-lot terms, an induction lemma over lots, i128 cash arithmetic, nonlinear_arith for qty*px splits | R60 |

### 21_kernel_services

**Before you start:** M250 → H140; M253 → H141, H142; M259 and H107 (topic 16) → H145; M192 (topic 16) → H143; H078 (topic 12) →
H146; M037 (topic 03) → H140, H142, H144, H145.

| ID | Title | New constructs | R |
|---|---|---|---|
| H140 | readv/writev iovec import and gather | overflow-safe running sum over untrusted lengths, error precedence through a flag, recursive Seq spec over a Vec of pairs, induction proof fns, flattened-index lemma, nested loops with restated invariants, early exit from an inner loop, Result |  |
| H141 | Descriptor tables with shared open-file refcounts | recursive count spec over `Seq<Option<u32>>`, a count-after-update lemma (broadcast group), nested Vec mutation, refcount overflow bound, errno precedence |  |
| H142 | Process table: fork, exit, wait, reparent to init | your own inductive invariant, enum state in a `Vec<struct>`, reparenting loop with invariant, lowest-index search, `Result<Option<_>>` |  |
| H143 | virtqueue driver: driver xor device ownership | your own struct invariant (distinct free list, set-vs-Vec length), Set views, u16 wrapping indices, validation of adversarial device input, &mut self ops |  |
| H144 | ELF loader: copy segments and zero bss | recursive segment-lookup spec, nested copy loops over `Vec<Phdr>`, vec![0u8; n], disjointness lemma derived from page-rounded ordering, int vs usize index arithmetic |  |
| H145 | IOMMU domains: map, unmap, isolation | your own invariant with a reverse-map (each Dev-owned frame is mapped by exactly one entry), two-table state with an ownership Vec, reuse of page arithmetic, Result errnos |  |
| H146 | Hypervisor isolation with grant tables | your own inductive invariant, spec-level state machine with a Step enum, Map with tuple keys, struct update syntax, exists in an invariant, choose for a witness, tuple-pattern triggers, two-state safety over a run, induction over a run |  |

### 22_robot_control_software

**Before you start:** E147 → H148, H150; M270 → H151; M266 → H152. **Pause:** in H150, do segments that cross properly first.
Segments on one line and segments that are single points are a second sitting.

| ID | Title | New constructs | R |
|---|---|---|---|
| H147 | tf2 lookup in a static transform tree | recursive transform spec over a parent array, leaf-to-root walk with invariant to_root(src) == compose(to_root(cur), acc), translation-bound invariant for i64 overflow, exec inverse and composition |  |
| H148 | Integral image: O(1) costmap footprint check | 2-D recursive sum specs, induction lemmas, double-loop build invariant, u32 no-overflow/no-underflow argument, O(1) query |  |
| H149 | RRT tree: every returned path is collision-free | your own data-structure invariant, parent-index walk with decreases, building and reversing a path Vec, rational-point containment lemma | R69 |
| H150 | Exact segment intersection, collinear cases included | existential spec with scaled rational witnesses, staged nonlinear_arith identities, orientation-sign case analysis, soundness and completeness directions |  |
| H151 | OctoMap-style log-odds raytrace update, all octants | octant reduction (axis swap, step signs), Bresenham invariant with signed steps, `Vec::set` frame reasoning, distinctness of ray cells, saturating i16 updates |  |
| H152 | Car-following shield that simulates both vehicles forward (RSS-style) | your own quantified invariant over simulated trajectories, monotonicity and shift lemmas on recursive specs, exec lockstep simulation loop, nondeterministic environment input |  |

### 23_simulation_engine_kernels

**Before you start:** M037 (topic 03) → H154, H158, H159, H165; M124 (topic 10) → H154; E147 (topic 22) → H158, H165.

| ID | Title | New constructs | R |
|---|---|---|---|
| H153 | Sweep and prune: exact pairs, with a probe bound from the x-overlaps | sweep with an early break justified by sortedness, instrumented cost counter behind module privacy, per-row count of a contiguous x-run, a recursive spec count related to a loop counter, lexicographic no_duplicates | R63 |
| H154 | Spatial hash by counting sort: every particle in exactly one bucket | 2-D to flat cell index with a nonlinear bound, histogram + exclusive scan with a counting identity, scatter with a cursor array, per-bucket filled-prefix invariant, recursive members spec, permutation as no_duplicates + coverage |  |
| H155 | Grid neighbour query is sound and complete | closed spec fns of a frozen module, private ghost cost counter, exact result set, no_duplicates, index_of, lemma that returns a witness, nonlinear_arith, uniform grid, spatial hash |  |
| H156 | Particle pool: age and cull by swap-remove without skipping | swap_remove on parallel Vecs inside a loop over the same Vec, index-map (handle) fix-up, liveness via slot check instead of exists, a loop invariant split into processed and unprocessed regions, a loop whose index does not always advance (decreases len - i) |  |
| H157 | Pairwise forces sum to zero: momentum is conserved exactly | recursive double-sum specs, antisymmetry lemma, prefix induction that peels the last row and column of the pair matrix, sum-update lemma for kick, overflow bounds \|f\| <= 255*R |  |
| H158 | Abelian sandpile: stabilization conserves grains and terminates | int-valued ghost potential as the loop decreases, weighted-sum update lemma, nonlinear discrete-Laplacian identity, ghost trace of legal moves, overflow bound cell <= total grains | R66 |
| H159 | Rollback netcode: a late input gives the state as if it had been known | your own window invariant over two rings (snapshots and inputs), prefix-agreement lemma for run under a Seq update, resimulation loop re-saving snapshots, ghost history update | R67 |
| H160 | Discrete-event loop: causality, FIFO ties, nothing lost | loop invariant linking a log, a queue view and a ghost children sequence, key monotonicity (child key > parent key because delay >= 1), multiset accounting across pop and schedule, snoc lemma for a recursive spec, budgeted loop instead of a liveness claim | R64 |
| H165 | Abelian sandpile: every stabilization topples the same cells equally often | induction over a trace, closed form of a replay in terms of counts, least-action argument by contradiction at the last toppling, 2-D neighbours in a flat index (div/mod facts from nonlinear_arith), pointwise-to-Seq equality, using one lemma in both directions | R66 |

## Answers

These answer the questions of [the tour in sessions](#the-tour-in-sessions).

1. `u64::MAX - 1`. The exact average ends in one half, and the division rounds down.
2. 0. For `r == 4` the condition `r >= d` still holds, so there is one more subtraction.
3. `Some(5)`. The second pair has the same key and replaces the first.
4. The contract also says that the remainder is below 5. That leaves only `(3, 2)`.
5. Yes, 3. Both ends belong to an interval.
6. `None`. The product is `u64::MAX`, which still fits. The addition of 1 does not.
7. 0. The shortest slice has two elements, and `interior` drops both ends.
8. 2. The first call stores 1, which is below the limit, so the second call is allowed.
9. 1. An integer above 0 is at least 1. The sequence that holds only 1 rules out 2.
10. `(4, 9)`. The contract ties each result to its argument, whichever thread ends first.
