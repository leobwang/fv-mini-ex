# Verus syllabus (author plan + progress tracker)

Verus 0.2026.09.27.3cf1832. One row per problem, from the v3 catalog (`plan/catalog/verus.md`, BUILD_SPEC §5 B2).
Planned: 152 easy, 284 medium, 160 hard. Each easy problem introduces about one construct, in order;
medium and hard problems are grouped by topic folder. `[Rnn]` = shared problem (DESIGN.md §7).
Status: `-` planned, `S` stub+solution written, `G` guide and cheatsheet written, `OK` everything in
BUILD_SPEC §12 passes.

## Conventions (all problems)

- Header `// ID | Title | time | tags [Rnn]`, then `// GOAL`, `// REFERENCE` (<= 12 lines), optional
  `// BANNED:` / `// NOTE:`; body; hints banner copied from E001.
- `use vstd::prelude::*;` then `verus! { ... } // verus!`. Extra `use` lines (e.g. `vstd::arithmetic::...`)
  go before `verus!`.
- Spec regions hold signatures + contracts + the spec fns / types they mention. Bodies follow `END SPEC`.
- Spec fns are plain `spec fn` (crate-private, body visible everywhere in the file). `pub open spec fn`
  appears only where `open` is the lesson (E003). Structs used by spec fns are private; a `View` impl uses
  `closed spec fn view` (open would require `pub` on struct + fields).
- `&mut` params, new mut-ref style: `requires` may say `v` or `old(v)`; `ensures` must say `old(v)` (entry)
  or `final(v)` (exit). Inside the body/invariants, `old(v)` is the entry value and `v` the current one.
- Stub holes: exec body `0 // TODO`, `false // TODO`, `Vec::new() // TODO`, `None // TODO`, `()`-returning
  exec bodies `{ }` (must still fail); proof fn bodies `{ }`; learner-written spec fn bodies `0 // TODO`.
- Facts learned while probing this version (cards must match):
  - `==` on Seq/Set/Map in `ensures`/`assert`/invariants is proved extensionally automatically;
    `=~=` is still needed when the equality is *inside* a function argument (e.g. `sum(s.push(x).drop_last())`).
  - Nonlinear facts (`a*(i+1) == a*i + a`, `x*x*x > 0`) need `by (nonlinear_arith)` or vstd lemmas.
    Constant multiplication (`3 * q`) and `/ c`, `% c` for literal `c` are linear and automatic.
  - Commutativity is not automatic either: `lemma_fundamental_div_mod(x, d)` gives `x == d * (x / d) + x % d`.
  - Recursive spec fns have fuel 1: `pow2(3) == 8` needs a chain of asserts, `reveal_with_fuel`, or `by (compute)`.
  - `vstd::set::Set` is finite-only; `Set::new` returns `Option<Set>`. Use `set![..]`, `.insert`, `.filter`.
    `Map::new(dom_set, |k| v)`; `map![k => v]`.
  - `choose|x| P(x)` needs a trigger (wrap `P` in a spec fn or mention `s[x]`).
  - `pow` in `vstd::arithmetic::power` is opaque; problems define their own `pow2`/`pow` spec fns instead.
  - A narrowing exec cast `x as u8` is accepted but its value is unknown unless `x` fits: reduce first.
  - A loop `decreases` measure must stay >= 0 after the last iteration too (`2*n - p`, not `n - p`).
  - Auto-trigger quirks: `forall|j| .. s[j] == s[0]` and `.. r.0 <= v[i] <= r.1` fail to infer a trigger;
    write `s[0] == s[j]`, split chains, or annotate `#[trigger]`.
  - Never write the two spec-marker words in comments: the checker matches them anywhere.

## Easy

### Tour (E001–E076)

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E001 | Absolute value | `verus!`, `fn`, `requires`/`ensures`, overflow | R01 | OK |
| E002 | Max of two | `\ | \ | OK |
| E003 | Clamp | `pub open spec fn`, calling spec fns in ensures |  | OK |
| E004 | Average without overflow | `int`, `as int`, spec arithmetic is unbounded |  | OK |
| E005 | Saturating add | `u64::MAX`, overflow-safe comparison |  | OK |
| E006 | Sign | `match` + guards, `==>` |  | OK |
| E007 | Cube is positive | `proof fn`, calling a lemma |  | OK |
| E008 | Powers of two | recursive `spec fn`, `decreases`, `(n - 1) as nat` |  | OK |
| E009 | Unfold pow2 by hand | `assert`, fuel 1 (BANNED compute, reveal_with_fuel) |  | OK |
| E010 | pow2 beats n | induction in a `proof fn` (recursive call) |  | OK |
| E011 | Remainder by subtraction | `while` + `invariant` + `decreases` |  | OK |
| E012 | Last element | `Vec`, `v.len()`, `v[i]`, `v@`, `v@[i]` |  | OK |
| E013 | All below a bound | `for i in 0..n` + invariant, `forall\ | i: int\ | OK |
| E014 | Has a negative | `exists\ | i: int\ | OK |
| E015 | Range vector | `Vec::new()`, `push` in a loop |  | OK |
| E016 | Square of a u32 | `by (nonlinear_arith)` |  | OK |
| E017 | Triangular closed form | `proof { }` block in exec code |  | OK |
| E018 | A power of two above n | `assert(..) by { }`, proving `exists` |  | OK |
| E019 | Prepend by copying | `Seq`: `seq![]`, `+`, `.subrange` in invariants |  | OK |
| E020 | Checked double subtraction | `Option<T>` return, `is`, `->` |  | OK |
| E021 | Distinct among three | `Set`: `set![]`, `.len()`, `.contains` |  | OK |
| E022 | Two-entry lookup | `Map`: `map![]`, `.dom()`, `m[k]` |  | OK |
| E023 | Accumulator commands | `struct`/`enum` + `match` in spec |  | OK |
| E024 | Swap two cells | `&mut` params, `old(x)`, `final(x)` |  | OK |
| E025 | Clamp all in place | `v.set(i, x)`, `old(v)` in loop invariants |  | OK |
| E026 | Next power of two | `let ghost mut`, ghost updates in `proof { }` |  | OK |
| E027 | Make the trigger fire | `#[trigger]`, trigger terms |  | OK |
| E028 | Choose a witness | `choose\ | x\ | OK |
| E029 | Bit tricks as arithmetic | `by (bit_vector)` |  | OK |
| E030 | Division with remainder | calling a vstd lemma (`vstd::arithmetic::div_mod`), tuple return |  | OK |
| E031 | Swap keeps the multiset | `broadcast use`, `to_multiset` |  | OK |
| E032 | All equal slice | `&[T]` slices, two-variable `forall`, `<==>` |  | OK |
| E033 | Generic swap | generics `<T: Copy>` |  | OK |
| E034 | Sum after push | `.drop_last()`/`.last()`, `=~=` inside arguments |  | OK |
| E035 | Evaluate by computation | `by (compute)` |  | OK |
| E036 | Interval intersection | `impl` blocks, `&self` methods, spec methods |  | OK |
| E037 | Floor division of signed ints | exec `/` truncates, spec `/` floors |  | OK |
| E038 | Powers of three, recursively | recursive exec `fn` + `decreases` |  | OK |
| E039 | Double every element | spec closures, `.map_values` |  | OK |
| E040 | Ghost argument | `Ghost(x): Ghost<T>` parameter |  | OK |
| E041 | Rotate last to front | `pop`, `insert`, `unwrap` specs |  | OK |
| E042 | ASCII upper case | `u8`, byte literals `b'a'` |  | OK |
| E043 | Wrapping hash step | `wrapping_mul`/`wrapping_add` |  | OK |
| E044 | Narrowing casts | exec `as u8` known only when the value fits |  | OK |
| E045 | Ends of a sorted Vec | spec predicate in `requires`, `Seq::contains` |  | OK |
| E046 | Wide product | u128/i128 types, widening `as u128` casts (builds on E016 nonlinear_arith) |  | OK |
| E047 | Checked area | std `checked_add`/`checked_mul` vstd specs (u32/u64/u128/i64) |  | OK |
| E048 | Question mark on Option | `?` early return on Option in exec fns |  | OK |
| E049 | Lowest set bit | vstd spec of `u64::trailing_zeros` (bit r set, minimality, r < width); `leading_zeros` on the card |  | OK |
| E050 | Truncating cast | `#[verifier::truncate]` on exec casts (contrast with E044) |  | OK |
| E051 | Shift is division | vstd::arithmetic::power2 (pow2, lemma2_to64) and vstd::bits shift lemmas |  | OK |
| E052 | Calc chain | `calc!` (vstd::calc_macro, `use vstd::calc_macro::*;`), relation chains (==), (<), (<=) |  | OK |
| E053 | Multiset by hand | vstd::multiset::Multiset API: empty, insert, singleton, add, count, contains, len |  | OK |
| E054 | Middle of a slice | sub-slices `&s[a..b]` (and `vstd::slice::slice_subrange`), `v.as_slice()` |  | OK |
| E055 | Zero a mutable slice | `&mut [T]` parameters and IndexMut writes `s[i] = x` (also `v[i] = x` on Vec) |  | OK |
| E056 | Concatenate | Vec bulk-op specs: `clone`, `extend_from_slice` (card: `append`, `truncate`, `split_off`) |  | OK |
| E057 | Swap two Vecs | `std::mem::swap` / `core::mem::swap` on &mut values |  | OK |
| E058 | Fixed-size arrays | `[T; N]` arrays: `a@` view, `a[i]`, `a.len()`, array literals `[0u8; 16]` |  | OK |
| E059 | Pigeonhole bound | vstd::set_lib lemmas: set_int_range(lo, hi), lemma_int_range, lemma_len_subset |  | OK |
| E060 | Distinct entries are few | `Seq::no_duplicates`, `s.unique_seq_to_set()` (to_set().len() == len), `Seq::to_set` |  | OK |
| E061 | HashMap counter | std HashMap with its `m@: Map<K, V>` view (vstd::std_specs::hash); card mentions vstd::hash_map::HashMapWithView |  | OK |
| E062 | Result and errors | `Result<T, E>` returns: `Ok`/`Err`, `r is Ok`, `r->Ok_0`, `?` on Result, `matches` |  | OK |
| E063 | Exec equality on enums | `#[derive(PartialEq, Eq, Structural)]` so exec `==` on enums and structs means spec `==`; Copy enums stored in Vec |  | OK |
| E064 | Struct with a type invariant | `#[verifier::type_invariant]` + `use_type_invariant`, private fields in a `mod`, `pub closed spec fn` observers |  | OK |
| E065 | Trait with laws | traits with abstract `spec fn` and `proof fn` (law) members, `impl Trait for S`, generic proof fns over `M: Trait` |  | OK |
| E066 | Loop over an iterator | `for x in it: v.iter()` iterator loops, the ghost loop index `it.index@` |  | OK |
| E067 | Higher-order spec predicate | `spec_fn(A) -> B` types as spec fn parameters; passing spec closures as arguments |  | OK |
| E068 | Your own broadcast lemma | `broadcast proof fn` with `#[trigger]`, `broadcast group`, using your own group |  | OK |
| E069 | Termination via a proof | `decreases .. via f` + `#[via_fn]` proof fns for termination |  | OK |
| E070 | Memoized evaluation | `#[verifier::memoize]`, `by (compute_only)` vs `by (compute)` |  | OK |
| E071 | Tracked map of tokens | tracked values: `tracked` params and `let tracked`, Map::tracked_empty / tracked_insert / tracked_remove / tracked_borrow |  | OK |
| E072 | Heap cell with a permission | vstd::simple_pptr::{PPtr, PointsTo}: new, read, write, borrow, into_inner; `Tracked<&mut T>` params |  | OK |
| E073 | Ghost variable pair | ghost resources: vstd::resource::ghost_var::{GhostVarAuth, GhostVar}: new, agree, update, id |  | OK |
| E074 | Join a spawned thread | vstd::thread::spawn with a closure `ensures`, JoinHandle::join returning Result |  | OK |
| E075 | Atomic invariant | vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant!} over vstd::atomic::{PAtomicU64, PermissionU64} |  | OK |
| E076 | Atomics with ghost state | vstd::atomic_ghost: struct_with_invariants!, atomic_with_ghost!, AtomicU64 (card: AtomicU32, AtomicBool) |  | OK |

### Topic warm-ups

#### 01_specs_and_proof_engineering

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E077 | Fuel | reveal_with_fuel |  | OK |
| E078 | Your first broadcast lemma | broadcast proof fn, #[trigger] in ensures, broadcast use of a single own lemma |  | OK |
| E079 | A calc chain | calc! (vstd::calc_macro), mixed relations, step justification blocks |  | OK |

#### 02_machine_arithmetic_and_overflow

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E080 | Magnitude of any i64 | i64::MIN asymmetry, signed-to-unsigned cast only when nonnegative, -(x + 1) trick |  | OK |
| E081 | Checked multiply-add | vstd specs of std checked_mul / checked_add, `?` on Option |  | OK |
| E082 | Widening multiply into high and low words | u128 widening casts, u128 overflow obligation, splitting by / and % with the literal 2^64 |  | OK |
| E083 | Wraparound-safe timer comparison | modeling a w-bit hardware counter as true time mod 2^w with Ghost parameters, wrapping_sub as a modular difference |  | OK |

#### 03_vec_and_slice_algorithms

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E084 | Swap two slice entries | index assignment `s[i] = x` on `&mut [T]`, slice view `s@`, the `final(s)@` update chain |  | OK |
| E085 | Split a slice into halves | range slicing `&s[a..b]`, `&s[..m]` and `&s[m..]`; `s.split_at(m)`; Seq `+` on slice views |  | OK |
| E086 | Multiset of a split | `vstd::seq_lib::lemma_multiset_commutative`; rewriting `s` as `s.subrange(0, k) + s.subrange(k, n)` with an `=~=` assert |  | OK |

#### 04_structs_view_type_invariants

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E087 | Read a struct through its view | impl View, self@ with a tuple view, overflow-safe comparison |  | OK |
| E088 | Use a type invariant | use_type_invariant(self) |  | OK |
| E089 | Write the type invariant | #[verifier::type_invariant], invariant checked at every construction |  | OK |

#### 05_traits_generics_closures_iterators

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E090 | Closure with a contract | closure literal `\|x: u64\| -> (r: u64) requires .. ensures .. { .. }`, f.requires / f.ensures |  | OK |
| E091 | Generic min through Ord::cmp | vstd::std_specs::cmp::OrdSpec, obeys_cmp_spec, cmp_spec, match on core::cmp::Ordering |  | OK |
| E092 | Loop over v.iter() with its ghost index | `for x in it: v.iter()`, it.index@, `*x == v@[it.index@]` inside the body |  | OK |

#### 06_heap_data_structures

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E093 | Heap root is the minimum | induction along the parent chain (recursive proof fn call on parent(i)), heap index function, decreases on an int index |  | OK |
| E094 | Allocate, write and read through a PPtr | vstd::simple_pptr::{PPtr, PointsTo}, PPtr::new returning (ptr, Tracked(perm)), p.borrow(Tracked(&perm)), p.write(Tracked(&mut perm), v), returning a Tracked value |  | OK |
| E095 | Add to a HashMap entry | std::collections::HashMap through its view m@ (Map<u64,u64>), get returning Option<&u64>, insert, dom().contains |  | OK |

#### 07_ghost_and_tracked_resources

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E096 | Move a permission between keys | tracked Map: tracked_remove, tracked_insert; tracked &mut parameters; *final(m) |  | OK |
| E097 | Bump a PCell through its permission | vstd::cell::pcell::{PCell, PointsTo}, Tracked(&perm)/Tracked(&mut perm) arguments, cell.read/write, *perm.value() |  | OK |
| E098 | A points-to agrees with its authority | vstd::resource::map::{GhostMapAuth, GhostPointsTo}, calling a resource lemma (agree), Loc ids |  | OK |

#### 08_concurrency

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E099 | Hand back a thread's promise | vstd::thread::spawn, closure ensures, JoinHandle::predicate, join |  | OK |
| E100 | Aligned bump offset | vstd::atomic_ghost::AtomicU64, struct_with_invariants!, atomic_with_ghost! (load) |  | OK |
| E101 | Consistent snapshot under an RwLock | vstd::rwlock::{RwLock, RwLockPredicate}, acquire_read, ReadHandle::borrow, release_read |  | OK |
| E102 | Ghost view: agree, then update | vstd::resource::ghost_var::{GhostVarAuth, GhostVar}, agree, update |  | OK |

#### 09_graphs_and_dynamic_programming

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E103 | Neighbour lookup in adjacency lists | nested Vec view g@[u]@[k], deep_view, bridge assert to instantiate a two-variable wf forall and a contains witness |  | OK |
| E104 | Reachability by an explicit walk | reachable as an exists over walks, supplying the walk witness seq![a, b, c] so the walk_from_to trigger fires |  | OK |
| E105 | Forward edges never return | induction over a walk with decreases p.len() and p.drop_last(), naming the index as int to fire the edge trigger |  | OK |

#### 10_bits_bytes_encodings

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E106 | Set one bit | bit(x, i) spec convention, per-bit forall postcondition, by (bit_vector) with requires, exec shift-amount check |  | OK |
| E107 | Lowest set bit | u64::trailing_zeros and its vstd spec (std methods that carry specs) |  | OK |
| E108 | UTF-8 encode one scalar | case split on code-point ranges against a frozen standard, exact `as u8` casts, Vec::push building a Seq |  | OK |

#### 11_hardware_arithmetic_and_isa_models

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E109 | Full adder from gates | exec bool gates ^, &&, \|\|; the b2n bit-to-number convention; tuple return |  | OK |
| E110 | 32-bit Kogge-Stone in one bit_vector call | assert(..) by (bit_vector) requires ..; wires passed as hypotheses; let-bound names are opaque inside bit_vector |  | OK |
| E111 | Sign-extend the I-type immediate | the topic's signed(x: u32) -> int convention; u32/i32 casts are known only inside bit_vector; conditional bv facts that carry range bounds |  | OK |

#### 12_kernel_memory_management

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E112 | Split a virtual address | by (bit_vector) on shifts/masks; u64 literals in bit_vector |  | OK |
| E113 | Build a page-table entry | by (bit_vector) requires ... (bit_vector forgets the context) |  | OK |
| E114 | Bump frame allocator | Ghost<Set<nat>> field, ghost update in proof { } inside a &mut self method |  | OK |

#### 13_storage_engines

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E115 | Little-endian page header field | u8 to u16 widening casts, % 256 and / 256 as u8 narrowing, frame clause with forall over other bytes |  | OK |
| E116 | Route a key in a fan-out-3 node | if-else chains, <==> postconditions, the half-open separator convention |  | OK |
| E117 | A tombstone hides the older value | enum with payload, nested match on Option<Entry>, matches/is in ensures, #[derive(PartialEq, Eq, Structural)] |  | OK |
| E118 | Detect a torn page by sector stamps | extensional equality =~= with a case split on mask[0], Ghost parameters carrying the crash scenario, the frozen torn-write model |  | OK |

#### 14_packet_processing_and_networking

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E119 | End-around carry | widening to u32 to avoid overflow, narrowing `as u16` known only when the value fits |  | OK |
| E120 | Serial-number comparison | wrapping_sub and its mod-2^32 spec |  | OK |
| E121 | Bounds-checked big-endian read | slices, Option with ->Some_0, overflow-safe bounds check (off <= len - 2 after len >= 2) |  | OK |

#### 15_security_sandboxing_crypto_arithmetic

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E122 | Constant-time select | by (bit_vector) on a mask identity, BANNED branching keywords, constant-time select idiom |  | OK |
| E123 | SFI address masking | bit_vector with requires, sandbox region invariant (in-region, and identity on in-region addresses) |  | OK |
| E124 | Split a wide limb at bit 51 | u128 bit_vector with requires, & and >> instead of % and /, radix-2^51 limbs |  | OK |

#### 16_ml_llm_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E125 | KV blocks for a sequence | overflow-safe ceiling division, / and % by a literal |  | OK |
| E126 | Sliding-window causal mask | usize subtraction underflow, && short-circuit guarding a subtraction |  | OK |
| E127 | Accepted draft prefix | while loop whose two-part exit condition becomes a maximality postcondition |  | OK |

#### 17_memory_hierarchy

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E128 | Same cache line by XOR | by (bit_vector) linking XOR to division by a power of two |  | OK |
| E129 | Direct-mapped hit check | computed Vec index from an address (u64 -> usize cast of a value known < 64), spec fns of the address in ensures |  | OK |
| E130 | Tree-PLRU protects the two most recent ways | by (bit_vector) over (unfolded) spec fns, proving an exists with a concrete witness |  | OK |
| E131 | FIFO's Belady anomaly | by (compute_only) on a recursive Seq simulation |  | OK |

#### 18_rdma_and_interconnects

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E132 | Access inside a memory region | overflow-safe comparison in u64, `as int` in ensures |  | OK |
| E133 | PSN addition by masking | by (bit_vector) with requires, spec wrapping `add` |  | OK |
| E134 | Spend a send credit | &mut self, old/final on struct fields |  | OK |

#### 19_gpu_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E135 | Masked load with a fill value | bounds-guarded indexing, if-expression in ensures |  | OK |
| E136 | Lane and warp id by bit operations | by (bit_vector) |  | OK |
| E137 | Who owns accumulator element (r, c) | tuple return, inverting an index map (literal / and % are automatic) |  | OK |
| E138 | A misaligned warp request touches a fifth sector | exists with an explicit witness (x = max(base, 32*s)) |  | OK |

#### 20_trading_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E139 | Does the order cross? | match on an enum in exec and spec code, the domain vocabulary (side, best bid/ask, limit) |  | OK |
| E140 | Tick and lot validation | `%` with a variable divisor (the exec division-by-zero goal is discharged by requires), a conjunction of venue rules |  | OK |
| E141 | Iceberg refresh goes to the back | Vec::remove(0) + push specs (re-queueing), with a three-way case split as straight-line code |  | OK |

#### 21_kernel_services

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E142 | access_ok without wraparound | overflow-safe comparison (rearranged to `len <= T && addr <= T - len`), spec const |  | OK |
| E143 | fget rejects bad descriptors | i32 -> usize cast after a sign check, Result with the frozen Errno enum |  | OK |
| E144 | SIGKILL and SIGSTOP cannot be blocked | by (bit_vector) with a requires clause tying r to the exec expression |  | OK |

#### 22_robot_control_software

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E145 | Turning in 90-degree steps | exec match returning an enum, tuple-valued spec fns |  | OK |
| E146 | Signed tick delta of a wrapping encoder | wrapping_sub on u16, true counts as Ghost<int> parameters |  | OK |
| E147 | Orientation test in i64 without overflow | i32 -> i64 widening, a by (nonlinear_arith) product bound with requires (applied twice) |  | OK |

#### 23_simulation_engine_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| E148 | xorshift32: exec step equals the spec | u32 shift/xor ops agree in exec and spec, by (bit_vector) |  | OK |
| E149 | Fixed timestep: how many physics steps this frame | u64 / and % by a constant, ghost field update, clamp |  | OK |
| E150 | Calendar queue: tick pops exactly the due events | IndexMut on a nested Vec (`self.slots[s].push(e)`), std::mem::swap(&mut tmp, &mut self.slots[s]) to take a slot |  | OK |
| E151 | AABB overlap needs a witness | exists in an ensures, supplying a witness (max of the mins) in a proof block |  | OK |

## Medium

### 01_specs_and_proof_engineering

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M001 | Opaque sortedness | #[verifier::opaque], reveal in proof blocks, assert(..) by { reveal(..) }, loop invariant over an opaque predicate |  | OK |
| M002 | Closed spec behind a module | mod, pub closed spec fn, exported lemmas, induction with own decreases, as int |  | OK |
| M003 | Pointwise lemma over a Seq | assert forall .. implies .. by, per-element lemma call, induction for the strict lemma, map_values indexing |  | OK |
| M004 | Sum distributes over concat | induction on Seq (decreases b.len()), =~= inside function arguments |  | OK |
| M005 | Reverse is an involution | recursive Seq spec, learner-invented helper lemma (rev(seq![x] + t) == rev(t).push(x)), induction, =~= |  | OK |
| M006 | Even/odd mutual recursion | mutually recursive spec fns, simultaneous induction (both facts in one lemma), loop invariant over a recursive predicate, BANNED operator |  | OK |
| M007 | Ackermann grows | lexicographic decreases in proof fns, nested induction, unfolding with asserts |  | OK |
| M008 | Digits: termination by a lemma | decreases .. when .. via, #[via_fn], nonlinear_arith or vstd div_mod lemmas, induction following a via-terminated function |  | OK |
| M009 | First zero with loop/break | loop, break, invariant_except_break, invariant, loop ensures, decreases |  | OK |
| M010 | Loop isolation | #[verifier::loop_isolation(false)], nonlinear overflow bound with by (nonlinear_arith) requires |  | OK |
| M011 | Cover relations: witnesses for ∀∃ | choose for witnesses, assert forall with a trigger on the wrapped predicate, explicit witness index (i - a.len() + b.len()), getting ground trigger terms |  | OK |
| M012 | Counting three ways | vstd::seq_lib (group_to_multiset_ensures, Seq::lemma_filter_push, Seq::lemma_reverse_to_multiset), reveal(Seq::filter), induction with =~=, transport of a fact across equivalent definitions |  | OK |
| M013 | Modular product under the rlimit | lemma_fundamental_div_mod, lemma_mod_multiples_vanish, small `by (nonlinear_arith) requires ..` steps, reading `Resource limit (rlimit) exceeded` |  | OK |
| M285 | Quorum intersection | induction on a Set (`decreases b.len()`, `b.choose()`, `b.remove(x)`), =~= on sets, set cardinality, vstd::set_lib::lemma_len_subset, naming the witness of an exists | R42 | OK |

### 02_machine_arithmetic_and_overflow

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M014 | Sum 0..n by a loop | while + invariant 2*s == i*(i+1), by (nonlinear_arith) step, overflow bound restated in the invariant | R03 | OK |
| M015 | Powers-of-two table | lemma call from exec via proof { }, by (compute) for pow2(62), conditional invariant i < n ==> p == pow2(i) |  | OK |
| M016 | Digit sum | recursion on n / 10, done + todo == total invariant, own bounding lemma digit_sum(n) <= n |  | OK |
| M017 | Fibonacci, iterative | monotonicity lemma by induction, lemma call before each addition, stopping one step early | R10 | OK |
| M018 | Checked sum of a Vec | Option result, prefix-sum invariant with subrange and =~=, prefix <= whole monotonicity lemma |  | OK |
| M019 | Integer square root | widening to u64, by (nonlinear_arith) with requires, contradiction-style bound r < 2^16, decreases 0x1_0000 - r | R12 | OK |
| M020 | Integer log2 | sandwich invariant pow2(r)*m <= n < pow2(r)*(m+1), nonlinear steps with explicit requires, let ghost |  | OK |
| M021 | Ceiling and round-half-even division | characterization specs, variable-divisor div lemmas (lemma_fundamental_div_mod, lemma_mod_pos_bound), overflow-safe rounding (a/b plus 1 when a%b != 0), comparing rem with b - rem instead of 2*rem |  | OK |
| M022 | Euclidean division for i64 | u64 magnitudes (reusing the easy magnitude trick), unsigned / and % on magnitudes, sign case split with -(uq + 1) corrections, Euclidean uniqueness lemma for a negative divisor by nonlinear_arith, building an i64 from a u64 up to 2^63 without a reinterpreting cast |  | OK |
| M023 | Q15 rounding doubling multiply-high (SQRDMULH) | Q15 fixed point, saturation as a single special case, signed arithmetic shift bridged by a by (bit_vector) bracket, tight nonlinear product bound |  | OK |
| M024 | 64×64→128 multiply from 32-bit halves | splitting a word by % and / 2^32, partial-product bound lemma (x*y <= 0xFFFF_FFFE_0000_0001), column carry propagation, one nonlinear_arith expansion of a*b |  | OK |
| M025 | Multi-limb addition with carry (mpn_add_n) | carry chain with wrapping_add and carry detection (s < x), value-of-prefix invariant with subrange and =~=, unfolding base_pow(i + 1) == 2^64 * base_pow(i) with nonlinear_arith |  | OK |
| M026 | Division by a constant via multiply and shift | vstd::arithmetic::power2 (lemma_pow2_adds, lemma2_to64), vstd::bits::lemma_u64_shr_is_div for a variable shift, Ghost divisor, nonlinear_arith with exactly the right hypotheses, by (compute) for the instances |  | OK |
| M027 | GCD by Euclid | loop invariant gcd(x, y) == gcd(a, b), divisibility lemma by induction following the spec recursion, vstd div_mod lemmas | R13 | OK |
| M028 | Fast modular exponentiation | squaring loop, congruence invariant (r * base^k) % m == b^e % m, mul_mod_noop lemmas, own pow lemmas | R11 | OK |

### 03_vec_and_slice_algorithms

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M029 | Linear search | Option<usize> result, while + invariant, early return, forall | R04 | OK |
| M030 | Last occurrence | backward scan, usize vs int, underflow on `i - 1` |  | OK |
| M031 | Max element | for loop, forall + exists postcondition, ghost witness index | R05 | OK |
| M032 | Is sorted | <==>, pairwise invariant from adjacent checks, counterexample terms | R08 | OK |
| M033 | Count occurrences | recursive spec on Seq, subrange invariant, =~= inside a spec call | R06 | OK |
| M034 | Palindrome check | two indices, <==>, assert forall with the mirror index, explicit #[trigger] | R17 | OK |
| M035 | Reverse in place | &mut Vec, two-index swap loop, old(v)/final(v), untouched-middle invariant | R07 | OK |
| M036 | Rotate by k | % indexing, usize vs int, vstd::arithmetic::div_mod lemmas |  | OK |
| M037 | Prefix sums | recursive sum spec, subrange, =~=, overflow bound invariant | R18 | OK |
| M038 | Filter evens | Seq::filter (opaque), reveal(Seq::filter), subrange invariant |  | OK |
| M039 | Remove a value in place | read/write two pointers on `&mut [u64]`; `s[w] = y`; an invariant relating the written prefix to the spec of the read prefix; the unread suffix unchanged |  | OK |
| M040 | All distinct | nested loops, two-index invariant, inner loop restating outer facts, early return |  | OK |
| M041 | Longest plateau | optimality spec (exists + forall), ghost witness, current-run invariant |  | OK |
| M042 | Binary search | half-open window invariant, overflow-safe midpoint, restating requires in the loop | R09 | OK |
| M043 | Lower bound in a sorted slice | partition-point invariant (no early exit), `&[u64]` slice parameter, overflow-safe midpoint, the sorted requires restated in the loop |  | OK |
| M044 | Common element of sorted Vecs | two pointers, pair-exclusion invariant, two-witness exists |  | OK |
| M045 | Merge two sorted Vecs | sorted + to_multiset, subrange push rewriting, broadcast use group_to_multiset_ensures | R15 | OK |
| M046 | Dedup a sorted Vec | strictly increasing output, Seq::contains, group_seq_properties | R16 | OK |
| M047 | Minimum to front | to_multiset permutation, swap via set, update-chain view, ghost argmin |  | OK |
| M048 | Insert into sorted Vec | Vec::insert and its Seq::insert view, index shifting, multiset insert |  | OK |

### 04_structs_view_type_invariants

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M049 | Stack with a Seq view | impl View, closed spec fn view, &mut self, final(self), Option in ensures |  | OK |
| M050 | Running statistics | well_formed struct invariant (Style W), Ghost field, &mut self, recursive sum spec, =~= inside arguments |  | OK |
| M051 | Wall clock behind a module | learner-written type invariant, mod privacy with a pub struct and private fields, nat view, field assignments re-checked one at a time |  | OK |
| M052 | Mutating a type-invariant struct | type invariant mutation rules, Vec::push/set rejected on fields, IndexMut checked before the store, whole-struct std::mem::swap, destructure and rebuild, loop over a local Vec |  | OK |
| M053 | Min-stack with a prefix-min column | learner-designed well_formed, auxiliary representation state, forall + exists in a postcondition, witness maintenance under push |  | OK |
| M054 | Epoch-stamped array with O(1) clear | view through a validity filter, learner-designed well_formed, Seq::new extensional equality |  | OK |
| M055 | Sorted-Vec map: lookup | Map view via Map::new, choose plus uniqueness from strict sortedness, to_set membership |  | OK |
| M056 | Compressed sparse row graph | variable-length Seq<Seq> view defined by an offset array, subrange views, copy loop with a concatenation invariant, pointwise =~= on unchanged rows |  | OK |
| M057 | Row-major matrix | type invariant, by (nonlinear_arith) index bound, nested Seq view, assert forall + =~= on nested sequences |  | OK |
| M058 | Canonical polynomial | canonical-form type invariant, use_type_invariant on two values, witness for inequality, trimming loop before construction |  | OK |
| M059 | Interval set: membership and validation | ISet<int> view, named membership predicate for triggers, runtime validation before construction, use_type_invariant |  | OK |
| M060 | Two-stack queue over a verified stack | layered abstraction (reasoning only through an inner type's view), Seq::reverse, transfer loop invariant, module privacy |  | OK |

### 05_traits_generics_closures_iterators

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M061 | Counter trait | trait with spec fn, method contracts inherited by impls, &mut self old/final, generic client using only trait contracts |  | OK |
| M062 | Default method verified once | default method body in a trait, verification against abstract spec fns, loop with subrange invariant, impl inheriting the default |  | OK |
| M063 | Newest version via a total-order trait | proof fn laws in a trait, calling T::le_trans / T::le_total from proof blocks in a generic loop, implementing laws for a concrete type |  | OK |
| M064 | Chunked reduction over a monoid | generic induction proof over a trait's laws, =~= on concatenations, newtype impls, by (bit_vector) for OrU8 laws |  | OK |
| M065 | Lookup with a custom equality | vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl}, obeys_eq_spec, eq_spec versus spec ==, generic search loop |  | OK |
| M066 | Invoice total over trait objects | Box<dyn Trait>, dynamic dispatch of spec and exec methods, checked_add, monotone-prefix helper lemma, nonlinear overflow bound for qty * unit_cents |  | OK |
| M067 | Higher-order all-satisfy | closure parameters, f.requires / f.ensures, loop invariant restating closure preconditions, closure literal with contract |  | OK |
| M068 | Fold with a caller-supplied invariant | Ghost<spec_fn> parameter, quantified closure obligations with triggers, loop invariant re-stating requires, assert forall .. implies .. by in the client |  | OK |
| M069 | Compose a fee and a tax closure | returning impl Fn, move closures capturing closures, existential intermediate in ensures, nested-forall closure preconditions, loop invariants carrying closure facts |  | OK |
| M070 | Binary search with a comparator closure | closure over &T returning core::cmp::Ordering, Ghost<spec_fn> tie between closure and spec key, match on Ordering, overflow-safe midpoint |  | OK |
| M071 | Memoize a closure | closure stored in a struct field, (self.f)(x), struct invariant quantifying self.f.ensures, &mut self with old/final |  | OK |
| M072 | Mark-to-market with zip | std iterator adapter zip in a for loop, `*p.0 == qty@[it.index@]` / `*p.1 == px@[it.index@]`, prefix invariant via subrange, nonlinear overflow bound |  | OK |
| M073 | Drive a std iterator by hand | vstd::std_specs::iter::IteratorSpec, prophetic remaining(), obeys_prophetic_iter_laws, decrease()->Some_0 as termination measure, loop + match it.next(), `(*final(it))` in ensures |  | OK |
| M074 | A page-range iterator for for-loops | vstd::std_specs::iter::IteratorSpecImpl (obeys_prophetic_iter_laws, remaining, will_return_none, decrease, peek), user type in a std for loop, total next without requires |  | OK |

### 06_heap_data_structures

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M075 | Boxed linked list | enum with Box, recursive spec view, recursive exec fn with decreases self, unreached(), loop with a &List cursor + loop ensures + decreases cur.to_seq().len() |  | OK |
| M076 | Increment every node in place | &mut recursion through Option<Box<_>> (match l { Some(node) => .. &mut node.next }), old/final on a &mut list, decreases on the old view length, pointwise index-shift reasoning |  | OK |
| M077 | In-order traversal of a BST is sorted | two views of one Box tree (Set and Seq), induction on a tree in a proof fn with decreases t, choose witnesses for Seq::contains, &mut Vec accumulator across recursive exec calls |  | OK |
| M078 | BST rotation preserves order | nested by-value destructuring of Box fields, ghost copies of moved subtrees, assert forall over Set membership to re-establish bst, Seq concat associativity with =~= |  | OK |
| M079 | Binary heap push by sift-up | to_multiset with group_to_multiset_ensures, a weakened loop invariant ('heap except at k' plus the grandparent bridge clause), loop + break with a loop ensures, swap helper with a multiset contract |  | OK |
| M080 | Walk an arena-index linked list | index-as-pointer linked structure in a Vec, Ghost<Seq<usize>> logical order, a ghost position counter in the loop invariant (cur == order[pos], or NIL when pos == \|order\|), decreases \|order\| - pos, why a pointer walk terminates |  | OK |
| M081 | Three-node PPtr list | PPtr::new for nodes that contain pointers, following Option<PPtr<Node>> links (unwrap, then match pptr() with the right perm), take/put through an &mut permission, free after take, `let tracked mut` for an owned tracked parameter |  | OK |
| M082 | PPtr stack with a tracked permission map | Tracked<Map<nat, PointsTo>> field, self.perms.borrow_mut().tracked_insert / tracked_remove, ghost field update in proof { self.ptrs@ = .. }, assert forall over a #[trigger] wf_node(i) helper, Seq::new view with =~= |  | OK |
| M083 | Histogram in a HashMap | std HashMap view as a loop invariant over a prefix (v@.subrange(0, i)), get-or-default + insert, recursive count spec on drop_last with =~= on subrange push, Seq::contains witness reasoning (choose) |  | OK |
| M084 | Separate-chaining hash table | nested Vec<Vec<_>> with IndexMut (self.buckets[b].push(e), self.buckets[b].set(i, e)), home-bucket invariant used to conclude global absence from one bucket's scan, exists over two indices with triggers, frame reasoning for untouched buckets |  | OK |
| M085 | Open-addressing lookup with linear probing | wrap-around index computation (h + d) % cap with an overflow bound, invariant 'no earlier probe holds k', choose of a witness slot and its probe distance, contradiction by case split dk < d / dk > d, exists postcondition with a witness assert |  | OK |

### 07_ghost_and_tracked_resources

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M086 | Tracked permission token | tracked struct, Tracked<T>, Ghost<T>, let tracked, Tracked(&k) re-borrowing, Tracked(k) patterns |  | OK |
| M087 | Coins that cannot be forged or copied | module privacy for unforgeable tracked tokens, closed spec accessors, splitting/joining tracked values inside &mut fields (borrow_mut), exec/ghost consistency invariant |  | OK |
| M088 | Lazy initialization with an uninit permission | pcell_maybe_uninit::{PCell, PointsTo}, is_init/is_uninit, put/take/borrow, exec flag mirrored to permission state |  | OK |
| M089 | DMA buffer handoff | Tracked<Option<PointsTo>> field, tracked_take / Some(p) moves, ownership transfer to a device model, Ghost bookkeeping field |  | OK |
| M090 | Slot arena with per-slot permissions | Vec<PCell> + tracked Map of permissions, tracked_remove/put/tracked_insert round trip, Map::new(dom, f) view, =~= on views |  | OK |
| M091 | Carve a raw region into pages | vstd::raw_ptr::PointsToRaw split/join, vstd::set_lib::set_int_range, recursive proof fn returning tracked values, tracked Seq (tracked_empty/tracked_push/tracked_pop), decreases |  | OK |
| M092 | Device bring-up typestate with a ghost variable | vstd::resource::ghost_var::{GhostVarAuth, GhostVar}, agree/update through a Tracked field, wf ties exec registers to the auth, typestate |  | OK |
| M093 | Per-key ownership of a table | GhostMapAuth/GhostPointsTo/GhostSubmap::split_points_to, update with auth, key in-bounds via agree, frame reasoning |  | OK |
| M094 | Name registry with duplicable receipts | persistent (duplicable) ghost fragments: persist/duplicate/agree, linear scan with invariant, receipts that prove presence |  | OK |
| M095 | Recycled IDs stay unique | vstd::resource::set::{GhostSetAuth, GhostSingleton}, insert/delete_singleton/agree/disjoint, free-list invariant, Option result |  | OK |
| M096 | Fractional read shares of a config | FracGhost split_to/combine/agree/update inside a Tracked field, spec real fractions, full permission needed for update, exec field mirrored by a fractional ghost |  | OK |
| M097 | Semaphore permits as a resource algebra | vstd::resource::pcm::{PCM, Resource}, algebra::ResourceAlgebra, Resource extract/split/join/validate/validate_2, loc ids |  | OK |
| M098 | Design a write-once register algebra | defining op/valid/unit, ResourceAlgebra/PCM laws, frame-preserving update, idempotent (duplicable) elements, validate_2 |  | OK |

### 08_concurrency

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M099 | Linearizable transfer under one big lock | RwLock acquire_write/release_write, tracked value inside the lock, GhostVar agree/update, overflow bound from the lock predicate |  | OK |
| M100 | Fork two half-sums | Vec::split_off spec, ghost snapshot before a move, closure ensures over moved data, JoinHandle::predicate in a fn postcondition |  | OK |
| M101 | Striped ID allocator on a raw atomic | vstd::atomic::{PAtomicU64, PermissionU64}, vstd::invariant::{AtomicInvariant, InvariantPredicate}, open_atomic_invariant!, Arc + spawn |  | OK |
| M102 | Two threads, one counter, ghost contributions | Owicki-Gries auxiliary (contribution) variables, GhostVar agree/update inside atomic_with_ghost!, fetch_add, Tracked closure results through join |  | OK |
| M103 | High-water mark with lower-bound tokens | custom PCM Resource (update, split, validate_2), atomic_with_ghost! fetch_max with update prev -> next, monotone ghost state |  | OK |
| M104 | Reference-count ghost algebra | vstd::resource::algebra::ResourceAlgebra + pcm::PCM impl, Resource::update/split/join/validate_2, auth-fragment counting |  | OK |
| M105 | Peterson's algorithm: find the invariant | spec transition system, inductive strengthening, Seq update, #[trigger] on s.pc[i] |  | OK |
| M106 | Reader-writer lock on one atomic word | counting invariant, recursive count spec, induction lemmas about Seq::update, spec model |  | OK |
| M107 | Sense-reversing barrier: nobody leaves early | episode ghost counter, counting over local senses, Seq::update count lemma, spec model |  | OK |
| M108 | ABA: a bad interleaving as a proof | existential witness for a trace, explicit Map/Seq states, step-by-step assert, counterexample as a theorem |  | OK |
| M286 | Two-phase commit is atomic | message-set network, Step enum, frozen inductive invariant, from a set's size to its members (vstd::set_lib::lemma_subset_equality), assert forall .. implies .. by, trace induction | R43 | OK |
| M287 | OR-set: a concurrent add wins | CRDT as a spec transition system, nested Seq/struct/Set updates, Set::filter and union, freshness invariant, induction that starts in the middle of a trace, exists witness inside a set | R44 | OK |
| M288 | Seqlock: accepted reads are published, and why the even check matters | ghost log of results, carrying the witness of Seq::contains across a push (choose, then assert at the same index), trace induction, counterexample trace as an exists proof | R58 | OK |

### 09_graphs_and_dynamic_programming

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M109 | Adjacency lists from an edge list | nested mutation g[u].push(v), vec of empty rows built by push, drop_last =~= unfolding of a recursive spec, per-row forall invariant |  | OK |
| M110 | In-degree of every vertex | nested loops over ragged rows, two nested recursive count specs, per-bucket invariant with one bucket changing, overflow bound by lemma |  | OK |
| M111 | Check a topological order | position array vec![n; n] with n as the 'not yet seen' sentinel, duplicate and coverage detection, double loop over all edges, <==> with explicit counterexample witnesses on each false branch |  | OK |
| M112 | Expand one BFS frontier | &mut Vec<bool> marked set, nested loop frontier x ragged row, exists-witness invariant (index pair), no_duplicates of a pushed Vec via 'every entry already marked' |  | OK |
| M113 | Quick-find union | relabelling loop with &mut Vec, saving id[a]/id[b] before the loop, two-variable forall postcondition over old/final |  | OK |
| M114 | Count paths in a DAG, bottom-up | table filled in decreasing u (reverse topological order), inner fold over an adjacency list matching a mutually recursive spec, mod arithmetic keeping u64 sums < 2P |  | OK |
| M115 | Longest path in a DAG, memoized | top-down recursive exec fn with decreases g.len() - u, &mut memo threaded through recursion, memo-soundness invariant, bound lemma lp(u) <= n - u for the + 1 |  | OK |
| M116 | Minimum number of coins | 1D table with INF sentinel mirroring an Option-valued spec, inner min over coins, bound invariant dp[c] != INF ==> dp[c] <= c |  | OK |
| M117 | Maximum subarray sum (Kadane) | DP proved against the real optimum (exists witness + forall bound) rather than a recurrence, ghost witness indices, suffix-sum lemma sum(i..k+1) == sum(i..k) + a[k], i64 bound lemma |  | OK |
| M118 | Subset-sum table | 2D table built by pushing completed rows, nested-view invariant t@[k]@[s], row construction reading the previous row by index |  | OK |
| M119 | Longest palindromic subsequence (interval DP) | interval DP iterated by length, rows indexed by length with row len of size n - len + 1, dependency two rows back, index arithmetic i + len - 1 with usize |  | OK |
| M120 | All-pairs shortest paths (Floyd-Warshall) | three-index recurrence, matrix of rows rebuilt per round (rolling 2D table), INF-aware saturating min-plus step, triple-nested invariants over deep_view |  | OK |

### 10_bits_bytes_encodings

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M121 | Register bit fields | variable-width masks, bit_vector with several requires, add/sub inside bit_vector, underflow of (1 << w) - 1 |  | OK |
| M122 | Bitmap over words | word/offset split i / 64 and i % 64, Vec::set, assert forall over a Seq::new view, =~=, bit_vector per word |  | OK |
| M123 | Bits to number | Vec<bool>, Horner loop, pow2 bound invariant, by (compute) for 2^64, overflow |  | OK |
| M124 | Byte histogram | vec![0; 256], bytes as indices, per-bucket invariant, Vec::set, overflow bound h[b] <= i |  | OK |
| M125 | Little-endian n-byte codec | variable-width byte loop, exact `as u8` cast after % 256 or & 0xFF, value spec over Seq with front recursion, inductive bound lemma le_val(s) < pow256(s.len()) for decode overflow, nonlinear weight invariant |  | OK |
| M126 | Marshal an array of records | big-endian field layout, enum tag decode with rejection, loop over a flat buffer with 7*i offsets, ghost flatten invariant ser_all(out@) == s@.subrange(0, 7i), subrange concatenation with =~=, exists witness for rejection |  | OK |
| M127 | LEB128 encode | loop invariant out@ + leb(rest) == leb(x), Seq associativity, bit_vector (or arithmetic) for the 7-bit group and continuation bit, inductive length-bound lemma |  | OK |
| M128 | Base64 group codec | 24-bit packing, sextet split by bit_vector or div_mod lemmas, alphabet map and its inverse by range cases, Option decoder with exact rejection |  | OK |
| M129 | Run-length encoding | variable-length codec with a ghost decode invariant, pending-run state, Seq::new repeat, =~= on concatenations, u8 counter cap at 255 |  | OK |
| M130 | Adler-32 | mod congruence lemmas (vstd::arithmetic::div_mod::lemma_add_mod_noop), invariants on reduced state a == sum_a(prefix) % 65521, u32 bounds, packing (b << 16) \| a by bit_vector or * 65536 + |  | OK |
| M131 | CRC-32, bit by bit | nested loop invariants, front-peeled remaining-work invariant crc_bits(cur, 8 - k) == crc_byte(c, b), drop_last prefix invariant, by (compute) on a frozen standard check value |  | OK |

### 11_hardware_arithmetic_and_isa_models

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M132 | Ripple-carry adder at any width | induction over Seq<bool> via drop_first; pow2 unfolding; spec tuples; drop_first of a pushed-front result (=~=) |  | OK |
| M133 | Group generate and propagate | induction on Seq with concatenation; (a1 + a2).drop_first() =~= a1.drop_first() + a2; carry-lookahead algebra (block carry-out = G \| P*cin, block merge) |  | OK |
| M134 | Bit-serial adder as a clocked circuit | the cycle-function model run(s, k) and its unfolding lemma run(s, k+1) == cycle(run(s, k)); induction over cycles; a bit_vector step lemma with a variable shift, widened to u64; the mask/mod bridge |  | OK |
| M135 | Carry-save accumulation | 3:2 compressor identity by bit_vector (widened to u64); modular sum invariant with vstd lemma_add_mod_noop; exec loop refining a spec fold (invariant (s, c) == csa_fold(v@.subrange(0, i))) |  | OK |
| M136 | Shift-and-add multiplier | nonlinear invariant acc + mcand * mplier == a * b (by (nonlinear_arith)); bit_vector bridges x & 1 == x % 2, x >> 1 == x / 2, x << 1 == 2x; exec loop invariant st == run(init, i); u64 overflow bounds |  | OK |
| M137 | Booth radix-2 signed multiplier | Booth recoding (digits -1, 0, +1) as a telescoping sum; invariant acc == signed(x) * (lo_i(y) - b2n(prev) * 2^i) with lo_i(y) = y % pow2(i); signed(y) == lo_32(y) - y_31 * 2^32; pow2 lemmas; nonlinear_arith |  | OK |
| M138 | Restoring divider | invariant q*d + r == n >> (32 - i) with r < d (and the separate d == 0 shape); bit_vector fact n >> (k-1) == 2*(n >> k) + ((n >> (k-1)) & 1) (probed); vstd lemma_fundamental_div_mod_converse; bound q < 2^i |  | OK |
| M139 | Arithmetic shift right is floor division | case split on the sign bit; bit_vector facts x < 2^31 ==> sra == x >> k and x >= 2^31 ==> sra == !((!x) >> k) (both probed); !x == 2^32 - 1 - x; lemma_u32_shr_is_div; floor of a negative quotient via lemma_fundamental_div_mod_converse |  | OK |
| M140 | NZCV flags and condition codes | signed() bridging by case split on sign bits; bit_vector facts for the V formula; enum match over condition codes; Ghost parameters |  | OK |
| M141 | RISC-V B- and J-type immediates | multi-field bit_vector facts with requires (the B-type scramble round trip is probed); bridging bit fields to int weights; signed() |  | OK |
| M142 | RV32M DIV and REM corner cases | sign/magnitude reduction to u32 / and % (or exec i32 / with the overflow case excluded); truncation vs floor; signed() and wrap() bridging through negation by wrapping_sub; case analysis over the ISA's corner-case table |  | OK |
| M143 | RV32I ALU step with x0 hardwired | #[verifier::type_invariant] + use_type_invariant on a fixed-array register file; SLT by casts or sign-flip bridged with bit_vector; shift-amount masking (b & 31 < 32 needs a bv fact); match over an instruction enum |  | OK |
| M144 | Little-endian loads and stores with traps | byte assembly by shift/or bridged to the int spec (bit_vector on u32); Seq update frame reasoning; Result return for precise traps; alignment via % 4; overflow-safe range checks |  | OK |

### 12_kernel_memory_management

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M145 | Translate a virtual address | bit_vector index bridge, u64->usize indexing bounded by wf, Option, effective-permission AND across levels |  | OK |
| M146 | Write-protect 512 GiB with one bit | bit clear e & !2, field preservation by bit_vector, x86 AND semantics of RW across levels, frame reasoning for a non-leaf write |  | OK |
| M147 | Map a page into an existing PT | make_pte, one-word Vec::set, same-page lemma by bit_vector, IMap =~= with assert forall + #[trigger] |  | OK |
| M148 | Split a 2 MiB page | push loop with a per-entry table invariant, bit_vector on (h & !0x80) \| (i << 12) under the 2 MiB alignment requires, offset split arithmetic |  | OK |
| M149 | W^X hardening pass | for loop with Vec::set, old(t) in invariants with #[trigger], per-entry bit_vector, case split; effective-permission reasoning |  | OK |
| M150 | Share the kernel half | 512-iteration loop with a two-range invariant, writes into a fresh frame are invisible to existing walks, upper half <-> l4i >= 256 (bit_vector or div), Ghost lvl |  | OK |
| M151 | Find an unmapped area | sorted-interval invariant, 'no valid start below cur' invariant, interval overlap reasoning, overflow-safe a + n |  | OK |
| M152 | Usable frames from the E820 map | nested loops with exists/forall invariants, interval containment vs intersection, multiplication-by-4096 overflow bound, ghost witness |  | OK |
| M153 | Bitmap frame allocator | word-scan loop with an 'earlier words full' invariant, (!w).trailing_zeros(), set/clear-bit bit_vector lemmas with a variable shift, the all-ones lemma via forall in a bit_vector requires |  | OK |
| M154 | Buddy and parent of a block | vstd::bits::lemma_u64_shl_is_mul + lemma_u64_pow2_no_overflow (shift <-> pow2), lemma_u64_low_bits_mask_is_mod (mask <-> mod), bit_vector with variable shifts and sub()/add() |  | OK |
| M155 | Slab on one page | wf with Seq::no_duplicates + ghost Set, push loop in new, Vec pop/push with ghost updates, by (nonlinear_arith) for slot*size bounds and range disjointness |  | OK |
| M156 | Frame reference counts | recursive count spec on Seq, inductive helper lemmas for count over push and remove and count == 0 <==> !contains, overflow check, Vec::set |  | OK |

### 13_storage_engines

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M157 | Read a record through the slot directory | le16 decode in usize, instantiating a wf forall with a trigger assert, a byte copy loop with a subrange invariant, index-bound reasoning from wf |  | OK |
| M158 | Insert a record into a slotted page | le16 encode (write_u16 shape), a copy loop writing below free_end, frame reasoning that old records lie at or above free_end, restating wf with the new free_end |  | OK |
| M159 | Index range scan returns the table-scan rows | lower-bound binary search on key, a recursive filter spec, a lemma that scan distributes over concatenation (induction on Seq), lemmas that a sorted prefix below lo and a suffix at or above hi contribute nothing, a scan-membership lemma joined to consistency |  | OK |
| M160 | Keep a secondary index consistent on delete | two &mut Vec parameters, finding the (key, rid) entry by search with an exists witness from consistency, the Vec::remove spec, <==> over pairs, strict sortedness preserved by removal |  | OK |
| M161 | Search a two-level B+-tree of fan-out 3 | routing over seps (the route3 convention), scan of one leaf, proof that the other leaves cannot hold k (bounds from wf), nested Vec views, exists witness for Some |  | OK |
| M162 | Point lookup across LSM levels | outer loop over levels with invariant lsm_get(levels, k, 0) == lsm_get(levels, k, i), an inner binary search returning Option<index> with a not-found exclusion, the Entry match, unfolding a recursive spec indexed from the front |  | OK |
| M163 | Bloom filter has no false negatives | by (bit_vector) set-bit and keep-other-bits lemmas, Ghost<Set> field (finite Set), assert forall .. implies .. by to maintain wf across a Vec::set, word/bit index split i/64 and i%64 |  | OK |
| M164 | Directory doubling in extendible hashing | by (bit_vector) mask lemma with variable shifts and as u32 casts, a copy loop building dir + dir, assert forall over all u32 hashes calling the lemma |  | OK |
| M165 | Flush dirty frames, then a crash loses nothing | a loop over frames writing back dirty ones, an invariant relating the processed prefix to the logical view, distinct-pid reasoning so one write-back does not disturb another resident page, a recursive overlay spec |  | OK |
| M166 | Redo replay with the pageLSN test | a loop over the log with invariant pages@ == redo_spec(old, log@.subrange(0, i)), subrange/drop_last =~= unfolding, conditional Vec::set of a tuple, the pageLSN skip |  | OK |

### 14_packet_processing_and_networking

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M167 | Internet checksum of a buffer | step-2 while loop with decreases, recursive spec over a word count, odd-length case, u16 `!` related to `0xFFFF - x` by bit_vector |  | OK |
| M168 | Why the checksum verifies | induction on Seq via drop_last, % by a literal constant, assert forall for the all-zero case, Seq::update vs drop_last, combining lemmas into a theorem |  | OK |
| M169 | Ethernet/IPv4/UDP flow key | Option of a struct, variable offsets (VLAN tag, IHL options skipped), bounds checks ordered before reads, field extraction (IHL nibble, MF bit, 13-bit offset, 12-bit VID) with masks bridged by bit_vector or written as / and %, be16/be32 |  | OK |
| M170 | TCP options are well formed | recursive spec on a suffix (subrange), cursor loop that jumps by a data-dependent length, invariant `wf_opts(o@) == wf_opts(o@.subrange(i, n))`, decreases |  | OK |
| M171 | QUIC variable-length integer | two-bit length prefix via bit_vector (`b >> 6`, `b & 0x3F`) or / %, loop accumulating `v*256 + byte` with a pow2 bound invariant, Option<tuple> in ensures, overflow |  | OK |
| M172 | Segment acceptability and trim | wrapping_sub in two directions, mod-2^32 forall spec with #[trigger], tuple return, case split per RFC table, min via if |  | OK |
| M173 | First-match packet filter | Seq of structs in spec, Option field wildcard, exists/forall first-index spec, loop invariant 'no earlier rule matched', early return with witness |  | OK |
| M174 | Longest-prefix match | vstd::bits::lemma_u32_shr_is_div and pow2 (exec `>>` vs spec division), len == 0 special case (no shift by 32), argmax-with-tie-break loop invariant over a filtered set, Option<usize> |  | OK |
| M175 | Removing a shadowed rule | induction over Seq with drop_first, Seq::remove index shifting (=~=), semantic equivalence lifted by assert forall, helper lemmas (covers ==> (matches b ==> matches a); removing a rule that does not match p preserves eval at p) |  | OK |
| M176 | Learning switch never reflects | table well-formedness predicate (distinct keys), lookup spec over a Vec of pairs, find-then-set-or-push, Seq::update lemma under distinct keys, enum result with case spec |  | OK |
| M177 | Deficit round robin turn | conservation invariant with a recursive subrange sum, 'next packet does not fit' exit condition, overflow bound from deficit < maxp <= quantum, ghost parameter |  | OK |
| M178 | Conntrack admits replies only after a handshake | trace induction with take/drop_last, strengthened invariant relating state to a seen-prefix predicate, existential witnesses carried through induction |  | OK |

### 15_security_sandboxing_crypto_arithmetic

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M179 | Constant-time conditional swap | wrapping_sub mask from a bit, XOR-swap under a mask with bit_vector, &mut arrays with old/final and =~=, syntactic constant-time discipline |  | OK |
| M180 | Constant-time compare, specified by its trace | secret types behind module privacy, ghost leakage log, OR-of-XOR accumulator invariant with bit_vector, subrange equality invariant, =~= on logs |  | OK |
| M181 | Oblivious table lookup | secret index type (memory access pattern as leakage), mask-and-OR accumulation, loop invariant with a case split on idx@ < i, bit_vector select facts (MAX & x == x, 0 & x == 0, x \| 0 == x) |  | OK |
| M182 | Field subtraction with bias and weak reduction | u64 underflow avoidance with bias constants, u64 bit_vector split lemma (>> and & as / and %), carry chain, linear val with inline literal weights, lemma_mod_multiples_vanish with a variable multiple |  | OK |
| M183 | X25519 scalar clamping | &mut [u8; 32] with a@, recursive LE value spec, two induction lemmas (le < 256^len; le split at the last byte), by (compute) for 256^31, bit_vector for the byte masks |  | OK |
| M184 | Heartbeat echo that trusts no length field | attacker length field vs actual record length, overflow-safe check (n > rec.len() - 19 after rec.len() >= 19), copy loop with a subrange invariant, Seq concatenation and Seq::new with =~= |  | OK |
| M185 | Canonical DER length | bounds checks on an attacker-controlled offset, case analysis on the first byte, completeness proof by assert forall over n, Seq subrange equality |  | OK |
| M186 | RESOLVE_BENEATH path normalisation | Vec<Vec<u8>> stack with push(clone)/pop and deep_view, exec component classification (== on Vec<u8>), fold invariant on take(i), lemma linking the fold to the declarative depth condition |  | OK |
| M187 | Resolve a byte path inside the root | byte scan with a partial-component buffer, invariant relating split(path.take(i)) to (stack, current), clamped '..', root-prefix (never-escapes) lemma |  | OK |
| M188 | Landlock rule check | nested loops (rules × components) with an exec component-prefix check, OR-accumulator invariant over a fold, bitmask subset test, Vec of structs holding Vec<Vec<u8>> |  | OK |
| M189 | Landlock policies only restrict | induction over rule sequences, Seq prefix transitivity via =~= on subranges, bit_vector OR-monotonicity and base case, insert-at-index reasoning |  | OK |
| M190 | Capsicum rights only shrink | #[verifier::type_invariant], use_type_invariant, Ghost field, bit_vector subset preservation, &mut self with final |  | OK |

### 16_ml_llm_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M191 | Paged KV slot address | vstd div_mod lemmas, by (nonlinear_arith) with requires, no_duplicates as injectivity, u32/u64/int index casts |  | OK |
| M192 | KV block pool | Ghost<Set<nat>> field, explicit struct invariant with &mut self, Seq::no_duplicates, set cardinality |  | OK |
| M193 | Rolling-buffer KV cache | % indexing with a variable window, ghost history Seq, assert forall over the window, div_mod + nonlinear_arith distinctness lemma |  | OK |
| M194 | Packed varlen position ids | nested loop over segments, exists with explicit witness and trigger, uniqueness from strict monotonicity, nat subtraction |  | OK |
| M195 | FCFS admission under token and block budgets | two recursive sum specs over Seq, maximality postcondition, u64 accumulators with an overflow-bound lemma, reuse of blocks() |  | OK |
| M196 | One BPE merge pass | recursive spec on subranges, loop invariant 'out + apply(rest) == apply(all)', vstd::seq_lib::lemma_flatten_concat, induction following the spec's recursion |  | OK |
| M197 | Symmetric int8 quantization | signed exec division truncates toward zero, rounding by an offset, lemma_fundamental_div_mod, nonlinear_arith, clamp before a narrowing cast |  | OK |
| M198 | Top-k token selection | Vec<bool> 'taken' mask, nested loops, separation invariant 'selected >= unselected', no_duplicates, Seq::contains |  | OK |
| M199 | Nucleus (top-p) cutoff | fixed-point threshold by cross-multiplication, minimality postcondition, nonlinear overflow bound on den * sum, two-pass loop (total, then scan) |  | OK |
| M200 | Grammar-constrained greedy step | masked argmax with Option, flat 2-D indexing with variable stride (nonlinear bound), Option<(usize, u32)> tuple return with matches |  | OK |
| M201 | Greedy speculative decoding round | spec_fn ghost parameter as an abstract model, recursive spec over a growing context, induction lemma relating a draft prefix to the greedy rollout, Seq push/subrange |  | OK |
| M202 | MoE expert capacity slots | per-expert counter Vec (vec![0; ne]), count spec over prefixes, count-monotonicity induction, drop sentinel |  | OK |
| M203 | Group-wise absmax int8 quantization | absmax spec over a group, ceiling division plus the 'scale covers absmax' lemma, nested loops with index 32g + j, reuse of the rounding helper, nonlinear_arith |  | OK |

### 17_memory_hierarchy

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M204 | Tag, index, offset round trip | vstd::bits lemma_u64_shr_is_div / lemma_u64_low_bits_mask_is_mod / lemma_u64_shl_is_mul / lemma_u64_pow2_no_overflow, pow2 from vstd::arithmetic::power2, lemma_pow2_adds, lemma_breakdown / lemma_fundamental_div_mod |  | OK |
| M205 | HBM address map with XOR channel hashing | struct-valued spec fns, by (bit_vector) with struct fields unpacked into locals, (x + y) as u64 inside bit_vector, two-sided bijection |  | OK |
| M206 | LRU recency list in a Vec | Vec::insert/remove/pop, Seq::remove/no_duplicates, search loop with not-found ==> absent, struct well_formed with &mut self + final(self) |  | OK |
| M207 | Write-back direct-mapped cache refines memory | abstract view spec fn over parallel Vecs, refinement ensures, struct invariant with a cross-structure clause, =~= on Seq::new |  | OK |
| M208 | Inclusive L2 with back-invalidation | cross-level inclusion invariant over two Vecs, Option match, frame conditions with forall, slot-index arithmetic 2s/2s+1 |  | OK |
| M209 | MSHR file merges misses | Map view built from parallel Vecs, distinctness invariant, enum result tied to frozen cases, Vec::remove with index shifting |  | OK |
| M210 | Store buffer forwarding | recursive spec over a Seq of tuples, induction lemma for apply on a pushed store, backward scan with a 'no younger match' invariant, Vec::remove(0) |  | OK |
| M211 | MSI snooping on a shared bus | loop over a Vec of states with a per-index invariant, ghost value as data-value invariant, Vec::set, struct invariant across two Vecs |  | OK |
| M212 | SECDED Hamming(8,4) | learner-written spec fn bodies under frozen theorems, enum results, by (bit_vector) over unfolded spec fns, u8 shifts and XOR |  | OK |
| M213 | DRAM bank timing checker | Ghost<Seq<(Cmd, u64)>> log, recursive 'most recent' spec fns returning Option, invariant equating cached fields with spec fns of the log, iff-style result spec |  | OK |
| M214 | tRRD and tFAW with a ring of four | ring buffer indexed (head + k) % 4 tied to the tail of a ghost Seq, constant-modulus index reasoning, iff result |  | OK |
| M215 | Round-robin refresh meets tREFW | ghost per-bin timestamps, modular round-robin invariant with constant multiples, deadline (safety) bound instead of liveness |  | OK |
| M216 | FR-FCFS with a row-hit cap | recursive first-match spec + search loop with forall/exists ensures, induction over an event trace, fairness as a frozen counting spec fn |  | OK |

### 18_rdma_and_interconnects

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M217 | One-sided WRITE stays in its region | Vec::set copy loop, frame invariants (bytes before/after unchanged), =~= on subrange concatenation, overflow-safe bounds, enum status |  | OK |
| M218 | R_Key decode and stale-key rejection | by (bit_vector) for >>/& vs / and %, u8 wrapping_add paired with a ghost nat generation, flag bits (ibverbs values), struct wf maintained by &mut self |  | OK |
| M219 | End-to-end credits from lossy ACKs | #[verifier::type_invariant], use_type_invariant, Ghost fields and Ghost params, closed spec accessors, max over stale messages |  | OK |
| M220 | QP states and flush on error | enum state machine with match on enum pairs, iff-specified transitions, Seq::map_values with a struct closure, building a Vec in a loop to an exact Seq equality, struct wf |  | OK |
| M221 | Selective signaling never stalls the send queue | ghost Set of signaled indices, learner-strengthened invariant (safe() alone is not inductive), exists witness in a struct invariant, iff-specified forced signaling |  | OK |
| M222 | Poll a CQ by its owner bit | bit_vector index split (ci & 7, (ci >> 3) & 1), wrapping u32 consumer index vs a ghost nat, quantified ring-content invariant, Seq push in a ghost history |  | OK |
| M223 | Segment a WRITE into MTU packets | loop pushing Copy structs with a running offset, PSN increment by mask (bit_vector), shape invariants over Seq<Pkt> with exact opcode placement |  | OK |
| M224 | Cumulative ACK with 24-bit PSNs | ghost unbounded mirror of a truncated counter, wrapping_sub + mask bridged by bit_vector, lemma_mod_multiples_vanish, assert forall for uniqueness in the window |  | OK |
| M225 | Masked fetch-and-add on 16-bit fields | by (bit_vector) per lane with requires, spec wrapping add, assert forall over a finite lane index, &mut u64 |  | OK |
| M226 | Data before flag on one RC queue pair | recursive spec over a Seq prefix, induction with a strengthened statement (k even/odd), Map::insert, =~= on take/drop_last |  | OK |
| M227 | Header-only version check tears | exists by explicit witness trace, reveal_with_fuel or by (compute) on a concrete run, choose/case split to refute consistency |  | OK |
| M228 | XY routing on a 4x4 mesh | two loops pushing structs, path-shape invariants over Seq, monotone-rank invariant, signed/unsigned index care |  | OK |

### 19_gpu_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M229 | Each element owned by exactly one thread | exists with witnesses i / bd and i % bd, vstd div_mod lemmas, nonlinear_arith, #[trigger] on the gid term |  | OK |
| M230 | vectorAdd launch writes each output once | frozen write-counting buffer, two-level loop invariants with #![trigger] multi-triggers, masked tail, overflow of blk*128 + t |  | OK |
| M231 | Grid-stride loop visits its residue class | loop with a variable step, % by a variable (vstd div_mod lemmas), completeness invariant with Seq::contains, overflow-safe stepping |  | OK |
| M232 | Masked 2D tile load stays in bounds | 2D row-major flattening with a variable row stride, nonlinear in-bounds proof (r*k + c < m*k), mask conjunction, nested loops |  | OK |
| M233 | int8 dot product never overflows int32 | i8 -> i32 casts, nonlinear product bound before the multiply, accumulator invariant \|acc\| <= i*16129, induction on a constant Seq::new for the witness |  | OK |
| M234 | Split-K partials add up to the full dot | range-split induction (dot(lo, hi) == dot(lo, mid) + dot(mid, hi)), min clamping, ceil-div cover lemma via lemma_fundamental_div_mod + nonlinear_arith, induction on the slice count |  | OK |
| M235 | Bank-conflict checker with broadcast | <==> result spec, per-bank table (Vec<bool> used + Vec<u32> first word) with an exists-based invariant, early return with a witness pair |  | OK |
| M236 | Odd strides are conflict-free | vstd lemma_add_mod_noop / lemma_mul_mod_noop_right to reduce mod 32, int -> u32 bridge for by (bit_vector), even witness via lemma_mod_multiples_basic |  | OK |
| M237 | XOR-swizzled shared-memory tile | by (bit_vector) for the XOR facts, bridging % 8 and & 7, combining bit facts with linear int arithmetic |  | OK |
| M238 | Store the mma accumulator fragment | lane-major loop invariant stated through the inverse layout, frozen write counter, Vec<Vec<i32>> indexing (probed r08) |  | OK |
| M239 | Warp shuffle-down reduction | =~= on subranges, induction over powers of two (o in {1,2,4,8,16} as a disjunction), recursion on o / 2 |  | OK |

### 20_trading_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M240 | Bounds-checked ITCH Add Order decode | slice bounds checks without usize overflow, u32 big-endian assembly (constant multiplication or bit_vector), Option of a struct, subrange indexing (buf@.subrange(off, ..)[k] == buf@[off + k]) |  | OK |
| M241 | Encode/decode identity for Add Order | bit_vector round trip in both directions (shift-extracted bytes vs arithmetic assembly), =~= on Seq<u8>, Vec push loop or 14 pushes, proof fns about frozen spec fns |  | OK |
| M242 | A/B feed arbitration with immediate gap declaration | ghost Set fields updated in proof blocks, vstd::set_lib::set_int_range, assert forall .. implies .. by with choose witnesses on Seq::contains, &mut self struct with a frozen wf |  | OK |
| M243 | Round a limit price to ticks, by side | exec / and % with a variable divisor, lemma_fundamental_div_mod, lemma_mod_bound, nonlinear_arith for (t+1)*tick, overflow-safe round-up |  | OK |
| M244 | Fat-finger gate: size, price band, notional | Result with an error enum, spec absolute distance, nonlinear_arith proofs that each product fits in u64, matching exec machine arithmetic to an int spec |  | OK |
| M245 | Worst-case exposure reserve | #[verifier::type_invariant], use_type_invariant(&*self), pub closed spec observers, &mut self, mixed i64/u64 arithmetic via i128 widening |  | OK |
| M246 | Microprice lies between bid and ask | u128 accumulation (the numerator reaches about 2^65), nonlinear_arith, lemma_div_is_ordered, lemma_div_multiples_vanish, a narrowing cast proved to fit |  | OK |
| M247 | Fee accrual with remainder carry | accumulator invariant (charged * 10_000 + carry == exact, carry < 10_000), recursive sum specs with drop_last, division by a literal (automatic) vs bps*notional (nonlinear), u128 accumulators |  | OK |
| M248 | Fill against one price level, time priority | loop producing two Vecs, recursive sum spec + push/subrange lemma, min, case split on a partial vs full last fill |  | OK |
| M249 | Price ladder with a cached best bid | Vec::set, an Option<usize> cache, a downward rescan loop with an invariant, struct wf, usize/int index arithmetic |  | OK |

### 21_kernel_services

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M250 | copy_from_user with faults | loop with early break on fault, Option from the frozen getter, overflow-safe access_ok reuse, two-component tuple result |  | OK |
| M251 | strncpy_from_user | three-way outcome spec, exists witness for the EFAULT case, scan loop with a nonzero-prefix invariant, u64 address arithmetic without overflow |  | OK |
| M252 | mmap argument validation | Result with frozen error precedence, by (bit_vector) bridging the mask round-up `(len + 4095) & !4095` to the int ceiling, overflow-safe round-up and range check |  | OK |
| M253 | F_DUPFD: lowest free descriptor | search loop with an 'all occupied before i' invariant, &mut Vec with old/final, errno precedence, not-found ==> none free |  | OK |
| M254 | preempt_count across nested interrupts | by (bit_vector) field lemmas with requires, recursive balance spec over Seq<bool>, loop invariant carrying the field equalities |  | OK |
| M255 | APIC in-service priority stack | Vec push/pop with a pairwise forall predicate, by (bit_vector) for 2 <= v >> 4 <= 15, induction lemma (class(s[i]) >= i + 2) |  | OK |
| M256 | O(1) scheduler priority bitmap | trailing_zeros spec, by (bit_vector) set/clear-bit lemmas with forall, nested Vec mutation (qs[p].push, remove(0)), struct well_formed predicate |  | OK |
| M257 | Consuming an adversarial avail ring | u16 wrapping_sub/wrapping_add, % 8 slot indexing, Ghost nat counter linked to a free-running u16 index, validation loop, Result |  | OK |
| M258 | virtio descriptor chain validation | recursive spec over an index function, bounded loop (loop detection by counting to QSZ), overflow-safe range check, phase flag (seen_write) in the invariant |  | OK |
| M259 | IOMMU: DMA reaches only mapped pages | page arithmetic with / and % (vstd div_mod lemmas), loop over pages with an all-checked invariant, by (bit_vector) on perm bits, a witness byte for the reject direction |  | OK |
| M260 | ELF PT_LOAD header checks | overflow-safe sums and rounding, % congruence, pairwise property from adjacent checks (transitivity), flag bits |  | OK |
| M261 | KVM memslot insertion and gfn -> hva | overflow-safe validation of untrusted u64 fields (npages*4096 bounded before multiplying), overlap-check loop whose invariant extends a pairwise predicate to a push, linear search with exists witness and not-found invariant, &mut Vec |  | OK |

### 22_robot_control_software

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M262 | Differential-drive odometry from wrapping encoders | telescoping-sum loop invariant over ghost sequences, per-step wrapping delta (as in encoder_tick_delta), i64 accumulator bound stated in the invariant |  | OK |
| M263 | Emergency-stop latch over an input trace | exec latch state related to a declarative exists/forall trace spec, choose to extract the trip index, loop invariant `latched <==> tripped_since_reset(ins@, j - 1)` |  | OK |
| M264 | Fixed-point PI controller over a trace: saturation, slew and anti-windup | struct wf with &mut self, nonlinear bounds for runtime-gain products, truncating division matched to tdiv, recursive state spec tied to a loop invariant |  | OK |
| M265 | Joint position, velocity and acceleration limiter | Vec loop with a per-index forall invariant, exists witness for the infeasible joint, three-way interval intersection, Option<Vec> |  | OK |
| M266 | Braking-distance shield for a static obstacle | exec forward simulation of the braking trajectory (a loop computing stop_dist), recursive spec unrolling in a loop invariant, nonlinear bound stop_dist(v) <= v*v for overflow |  | OK |
| M267 | LD06 LiDAR packet into LaserScan bins | LE u16 decoding from a slice, seam-wrapping modular angle, in-place Vec::set fold against a per-bin spec, frame property for untouched bins |  | OK |
| M268 | ROS 2 KEEP_LAST(depth) queue with a lost-message count | struct with Ghost fields as a delivery ledger, wrap-around indices without %, Seq::new view, =~= against a subrange of the ghost history, a counter tied to ghost indices |  | OK |
| M269 | World point to voxel index with floor semantics | exec signed `/` truncation vs spec floor, vstd lemma_fundamental_div_mod(_converse), 3-D linearization with nonlinear bounds, decoding by div/mod by NX and NX*NY |  | OK |
| M270 | Bresenham raytrace picks the nearest cells | loop invariant on an incremental error term, staged nonlinear association/distribution facts, i64 error variable |  | OK |
| M271 | Grid robot executes motion primitives without entering an obstacle | usize underflow at x = 0 heading West, flat index y*W + x with a nonlinear bound, simulation loop invariant over the output trace |  | OK |
| M272 | Ray-casting polygon geofence | recursive count spec over edges, sign-dependent cross-multiplication, i64 product bounds, parity loop invariant, (k+1) % n wrap |  | OK |
| M273 | Convex geofence: checking waypoints suffices | quantified ensures over rational points, affine-in-the-point cross identity, nested loops (legs x edges), triggers on a forall with three bound variables |  | OK |
| M274 | Multi-robot reservation table: no vertex or swap conflicts | learner-written pairwise invariant over a Vec of Vecs, nested search loops with exact exists/forall result, conflict symmetry via choose, push-preserves-pairwise reasoning |  | OK |

### 23_simulation_engine_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| M275 | Bounded particle: no overflow over any number of steps | exec >> 4 bridged to spec /16 by bit_vector, overflow proof from a preserved invariant, reflection bound (VMAX/16 <= 2*ARENA), loop invariant state == run(p0, acc@.take(i)) |  | OK |
| M276 | Render interpolation between two physics states | nonlinear_arith bounds on a product, i64 widening, arithmetic >> bridged by bit_vector, sign case split for betweenness |  | OK |
| M277 | Periodic box: wrap and minimum image | exec % on signed ints is a truncating remainder vs spec Euclidean %, vstd div_mod lemmas, existential witness with a trigger, per-k nonlinear optimality argument |  | OK |
| M278 | Bit-reversible Verlet integration | wrapping_add/wrapping_sub in spec, one-step reversibility by bit_vector, induction from the far end (a run-snoc lemma), explicit unfolding in the base case |  | OK |
| M279 | Collision impulse never creates energy | i128 intermediates with nonlinear bounds before each multiply, floor-division facts (lemma_fundamental_div_mod, lemma_mod_pos_bound, lemma_div_pos_is_pos), splitting a degree-3 identity into small nonlinear steps |  | OK |
| M280 | Unbiased bounded draw by rejection | Lemire's threshold trick (0u32.wrapping_sub(n) % n), vstd div_mod lemmas, existential witness for the accepting index, bounded retry loop instead of an unbounded rejection loop |  | OK |
| M281 | All overlapping pairs, brute force | nested loops with a lexicographic coverage invariant (pairs (a, c) with a < i, or a == i and c < j), <==> spec over a Seq of tuples, no_duplicates from strictly increasing pushes |  | OK |
| M282 | Game of Life step into a second buffer | flat row-major indexing with nonlinear bounds, a guarded neighbour read helper, a two-level loop invariant over written cells, index distinctness (r2*w + c2 != r*w + c) with an explicit trigger |  | OK |
| M283 | Flux-form diffusion conserves mass exactly | periodic neighbour index without %, per-entry exec == spec loop, telescoping-sum lemma with a wrap-around term, overflow bounds on the update |  | OK |
| M284 | Event queue: equal times pop in scheduling order | binary search for an upper-bound insertion point in a descending Vec, lexicographic keys with a monotone tiebreak counter, Vec::insert/pop, pairwise sortedness preserved by insert |  | OK |

## Hard

### 01_specs_and_proof_engineering

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H001 | Ackermann monotonicity | lexicographic decreases, nested induction using earlier lemmas inside later ones, lemma dependency ordering, unfolding nested calls with asserts |  | OK |
| H002 | Mirror a rose tree | mutually recursive enums with Box, mutually recursive spec fns with structural decreases, mutually recursive proof fns, generalising lemmas about app, explicit unfolding asserts on constructor terms |  | OK |
| H003 | Subsequence is a partial order | exists over spec_fn witnesses, choose of a function, closure witnesses (composition, `if i < k { i } else { i + 1 }`), triggers on f(i), induction over a witness function |  | OK |
| H004 | Sum is permutation-invariant | vstd::seq_lib group_to_multiset_ensures, Seq::remove, choose of an index from contains, induction with a decreasing measure on one sequence, subrange decomposition with =~=, a small lemma library |  | OK |
| H005 | A broadcast lemma library behind a closed count | pub broadcast proof fn, pub broadcast group, trigger selection for library lemmas, closed spec abstraction barrier, split spec regions (ensures editable, parameters frozen) |  | OK |
| H006 | Bubble sort as a terminating spec | decreases with a spec-fn measure + via, termination proof by a counting lemma, induction that follows a via-terminated recursion (lemma `decreases inv(s)`), multiset of update |  | OK |
| H007 | Collatz below 1000 by reflection | proof by reflection (a learner-designed checker spec fn + a soundness lemma + one by (compute_only)), compute recursion-depth limits, a divide-and-conquer spec recursion, assert forall bridging |  | OK |

### 02_machine_arithmetic_and_overflow

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H008 | Multiply-accumulate a limb vector by a word (mpn_addmul_1) | u128 multiply-accumulate with the never-overflows bound, in-place &mut Vec update with old/final, prefix-value invariant over two sequences, nonlinear invariant step |  | OK |
| H009 | Newton integer square root for every u64 | integer AM-GM by nonlinear_arith, floor-division brackets with a variable divisor, decreasing loop measure, overflow bound for r + n/r |  | OK |
| H010 | Modular multiplication for any 64-bit modulus without wider types | overflow-safe modular addition (x >= m - y), bit loop with halving counter, additive congruence invariant, add_mod_noop / mul_mod_noop lemmas, nonlinear split x*k == 2x*(k/2) + x*(k%2) |  | OK |
| H011 | Barrett reduction for a 64-bit word | floor-division brackets for a variable divisor and for 2^64, nonlinear_arith chains with exact hypotheses, u128 intermediate and exact narrowing, remainder uniqueness via lemma_fundamental_div_mod_converse |  | OK |
| H012 | Inverse mod 2^32 by Newton–Hensel lifting | wrapping_mul / wrapping_sub specs as exact mod-2^32 values, Hensel lifting lemma in int, lemma_mod_mod to drop from mod 2^48 to mod 2^32, a bit_vector base case |  | OK |
| H013 | Montgomery reduction and multiplication (R = 2^32) | chained mod lemmas for (t + m*n) % R == 0, exact division by R via literal / and %, bound t' < 2n from t < nR and m < R, congruence transfer mod n, overflow budget from n < 2^31 |  | OK |

### 03_vec_and_slice_algorithms

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H014 | Two-sum on a sorted Vec | two pointers, multi-trigger, pair-exclusion invariant, overflow-safe comparison |  | OK |
| H015 | Lower bound on a probe budget | cost as an unforgeable Tracked budget, passing `Tracked<&mut T>` in a loop, module privacy and closed spec, induction lemma on a halving recursion, window-size invariant |  | OK |
| H016 | Dutch national flag | 3-way partition, swap, to_multiset, four-region invariant | R19 | OK |
| H017 | Insertion sort | in-place sort, adjacent swaps, to_multiset, nested loops | R14 | OK |
| H018 | Merge sort | exec recursion with decreases, subrange, merge, multiset of a split | R20 | OK |
| H019 | Quicksort on a slice | Lomuto partition with a pivot index; recursion on disjoint subslices via `split_at_mut`; ghost snapshots of subslice views; transferring a bound through multiset equality; sorted concatenation |  | OK |
| H020 | K-way merge of sorted runs | Vec<Vec<u64>> views; cursor vector `pos: Vec<usize>` updated by `pos[m] = pos[m] + 1`; a multiset fold over a family of runs; a frame lemma and a lemma for advancing one cursor; a ghost termination measure; argmin over run heads |  | OK |
| H021 | Sieve of Eratosthenes | nested loops, divides via exists + choose, nonlinear_arith, ghost loop counter, snapshot of r before set |  | OK |
| H161 | Heapsort on a slice | max-heap on a prefix of a slice, sift-down with an end bound and a frame clause, `#[verifier::opaque]` with local `reveal`, step lemma about `Seq::update`, a bound carried by an ensures quantified over u64, extraction loop with a cross invariant (prefix <= sorted suffix), countdown loop, to_multiset, hand-written slice swap | R22 | OK |

### 04_structs_view_type_invariants

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H022 | Ring buffer queue | learner-written well_formed, Seq::new view, wrap-around indices without %, &mut self |  | OK |
| H023 | Editor with an undo log | Ghost<Seq<Seq<u8>>> history, invariant over the whole history, Vec<enum> log with match, quantifier maintenance under push/drop_last |  | OK |
| H024 | Sorted-Vec map: insert and remove | Map view under Vec::insert/Vec::remove index shifting, choose uniqueness, =~= on maps, lower-bound search |  | OK |
| H025 | Gap buffer text editor | type invariant over indices only (IndexMut writes allowed), assignment order under per-write invariant checks, subrange-concatenation view, copy loops |  | OK |
| H026 | Sparse set (Briggs-Torczon) | type invariant with garbage-tolerant cells, IndexMut legality depends on which cells are constrained, swap-and-rebuild, injectivity to no_duplicates, set cardinality, pigeonhole via vstd::set_lib |  | OK |
| H027 | Interval set: insert with coalescing | functional rebuild under a type invariant, three-phase scan with region invariants, ISet extensional equality, merging touching intervals |  | OK |

### 05_traits_generics_closures_iterators

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H028 | Generic sorted container | generic struct over a law-carrying trait, wf predicate, closed View, Vec::insert/remove, to_multiset with subrange split, law calls inside assert forall, binary search over an abstract order |  | OK |
| H029 | Sort price levels with a comparator closure | comparator closure with relational contract, laws as quantified requires on a Ghost spec_fn, multi-trigger instantiation, in-place swaps on &mut Vec<T>, to_multiset permutation |  | OK |
| H030 | Cache safe under any eviction policy | generic struct parameterized by a policy trait, Ghost pattern params in trait methods, &mut field method calls on self.pol, parametric safety (holds for every lawful policy), no-duplicate-keys invariant, Option tuples in Vec |  | OK |
| H031 | Composable binary codecs | blanket generic impl over trait-bounded parameters, static trait spec fns (no self), proof obligations composed from component proofs, Seq associativity and subrange-shift reasoning, &mut Vec out-parameter with ghost snapshot |  | OK |
| H032 | Iterator adapters with a ghost view | user-designed iterator abstraction with non-prophetic ghost view, associated types and Item-equality bounds, generic structs over trait + closure + Ghost<spec_fn>, Seq::filter (opaque) reasoning, loops inside next with decreases on the inner view |  | OK |
| H033 | A generic runner for transition systems | associated State type, proof fn members as inductive-invariant obligations, generic exec loop using S::next_inv, choice decoding (choice % 3, choice / 3), stutter steps |  | OK |
| H034 | Simplifier correct for every lawful algebra | generic spec fn parameterized by a trait with an associated type, proof by structural induction generic in the algebra, exec recursion over Box enum with decreases e, trait laws as rewrite justifications |  | OK |

### 06_heap_data_structures

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H035 | Linked stack | Option<Box<Node>>, take(), moving out of a Box (*node), recursive view, recursive exec push_all with decreases, while loop with a two-list reversal invariant, Seq::reverse lemmas, cached-length invariant |  | OK |
| H036 | BST map | Box tree consumed and rebuilt by value, Map view with union_prefer_right, =~= map extensionality, quantifier triggers on dom().contains, unreached(), decreases self, remove_min helper |  | OK |
| H037 | Order-statistic tree: select and rank | augmented Box tree (a cached subtree size kept by the invariant), index arithmetic across left ++ [key] ++ right, turning inorder positions into key comparisons via a contains/keys lemma, rebuilding nodes while maintaining an augmented field, u64 bounds on sizes |  | OK |
| H038 | Binary heap: pop-min and heapify | sift-down with two children and the smaller-child choice, an invariant parameterised by a lower bound lo (down_from(s, lo, k)), outer heapify loop invariant heap_from(v@, i), multiset accounting for swap + pop, overflow-safe child indices 2k+1/2k+2, reuse of lemma_root_min in an assert forall |  | OK |
| H039 | Arena doubly linked list with O(1) unlink | index-linked doubly linked structure with a ghost order Seq, field updates through Vec IndexMut (self.nodes[x].next = y), Seq::remove position reasoning, distinctness to rule out aliasing between the prev and next updates, ghost position argument, frame reasoning for untouched arena slots |  | OK |
| H040 | Linked queue with head and tail PPtrs | two pointers into one chain (why Box cannot do this), mutating the old tail node through its permission (tracked_remove, take/put, re-insert), moving a tracked map out of a Tracked field (vstd::modes::tracked_swap), reindexing it after removing index 0 (Map::tracked_map_keys with Map::new(Set::range(0, n - 1), \|i\| i + 1)), ghost Seq update |  | OK |
| H041 | Open-addressing hash map insert | ghost Map field as the abstraction, invariant preservation when a None slot becomes Some (other keys' probe chains only gain occupancy), coverage of all slots by d -> (h + d) % cap for d < cap (vstd div_mod lemmas), uniqueness preservation, overwrite vs fresh-insert case split |  | OK |
| H162 | Expression compiler to a stack machine | Box enum AST, exec recursion over `&Expr` with `decreases e`, emitting into a `&mut Vec`, claim quantified over a `spec_fn` environment and a start stack, generalizing the empty-stack claim, append lemma for a front-peeling recursive spec, ghost snapshot of the output Vec, `=~=` inside a spec-fn argument | R29 | OK |

### 07_ghost_and_tracked_resources

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H042 | Generational arena with stale-handle safety | Vec<PCell> + tracked permission map, free-list invariant (distinct, exactly the reusable uninit slots), u32 generation counters, ghost issued set, Option results, Map views |  | OK |
| H043 | Bump allocator over a raw region with marks | PointsToRaw split/join/empty with set_int_range, tracked_swap on a Tracked field, nonlinear align-up with vstd::arithmetic::div_mod lemmas, usize overflow, contiguous-chunk joins |  | OK |
| H044 | Zero-copy buffer handoff through submission and completion queues | tracked Seq aligned with exec Vec (tracked_push/tracked_pop_front vs push/remove(0)), tracked Map for the device stage, ghost bookkeeping map, frozen device model, multi-stage ownership invariant |  | OK |
| H045 | RefCell borrow flags with permissions and reader tokens | Tracked<Option<PointsTo>> moved in and out, GhostMapAuth reader tokens with fresh keys (insert/delete_points_to/agree), dom().len() counting, exec flags tied to resource state |  | OK |
| H046 | Sharded table with submap ownership | GhostSubmap split/combine/update/agree, loop invariant over exec Vec + auth + submap simultaneously, restrict/remove_keys, frame reasoning |  | OK |
| H047 | Monotonic log sequence numbers as a resource algebra | designing an authoritative/fragment RA, law proofs, the unit and invalid elements under a frozen carrier, frame-preserving update (advance auth; raise frag before splitting), Resource extract/update/split/validate_2 inside an exec struct |  | OK |
| H048 | Epoch-based reclamation, sequential model | ghost-map guard tokens with epochs, tracked permission map with frees, exec min over a Vec, invariant linking freed nodes to all active guards, delete_points_to on unpin |  | OK |

### 08_concurrency

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H049 | Ticket lock model: exclusion and FIFO entry | N-thread spec model over Seq, pairwise-distinctness invariant, ghost history sequences, two-index triggers |  | OK |
| H050 | N threads, one counter | ghost Map of GhostVarAuth in an atomic invariant, sum-over-map lemmas, recursive tracked agree, spawn loop with JoinHandle::predicate, tracked map built in a loop |  | OK |
| H051 | Spinlock over a cell: no lost updates | AtomicBool CAS with `returning`, tracked_swap of a payload, PCell borrow/replace under a permission, GhostVar contributions, GhostSingleton disjointness for a forced solo acquire, bounded retry loop |  | OK |
| H052 | Fine-grained bank: a concurrent audit sees the total | per-object RwLocks holding ghost authorities, a global AtomicInvariant opened in a ghost-only block, GhostVar reservations, facts learned inside an invariant block justifying exec arithmetic, ReadHandle borrow |  | OK |
| H053 | Arc-style refcount: the last dropper reclaims | custom auth/fragment PCM with receipts, fetch_sub_wrapping with update prev -> next, Resource validate_2/join/update/split inside an atomic ghost block, tracked_swap of the payload perm |  | OK |
| H054 | SPSC ring buffer: no slot race, FIFO | stale snapshots, ownership of slot ranges, quantified buffer-content invariant, % by a literal, trace induction |  | OK |
| H055 | Treiber stack without address reuse | heap as Map, recursive list representation, frame lemma, immutability of published nodes, linearization points at CAS, trace induction |  | OK |
| H056 | Lamport's bakery for three threads | pairwise ordering invariant, lexicographic order on (ticket, id), ghost 'passed' sets, trace induction |  | OK |
| H163 | Single-decree Paxos: agreement | message-set protocol model, learner-found inductive invariant, quorum intersection as a returned witness, "no other value can be chosen below b" as a stable property, triggers on messages in a set, trace induction | R45 | OK |

### 09_graphs_and_dynamic_programming

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H057 | LCS length by DP | recursive spec on prefixes with decreases i + j, rolling rows replaced whole, table invariant over a row, bound lemma lcs <= i for the + 1 |  | OK |
| H058 | 0/1 knapsack in one array | in-place DP with a descending inner loop, mixed-level split invariant, value bound lemma knap(i, c) <= i * 1_000_000_000 (literal multiplier, linear) |  | OK |
| H059 | Edit distance with an edit script | full 2D table (rows pushed), traceback loop from (n, m) to (0, 0) prepending ops with Vec::insert(0, op), suffix invariant over apply, cost accounting against the table, Copy enum in Vec |  | OK |
| H060 | BFS shortest distances | layered or queue BFS, potential certificate dist[w] <= dist[u] + 1 on processed edges, walk induction, choose witnesses, ghost visited Set + set_lib for termination |  | OK |
| H061 | Union-find with path compression | learner-written struct invariant over a parent forest, recursive &mut self method with decreases on Ghost fields, ghost rank/rep updates with Seq::new, trigger management on parent[x], single-write link spec that rules out a quick-find representation |  | OK |
| H062 | Dijkstra, dense O(n^2) version | settled flags with min-scan selection, settled <= unsettled invariant, edge constraint for settled vertices, weighted walk witnesses via choose, ghost counter bound dist <= cnt * 1_000_000 (linear), weighted potential lemma, ghost settled Set for termination |  | OK |
| H063 | Kahn's algorithm with a cycle certificate | in-degree array tracking edges from not-yet-removed vertices (two-level count spec), queue of zero in-degree vertices, removed/queued flags giving distinctness and coverage, positive count ==> exists predecessor lemma, ghost Set termination |  | OK |

### 10_bits_bytes_encodings

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H064 | Popcount (Kernighan) | by (bit_vector), sub, induction on x / 2, decreases, clear-lowest-bit loop |  | OK |
| H065 | LSB-first bit writer | accumulator struct invariant (nacc < 8, high bits of acc zero), bits crossing byte boundaries, bytes_bits push lemma, bit_vector for acc \| (b << nacc), zero padding on flush |  | OK |
| H066 | LEB128 decode, canonical | prefix-free codec reasoning, soundness + completeness spec, accumulator x \| (d << 7i) by bit_vector, ghost value of a digit prefix, 10-byte bound |  | OK |
| H067 | UTF-8 decode with validation | lead-byte classification, validity as the image of the encoder, reverse bridges (bytes ==> re-encoding), completeness over a quantified code point with assert forall |  | OK |
| H068 | Base64 with padding | group-wise loop over subranges, length arithmetic 4 * ceil(n / 3), padding cases, canonical rejection (nonzero pad bits, misplaced '=', bad length), injectivity of an encoder |  | OK |
| H069 | Table-driven CRC-32 | GF(2) linearity by bit_vector, induction over a fuel-1 recursion, table-building loop with a per-entry invariant, table lookup indexed by a masked byte |  | OK |
| H070 | Adler-32 with deferred modulo | NMAX overflow argument by nonlinear_arith, concatenation lemmas for sum_bytes / wsum / sum_b, mod congruence across chunks, loops over subranges |  | OK |

### 11_hardware_arithmetic_and_isa_models

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H071 | Kogge-Stone adder at any width | span invariant over prefix-network levels; induction on k with pow2 offsets; carry = generate of the prefix group; Seq::new extensionality (=~=); the CLA merge rule |  | OK |
| H072 | Non-restoring divider | virtual (restored) remainder abstraction R = (r >= 0 ? r : r + d); invariant q*d + R == n >> (32 - i), 0 <= R < d, -d <= r < d; exec i64 overflow bounds; lemma_fundamental_div_mod_converse |  | OK |
| H073 | Digit-by-digit square-root unit | nonlinear invariant root^2 + rem == top(n, i) with rem <= 2*root (by (nonlinear_arith)); bit_vector bridge for two-bit extraction and append; no-overflow bounds (rem < 2^18, root < 2^16); exec loop refining run |  | OK |
| H074 | Multicycle RV32M unit with a start/done handshake | a learner-written inductive invariant; per-op datapath invariants as a match on op; cycle counter tied to bits consumed; handshake safety; MULHU from the high half of a 64-bit accumulator |  | OK |
| H075 | RV32I interpreter refines the ISA spec | decode by match on opcode/funct3/funct7; I/B/U/J immediates bridged to int specs; pc arithmetic mod 2^32 via wrap(); JALR target (rs1 + imm) & !1; link register pc + 4; precise traps; register-file invariant |  | OK |
| H076 | Verify libgcc's __mulsi3 on the ISA model | program verification over machine semantics; run composition run(s, a + b) == run(run(s, a), b); HALT fixed point to absorb data-dependent step counts; modular nonlinear loop invariant (a0 + a2*a1) % 2^32 == (A*B) % 2^32; bit-length measure a1 < 2^j |  | OK |
| H077 | Pipelined datapath with forwarding refines the ISA | refinement by flushing (Burch-Dill); a learner-written inductive invariant over the latches; forwarding-priority lemma; stall as stutter; x0 exclusion |  | OK |

### 12_kernel_memory_management

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H078 | TLB shootdown and deferred free | learner-found inductive invariant, Seq of Maps, per-CPU quantifiers with triggers, generation counters, Map/Set reasoning |  | OK |
| H079 | Map a page, allocating tables | exec walk with table allocation from a free list, Ghost lvl updates (lvl.insert(n, l)), IMap refinement, zeroed-table lemma, tree/isolation preservation |  | OK |
| H080 | Unmap and reclaim empty tables | all-zero check loop, removing a table from the ghost level map, tree uniqueness to show unreachability, set conservation |  | OK |
| H081 | Collapse 512 pages into 2 MiB | checking loop establishing a contiguity/uniformity predicate, huge-entry construction by bit_vector, converse of split equivalence, zeroing an unreachable frame, IMap equality |  | OK |
| H082 | Buddy allocator | buddy bit lemmas from buddy_block_arithmetic, Vec::remove, split loop, coalescing loop with a 'coalesced except the carried block' invariant, alignment-based disjointness |  | OK |
| H083 | Slab cache with double-free detection | u16 bitmaps with bit_vector, u16::trailing_zeros, address decomposition a = page*4096 + 256*j, page lookup by a/4096, set <-> bitmap correspondence lemma, Err-based double-free detection |  | OK |
| H084 | Copy-on-write fork | count over two Vecs with update lemmas, writable ==> exclusive invariant, allocation from a free list, ghost abstract contents, loop invariant for fork |  | OK |

### 13_storage_engines

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H085 | Slotted page delete and compaction | le16 writes into a fresh page buffer, a slot loop with a moving write cursor, a recursive live_bytes sum over a prefix, frame lemmas for byte ranges below the cursor, nested copy loops |  | OK |
| H086 | B+-tree search at any height | recursive exec fn with decreases self, lexicographic spec recursion over a Vec<Box<Node>> (decreases self, 0int, nkids(self) - i), bound-propagation lemma by structural induction, Seq concatenation membership |  | OK |
| H087 | B+-tree insert with leaf split (height 2, fan-out 3) | Vec::insert into a nested Vec<Vec<..>>, split_off or truncate on the leaf, Map view of a sequence of runs with Map::insert, separator bounds after a split, reuse of the memtable upsert pattern |  | OK |
| H088 | LSM compaction merge with tombstones | two-pointer merge with three cases (newer key smaller, older key smaller, equal: newer wins), Map::union_prefer_right, Map::restrict with Set::filter, run_map lemmas over push, strict-sortedness invariant against the next unread keys |  | OK |
| H089 | Buffer pool refines a page map | learner-written struct invariant (wf) with a Ghost Map, pin counters with u32 overflow preconditions, write-back on eviction, distinct-residence invariant, frame-preservation clauses, refinement to an abstract Map |  | OK |
| H090 | The WAL rule makes redo recovery correct | plain spec state machine with a frozen recovery-in-crash step, learner-found inductive invariant (the on-disk page is the page as of its own pageLSN, which is at most flushed), induction over a recursive redo spec, Seq::take/push =~= reasoning |  | OK |
| H091 | Redo is idempotent under a crash during recovery | induction over a recursive Seq spec, composition lemma over concatenation, a per-page decomposition, generalizing the induction hypothesis, Seq::take/skip/=~= reasoning |  | OK |
| H092 | Shadow-paging commit survives torn writes | plain spec state machine with a frozen torn-write crash step and an atomic one-sector commit record, a learner-found inductive invariant over Map and Seq state, struct update syntax, Option matches in spec |  | OK |

### 14_packet_processing_and_networking

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H093 | NAT rewrite with incremental checksum | ghost-only data forcing an incremental algorithm, residues mod 0xFFFF over a Seq fold, Seq::update sum lemma, the +0/-0 corner, bit_vector for `!`, chaining two updates through an intermediate valid state |  | OK |
| H094 | DHCP options encode/decode round trip | spec encoder/decoder pair, nested Vec views (map_values with data@), Seq concatenation and subrange algebra, cursor loop with data-dependent jumps, both round-trip directions |  | OK |
| H095 | IPsec anti-replay window | u64 bitmap with variable shifts under by (bit_vector), ghost Set as abstract state, forall-over-bits invariant, three-case update (ahead of window with shift or reset, in window, too old), type invariant with a frozen constructor |  | OK |
| H096 | Selective-repeat receiver with wraparound | ghost absolute counter vs wrapping u32, half-space unwrapping lemma, ring slots via `& 7` (bit_vector) or %, delivery loop that clears slots, frozen invariant with Ghost fields, channel model in requires |  | OK |
| H097 | IPv4 fragmentation and reassembly | Vec<Vec<u8>> views via map_values, Seq::flatten with push lemmas and reveal_with_fuel, multiples of 8 (nonlinear_arith), u16 offset overflow bound, three holes linked by spec predicates |  | OK |
| H098 | NAPT translation table | #[verifier::type_invariant] + use_type_invariant, two-way injectivity, Map view of a Vec, linear-scan lookups with not-found ==> absent invariants, counter-based allocation proof |  | OK |
| H099 | DNS name decompression | lexicographic decreases on both a spec fn and a while loop, bit_vector or arithmetic for the 0xC0 tag and 14-bit offset, a spec/exec correspondence across jumps, output-length bound with early exit |  | OK |
| H100 | Token bucket conformance | ghost log as abstract history, quantified interval invariant the learner finds, nonlinear_arith to split rate*(now - t1), min-cap case split, recursive sum over a pushed Seq, type invariant with frozen constructor |  | OK |

### 15_security_sandboxing_crypto_arithmetic

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H101 | Field multiplication in radix 2^51 | u128 wide products, nonlinear bounds, row-by-row polynomial expansion with nonlinear_arith, congruence folding 2^255 ≡ 19, u128 carry chain with bit_vector splits |  | OK |
| H102 | Canonical field representative | carry chain computing a quotient, two-sided bounds val(h) < 2p, branch-free conditional subtraction, bit_vector splits, exact equality with % p |  | OK |
| H103 | Symlink resolution that never escapes the root | worklist loop with lexicographic decreases (hops, rest length), remaining-computation loop invariant (spec(state) == spec(initial)), Map-backed model behind a frozen exec lookup, prefix-preservation lemma over a nested recursion |  | OK |
| H104 | Seccomp classic-BPF filter verifier | exec checker loop over an enum Vec with overflow-safe jump arithmetic, interpreter spec with fuel, soundness theorem (checked ==> never faults and halts within len steps), induction on len - pc with fuel >= len - pc |  | OK |
| H105 | DER SEQUENCE children stay inside their parent | header parsing inside a parent window (the bound is end, not buf.len()), consumed-prefix loop invariant, prefix-freeness and uniqueness of DER headers, exists/forall completeness proof |  | OK |
| H106 | Noninterference for a while-free language | exec recursion over Box ASTs with decreases, structural induction proofs, a confinement lemma (implicit flows), two-run relational statement, spec_fn memories with pointwise update |  | OK |

### 16_ml_llm_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H107 | Paged KV-cache block manager | learner-written struct invariant, ghost ownership Map, flat 2-D table with literal stride, conservation via a ghost sum over S, loop returning blocks to the pool, frame clauses |  | OK |
| H108 | Fork and copy-on-write blocks | spec-level state machine (init/actions/inv), Map::new over a domain, Set extensionality, per-action preservation lemmas, holder-set len as refcount |  | OK |
| H109 | Prefix cache: never trust the hash | vstd::hash_map::HashMapWithView, recursive spec over a parent chain with a termination guard, content comparison loop, frame lemma for appended blocks, exists in a postcondition |  | OK |
| H110 | Continuous batching with preemption | Vec<struct> queues with remove/insert/pop, ghost multiset conservation (map_values + to_multiset), sum spec over Seq<Req>, two-phase loop invariants, reuse of blocks() and admission maximality |  | OK |
| H111 | BPE encode round trip | building a Vec<Vec<u8>> by clone + extend_from_slice, fold spec over merges by recursion on rank, nested-view spec (map_values of views), induction over merges reusing the merge-pass lemma, ids-in-range invariant |  | OK |
| H112 | MoE dispatch and combine | trait with abstract spec fn and exec contract (generic X: Experts), capacity buffer with a variable stride (nonlinear slot bound and injectivity), ghost inverse map slot -> token, three-phase loop invariants |  | OK |

### 17_memory_hierarchy

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H113 | General bit-field address mapper | loops over Vec with prefix-sum offsets, pow2 bounds as loop invariants, vstd::bits shift/mask lemmas, lemma_breakdown, lemma_pow2_adds, induction on the number of fields |  | OK |
| H114 | LRU has no Belady anomaly | induction over traces with a generalized start state, lemmas about erase/trunc commuting, no_duplicates preservation, counting spec fn monotonicity |  | OK |
| H115 | Age-counter LRU refines the recency list | ghost permutation refinement, loop over ways with a mixed old/new invariant, Seq::remove index shifting, existence of the max-age way from the permutation |  | OK |
| H116 | Two-way write-back cache with flush | learner-written well_formed, associativity (distinct-tags invariant), victim selection, flush loop over sets with a prefix invariant, view lemmas |  | OK |
| H117 | SECDED (72,64) decoder | XOR fold over Seq<bool>, induction lemma on update, bit_vector facts about XOR of distinct small values, exec loop with subrange invariant, Seq extensionality |  | OK |
| H118 | DRAM rank controller and the tFAW window | per-bank state as spec fns of a filtered log, composing per-bank and rank invariants, counting spec fn over a sorted Seq, contradiction from five indices |  | OK |
| H119 | Directory MSI with in-flight invalidations | spec-level protocol state machine with structs, Set-of-messages network, learner-found inductive invariant, case split over transitions |  | OK |

### 18_rdma_and_interconnects

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H120 | MTT translation: DMA touches only registered pages | page-boundary splitting loop, / and % by literal 4096, recursive spec flattening segments to addresses, push/concat lemma, overflow-safe bounds |  | OK |
| H121 | Go-Back-N delivers each WRITE exactly once | plain spec-fn state machine (no state_machine! macro), learner-written inductive invariant, Seq quantifiers over channel contents, drop_first/remove/push lemmas, case split per action |  | OK |
| H122 | Duplicate atomics answered from the responder cache | exec struct with ghost history, recursive spec exec_all over a prefix, ring cache indexed by psn % 4, FA via wrapping add, CAS compare, Vec::set |  | OK |
| H123 | Link-level credits with 12-bit FCTBS/FCCL | spec state machine with ghost unbounded mirrors, positional FIFO invariant (suffix sums behind each Fc packet), recursive Seq sum + push/drop/remove lemmas, 12-bit modular window lemma |  | OK |
| H124 | KV-cache offload never reads a block in flight | exec struct with enum-per-block state, learner-written wf with slot-ownership injectivity, free-slot search loop over Vec<bool>, ghost Seq content tags, Vec::set on enum entries |  | OK |
| H125 | FaRM per-line versions make one READ consistent | interleaving spec state machine, ghost true-version mirrors, truncated-counter window argument, learner-found invariant over observed entries |  | OK |
| H126 | Dateline virtual channels break the ring cycle | closed-form route via Seq::new and %, exists in the CDG edge definition, learner-found rank function, induction along a path, explicit counterexample witness |  | OK |
| H164 | Ring all-reduce for every n | nested Seq::new step functions, learner-written window sum, induction on the step count with a quantified hypothesis, triggers at computed ring indices, window sum as a difference of prefix sums, two-phase composition, wraparound without `%` | R49 | OK |

### 19_gpu_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H127 | 2D ragged tiling covers the matrix once | row-major flattening with a variable width n, k / n and k % n via vstd lemmas, four-level loop invariants over a non-prefix written set, frozen write counters, ragged edges in both dimensions |  | OK |
| H128 | Grouped program ordering is a bijection | div/mod by variable divisors (lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_div_multiples_vanish, lemma_mod_multiples_vanish), min, explicit inverse function, nonlinear_arith, full-group vs ragged-last-group case split |  | OK |
| H129 | Masked int8 K-loop for a 4x4 output tile | frozen per-step contract plus frozen outer loop that pin the tiled structure, masked zero-fill, nested loops (i, jn, j), asymmetric int8 product bounds (-16256 <= p <= 16384), prefix-bound invariant, nonlinear_arith |  | OK |
| H130 | Warp inclusive scan by shuffle-up | window-sum invariant with max(0, l - 2d + 1), induction on doubling d, window concatenation lemma, Seq::new closures, case split l >= d |  | OK |
| H131 | XOR butterfly all-reduce | by (bit_vector) lane facts for l ^ o, strided residue-class sums, induction with index r + k*o, recursion on o / 2 over powers of two, u32 <-> int lane casts |  | OK |
| H132 | Stream compaction scatter is race-free | Seq::filter with reveal, count/scan spec, injectivity of the scatter map, surjectivity onto [0, cnt), frozen write counters, existential loop invariant |  | OK |
| H133 | Three-stage cp.async pipeline is safe | spec enum/struct state machine with struct-update syntax, trace induction over Seq<St> (drop_last recursion), learner-found inductive invariant, existential counterexample trace |  | OK |

### 20_trading_systems

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H134 | MoldUDP64 packet: parse, sequence numbers, round trip | recursive spec parser on Seq<u8> with decreases, a framing lemma over concatenation, induction on Seq<Msg>, an exec loop over an offset with a 'parsed prefix ++ parse(rest)' invariant, implicit sequence numbering, bit_vector or constant-multiply per field (u16, u32, u64) |  | OK |
| H135 | A/B arbitration with a reorder window | Vec<Option<_>> ring indexed by seq % 8 (constant modulus, linear), ghost Map + Set, a helper exec fn with its own contract used inside two loops, a window invariant the learner writes |  | OK |
| H136 | Seqlock top of book: no torn quote | hand-written spec state machine (struct-update syntax, step enum), inductive invariant discovery, a quantified invariant over word indices, =~= on Seq<int>, ghost history |  | OK |
| H137 | Risk gate under cancel/fill races | per-order slots with an enum state, a recursive sum over Seq<Slot> + update lemma, cached counters tied to spec sums, nondeterministic event order via unconstrained handler calls, i64/i128 exposure arithmetic |  | OK |
| H138 | Pro-rata fill allocation with FIFO residual | u128 products (f * w_i up to about 2^70), nonlinear div/mod lemmas, a two-pass loop (bases, then residual), recursive sums over prefixes, a counting argument (residual <= number of nonzero fractions) |  | OK |
| H139 | FIFO position ledger: the books balance | a FIFO consumption loop with a partial front lot, recursive sums of nonlinear per-lot terms, an induction lemma over lots, i128 cash arithmetic, nonlinear_arith for qty*px splits |  | OK |

### 21_kernel_services

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H140 | readv-style iovec gather | overflow-safe running sum over untrusted lengths, recursive Seq spec over a Vec of pairs, nested loops with a flattened-index invariant, early exit on fault, Result |  | OK |
| H141 | Descriptor tables with shared open-file refcounts | recursive count spec over Seq<Option<u32>>, a count-after-update lemma (broadcast group), nested Vec mutation, refcount overflow bound, errno precedence |  | OK |
| H142 | Process table: fork, exit, wait, reparent to init | learner-found inductive invariant, enum state in a Vec<struct>, reparenting loop with invariant, lowest-index search, Result<Option<_>> |  | OK |
| H143 | virtqueue driver: driver xor device ownership | learner-found struct invariant (distinct free list, set-vs-Vec length), Set views, u16 wrapping indices, validation of adversarial device input, &mut self ops |  | OK |
| H144 | ELF loader: copy segments and zero bss | recursive segment-lookup spec, nested copy loops over Vec<Phdr>, vec![0u8; n], disjointness lemma derived from page-rounded ordering, int vs usize index arithmetic |  | OK |
| H145 | IOMMU domains: map, unmap, isolation | learner-found invariant with a reverse-map (each Dev-owned frame is mapped by exactly one entry), two-table state with an ownership Vec, reuse of page arithmetic, Result errnos |  | OK |
| H146 | Hypervisor isolation with grant tables | plain struct + spec fn state machine (no state_machine! macro), Map with tuple keys and struct update, learner-found inductive invariant, per-transition preservation lemmas |  | OK |

### 22_robot_control_software

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H147 | tf2 lookup in a static transform tree | recursive transform spec over a parent array, leaf-to-root walk with invariant to_root(src) == compose(to_root(cur), acc), translation-bound invariant for i64 overflow, exec inverse and composition |  | OK |
| H148 | Integral image: O(1) costmap footprint check | 2-D recursive sum specs, induction lemmas, double-loop build invariant, u32 no-overflow/no-underflow argument, O(1) query |  | OK |
| H149 | RRT tree: every returned path is collision-free | learner-written data-structure invariant, parent-index walk with decreases, building and reversing a path Vec, rational-point containment lemma |  | OK |
| H150 | Exact segment intersection, collinear cases included | existential spec with scaled rational witnesses, staged nonlinear_arith identities, orientation-sign case analysis, soundness and completeness directions |  | OK |
| H151 | OctoMap-style log-odds raytrace update, all octants | octant reduction (axis swap, step signs), Bresenham invariant with signed steps, Vec::set frame reasoning, distinctness of ray cells, saturating i16 updates |  | OK |
| H152 | Car-following shield that simulates both vehicles forward (RSS-style) | learner-discovered quantified invariant over simulated trajectories, monotonicity and shift lemmas on recursive specs, exec lockstep simulation loop, nondeterministic environment input |  | OK |

### 23_simulation_engine_kernels

| ID | Title | New construct(s) | R | Status |
|---|---|---|---|---|
| H153 | Sweep and prune: exactly the overlapping pairs, output-sensitive | sweep with an early break justified by sortedness, instrumented cost counter behind module privacy, per-row count of a contiguous x-run, a recursive spec count related to a loop counter, lexicographic no_duplicates |  | OK |
| H154 | Spatial hash by counting sort: every particle in exactly one bucket | 2-D to flat cell index with a nonlinear bound, histogram + exclusive scan with a counting identity, scatter with a cursor array, per-bucket filled-prefix invariant, recursive members spec, permutation as no_duplicates + coverage |  | OK |
| H155 | Grid neighbour query is sound and complete | floor-division neighbourhood lemma, clamped 3x3 cell iteration, bucket-range scan with a visited-cells invariant, no_duplicates from bucket disjointness, instrumented cost bound behind module privacy |  | OK |
| H156 | Particle pool: age and cull by swap-remove without skipping | swap_remove on parallel Vecs inside a loop over the same Vec, index-map (handle) fix-up, liveness via slot check instead of exists, a loop invariant split into processed and unprocessed regions, a loop whose index does not always advance (decreases len - i) |  | OK |
| H157 | Pairwise forces sum to zero: momentum is conserved exactly | recursive double-sum specs, antisymmetry lemma, prefix induction that peels the last row and column of the pair matrix, sum-update lemma for kick, overflow bounds \|f\| <= 255*R |  | OK |
| H158 | Abelian sandpile: stabilization conserves grains and terminates | int-valued ghost potential as the loop decreases, weighted-sum update lemma, nonlinear discrete-Laplacian identity, ghost trace of legal moves, overflow bound cell <= total grains |  | OK |
| H159 | Rollback netcode: a late input gives the state as if it had been known | learner-designed window invariant over two rings (snapshots and inputs), prefix-agreement lemma for run under a Seq update, resimulation loop re-saving snapshots, ghost history update |  | OK |
| H160 | Discrete-event loop: causality, FIFO ties, nothing lost | loop invariant linking a log, a queue view and a ghost children sequence, key monotonicity (child key > parent key because delay >= 1), multiset accounting across pop and schedule, snoc lemma for a recursive spec, budgeted loop instead of a liveness claim |  | OK |
| H165 | Abelian sandpile: every stabilization topples the same cells equally often | induction over a trace, closed form of a replay in terms of counts, least-action argument by contradiction at the last toppling, 2-D neighbours in a flat index (div/mod facts from nonlinear_arith), pointwise-to-Seq equality, using one lemma in both directions | R66 | OK |


<!-- The coverage check below predates v3: it covers only the 100 problems that existed before it, and its ID ranges (written for the old IDs) were renumbered endpoint by endpoint, so a range may include problems it did not mean. -->
## Coverage check against DESIGN.md §8 (Verus)

Easy: verus!/fn/requires/ensures/overflow E001 · spec fn (open) E003 · proof fn E007 · int/nat, `as int` E004 ·
overflow preconditions E001, E005, E016 · if/match E002, E006 · while+invariant+decreases E011 · for loops E013 ·
Vec, `v@` E012 · forall/exists E013, E014 · assert E009 · assert-by E018 · proof block E017 · recursive spec fn E008 ·
induction E010 · Seq E019 · Set E021 · Map E022 · struct/enum + match E023 · `&mut` + old E024 · push/set E015, E025 ·
nonlinear_arith E016 · bit_vector E029 · Option E020 · let ghost E026 · #[trigger] E027 · choose E028 ·
vstd lemma E030 · broadcast use E031.
Medium: R02 (E002) R03-R13, R15-R18 (M014-M037) · View M049 · closed/opaque/reveal M001, M002 · reveal_with_fuel E077 ·
loop/break M009 · loop_isolation M010 · Ghost/Tracked M086 (+E040) · assert forall M003 · lemma from exec M015 ·
lexicographic decreases M007 · traits M061 · Box list M075 (+H035) · closures M067 · usize/int M030, M036 · to_multiset M047 ·
struct invariants M050.
Hard: R14 H017 · R20 H018 · R19 H016 · ring buffer H022 · linked list H035 · BST H036 · sieve H021 · bit tricks H064 ·
two-sum H014 · DP H057.
