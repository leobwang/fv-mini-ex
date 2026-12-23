# Verus catalog

Part of the v3 build spec (`plan/BUILD_SPEC.md`). Entries are designs, not built problems.
IDs are the planned final IDs (BUILD_SPEC §3.2); the tree wins if they disagree.

| | Easy | Medium | Hard |
|---|---|---|---|
| total after v3 | 152 | 284 | 160 |

## Contents

- [Old → new IDs](#old--new-ids)
- [Easy: tour](#easy-tour)
- [Topics](#topics) (one file per topic)
- [Integration changes](#integration-changes)
- [Change log](#change-log)

## Old → new IDs

Input for `plan/migrate-verus.json` (BUILD_SPEC §6.1).

| Old | New | Tier | Topic folder | Title |
|---|---|---|---|---|
| E01 | E001 | easy | (easy, flat) | Absolute value |
| E02 | E002 | easy | (easy, flat) | Max of two |
| E03 | E003 | easy | (easy, flat) | Clamp |
| E04 | E004 | easy | (easy, flat) | Average without overflow |
| E05 | E005 | easy | (easy, flat) | Saturating add |
| E06 | E006 | easy | (easy, flat) | Sign |
| E07 | E007 | easy | (easy, flat) | Cube is positive |
| E08 | E008 | easy | (easy, flat) | Powers of two |
| E09 | E009 | easy | (easy, flat) | Unfold pow2 by hand |
| E10 | E010 | easy | (easy, flat) | pow2 beats n |
| E11 | E011 | easy | (easy, flat) | Remainder by subtraction |
| E12 | E012 | easy | (easy, flat) | Last element |
| E13 | E013 | easy | (easy, flat) | All below a bound |
| E14 | E014 | easy | (easy, flat) | Has a negative |
| E15 | E015 | easy | (easy, flat) | Range vector |
| E16 | E016 | easy | (easy, flat) | Square of a u32 |
| E17 | E017 | easy | (easy, flat) | Triangular closed form |
| E18 | E018 | easy | (easy, flat) | A power of two above n |
| E19 | E019 | easy | (easy, flat) | Prepend by copying |
| E20 | E020 | easy | (easy, flat) | Checked double subtraction |
| E21 | E021 | easy | (easy, flat) | Distinct among three |
| E22 | E022 | easy | (easy, flat) | Two-entry lookup |
| E23 | E023 | easy | (easy, flat) | Accumulator commands |
| E24 | E024 | easy | (easy, flat) | Swap two cells |
| E25 | E025 | easy | (easy, flat) | Clamp all in place |
| E26 | E026 | easy | (easy, flat) | Next power of two |
| E27 | E027 | easy | (easy, flat) | Make the trigger fire |
| E28 | E028 | easy | (easy, flat) | Choose a witness |
| E29 | E029 | easy | (easy, flat) | Bit tricks as arithmetic |
| E30 | E030 | easy | (easy, flat) | Division with remainder |
| E31 | E031 | easy | (easy, flat) | Swap keeps the multiset |
| E32 | E032 | easy | (easy, flat) | All equal slice |
| E33 | E033 | easy | (easy, flat) | Generic swap |
| E34 | E034 | easy | (easy, flat) | Sum after push |
| E35 | E035 | easy | (easy, flat) | Evaluate by computation |
| E36 | E036 | easy | (easy, flat) | Interval intersection |
| E37 | E037 | easy | (easy, flat) | Floor division of signed ints |
| E38 | E038 | easy | (easy, flat) | Powers of three, recursively |
| E39 | E039 | easy | (easy, flat) | Double every element |
| E40 | E040 | easy | (easy, flat) | Ghost argument |
| E41 | E041 | easy | (easy, flat) | Rotate last to front |
| E42 | E042 | easy | (easy, flat) | ASCII upper case |
| E43 | E043 | easy | (easy, flat) | Wrapping hash step |
| E44 | E044 | easy | (easy, flat) | Narrowing casts |
| E45 | E045 | easy | (easy, flat) | Ends of a sorted Vec |
| M19 | E077 | easy | 01_specs_and_proof_engineering | Fuel |
| M17 | M001 | medium | 01_specs_and_proof_engineering | Opaque sortedness |
| M18 | M002 | medium | 01_specs_and_proof_engineering | Closed spec behind a module |
| M23 | M003 | medium | 01_specs_and_proof_engineering | Pointwise lemma over a Seq |
| M31 | M004 | medium | 01_specs_and_proof_engineering | Sum distributes over concat |
| M32 | M005 | medium | 01_specs_and_proof_engineering | Reverse is an involution |
| M37 | M006 | medium | 01_specs_and_proof_engineering | Even/odd mutual recursion |
| M25 | M007 | medium | 01_specs_and_proof_engineering | Ackermann grows |
| M20 | M009 | medium | 01_specs_and_proof_engineering | First zero with loop/break |
| M21 | M010 | medium | 01_specs_and_proof_engineering | Loop isolation |
| M01 | M014 | medium | 02_machine_arithmetic_and_overflow | Sum 0..n by a loop |
| M24 | M015 | medium | 02_machine_arithmetic_and_overflow | Powers-of-two table |
| M34 | M016 | medium | 02_machine_arithmetic_and_overflow | Digit sum |
| M08 | M017 | medium | 02_machine_arithmetic_and_overflow | Fibonacci, iterative |
| M39 | M018 | medium | 02_machine_arithmetic_and_overflow | Checked sum of a Vec |
| M10 | M019 | medium | 02_machine_arithmetic_and_overflow | Integer square root |
| M35 | M020 | medium | 02_machine_arithmetic_and_overflow | Integer log2 |
| M11 | M027 | medium | 02_machine_arithmetic_and_overflow | GCD by Euclid |
| M09 | M028 | medium | 02_machine_arithmetic_and_overflow | Fast modular exponentiation |
| M02 | M029 | medium | 03_vec_and_slice_algorithms | Linear search |
| M28 | M030 | medium | 03_vec_and_slice_algorithms | Last occurrence |
| M03 | M031 | medium | 03_vec_and_slice_algorithms | Max element |
| M06 | M032 | medium | 03_vec_and_slice_algorithms | Is sorted |
| M04 | M033 | medium | 03_vec_and_slice_algorithms | Count occurrences |
| M14 | M034 | medium | 03_vec_and_slice_algorithms | Palindrome check |
| M05 | M035 | medium | 03_vec_and_slice_algorithms | Reverse in place |
| M42 | M036 | medium | 03_vec_and_slice_algorithms | Rotate by k |
| M15 | M037 | medium | 03_vec_and_slice_algorithms | Prefix sums |
| M38 | M038 | medium | 03_vec_and_slice_algorithms | Filter evens |
| M33 | M040 | medium | 03_vec_and_slice_algorithms | All distinct |
| M44 | M041 | medium | 03_vec_and_slice_algorithms | Longest plateau |
| M07 | M042 | medium | 03_vec_and_slice_algorithms | Binary search |
| M45 | M044 | medium | 03_vec_and_slice_algorithms | Common element of sorted Vecs |
| M12 | M045 | medium | 03_vec_and_slice_algorithms | Merge two sorted Vecs |
| M13 | M046 | medium | 03_vec_and_slice_algorithms | Dedup a sorted Vec |
| M29 | M047 | medium | 03_vec_and_slice_algorithms | Minimum to front |
| M36 | M048 | medium | 03_vec_and_slice_algorithms | Insert into sorted Vec |
| M16 | M049 | medium | 04_structs_view_type_invariants | Stack with a Seq view |
| M30 | M050 | medium | 04_structs_view_type_invariants | Running statistics |
| M26 | M061 | medium | 05_traits_generics_closures_iterators | Counter trait |
| M41 | M067 | medium | 05_traits_generics_closures_iterators | Higher-order all-satisfy |
| M27 | M075 | medium | 06_heap_data_structures | Boxed linked list |
| M22 | M086 | medium | 07_ghost_and_tracked_resources | Tracked permission token |
| M43 | M123 | medium | 10_bits_bytes_encodings | Bits to number |
| M40 | M124 | medium | 10_bits_bytes_encodings | Byte histogram |
| H09 | H014 | hard | 03_vec_and_slice_algorithms | Two-sum on a sorted Vec |
| H03 | H016 | hard | 03_vec_and_slice_algorithms | Dutch national flag |
| H01 | H017 | hard | 03_vec_and_slice_algorithms | Insertion sort |
| H02 | H018 | hard | 03_vec_and_slice_algorithms | Merge sort |
| H07 | H021 | hard | 03_vec_and_slice_algorithms | Sieve of Eratosthenes |
| H04 | H022 | hard | 04_structs_view_type_invariants | Ring buffer queue |
| H05 | H035 | hard | 06_heap_data_structures | Linked stack |
| H06 | H036 | hard | 06_heap_data_structures | BST map |
| H10 | H057 | hard | 09_graphs_and_dynamic_programming | LCS length by DP |
| H08 | H064 | hard | 10_bits_bytes_encodings | Popcount (Kernighan) |

## Easy: tour

E001–E045 are the old E01–E45, unchanged and in the same order (see `SYLLABUS.md`).
The tour additions below follow. Each introduces one construct the topics need.

**Coverage notes:**

- DESIGN.md section 8 Verus EASY checklist: every item is already covered by E01-E45 (see the coverage block in verus/SYLLABUS.md). The additions E046-E076 add no gap and only extend the tour.
- Section 8 Verus MEDIUM items still NOT covered by any easy problem (E01-E45 plus these additions). Each stays covered only by its medium problem. impl View / spec fn view (M16). closed spec fn + #[verifier::opaque] + reveal (M17, M18; E064 uses pub closed spec fn accessors but not opaque/reveal). reveal_with_fuel (M19; E09 bans it). loop + break + invariant_except_break (M20). #[verifier::loop_isolation(false)] (M21). assert forall .. implies .. by (M23). lexicographic decreases (M25). Box-based recursive enum with a Seq view (M27). well_formed struct invariants under &mut self (M30; E064 teaches the type_invariant alternative). Shared R problems (M01-M15).
- Medium items now partly warmed by an easy problem: Ghost/Tracked basics (E40 Ghost params; E071 tracked values; E072 Tracked<&mut T>). Traits with specs (E065 adds spec and proof members; M26 keeps exec method contracts). Closures (E067 spec_fn params; M41 keeps exec closures with requires/ensures).
- Section 8 HARD items are all covered by H01-H10. None depends on the new easy problems.
- Topic constructs probed OK but deliberately left out of the tour (introduce them in the topic's first problem card instead). Topic 01: hide/reveal of open spec fns, #![trigger] multi-triggers, CLI --triggers / --profile / --expand-errors, #[verifier::spinoff_prover] (card mention). Topic 10: vstd::assert_seqs_equal! (path-qualified). Topics 02/14/20: saturating_* and min/max (same pattern as E43/E047). Topic 05: core::cmp::Ordering and u64::cmp, Box<dyn Trait>, Seq::filter_distributes_over_add, IteratorSpec, laws_eq/laws_cmp. Topic 09: VecDeque, deep_view and nested g[i].set/push. Topics 12/06: IMap, ISet, Map::new(Set, f), Set::<int>::range with int-suffixed literals. Topic 15: #[verifier::inline] spec fns, spec const with int literals. Topic 18: struct-update syntax in spec. Topics 07/08: Seq::flatten, PCell (both variants), PointsToRaw, resource::map/set/frac/pcm, LocalInvariant, RwLock, Arc sharing.
- Not usable at the pin under --no-cheating: verus_state_machines_macros state_machine! / tokenized_state_machine!, std::mem::replace, i64::rem_euclid, and assume(obeys_key_model). Any topic problem relying on them must use the documented substitutes: hand-written struct + Step enum + init/next/inv spec fns; mem::swap; checked_rem_euclid; u64 keys with group_hash_axioms.
- Policy BANNED lines needed by these entries: E050 `%`; E051 `bit_vector`; E058 `from_le_bytes`. The repo-wide ban of #[verifier::rlimit] and #[verifier::nonlinear] should be enforced in topic 01 problems via BANNED: rlimit, nonlinear (they compile at the pin).
- Author checks before freezing. E070: confirm the memoize attribute can sit outside the BEGIN SPEC region without changing the spec hash. E063: the derive line lives in the spec region. E052: calc! is a scaffold, not enforced. E056: a loop also solves it.
- Numbering: E01-E45 are renamed E001-E045, and the new problems are E046-E076 (31 entries, slightly over the planned E075). If exactly 30 are wanted, drop E057 (mem::swap; tiny, can move to a topic card) or fold E048 into E047.

| ID | Title | Construct |
|---|---|---|
| E046 | Wide product | u128/i128 types, widening `as u128` casts (builds on E16 nonlinear_arith) |
| E047 | Checked area | std `checked_add`/`checked_mul` vstd specs (u32/u64/u128/i64) |
| E048 | Question mark on Option | `?` early return on Option in exec fns |
| E049 | Lowest set bit | vstd spec of `u64::trailing_zeros` (bit r set, minimality, r < width); `leading_zeros` on the card |
| E050 | Truncating cast | `#[verifier::truncate]` on exec casts (contrast with E44) |
| E051 | Shift is division | vstd::arithmetic::power2 (pow2, lemma2_to64) and vstd::bits shift lemmas |
| E052 | Calc chain | `calc!` (vstd::calc_macro, `use vstd::calc_macro::*;`), relation chains (==), (<), (<=) |
| E053 | Multiset by hand | vstd::multiset::Multiset API: empty, insert, singleton, add, count, contains, len |
| E054 | Middle of a slice | sub-slices `&s[a..b]` (and `vstd::slice::slice_subrange`), `v.as_slice()` |
| E055 | Zero a mutable slice | `&mut [T]` parameters and IndexMut writes `s[i] = x` (also `v[i] = x` on Vec) |
| E056 | Concatenate | Vec bulk-op specs: `clone`, `extend_from_slice` (card: `append`, `truncate`, `split_off`) |
| E057 | Swap two Vecs | `std::mem::swap` / `core::mem::swap` on &mut values |
| E058 | Fixed-size arrays | `[T; N]` arrays: `a@` view, `a[i]`, `a.len()`, array literals `[0u8; 16]` |
| E059 | Pigeonhole bound | vstd::set_lib lemmas: set_int_range(lo, hi), lemma_int_range, lemma_len_subset |
| E060 | Distinct entries are few | `Seq::no_duplicates`, `s.unique_seq_to_set()` (to_set().len() == len), `Seq::to_set` |
| E061 | HashMap counter | std HashMap with its `m@: Map<K, V>` view (vstd::std_specs::hash); card mentions vstd::hash_map::HashMapWithView |
| E062 | Result and errors | `Result<T, E>` returns: `Ok`/`Err`, `r is Ok`, `r->Ok_0`, `?` on Result, `matches` |
| E063 | Exec equality on enums | `#[derive(PartialEq, Eq, Structural)]` so exec `==` on enums and structs means spec `==`; Copy enums stored in Vec |
| E064 | Struct with a type invariant | `#[verifier::type_invariant]` + `use_type_invariant`, private fields in a `mod`, `pub closed spec fn` observers |
| E065 | Trait with laws | traits with abstract `spec fn` and `proof fn` (law) members, `impl Trait for S`, generic proof fns over `M: Trait` |
| E066 | Loop over an iterator | `for x in it: v.iter()` iterator loops, the ghost loop index `it.index@` |
| E067 | Higher-order spec predicate | `spec_fn(A) -> B` types as spec fn parameters; passing spec closures as arguments |
| E068 | Your own broadcast lemma | `broadcast proof fn` with `#[trigger]`, `broadcast group`, using your own group |
| E069 | Termination via a proof | `decreases .. via f` + `#[via_fn]` proof fns for termination |
| E070 | Memoized evaluation | `#[verifier::memoize]`, `by (compute_only)` vs `by (compute)` |
| E071 | Tracked map of tokens | tracked values: `tracked` params and `let tracked`, Map::tracked_empty / tracked_insert / tracked_remove / tracked_borrow |
| E072 | Heap cell with a permission | vstd::simple_pptr::{PPtr, PointsTo}: new, read, write, borrow, into_inner; `Tracked<&mut T>` params |
| E073 | Ghost variable pair | ghost resources: vstd::resource::ghost_var::{GhostVarAuth, GhostVar}: new, agree, update, id |
| E074 | Join a spawned thread | vstd::thread::spawn with a closure `ensures`, JoinHandle::join returning Result |
| E075 | Atomic invariant | vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant!} over vstd::atomic::{PAtomicU64, PermissionU64} |
| E076 | Atomics with ghost state | vstd::atomic_ghost: struct_with_invariants!, atomic_with_ghost!, AtomicU64 (card: AtomicU32, AtomicBool) |

#### E046 · Wide product

`wide_product` · easy · 1-2 min

- **Spec:** Implement `fn mul_wide(a: u64, b: u64) -> (r: u128) ensures r == a as int * b as int`. The body casts both operands to u128 and multiplies them. The learner must discharge the u128 overflow check with a `by (nonlinear_arith) requires a <= u64::MAX, b <= u64::MAX` assert.
- **Constructs:** u128/i128 types, widening `as u128` casts (builds on E16 nonlinear_arith)
- **Notes:** Trap: the solver does not know a*b < 2^128 without nonlinear_arith. The card also shows `i128` for signed products (`(a as i128) * (b as i128)`, which was probed). Warms topics 02, 15 and 20.

#### E047 · Checked area

`checked_area` · easy · 2-3 min

- **Spec:** Implement `fn area_plus(w: u64, h: u64, m: u64) -> (r: Option<u64>) ensures r is Some <==> w * h + m <= u64::MAX, r is Some ==> r->0 == w * h + m` with std `checked_mul` and `checked_add` and a `match` on the first result.
- **Constructs:** std `checked_add`/`checked_mul` vstd specs (u32/u64/u128/i64)
- **Notes:** Card: `x.checked_mul(y)` returns Some exactly when the int product fits. It also lists the i64 forms and `checked_rem_euclid`. Also note: `i64::rem_euclid` is NOT supported at this pin, and `checked_next_multiple_of` only gives bounds (r >= a, r < a + b), not `r % b == 0`. The None branch may need a short `by (nonlinear_arith)` assert.

#### E048 · Question mark on Option

`question_mark_on_option` · easy · 1-2 min

- **Spec:** Implement `fn dot2(a: u64, b: u64, c: u64, d: u64) -> (r: Option<u64>) ensures r is Some <==> (a * b <= u64::MAX && c * d <= u64::MAX && a * b + c * d <= u64::MAX), r is Some ==> r->0 == a * b + c * d`. The body uses `?` on each `checked_mul` and returns `x.checked_add(y)`.
- **Constructs:** `?` early return on Option in exec fns
- **Notes:** Builds on E047. The probe solution is three lines and verifies without nonlinear help.

#### E049 · Lowest set bit

`lowest_set_bit` · easy · 1-2 min

- **Spec:** Given `spec fn bit(x: u64, k: u32) -> u64 { (x >> k) & 1 }`, implement `fn lowest_bit(x: u64) -> (r: u32) requires x != 0 ensures r < 64, bit(x, r) == 1, forall|k: u32| k < r ==> #[trigger] bit(x, k) == 0`.
- **Constructs:** vstd spec of `u64::trailing_zeros` (bit r set, minimality, r < width); `leading_zeros` on the card
- **Notes:** The solution is one call, `x.trailing_zeros()`. The lesson is that the std spec already gives minimality. The axiom is vstd::std_specs::bits::axiom_u64_trailing_zeros, and u16 has the same spec. A follow-up that proves `x % (1 << tz) == 0` by bit_vector with a quantified requires exceeded rlimit 10, so keep it out. Warms topics 10, 12 and 21.

#### E050 · Truncating cast

`truncating_cast` · easy · 2-3 min

- **Spec:** Implement `fn split16(x: u16) -> (r: (u8, u8)) ensures r.0 == x / 256, r.1 == x % 256`. The low byte must come from `#[verifier::truncate] (x as u8)`. Its value is learned with `assert(lo == x % 256) by (bit_vector) requires lo == #[verifier::truncate] (x as u8);`, and the high byte comes from `(x >> 8) as u8` plus a bit_vector fact `x >> 8 == x / 256`.
- **Constructs:** `#[verifier::truncate]` on exec casts (contrast with E44)
- **Notes:** BANNED: % (the checker skips spec regions). Without the ban, the E44 trick `(x % 256) as u8` trivializes the problem. Probe fact: the stub body `((x / 256) as u8, x as u8)` fails, and a truncating cast verifies but its value is unknown until a bit_vector assert. Warms topics 10, 11 and 14.

#### E051 · Shift is division

`shift_is_division` · easy · 2-3 min

- **Spec:** Using `vstd::arithmetic::power2::pow2` and `vstd::bits`, implement `fn shr_div(x: u64, k: u64) -> (r: u64) requires k < 64 ensures r == x as nat / pow2(k as nat)` (body `x >> k` plus `proof { lemma_u64_shr_is_div(x, k); }`). Then implement `fn kib(x: u64) -> (r: u64) ensures r == x / 1024`, which calls `shr_div(x, 10)` and uses `lemma2_to64()` to learn `pow2(10) == 1024`.
- **Constructs:** vstd::arithmetic::power2 (pow2, lemma2_to64) and vstd::bits shift lemmas
- **Notes:** BANNED: bit_vector (it would prove `x >> 10 == x / 1024` directly). Traps on the card: vstd lemmas are proof mode, so they must sit in `proof { }`. `lemma_u64_shl_is_mul(x, s)` requires `x * pow2(s) <= u64::MAX`, so call `lemma2_to64()` BEFORE it. `lemma_u64_low_bits_mask_is_mod(x, n)` has the form `x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)`.

#### E052 · Calc chain

`calc_chain` · easy · 1-2 min

- **Spec:** Prove `proof fn pow2_three(a: nat, b: nat, c: nat) ensures pow2(a + b + c) == pow2(a) * pow2(b) * pow2(c)` (vstd pow2). The stub provides a `calc! { (==) pow2(a + b + c); { } pow2(a + b) * pow2(c); { } pow2(a) * pow2(b) * pow2(c); }` skeleton with empty justification blocks. The learner fills each block with `lemma_pow2_adds(..)`.
- **Constructs:** `calc!` (vstd::calc_macro, `use vstd::calc_macro::*;`), relation chains (==), (<), (<=)
- **Notes:** The stub with empty blocks fails (an assertion fails inside the calc expansion). Two bare lemma calls without calc also pass, so calc is a scaffold, not enforced. The card shows a mixed `(<)` / `(<=)` chain. Warms topic 01.

#### E053 · Multiset by hand

`multiset_by_hand` · easy · 1-2 min

- **Spec:** Write the body of `spec fn bag(a: int, b: int, c: int) -> Multiset<int>` (stub `Multiset::empty() // TODO`). The frozen lemma `proof fn bag_facts(a: int, b: int, c: int) ensures bag(a,b,c).len() == 3, bag(a,b,c).contains(b), bag(a,a,c).count(a) >= 2, bag(a,b,c) == bag(c,b,a)` must then verify with an empty body.
- **Constructs:** vstd::multiset::Multiset API: empty, insert, singleton, add, count, contains, len
- **Notes:** `use vstd::multiset::Multiset;`. The solution `Multiset::empty().insert(a).insert(b).insert(c)` verifies the lemma automatically, including the order-independence equality and an equality with `singleton(a).add(singleton(b).add(singleton(c)))`. The stub fails. Warms topics 03 and 05.

#### E054 · Middle of a slice

`middle_of_a_slice` · easy · 1 min

- **Spec:** Implement `fn interior(s: &[u64]) -> (r: &[u64]) requires s.len() >= 2 ensures r@ == s@.subrange(1, s@.len() - 1)` by sub-slicing.
- **Constructs:** sub-slices `&s[a..b]` (and `vstd::slice::slice_subrange`), `v.as_slice()`
- **Notes:** Card: `&s[a..b]` and `slice_subrange(s, a, b)` both have the subrange spec, and so does `s.split_at(k)`. `s.to_vec()` is unsupported, so use `vstd::slice::slice_to_vec(s)`. A trap from the probe: `v@.subrange(0, v@.len() / 2)` is a type error (nat vs int), so write `(v.len() / 2) as int`.

#### E055 · Zero a mutable slice

`zero_a_mutable_slice` · easy · 2-3 min

- **Spec:** Implement `fn zero_prefix(s: &mut [u64], k: usize) requires k <= old(s).len() ensures final(s)@.len() == old(s)@.len(), forall|i: int| 0 <= i < k ==> final(s)@[i] == 0, forall|i: int| k <= i < old(s)@.len() ==> final(s)@[i] == old(s)@[i]` with a while loop that writes `s[i] = 0`.
- **Constructs:** `&mut [T]` parameters and IndexMut writes `s[i] = x` (also `v[i] = x` on Vec)
- **Notes:** Builds on E25 (old(v) in invariants). The invariant needs `s@.len() == old(s)@.len()` and the untouched-suffix clause. The card mentions `split_at_mut` and `&mut v.as_mut_slice()[a..b]`, both probed. `slice::swap` and `Vec::swap` are NOT supported.

#### E056 · Concatenate

`concatenate` · easy · 1 min

- **Spec:** Implement `fn concat(a: &Vec<u64>, b: &[u64]) -> (r: Vec<u64>) ensures r@ == a@ + b@` with no loop: clone `a`, then `extend_from_slice(b)`.
- **Constructs:** Vec bulk-op specs: `clone`, `extend_from_slice` (card: `append`, `truncate`, `split_off`)
- **Notes:** All probed: `append(&mut b)` gives a@ + b@. `truncate(n)` gives `subrange(0, n)` when n < len. `split_off(k)` splits at k. `vec![x; n]` and `remove(0)` have specs too. A loop solution also verifies, so the card steers toward the library.

#### E057 · Swap two Vecs

`swap_two_vecs` · easy · 1 min

- **Spec:** Implement `fn order_by_len(a: &mut Vec<u64>, b: &mut Vec<u64>) ensures final(a)@.len() <= final(b)@.len(), (final(a)@ == old(a)@ && final(b)@ == old(b)@) || (final(a)@ == old(b)@ && final(b)@ == old(a)@)`.
- **Constructs:** `std::mem::swap` / `core::mem::swap` on &mut values
- **Notes:** NOTE line: `std::mem::replace` and `std::mem::take` are NOT supported at this pin (replace was probed: 'not supported'). Swap with a temporary instead.

#### E058 · Fixed-size arrays

`fixed_size_arrays` · easy · 2-3 min

- **Spec:** Implement `fn le_u32(b: [u8; 4]) -> (r: u32) ensures r == b@[0] + 256 * b@[1] + 65536 * b@[2] + 16777216 * b@[3]` (little-endian assembly), and `fn put_last(b: &mut [u8; 4], x: u8) ensures final(b)@ == old(b)@.update(3, x)`.
- **Constructs:** `[T; N]` arrays: `a@` view, `a[i]`, `a.len()`, array literals `[0u8; 16]`
- **Notes:** BANNED: from_le_bytes (std and vstd::bytes would trivialize it). Constant multipliers keep the arithmetic linear, so no nonlinear_arith is needed. Warms topics 10, 15 and 20.

#### E059 · Pigeonhole bound

`pigeonhole_bound` · easy · 1-2 min

- **Spec:** Prove `proof fn bounded_set_len(s: Set<int>, n: int) requires n >= 0, forall|x: int| s.contains(x) ==> 0 <= x < n ensures s.len() <= n` with `vstd::set_lib::{set_int_range, lemma_int_range, lemma_len_subset}`.
- **Constructs:** vstd::set_lib lemmas: set_int_range(lo, hi), lemma_int_range, lemma_len_subset
- **Notes:** Solution: `lemma_int_range(0, n); lemma_len_subset(s, set_int_range(0, n));`. NOTE line: every vstd `Set` is finite at this pin. `s.finite()` is deprecated (a warning that it is always true), so do not use it in specs. Warms topics 04, 09 and 12.

#### E060 · Distinct entries are few

`distinct_entries_are_few` · easy · 2-3 min

- **Spec:** Prove `proof fn distinct_bounded(s: Seq<int>, n: int) requires n >= 0, s.no_duplicates(), forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < n ensures s.len() <= n`.
- **Constructs:** `Seq::no_duplicates`, `s.unique_seq_to_set()` (to_set().len() == len), `Seq::to_set`
- **Notes:** Builds on E059: `s.unique_seq_to_set(); lemma_int_range(0, n); lemma_len_subset(s.to_set(), set_int_range(0, n));`. This is the visited-set termination count used by topic 09 BFS/DFS.

#### E061 · HashMap counter

`hashmap_counter` · easy · 2-3 min

- **Spec:** With `use std::collections::HashMap;` and module-level `broadcast use vstd::std_specs::hash::group_hash_axioms;`, implement `fn bump(m: &mut HashMap<u64, u64>, k: u64) requires old(m)@.contains_key(k) ==> old(m)@[k] < u64::MAX ensures final(m)@ == old(m)@.insert(k, if old(m)@.contains_key(k) { (old(m)@[k] + 1) as u64 } else { 1 })` using `m.get(&k)` and `m.insert(k, c)`.
- **Constructs:** std HashMap with its `m@: Map<K, V>` view (vstd::std_specs::hash); card mentions vstd::hash_map::HashMapWithView
- **Notes:** Probed: with u64 keys, insert, get, remove and contains_key need only `group_hash_axioms`, with no `obeys_key_model` assumption (assume is rejected by --no-cheating anyway). `get` returns `Option<&V>`, so the match needs `*v`. Warms topics 06 and 16.

#### E062 · Result and errors

`result_and_errors` · easy · 2-3 min

- **Spec:** Given `enum DigitErr { NotDigit }` and `spec fn is_digit(c: u8) -> bool { b'0' <= c <= b'9' }`, implement `fn digit(c: u8) -> (r: Result<u8, DigitErr>) ensures r is Ok <==> is_digit(c), r is Ok ==> r->Ok_0 == c - b'0'`. Then implement `fn two_digits(a: u8, b: u8) -> (r: Result<u8, DigitErr>) ensures r is Ok <==> is_digit(a) && is_digit(b), r is Ok ==> r->Ok_0 == 10 * (a - b'0') + (b - b'0')`, which uses `?` on `digit`.
- **Constructs:** `Result<T, E>` returns: `Ok`/`Err`, `r is Ok`, `r->Ok_0`, `?` on Result, `matches`
- **Notes:** Builds on E048 (`?` on Option) and E42 (byte literals). The card shows `r matches Ok(x) && x > 3` as an alternative to `->Ok_0`.

#### E063 · Exec equality on enums

`exec_equality_on_enums` · easy · 1 min

- **Spec:** Given `#[derive(PartialEq, Eq, Structural, Clone, Copy)] enum Light { Red, Yellow, Green }`, implement `fn must_stop(v: &Vec<Light>, i: usize) -> (r: bool) requires i < v.len() ensures r <==> v@[i as int] != Light::Green` with exec `!=`.
- **Constructs:** `#[derive(PartialEq, Eq, Structural)]` so exec `==` on enums and structs means spec `==`; Copy enums stored in Vec
- **Notes:** Modeling choice: the derive line is inside the frozen spec region. The lesson is that exec `==` works only because of `Structural`, and the card says a manual `match` is the alternative. A Copy struct in a Vec (`v[0].x`) was also probed. Warms topics 09, 13 and 18.

#### E064 · Struct with a type invariant

`struct_with_a_type_invariant` · easy · 2-3 min

- **Spec:** In `mod iv`, `pub struct Interval { lo: u64, hi: u64 }` has `#[verifier::type_invariant] spec fn inv(self) -> bool { self.lo <= self.hi }` and accessors `pub closed spec fn lo(self) -> int`, `hi(self) -> int`. Implement `pub fn new(a: u64, b: u64) -> (r: Interval)` (r.lo() is min(a, b) and r.hi() is max(a, b)), `pub fn width(&self) -> (r: u64) ensures r == self.hi() - self.lo()` (needs `proof { use_type_invariant(self); }` to rule out underflow), and `pub fn shift_lo(self, d: u64) -> (r: Interval) requires self.lo() + d <= self.hi() ensures r.lo() == self.lo() + d, r.hi() == self.hi()`.
- **Constructs:** `#[verifier::type_invariant]` + `use_type_invariant`, private fields in a `mod`, `pub closed spec fn` observers
- **Notes:** Probe fact for the card: a `&mut self` method that passes `&mut self.field` to a call (e.g. `self.v.push(..)`) is rejected unless the function is marked no_unwind. So invariant-carrying structs use by-value methods or whole-struct reassignment, and Vec-mutating structs use a `wf()` predicate (topics 10, 12, 17). Constructors are checked against the invariant automatically. Warms topics 04, 13, 15, 18 and 20.

#### E065 · Trait with laws

`trait_with_laws` · easy · 2-3 min

- **Spec:** Given `pub trait Monoid { spec fn op(a: int, b: int) -> int; spec fn id() -> int; proof fn law_id(a: int) ensures Self::op(Self::id(), a) == a, Self::op(a, Self::id()) == a; proof fn law_assoc(a: int, b: int, c: int) ensures Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c)); }`, complete `impl Monoid for Mul` (op is a * b, id is 1), with law_assoc proved by nonlinear_arith. Then prove generically `proof fn fold3<M: Monoid>(a: int, b: int, c: int) ensures M::op(M::id(), M::op(M::op(a, b), c)) == M::op(a, M::op(b, c))` from the laws.
- **Constructs:** traits with abstract `spec fn` and `proof fn` (law) members, `impl Trait for S`, generic proof fns over `M: Trait`
- **Notes:** Probe fact: `open spec fn` inside an impl requires both the trait and the struct to be `pub` (otherwise: 'function is marked open but not marked pub'). This is the first trait in the easy tour, while M26 covers exec methods with contracts. Warms topics 05 and 16.

#### E066 · Loop over an iterator

`loop_over_an_iterator` · easy · 2-3 min

- **Spec:** Implement `fn all_below(v: &Vec<u8>, k: u8) -> (r: bool) ensures r <==> forall|i: int| 0 <= i < v@.len() ==> v@[i] < k` with `for x in it: v.iter()` and an early `return false`. The invariant is `forall|j: int| 0 <= j < it.index@ ==> v@[j] < k`.
- **Constructs:** `for x in it: v.iter()` iterator loops, the ghost loop index `it.index@`
- **Notes:** Probe facts for the card: at this pin the for-loop wrapper (VerusForLoopWrapper) has fields `index`, `snapshot`, `iter` and `history`. There is no `pos` or `elements` (the old tutorials use them). `x` is known to equal `v@[it.index@]`, and `v.iter().rev()` also works. A sum over `v@.take(it.index@)` verified too. Warms topic 05.

#### E067 · Higher-order spec predicate

`higher_order_spec_predicate` · easy · 1-2 min

- **Spec:** Write the body of `spec fn all(s: Seq<int>, p: spec_fn(int) -> bool) -> bool` (stub `false // TODO`) so that the frozen lemmas verify. The first is `proof fn all_weaken(s, p, q) requires all(s, p), forall|x: int| #[trigger] p(x) ==> q(x) ensures all(s, q)`, with an empty body. The second is `proof fn client(s: Seq<int>) requires forall|i: int| 0 <= i < s.len() ==> s[i] > 5 ensures all(s, |x: int| x > 0)`, also with an empty body.
- **Constructs:** `spec_fn(A) -> B` types as spec fn parameters; passing spec closures as arguments
- **Notes:** The solution body is `forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i])`. The stub `false` fails on `client`. Builds on E39 (closures). Warms topics 01, 05 and 16.

#### E068 · Your own broadcast lemma

`your_own_broadcast_lemma` · easy · 2-3 min

- **Spec:** For `spec fn tri(n: nat) -> nat` (n + tri(n-1)), make the frozen `proof fn client(s: Seq<nat>) requires forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j] ensures forall|i: int, j: int| 0 <= i <= j < s.len() ==> tri(s[i]) <= tri(s[j])` verify. Declare `broadcast proof fn lemma_tri_mono(m: nat, n: nat) requires m <= n ensures #[trigger] tri(m) <= #[trigger] tri(n) decreases n` (proved by induction) and `broadcast group group_tri { lemma_tri_mono }`, then `broadcast use group_tri;` in client.
- **Constructs:** `broadcast proof fn` with `#[trigger]`, `broadcast group`, using your own group
- **Notes:** The stub (client with an empty body) fails. Monotonicity needs induction, while a plain `tri(n) >= n` would pass with fuel 1, which is why that variant was rejected. Recursive broadcast lemmas are accepted. Write explicit triggers in client's quantifiers to silence the auto-trigger notes. Builds on E10 and E31. Warms topics 01 and 21.

#### E069 · Termination via a proof

`termination_via_a_proof` · easy · 1-2 min

- **Spec:** `spec fn num_digits(n: nat, b: nat) -> nat decreases n via num_digits_decreases { if b < 2 || n < b { 1 } else { 1 + num_digits(n / b, b) } }` is frozen. Prove `#[via_fn] proof fn num_digits_decreases(n: nat, b: nat)` (stub `{ }`) so that termination checks.
- **Constructs:** `decreases .. via f` + `#[via_fn]` proof fns for termination
- **Notes:** Probed: both plain `decreases n` and an empty via_fn fail with 'could not prove termination', because n / b < n is nonlinear for variable b. The solution is `if !(b < 2 || n < b) { assert(n / b < n) by (nonlinear_arith) requires b >= 2, n >= b; }`. The card also shows `decreases x when x >= 0`. Warms topic 01.

#### E070 · Memoized evaluation

`memoized_evaluation` · easy · 1-2 min

- **Spec:** Prove `proof fn fib80() ensures fib(80) == 23416728348467685` for the naive doubly recursive `spec fn fib(n: nat) -> nat`, with `assert(..) by (compute_only)`. The learner must add `#[verifier::memoize]` to fib.
- **Constructs:** `#[verifier::memoize]`, `by (compute_only)` vs `by (compute)`
- **Notes:** Probed: without memoize, `by (compute_only)` reports 'assert_by_compute timed out' even for fib(60). With memoize, fib(80) verifies. Modeling choice: the attribute line must go ABOVE the BEGIN marker so the frozen region is unchanged, and the author must confirm that check.py's spec hash ignores it. Otherwise ship memoize in the stub and make compute_only the lesson. Builds on E35. Warms topic 01.

#### E071 · Tracked map of tokens

`tracked_map_of_tokens` · easy · 2-3 min

- **Spec:** With `pub tracked struct Tok { pub ghost id: int }`, prove `proof fn move_token(tracked m: &mut Map<int, Tok>, from: int, to: int) requires old(m).dom().contains(from), !old(m).dom().contains(to) ensures final(m).dom() == old(m).dom().remove(from).insert(to), final(m)[to] == old(m)[from], forall|k: int| k != from && k != to && old(m).dom().contains(k) ==> #[trigger] final(m)[k] == old(m)[k]` with `tracked_remove` and `tracked_insert`.
- **Constructs:** tracked values: `tracked` params and `let tracked`, Map::tracked_empty / tracked_insert / tracked_remove / tracked_borrow
- **Notes:** The card also shows `vstd::modes::tracked_swap(a, b)` (NOT in the prelude, so it needs the full path) and Option/Seq tracked ops (tracked_take, Seq::tracked_empty, tracked_push, tracked_pop), all probed. Warms topics 06 and 07.

#### E072 · Heap cell with a permission

`heap_cell_with_a_permission` · easy · 2-3 min

- **Spec:** With `use vstd::simple_pptr::*;`, implement `fn incr(p: PPtr<u64>, Tracked(perm): Tracked<&mut PointsTo<u64>>) requires old(perm).pptr() == p, old(perm).is_init(), old(perm).value() < u64::MAX ensures final(perm).pptr() == p, final(perm).is_init(), final(perm).value() == old(perm).value() + 1`. Then implement `fn demo() -> (r: u64) ensures r == 8`, which allocates 7 with `PPtr::new`, calls incr, and frees with `into_inner`.
- **Constructs:** vstd::simple_pptr::{PPtr, PointsTo}: new, read, write, borrow, into_inner; `Tracked<&mut T>` params
- **Notes:** Inside incr, pass `Tracked(&*perm)` to read and `Tracked(perm)` to write. The card mentions vstd::cell::pcell::PCell (new/replace/borrow) and pcell_maybe_uninit::PCell (take/put, is_uninit), both probed, as the same idea for cells. Warms topics 06, 07 and 08.

#### E073 · Ghost variable pair

`ghost_variable_pair` · easy · 2-3 min

- **Spec:** With `use vstd::resource::ghost_var::*;`, prove `proof fn bump(tracked auth: &mut GhostVarAuth<int>, tracked frag: &mut GhostVar<int>) requires old(auth).id() == old(frag).id() ensures final(auth).id() == old(auth).id(), final(frag).id() == old(frag).id(), final(auth)@ == old(frag)@ + 1, final(frag)@ == old(auth)@ + 1` using `auth.agree(frag)` and `auth.update(frag, v)`.
- **Constructs:** ghost resources: vstd::resource::ghost_var::{GhostVarAuth, GhostVar}: new, agree, update, id
- **Notes:** The trap is that the cross clauses (auth from frag, frag from auth) need `agree` first. `GhostVarAuth::<int>::new(0)` returns a tracked (auth, frag) pair with equal ids, which was probed as a returned tracked tuple. Warms topics 07 and 08.

#### E074 · Join a spawned thread

`join_a_spawned_thread` · easy · 2-3 min

- **Spec:** With `use vstd::thread::{spawn, JoinHandle};`, implement `fn par_square(a: u32, b: u32) -> (r: (u64, u64)) ensures r.0 == a * a, r.1 == b * b`. Compute a*a in a spawned closure `move || -> (r: u64) ensures r == a * a { .. }` and b*b on the main thread, then match `h.join()`. The Err branch recomputes a*a.
- **Constructs:** vstd::thread::spawn with a closure `ensures`, JoinHandle::join returning Result
- **Notes:** NOTE line: import spawn and JoinHandle explicitly. Never glob vstd::thread. Both squares need the E16 nonlinear assert. Arc + spawn + an atomic was also probed (verifies). Warms topic 08.

#### E075 · Atomic invariant

`atomic_invariant` · easy · 2-3 min

- **Spec:** Given `pub struct EvenPred;` and `impl InvariantPredicate<int, PermissionU64> for EvenPred { open spec fn inv(k: int, perm: PermissionU64) -> bool { perm.view().patomic == k && perm.view().value % 2 == 0 } }`, implement `fn read_even(at: &PAtomicU64, Tracked(inv): Tracked<&AtomicInvariant<int, PermissionU64, EvenPred>>) -> (r: u64) requires inv.constant() == at.id() ensures r % 2 == 0`. Also implement `fn reset(at: &PAtomicU64, Tracked(inv): Tracked<&AtomicInvariant<..>>) requires inv.constant() == at.id()`, which stores 0. Both use `open_atomic_invariant!(inv => perm => { .. })`.
- **Constructs:** vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant!} over vstd::atomic::{PAtomicU64, PermissionU64}
- **Notes:** Inside the block, use `at.load(Tracked(&perm))` and `at.store(Tracked(&mut perm), 0)`. The invariant must hold again at the block's end, which is why `store(1)` would fail. The card mentions LocalInvariant / open_local_invariant! (probed). Warms topic 08.

#### E076 · Atomics with ghost state

`atomics_with_ghost_state` · easy · 2-3 min

- **Spec:** With `use vstd::atomic_ghost::*;`, declare via `struct_with_invariants!` a `pub struct EvenCounter { pub c: AtomicU64<_, (), _> }` whose `pub open spec fn wf(&self)` says `invariant on c with () is (v: u64, g: ()) { v % 2 == 0 }`. Implement `fn new_counter() -> (r: EvenCounter) ensures r.wf()`, `fn read(ctr: &EvenCounter) -> (r: u64) requires ctr.wf() ensures r % 2 == 0` via `atomic_with_ghost!(&ctr.c => load(); ghost g => { })`, and `fn add_two(ctr: &EvenCounter) requires ctr.wf()`, which uses `compare_exchange(v, v + 2)` when v < 1000.
- **Constructs:** vstd::atomic_ghost: struct_with_invariants!, atomic_with_ghost!, AtomicU64 (card: AtomicU32, AtomicBool)
- **Notes:** Construct with `AtomicU64::new(Ghost(()), 0, Tracked(()))`. add_two is safe only because v is known even from read's ensures, which is the point of the exercise. Probed under --no-cheating. Warms topic 08.

**Features checked (tour):**

| Feature | OK | Evidence |
|---|---|---|
| u128 widening product | yes | `assert((a as u128) * (b as u128) <= u128::MAX) by (nonlinear_arith) requires a <= u64::MAX, b <= u64::MAX; (a as u128) * (b as u128)` with ensures r == a as int * b as int: verified. The i128 analogue from i64 also verified. |
| u128 hi/lo split | yes | `#[verifier::truncate] (p as u64)` + bit_vector `p == (p >> 64) * 0x1_0000_0000_0000_0000 + (p & 0xFFFF_FFFF_FFFF_FFFF)`: verified. A plain `p as u64` gives the 'value may be out of range' recommendation. |
| checked_add / checked_mul (u32, u64, u128, i64) | yes | `w.checked_mul(h)`, `a.checked_add(b)` with `r is Some <==> a + b <= u32::MAX` and `r->0 == ..`: verified. `u128::checked_add` and `i64::checked_add`/`checked_rem` compile. |
| i64::rem_euclid | **no** | error: `core::num::impl&%3::rem_euclid` is not supported. Use `checked_rem_euclid` (ensures r is Some ==> r->0 == a % b, verified) or `checked_div_euclid` (compiles, value unspecified). |
| u64::checked_next_multiple_of | yes | `r is Some ==> r->0 >= a` and `r->0 < a + b` verified. `r is Some ==> r->0 % b == 0` FAILED (not derivable automatically). |
| ? on Option in exec fn | yes | `let x = a.checked_mul(b)?; let y = c.checked_mul(d)?; x.checked_add(y)` verified against the iff spec |
| saturating_add/sub/mul, wrapping_sub, min, max | yes | `a.saturating_sub(b)`, `a.saturating_add(b)`, `a.saturating_mul(b)`, `a.min(b)`, `a.max(b)`, `a.wrapping_sub(b) == (a - b) % 0x1_0000_0000_0000_0000int`: all verified |
| u64/u16 trailing_zeros spec | yes | `x.trailing_zeros()` proves `r < 64, (x >> r) & 1 == 1, forall\|k: u32\| k < r ==> #[trigger] bit(x, k) == 0`. u16: r < 16. `leading_zeros`: r <= 64 verified. |
| #[verifier::truncate] cast value | yes | `let lo = #[verifier::truncate] (x as u8); assert(lo == x % 256) by (bit_vector) requires lo == #[verifier::truncate] (x as u8);` verified. WITHOUT the bit_vector assert, ensures r == x % 256 FAILS. |
| vstd::bits shift lemmas | yes | `use vstd::bits::*; use vstd::arithmetic::power2::*;` `proof { lemma_u64_shr_is_div(x, k); }` gives x >> k == x as nat / pow2(k as nat). `proof { lemma2_to64(); lemma_u64_shl_is_mul(x, 8); }` works, but with lemma2_to64 AFTER: 'precondition not satisfied'. Called outside proof{}: 'cannot call function with mode proof'. |
| lemma_u64_low_bits_mask_is_mod | yes | ensures `x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)` with n < 64 verified. The form `== x as nat % pow2(n)` failed. |
| power2 lemmas | yes | lemma_pow2_adds(a, b), lemma_pow2_pos(a), lemma_pow2_strictly_increases(a, b), lemma2_to64() all verified from vstd::arithmetic::power2::* |
| calc! macro | yes | `use vstd::calc_macro::*;` `calc! { (==) pow2(a+b+c); { lemma_pow2_adds(a + b, c); } pow2(a+b) * pow2(c); { lemma_pow2_adds(a, b); } pow2(a)*pow2(b)*pow2(c); }` verified. Mixed `(<) x; (<) { } y; (<=) { } z;` verified. Empty blocks: 'assertion failed'. |
| Multiset API | yes | `use vstd::multiset::Multiset;` Multiset::empty().insert(x).insert(y).insert(x).count(x) == 2, .len() == 3, .add(..), .contains, Multiset::singleton, equality up to order: verified with an empty body |
| sub-slices and vstd::slice | yes | `&s[1..s.len() - 1]` and `use vstd::slice::*; slice_subrange(s, 1, s.len() - 1)` give r@ == s@.subrange(..). `slice_to_vec(s)`, `s.split_at(1)`, `&v.as_slice()[0..v.len() / 2]` verified |
| &mut slices / IndexMut | yes | `s[0] = 0` gives final(s)@ == old(s)@.update(0, 0). `v[0] = 0` on Vec, `&mut v.as_mut_slice()[1..3]`, `s.split_at_mut(1)` verified |
| Vec bulk ops | yes | clone + extend_from_slice (r@ == a@ + b@), append(&mut b), truncate(n), split_off(k), remove(0), vec![7u8; n] all verified |
| std::mem::swap | yes | `std::mem::swap(a, b)` on &mut Vec and `core::mem::swap` on &mut u64 verified |
| std::mem::replace | **no** | error: `core::mem::replace` is not supported |
| [T; N] arrays | yes | `a@[0]`, `a[2] = 9` on &mut [u64; 4], `a.len() == 4`, literal `[1, 2, 3]` with r@ == seq![1u8, 2, 3], `[0u8; 16]` verified |
| vstd::set_lib pigeonhole | yes | `use vstd::set_lib::*; lemma_int_range(0, n); lemma_len_subset(s, set_int_range(0, n));` verified. `s.finite()` emits a deprecation warning: 'Every Set is always finite'. |
| no_duplicates / unique_seq_to_set | yes | `s.unique_seq_to_set()` gives s.to_set().len() == s.len(), verified |
| std HashMap view | yes | `use std::collections::HashMap;` + `broadcast use vstd::std_specs::hash::group_hash_axioms;` with u64 keys: insert/get/remove/contains_key and m@[k] verified, no assume needed |
| HashMapWithView | yes | `use vstd::hash_map::HashMapWithView;` new/insert/get with m@ verified under group_hash_axioms |
| assume(obeys_key_model) | **no** | error: assume/admit not allowed with --no-cheating |
| VecDeque | yes | `use std::collections::VecDeque;` push_back, pop_front == Some(1u64), d@ == seq![..], len verified |
| vstd::assert_seqs_equal! | yes | `vstd::assert_seqs_equal!(a, b)` and the form `.., i => { }` verified (path-qualified) |
| Result + ? + matches | yes | `r is Ok`, `r->Ok_0`, `let q = div(a, b)?;`, `r matches Ok(x) && x > 3` verified |
| derive Structural equality | yes | `#[derive(PartialEq, Eq, Structural, Clone, Copy)]` on an enum and a struct: exec `==`/`!=` means spec ==. Vec<Light> indexing and `v[0].x` on a Copy struct verified |
| #[verifier::type_invariant] + use_type_invariant | yes | struct in `mod` with private fields, `proof { use_type_invariant(self); }` in &self and `use_type_invariant(&self)` in by-value methods verified |
| type_invariant with &mut field mutation | **no** | `self.v.push(..)` in &mut self: 'this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind' |
| trait with spec fn + proof fn members | yes | `pub trait Monoid { spec fn op..; proof fn law_id(a: int) ensures ..; }` + `impl Monoid for Mul` + generic `proof fn fold3<M: Monoid>` verified. With a non-pub trait/struct: 'function is marked open but not marked pub' |
| Box<dyn Trait> | yes | `fn total(b: &Box<dyn Shape>) -> (r: u64) ensures r == b.area_spec() { b.area() }` and `Box::new(Sq { s: 3 })` coerced to Box<dyn Shape> verified |
| for-iterator loop | yes | `for x in it: v.iter() invariant forall\|j: int\| 0 <= j < it.index@ ==> v@[j] < k` verified. `iter.pos` / `iter.elements`: error E0609 (available fields: index, snapshot, iter, history). `v.iter().rev()` verified |
| core::cmp::Ordering | yes | `a.cmp(&b)` with `ensures r is Less <==> a < b` verified, as is returning Ordering::Less/Equal/Greater |
| spec_fn parameters | yes | `spec fn all(s: Seq<int>, p: spec_fn(int) -> bool)`, passing `\|x: int\| x > 0` verified |
| Seq::reverse / lemma_reverse_to_multiset / lemma_filter_push | yes | `s.lemma_reverse_to_multiset()`, `s.lemma_filter_push(x, \|y: int\| y > 0)` verified |
| broadcast proof fn + broadcast group | yes | `broadcast proof fn lemma_tri_mono(m: nat, n: nat) requires m <= n ensures #[trigger] tri(m) <= #[trigger] tri(n) decreases n`, `broadcast group group_tri { lemma_tri_mono }`, `broadcast use group_tri;` verified (recursive broadcast fn OK) |
| #[verifier::memoize] + by (compute_only) | yes | fib(80) == 23416728348467685 by (compute_only) verified with memoize. Without it, fib(60): 'assert_by_compute timed out' |
| hide / reveal | yes | `hide(f);` on an open spec fn makes `ensures f(x) == x + 1` fail. `reveal(f)` restores it. `#[verifier::opaque]` + reveal verified |
| decreases via #[via_fn] | yes | `decreases n via num_digits_decreases` + `#[via_fn] proof fn` with a nonlinear assert verified. Plain `decreases n` and an empty via fn: 'could not prove termination'. `decreases x when x >= 0` verified |
| #![trigger] multi-trigger | yes | `forall\|a: int, b: int\| #![trigger s[a], s[b]] ..` and `#![trigger f(x), f(y)]` verified |
| #[verifier::inline] spec fn, spec const, int literal suffix | yes | `#[verifier::inline] spec fn page_size() -> int { 4096int }`, `spec const BIG: int = 1_000_000_000_000_000_000_000int;` verified (spec const warns non_snake_case) |
| Seq::flatten | yes | `a.lemma_flatten_push(x)` and `reveal_with_fuel(Seq::flatten, 3)` on a literal verified |
| IMap / ISet / Map::new / Set::range | yes | `use vstd::imap::IMap; IMap::<int,int>::new(\|k\| true, \|k\| 2*k)`, `ISet::<int>::new(..).union(..)` (prelude), `Map::<int,int>::new(set![..], \|k\| k*10).remove(2)`, `Set::<int>::range(0int, 3int)` verified. `Set::range(0, 3)` without suffix: E0283 type annotations needed |
| deep_view and nested Vec mutation | yes | `g.deep_view()[i][j]`, `g[i].set(j, 0)`, `g[i].push(7)` on &mut Vec<Vec<u64>> verified |
| struct update syntax in spec | yes | `S { a: s.a + 1, ..s }` in a spec fn verified |
| tracked Map/Option/Seq ops + tracked_swap | yes | Map::tracked_empty, tracked_insert, tracked_borrow, tracked_remove; `vstd::modes::tracked_swap(a, b)`; Option::tracked_take; Seq::tracked_empty/tracked_push/tracked_pop verified |
| vstd::simple_pptr | yes | `use vstd::simple_pptr::*;` PPtr::<u64>::new(5), borrow, read, write(Tracked(&mut perm), 7), into_inner; `Tracked(perm): Tracked<&mut PointsTo<u64>>` param with pptr()/is_init()/value() verified |
| vstd::cell::pcell and pcell_maybe_uninit | yes | `use vstd::cell::pcell::*;` PCell::new/replace/borrow verified. `use vstd::cell::pcell_maybe_uninit::*;` take/put/is_uninit verified |
| vstd::resource::ghost_var | yes | `use vstd::resource::ghost_var::*;` GhostVarAuth::<int>::new(3) gives a tracked (auth, frag) pair; auth.update(&mut frag, 4), auth.agree(&frag), id() verified |
| vstd::thread spawn/join | yes | `use vstd::thread::{spawn, JoinHandle};` spawn(move \|\| -> (r: u64) ensures r == 2 * a { .. }), match h.join() { Ok(x) => .., Err(_) => .. } verified |
| AtomicInvariant + open_atomic_invariant! over PAtomicU64 | yes | `use vstd::invariant::*; use vstd::atomic::*;` impl InvariantPredicate<int, PermissionU64>, AtomicInvariant::new(at.id(), perm, 0), `open_atomic_invariant!(inv => perm => { r = at.load(Tracked(&perm)); })`, store verified |
| LocalInvariant + open_local_invariant! | yes | LocalInvariant::new(3, 3, 0) and open_local_invariant!(&i => x => { .. }) in exec fn verified |
| atomic_ghost struct_with_invariants! / atomic_with_ghost! | yes | `use vstd::atomic_ghost::*;` struct_with_invariants!{ pub struct EvenCounter { pub c: AtomicU64<_, (), _> } pub open spec fn wf(&self) -> bool { invariant on c with () is (v: u64, g: ()) { v % 2 == 0 } } }; atomic_with_ghost!(&ctr.c => load(); ghost g => { }) and compare_exchange(v, v + 2) verified |
| Arc + spawn + AtomicBool | yes | `use std::sync::Arc;` Arc::new(Flag{..}), clone, spawn(move \|\| atomic_with_ghost!(&f2.b => store(true); ..)) verified |
| vstd::rwlock | yes | `use vstd::rwlock::*;` RwLockPredicate impl, RwLock::new(4, Ghost(Even)), acquire_read/borrow/release_read, acquire_write/release_write verified |
| state_machine! macro | **no** | `use verus_state_machines_macros::state_machine;` error: external_body/assume_specification not allowed with --no-cheating |
| attributes spinoff_prover, rlimit, loop_isolation(false), nonlinear | yes | #[verifier::spinoff_prover], #[verifier::rlimit(20)], #[verifier::loop_isolation(false)], #[verifier::nonlinear] all accepted and verified (rlimit/nonlinear must be BANNED by policy) |
| CLI --triggers / --expand-errors | yes | `--triggers` prints 'automatically chose triggers for this expression'. `--expand-errors` is accepted and reports failing postconditions |

## Topics

| # | Topic | Easy | Medium | Hard | File |
|---|---|---|---|---|---|
| 01 | Specs and proof engineering | 4 | 14 | 7 | [01_specs_and_proof_engineering.md](verus/01_specs_and_proof_engineering.md) |
| 02 | Machine arithmetic and overflow | 4 | 15 | 6 | [02_machine_arithmetic_and_overflow.md](verus/02_machine_arithmetic_and_overflow.md) |
| 03 | Vec and slice algorithms | 3 | 20 | 9 | [03_vec_and_slice_algorithms.md](verus/03_vec_and_slice_algorithms.md) |
| 04 | Structs, View, type invariants | 3 | 12 | 6 | [04_structs_view_type_invariants.md](verus/04_structs_view_type_invariants.md) |
| 05 | Traits, generics, closures, iterators | 3 | 14 | 7 | [05_traits_generics_closures_iterators.md](verus/05_traits_generics_closures_iterators.md) |
| 06 | Heap data structures | 3 | 11 | 8 | [06_heap_data_structures.md](verus/06_heap_data_structures.md) |
| 07 | Ghost and tracked resources | 3 | 13 | 7 | [07_ghost_and_tracked_resources.md](verus/07_ghost_and_tracked_resources.md) |
| 08 | Concurrency | 4 | 13 | 9 | [08_concurrency.md](verus/08_concurrency.md) |
| 09 | Graphs and dynamic programming | 3 | 12 | 7 | [09_graphs_and_dynamic_programming.md](verus/09_graphs_and_dynamic_programming.md) |
| 10 | Bits, bytes, encodings | 3 | 11 | 7 | [10_bits_bytes_encodings.md](verus/10_bits_bytes_encodings.md) |
| 11 | Hardware arithmetic and ISA models | 3 | 13 | 7 | [11_hardware_arithmetic_and_isa_models.md](verus/11_hardware_arithmetic_and_isa_models.md) |
| 12 | Kernel memory management | 3 | 12 | 7 | [12_kernel_memory_management.md](verus/12_kernel_memory_management.md) |
| 13 | Storage engines | 4 | 10 | 8 | [13_storage_engines.md](verus/13_storage_engines.md) |
| 14 | Packet processing and networking | 3 | 12 | 8 | [14_packet_processing_and_networking.md](verus/14_packet_processing_and_networking.md) |
| 15 | Security, sandboxing, crypto arithmetic | 3 | 12 | 6 | [15_security_sandboxing_crypto_arithmetic.md](verus/15_security_sandboxing_crypto_arithmetic.md) |
| 16 | ML/LLM systems | 3 | 13 | 6 | [16_ml_llm_systems.md](verus/16_ml_llm_systems.md) |
| 17 | Memory hierarchy | 4 | 13 | 7 | [17_memory_hierarchy.md](verus/17_memory_hierarchy.md) |
| 18 | RDMA and interconnects | 3 | 12 | 8 | [18_rdma_and_interconnects.md](verus/18_rdma_and_interconnects.md) |
| 19 | GPU kernels (modeled) | 4 | 11 | 7 | [19_gpu_kernels.md](verus/19_gpu_kernels.md) |
| 20 | Trading systems | 3 | 10 | 6 | [20_trading_systems.md](verus/20_trading_systems.md) |
| 21 | Kernel services | 3 | 12 | 7 | [21_kernel_services.md](verus/21_kernel_services.md) |
| 22 | Robot control software | 3 | 13 | 6 | [22_robot_control_software.md](verus/22_robot_control_software.md) |
| 23 | Simulation engine kernels | 4 | 10 | 9 | [23_simulation_engine_kernels.md](verus/23_simulation_engine_kernels.md) |

## Integration changes

Cross-topic edits from the per-language integration pass, already applied above.

- removed `15/esp_anti_replay_window`: Near-duplicate of 14/ipsec_anti_replay_window: same RFC 4303 64-entry window, same accept/reject-exactly spec and ghost accepted set. Topic 14's scope covers sliding windows, so the problem stays there.
- removed `20/token_bucket_throttle`: Same refill-with-min token bucket and admit rule as 14/token_bucket_conformance. Its ghost bound is the t1 = start special case of the hard problem's (sigma, rho) arrival curve. Mention the order-throttle use in 14's GOAL instead.
- removed `08/seqlock_reader_model`: Near-duplicate of 20/seqlock_top_of_book (the same writer/reader seqlock model, with 2 words instead of 4). It is also a medium with a learner-written inv, which breaks BUILD_SPEC §3.7. Topic 20's scope names the seqlock explicitly.
- removed `06/two_stack_queue`: Same queue as 04/two_stack_queue_layered: the view is front plus reversed back, and the reverse-transfer proof is the same. Its rev_onto by-value reversal also repeats 06/linked_stack's reverse (H05).
- removed `13/memtable_upsert`: Overwrite-or-insert into a strictly sorted key Vec is 04/sorted_map_insert_remove's insert, and also 03/insert_sorted (M36). The tombstone payload adds nothing new, and 13 keeps runs through lsm_point_lookup and lsm_compaction_merge.
- removed `20/price_level_book`: Same proof as 04/sorted_map_insert_remove: a sorted-Vec map under a recursive Map view, with insert/overwrite and remove-on-zero. Topic 20 keeps its book representation in price_ladder_best_bid and seqlock_top_of_book.
- removed `20/big_endian_u16_field`: Spec-for-spec duplicate of 15/bounds_checked_read_u16: a bounds-checked big-endian u16 with an Option result and an overflow-safe offset check. 20/itch_add_order_decode already practises bounds-checked BE fields.
- removed `14/network_byte_order_u16`: Subsumed by bounds_checked_read_u16 (moved into 14), which is the same be16 read plus the overflow-safe check. One warm-up per construct.
- removed `10/bitmap_allocator_first_fit`: Near-duplicate of 12/bitmap_frame_allocator: a u64-word bitmap allocator with alloc/free and a per-frame view. Keep the kernel-domain version, and fold in the first-fit clause as a note on 12. Topic 10 keeps bitmap_words_test_set_clear.
- removed `03/heapsort`: Its proof is 06/heap_pop_and_heapify (heapify plus repeated sift-down pop) run in a loop. The sift-down invariants already have a home in 06, and 03 still has 7 hards after this removal.
- removed `02/signed_overflow_sign_bit_tests`: Its core lemmas, ((a^s)&(b^s)) and ((a^b)&(a^s)) as signed add/sub overflow tests, are exactly the V-flag obligations of 11/nzcv_flags_and_conditions. Saturating add is E005. Topic 02 is also the heaviest medium topic (16).
- removed `04/run_length_encoded_seq`: Same flatten-of-(value,count)-runs view and canonical-adjacency invariant as 10/run_length_encoding, and the push case is the same proof step. Topic 04 has 13 mediums without it.
- removed `19/grid_size_ceil_div`: Duplicates 16/blocks_needed (overflow-aware ceiling division, the 16/E-level task), and its characterization is restated as cdiv in 19/launch_covers_each_index_once. It is also too small for medium.
- removed `23/aabb_overlap_test`: Duplicate of 22/aabb_overlap_witness (same 2-D closed AABB overlap, frozen Aabb struct and separating-axis test). It also overlaps existing E36 (Interval intersection), since its spec is just the product of two interval tests with r == overlaps. The 22 entry is stronger because it proves the closed form against an exists-witness. Keep that one, moved into 23 (see move). (robotics/simulation pass)
- removed `22/heartbeat_watchdog_wrapping`: Near-duplicate of planned E084 (Wraparound-safe timer comparison), with the same model: true times as Ghost ints, stamp == t % 2^32, a 2^31 window, and wrapping_sub compared against a bound. The only addition is a first-match scan over channels, which is M029 linear search. 22/wheel_odometry_wrapping_encoders already covers 'wrap model inside a loop' and adds a telescoping-sum invariant. (robotics/simulation pass)
- removed `23/snapshot_ring_restore`: Near-duplicate. The overwrite-oldest bounded ring with a ghost full history (view == a suffix of hist, depth = min(n, C)) is taught by 22/keep_last_lost_count_queue (medium), and the ring core by H022 (Ring buffer queue). 23/rollback_resimulate already freezes the same C-sized snaps ring. The restore-k-from-newest operation belongs there as a hard milestone ('restore k ago returns hist[len-1-k]'), not as a separate medium. (robotics/simulation pass)
- moved `02/sieve` to 03: BUILD_SPEC §2 assigns H07 to topic 03 (sorts, searches and sieves on Vec/slices). The difficulty is divisibility and a nested marking loop, not machine arithmetic. This also refills 03's hard tier after the heapsort removal.
- moved `15/bounds_checked_read_u16` to 14: An attacker-controlled offset with an overflow-safe bounds check is the packet-parsing warm-up that 14/parse_flow and the TLV problems build on. It replaces the removed unchecked network_byte_order_u16 and balances easy tiers (14: 3, 15: 3).
- moved `22/aabb_overlap_witness` to 23: AABB overlap is the basic collision kernel of a physics engine. Its main consumers are 23/brute_force_broad_phase, 23/sweep_and_prune and 23/grid_neighbor_query, which currently freeze Aabb/overlaps from the removed 23 easy. Moving it keeps the witness-based spec and gives 23 its third easy. 22/rrt_tree_safe_paths can still import it, because easies sit flat in verus/easy/. (robotics/simulation pass)
- retiered `08/ticket_lock_model_fifo` medium -> hard: The learner writes inv, which BUILD_SPEC §3.7 allows only in hard protocol problems. The FIFO invariant relating taken, entered, my and serving over N threads is a 40+ line inductive invariant that needs milestones.
- retiered `04/two_stack_queue_layered` hard -> medium: It uses only Stack's verified API. The proof is one transfer loop whose invariant keeps front@.reverse() + back@ constant, plus straightforward method contracts, which is 20-30 min of medium work.
- retiered `16/groupwise_int8_quant` hard -> medium: This is 16/int8_quantize_round per group plus an absmax loop and the (m+126)/127 scale. The only new obligation is |x| <= 127*s from the ceiling, which is medium-sized and not 40-200 lines.
- retiered `23/timing_wheel_tick` easy -> medium: Not a 1-3 min easy. It needs nested Vec<Vec<Ev>> mutation of one slot (IndexMut push, or take/replace), a wf quantified over all slots and events, and a nontrivial step in tick. Showing every due event has t == now needs t % W == now % W together with now <= t < now + W. Re-establishing wf after now += 1 needs a per-slot frame argument. That is a 10-15 min medium with a quantified struct invariant. (robotics/simulation pass)
- retiered `22/multi_robot_reservation_table` hard -> medium: The learner wf is just 'every plan has length H and the plans are pairwise !conflict'. try_reserve is a nested scan (plans x ticks) that refutes an exists. no_collisions follows from wf by instantiation, plus symmetry of bad() if wf is stated only for i < j. That is 15-25 min with no milestone-worthy lemma, so it is a medium. (robotics/simulation pass)
- retiered `22/convex_geofence_mission_check` hard -> medium: mission_ok is a double loop of edge-function sign checks in i64. The leg claim is one nonlinear_arith lemma: the edge function is linear in (X, den), so f((den-t)*w0 + t*w1, den) == (den-t)*f(w0) + t*f(w1) >= 0. The frozen strict-convexity requires is not even needed, because a half-plane intersection is convex. About 20-30 min, medium. (robotics/simulation pass)
- retiered `22/tf2_static_lookup` medium -> hard: Under-tiered. It needs SE(2) quarter-turn algebra lemmas (compose associativity, inv as a left/right inverse, apply/compose homomorphism, each by case split on r), a parent-walking loop with invariant to_root(i) == compose(to_root(cur), acc), exec compose/inv with translation bounds growing to 64 * 2^20, and the frozen apply corollary. That is roughly 60-120 lines with natural milestones, so it is a hard. (robotics/simulation pass)
- retiered `23/timing_wheel_tick` medium -> easy: the audit found that it verifies with no proof text; its lesson is the one construct std::mem::swap on a nested Vec, so it is an easy (audit)

**Gaps the integration pass reported** (not yet filled; the topic pilots decide):

- #[verifier::spinoff_prover] and #[verifier::rlimit(..)] are named in topic 01's BUILD_SPEC scope, but no entry targets them. 01/nonlinear_under_budget only implies an rlimit, so its GOAL should name the attribute.
- by (integer_ring) is never targeted. It is the natural tool for 02/montgomery_redc, 02/barrett_reduction, 02/inverse_mod_2_32_newton_hensel and 01/nonlinear_under_budget, so at least one entry should require it.
- The trusted boundary is never taught as a construct: assume_specification, #[verifier::external_body] and external_fn_specification. Frozen modules such as UserMem, gmem::Buf and mod ct probably rely on them, and the learner never writes one.
- The Easy tour table in plan/catalog/verus.md is empty (BUILD_SPEC §7 expects E046 to about E075). Topic warm-ups introduce, with no tour step: #[verifier::type_invariant], &mut [T] slices, exec closures with requires/ensures, iterators, PPtr/PointsTo, PCell, atomic_with_ghost!/struct_with_invariants!, HashMap view, u128, [T; N] arrays, broadcast proof fn and tracked proof params.
- No HashSet/HashSetWithView, and no String/&str/char handling anywhere (all text is u8 sequences).
- vstd Seq::fold_left/fold_right and their lemmas are never used. Every sum or count is a hand-written drop_last recursion, which is fine but leaves the library folds untaught.
- The shared R21–R60 table (plan/catalog/shared.md) is empty, so no new Verus entry carries an [Rnn] tag. BUILD_SPEC §3.8 requires these to be assigned before building.
- DESIGN §8 Verus checklist: every easy item is covered by E001–E045, and every medium/hard item is covered (shared R02–R20, View, opaque/reveal, fuel, loop/break, loop_isolation, Ghost/Tracked, assert forall, lexicographic decreases, trait specs, Box list, to_multiset, struct invariants, and all ten hard ideas). No checklist gap.
- (robotics/simulation pass) Robotics: a trapezoidal velocity-profile generator (ros2 joint_trajectory_controller / Ruckig-lite). Integer per-tick profile from (x0, v0 = 0) to a target. Spec: |v| <= VMAX, |dv| <= AMAX, the profile reaches the target exactly with v = 0 and never overshoots. joint_limit_filter only clamps one tick and does not plan.
- (robotics/simulation pass) Robotics: behavior-tree tick semantics (BehaviorTree.CPP). A frozen recursive spec tick over an enum tree of Sequence/Fallback/Condition/Action with Success/Failure/Running. The exec version is an iterative tick with an explicit stack and must equal the spec. A medium could also show that a reactive Sequence re-checks earlier conditions every tick.
- (robotics/simulation pass) Robotics: costmap inflation as an exact distance transform (Nav2 InflationLayer). A two-pass L1 or Chebyshev chamfer over a grid; the spec is that every cell holds min over obstacles of the distance, capped at an inflation radius. It is a hard with a clear sound/complete split, and it complements integral_image and logodds.
- (robotics/simulation pass) Robotics: a PWM/H-bridge dead-time interlock (motor driver gate logic). Over a tick trace, the high-side and low-side gates of a leg are never both on, and every switch-over is separated by >= DEADTIME ticks of both off. An easy/medium hardware-safety trace property.
- (robotics/simulation pass) Simulation: continuous collision detection / no tunneling. A swept-AABB or segment-vs-slab time-of-impact test for a fast particle. Spec: the returned earliest t in [0, den] (rational) is the first contact, and no step of the integrator crosses a thin wall undetected. The naive discrete check is shown to miss.
- (robotics/simulation pass) Simulation: a BVH / AABB-tree query (Box2D b2DynamicTree, Bullet dbvt). Frozen containment invariant: each node box contains its children. The query returns exactly the leaves overlapping a probe box, with pruning justified by containment. This is the third broad-phase structure next to brute force, SAP and the uniform grid.
- (robotics/simulation pass) Simulation: a 1-D contact/constraint projection (position-based dynamics, Gauss-Seidel non-penetration). Sorted bodies on a line with radii; one projection sweep yields x[i+1] - x[i] >= r[i] + r[i+1] for all i, preserves order and moves the center of mass by at most a stated bound. The catalog has impulses and integrators but no constraint solver.

**Integration notes:**

- 08/peterson_mutual_exclusion_model is a medium with a learner-written inv, which breaks BUILD_SPEC §3.7. Either freeze inv (and retitle away from 'find the invariant'), or retier to hard. It was left as a note to keep 08's tiers balanced (10 medium / 8 hard after the edits).
- 17/msi_snooping_bus gives its invariant 'in the SKELETON'. Under §3.7, a medium protocol problem's Inv must be a frozen spec predicate, not skeleton text.
- 05/iterate_with_a_named_iterator has exactly E013's spec (all_below(v, k) == forall i. v[i] < k). Change the function (e.g. first index at least k, or count below k) so it is not the same problem with a different loop form.
- 03/swap_slice_entries overlaps E024 (swap two &mut cells) and E031 (the update.update swap spec). 03/multiset_of_a_split overlaps E031's to_multiset broadcast group. Keep both only if their GOALs name the new construct (&mut [T] index assignment; subrange add-multiset lemma).
- 19/lane_and_warp_id and 17/same_cache_line_by_xor are single bit_vector assertions like E029. They are acceptable as domain warm-ups only if each introduces a definition that later problems in its topic reuse.
- Three overflow-safe interval-containment checks remain as warm-ups: 18/mr_bounds_check, 21/access_ok_range_check and bounds_checked_read_u16 (now in 14). Consider dropping 18/mr_bounds_check, since 18/rdma_write_region already contains the MR bounds check.
- 01/fuel (was M19, now easy) overlaps E009 'Unfold pow2 by hand (assert, fuel)'. Its GOAL and guide must make reveal_with_fuel the point, with E009 cross-referenced.
- 07/monotonic_lsn_witnesses (the learner designs an auth + max lower-bound RA) and 08/high_water_mark_tokens (frozen Mono PCM under an atomic) use the same algebra. Have 08 freeze the same carrier shape so its lesson is the atomic invariant, not the algebra again. 07/write_once_register_ra, 07/semaphore_permits_pcm and 08/refcount_pcm_ghost_steps make four or five PCM problems in total; check that each adds a new RA idea.
- 12/tlb_shootdown_deferred_free and 07/epoch_reclamation_sequential share the 'free only after every participant passed the generation' invariant. Cross-reference them in the cheatsheets.
- 20/ab_arbitration_reorder_window and 14/selective_repeat_receiver are both 8-slot modular reorder buffers. They are distinct enough because 20 declares losses and 14 has u32 wraparound, but their skeletons should not share invariant wording.
- 06/hashmap_histogram, 10/byte_histogram (M40) and 03/count_occurrences (M04) share the count spec. That is fine as a progression, but 06's GOAL should stress the HashMap view API.
- 16/kv_block_pool, 07/recycled_ids_stay_unique and 12/single_page_slab are all free-list allocators with a ghost used set. They are acceptable across domains, but each card should point to the earlier one.
- 12 mediums kernel_half_sharing, map_page_in_l1 and write_protect_l4_region carry four-level walk equalities for all va, plus wf/tree/isolation/permissive_upper preservation. Time them honestly; kernel_half_sharing in particular may be hard.
- 12/bitmap_frame_allocator should absorb the first-fit clause from the removed 10/bitmap_allocator_first_fit (Some(f) ==> every g < f is allocated), so that the spec pins the result.
- 18/qp_state_flush has a garbled wf clause ('or Err-pending is impossible, i.e.'). It also says '->Err only via to_error' while allowed() includes any->Err for modify. Fix both before building.
- 11/rv32m_signed_div_rem and 02/euclidean_division_i64 both handle the MIN / -1 corner (truncating with RISC-V results vs Euclidean with None). Cross-reference them so the second does not feel like a repeat.
- 13/torn_page_stamp_check may be medium rather than easy: proving uniform <==> (p == old || p == new) over a 4-sector mask needs per-sector case reasoning.
- Tier counts after the edits (easy/medium/hard): 02 has 4/15/6, still the heaviest medium tier. 03 has 3/20/8, 04 has 3/13/6, 08 has 4/10/8, 10 has 3/11/7, 13 has 4/10/8, 15 has 3/12/6, 19 has 4/11/7 and 20 has 3/10/6. Every topic keeps at least 6 hards.
- (robotics/simulation pass) Counts after these edits. 22: 3 easy (grid_heading_turn, encoder_tick_delta, orientation_without_overflow), 13 medium, 6 hard (integral_image, rrt, segment_intersection, logodds, car_following, tf2_static_lookup). 23: 3 easy (aabb_overlap_witness moved in, xorshift32_step, fixed_timestep_accumulator), 11 medium (timing_wheel_tick added, snapshot_ring_restore removed), 8 hard. That is the top of the 6-8 in other topics. Every one of its hards checks out as genuinely hard: sandpile needs a termination argument, SAP has an output-sensitive cost bound, newton3 needs a double-sum swap, and the rest are similar. The 2-3 gap entries above are better added as mediums than as more hards.
- (robotics/simulation pass) 22/encoder_tick_delta is kept as the warm-up for wheel_odometry_wrapping_encoders, but it is close to planned E084 (same Ghost true-time model and window precondition). Its GOAL must cite E084 and make the new lesson explicit. The new lesson is reconstructing a signed delta: the u16 -> i16 reinterpretation cast is unknown in Verus, so the body branches on wrapping_sub >= 32768 and subtracts 65536. If no such distinction is wanted, remove it and let odometry carry the lesson.
- (robotics/simulation pass) Moved 23/aabb_overlap_witness. Because 23/aabb_overlap_test is removed, brute_force_broad_phase, sweep_and_prune and grid_neighbor_query must take Aabb, wf and the closed-form overlaps spec from the moved easy. One option is a frozen lemma in that easy saying overlaps <==> the exists-witness. Rename the fields consistently (xmin/... vs min_x/...). 22/rrt_tree_safe_paths references the same easy across topics.
- (robotics/simulation pass) 22/keep_last_lost_count_queue is kept, but its GOAL should name H022 (Ring buffer queue) as the base layout and state what is new: overwrite-oldest when full, plus the ghost next/taken accounting that makes the lost count exact.
- (robotics/simulation pass) 23/rollback_resimulate should absorb the removed snapshot ring as a MILESTONE: restore(k) returns hist[len-1-k] and truncates the ghost history.
- (robotics/simulation pass) Consider citing planned M022 (Euclidean division for i64) and M057 (Row-major matrix) in the GOALs of 22/world_point_to_voxel_index and 23/periodic_minimum_image. Their wrap/floor-key parts reuse M022's lesson, so the new content is the in-range Option and flat-index inverse (voxel) and the minimum-image optimality (periodic).
- (robotics/simulation pass) 23/particle_pool_cull overlaps H026 (Sparse set, Briggs-Torczon) on the dense array, slot map and swap-remove layout. It is kept because the bulk cull loop that must not skip the swapped-in element is a new invariant lesson. Its GOAL should reference H026.
- (robotics/simulation pass) 22/bresenham_first_octant -> 22/logodds_raytrace_update and 22/braking_distance_shield -> 22/car_following_shield_forward_sim are intended progressions, not duplicates. The hards should freeze or reuse the medium's spec (the first-octant rule, and stop_dist/brake_*) so the shared part is visibly a prerequisite.
- (robotics/simulation pass) 22/segment_intersection_exact is framed as a simulator wall test, but it stays in 22 with the orientation and geofence cluster it depends on (orientation_without_overflow).

## Change log

| Date | Entry | Change | Reason |
|---|---|---|---|
| 2026-12-02 | all | catalog generated | catalog run (draft → review → integration) |
| 2026-12-02 | topics 22–23 | added | robotics and simulation catalog run (draft → review → integration), then an adversarial audit |
| 2026-12-02 | E046 | reshaped: adds a signed hole (i64 × i64 into i128) | u64 → u128 alone repeats E016 with wider types; i128 adds the two-sided bound |
| 2026-12-02 | E050 | reshaped: ensures x == 256 * r.0 + r.1 | same meaning for u8 parts, and the frozen statement needs no / or % |
| 2026-12-02 | E051 | reshaped: second hole is proof fn shift_ten (x >> 10 == x / 1024) | the exec kib verified with x / 1024 alone, without the shift lemma |
| 2026-12-02 | E053 | reshaped: exact multiplicity clause replaces count(a) >= 2 | the catalog's clauses accepted a wrong bag (three copies of b) |
| 2026-12-02 | E055 | reshaped: requires written on s, not old(s) | follows the &mut convention of topic 03 |
| 2026-12-02 | E056 | reshaped: BANNED: while, for, loop | a loop also solved it; the ban forces the bulk Vec operation |
| 2026-12-02 | E059 | reshaped: lemma_int_range not needed | measured: the range-set facts are known by default at the pin |
| 2026-12-02 | E063 | reshaped: #[derive(Structural)] written by the learner outside the spec | otherwise the taught attribute sits in the frozen spec |
| 2026-12-02 | E064 | reshaped: shift_lo replaced by extend | shift_lo never needed use_type_invariant |
| 2026-12-02 | E065 | reshaped: private trait and struct, plain spec fns | a pub trait needs open/closed spec fns and a pub struct (Traps) |
| 2026-12-02 | E066 | reshaped: BANNED: len, get | otherwise E013's index loop solves it; the ban forces the iterator |
| 2026-12-02 | E067 | reshaped: frozen lemma all_elim added | with only the catalog's lemmas, the body true verified |
| 2026-12-02 | E068 | reshaped: client's body frozen as broadcast use group_tri | a plain lemma call inside assert forall also verified |
| 2026-12-02 | E072 | reshaped: function takes and lends a PointsTo permission | the catalog's demo verified with a bare 8 and never touched the heap |
| 2026-12-02 | E073 | reshaped: trap rewritten | measured: GhostVarAuth::update already ensures agreement at the pin, so no agree call is needed |
| 2026-12-02 | E074 | reshaped: three spec regions (given square, hole square_in_thread, par_square) | forces the JoinHandle predicate route |
| 2026-12-02 | E075 | reshaped: invariant constant carries a ghost parity | EvenPred with ensures r % 2 == 0 was met by return 0 |
| 2026-12-02 | E076 | reshaped: counter holds GhostVarAuth<int>; get ensures r == view | the catalog's stubs verified (r % 2 == 0 met by 0; add_two had no ensures) |
| 2026-12-02 | E080 | dropped | duplicate of the tour's E070 (memoized evaluation by compute_only on a frozen fib) |
| 2026-12-02 | E079 | reshaped: goal pow2(n)*pow2(n) <= pow2(2n + k) | with + 1 one lemma call proved it and the monotonicity step taught nothing |
| 2026-12-02 | M008 | reshaped: lemma_ndigits_bound requires b >= 2, n >= 1 with two plain bounds | same meaning for n >= 1; the guarded form was harder to state and use |
| 2026-12-02 | M013 | kept as planned, each lemma in its own spec region | both bodies are holes |
| 2026-12-03 | M086 (existing) | spec change approved by the user (end of Phase 1) | Fix pass: added `// BANNED: pub, impl` to M086's card (problem.rs and solution.rs, spec regions unchanged) so a helper inside mod bank cannot export a field write, a forged Key or a Vault; refroze verus M086 (banned ['pub','impl']); guide's Hall/Ticket lost their `pub` (no module |
| 2026-12-03 | E077 (existing) | spec change approved by the user (end of Phase 1) | verus E077: BANNED `compute` -> `compute, compute_only, rlimit` (problem.rs and solution.rs, spec regions untouched; verus/specs.json refrozen per ID, banned list now ['compute','compute_only','rlimit'], spec hashes unchanged); cheatsheet Traps bullet updated to name compute_only |
| 2026-12-03 | M001 (existing) | spec change approved by the user (end of Phase 1) | verus M001: reshape (approved): spec region fn check_sorted(v: &Vec<i64>) -> (b: bool) ensures b == sorted(v@), header 10-15 min; fix pass: BANNED line is now `rlimit, forall, exists` (was rlimit), so the loop invariant must be the opaque sorted(v@.subrange(0, i as int)); the gui |
| 2026-12-03 | M002 (existing) | spec change approved by the user (end of Phase 1) | verus M002: added BANNED: rlimit. The spec now names the predicate by its full path, `crate::parity::even`, in every requires/ensures outside the module. The glob `use parity::*;` became `use parity::{even, lemma_even_zero, lemma_even_add2, lemma_even_add};`. lemma_even_combo was |
| 2026-12-03 | M003 (existing) | spec change approved by the user (end of Phase 1) | verus M003: spec adds learner-proved lemma_pow2_strict(a < b ==> pow2(a) < pow2(b)) and lemma_map_strict (strictly_sorted preserved by map_values pow2); BANNED: rlimit. Fix pass: the pow2(a) > 0 step is now described as a missing fact with two routes (lemma_pow2_mono(0, a) or an  |
| 2026-12-03 | M004 (existing) | spec change approved by the user (end of Phase 1) | verus M004: added `// BANNED: rlimit` (topic-01 rule) to the header of problem.rs and solution.rs, right after GOAL. Refroze, so specs.json M004 now has banned ["rlimit"]; the spec hash 4ecde73f53042fd0 is unchanged. Added the standard Traps bullet "`rlimit` is banned" to cheatsh |
| 2026-12-03 | M005 (existing) | spec change approved by the user (end of Phase 1) | verus M005: added `// BANNED: rlimit` to the card (topic-01 rule) in both problem.rs and solution.rs; spec regions unchanged and byte-identical; re-frozen. |
| 2026-12-03 | M006 (existing) | spec change approved by the user (end of Phase 1) | verus M006 reshaped per catalog (b): the spec drops lemma_parity (the % link). It now freezes lemma_even_xor_odd(n): is_even(n) != is_odd(n) and lemma_parity_add(a, b) (is_even(a+b) == (is_even(a) == is_even(b)), is_odd(a+b) == (is_even(a) != is_even(b))), each a separate learner |
| 2026-12-03 | M007 (existing) | spec change approved by the user (end of Phase 1) | verus M007: added `// BANNED: rlimit` (topic-01 rule) after GOAL in problem.rs and solution.rs; added the standard "`rlimit` is banned" Traps bullet to cheatsheet.md; refroze M007 (banned list [] -> ["rlimit"], spec hashes unchanged b8a47fd87aff5009 / d039e24273cc0c3b). |
| 2026-12-03 | M009 (existing) | spec change approved by the user (end of Phase 1) | verus M009: BANNED line is now `while, for, rlimit` (catalog). The GOAL and cheatsheet no longer claim the checker forces `loop` + `break`. They say an early `return` or a recursive helper also passes. |
| 2026-12-03 | M010 (existing) | spec change approved by the user (end of Phase 1) | verus M010: added `// BANNED: rlimit` (topic-01 rule) to problem.rs and solution.rs, refroze specs.json (M010 banned: ["rlimit"], spec hash unchanged 88dfa0ed355e178e), and added a cheatsheet pitfall line on why rlimit is banned. The reviewer's suggested extra `nonlinear` ban was |
| 2026-12-03 | E007 (existing) | spec change approved by the user (end of Phase 1) | verus E007: the spec-region comment in lemma_mul_pos changed from '(This proof style is the subject of E16.)' to '(This proof style is the subject of a later exercise.)' in problem.rs and solution.rs (the spec regions are byte-identical). Refrozen: specs.json E007 spec hash 1c79d |
| 2026-12-03 | E018 (existing) | spec change approved by the user (end of Phase 1) | verus E018: the comment in lemma_pow2_gt's spec region, '// Provided (this is E10).', is now '// Provided.' in both problem.rs and solution.rs, and the spec is refrozen (spec hash 130d5f9d5eef7d71 -> 35bc7f0b9c4952a5). The spec region no longer holds a problem ID. |
| 2026-12-03 | E082 | reshaped | Reshaped from u64 to i64. The catalog's u64 spec (a * b + c, checked_mul then checked_add, `?`) duplicates E047 Checked area (w * h + m, the same specs, and the same 'chaining is exact because the addend is >= 0' point) and E048 Question mark on Option. The ne |
| 2026-12-03 | E083 | reshaped | Spec reshaped from mul_wide(a, b) to fn mul_add_wide(a: u64, b: u64, c: u64, d: u64) -> (r: (u64, u64)) ensures r.0 * 0x1_0000_0000_0000_0000 + r.1 == a * b + c + d. The title is unchanged. |
| 2026-12-03 | M026 | reshaped | Renamed to fit the topic's naming: the dividend x becomes a, the divisor d becomes b, and the magic m becomes c. The frozen locals are q = a / b and m = a % b, and the result is r. The spec fn is magic_ok(b: int, c: int, s: nat), and the shift is s. |
| 2026-12-03 | H009 | reshaped | Time is now 45-75 min (catalog: 1-1.5 h). The topic convention says every by (nonlinear_arith) step appears in the SKELETON in its exact form, so what the learner has left is the loop design and putting the steps together. |
| 2026-12-03 | H013 | reshaped | Time 1-2 h -> 1-1.5 h. The divisibility milestone closes with a 3-call vstd chain, not the ~12-line hint chain the draft reported: lemma_mul_mod_noop_left(tl*ninv, n, R); lemma_mul_is_associative(tl, ninv, n); lemma_mul_mod_noop_right(tl, ninv*n, R). Once (nin |
| 2026-12-03 | H015 | reshaped | Milestones: 2 instead of 3. Catalog milestone 3 (the loop invariant) is not a helper declaration that can have a hole, so the budget invariant `p.left() >= probes_needed((hi - lo) as nat)` is the starred creative clause in the SKELETON's invariant table and ap |
| 2026-12-03 | E089 | reshaped | Replaced headroom(&self) (r == 100 - value(), a u8 subtraction in a &self method) with complement(&mut self) ensures final(self)@ == 100 - old(self)@. Reason: headroom is the same as E064's width (use_type_invariant(self) before a subtraction in a &self method |
| 2026-12-03 | E090 | reshaped | Reshaped the object. The catalog's `Ordered { lo, hi }` with new(a, b) and width() was almost line for line the existing tour problem E064 (Interval with private lo/hi, `inv` lo <= hi, new from min/max, width). The only difference was that the invariant body w |
| 2026-12-03 | M053 | reshaped | get_min is frozen together with its body `self.mins[self.mins.len() - 1]`. That forces O(1): the catalog's scanning loophole is gone, and get_min now pins well_formed from above, as is_time_of_day does in M051. The learner's holes are well_formed (stub false), |
| 2026-12-03 | M059 | reshaped | valid(iv@) is stated pairwise, `forall i < j: iv[i].1 < iv[j].0` plus `lo < hi`, not adjacent-only `iv[i].1 < iv[i+1].0`. It accepts exactly the same lists. This lets lowest use the invariant with no induction. It also makes from_vec teach 'neighbour check, pa |
| 2026-12-03 | M060 | reshaped | Time 30-60 min -> 15-20 min: the catalog's band is outside the medium tier (5-20 min). Once Seq::reverse facts are automatic, the only creative step is the transfer-loop invariant. |
| 2026-12-03 | M064 | reshaped | Newtype impl: AndU8(u8) (op = bitwise and, id() = AndU8(0xFF)) replaces OrU8(u8). OrU8's identity is OrU8(0), so a natural stub for identity() would already be the answer; for AndU8 the stub AndU8(0) // TODO fails. The lesson is unchanged: three laws proved by |
| 2026-12-03 | M066 | reshaped | Spec kept as cataloged: frozen trait LineItem (spec cents -> nat, cents_exec -> (r: u64) ensures r == self.cents()), frozen structs Flat {cents: u32} and PerUnit {qty: u32, unit_cents: u32} with their spec cents in per-impl spec regions, frozen total (recursiv |
| 2026-12-03 | M069 | reshaped | Built as the catalog spec says: compose's signature and its two ensures are frozen (trigger on h.requires((x,)) and on h.ensures((x,), z)), and fee_then_tax is frozen with prices <= 1_000_000 and out[i] == (prices[i] + 50) + (prices[i] + 50) / 10. Learner hole |
| 2026-12-03 | M071 | reshaped | Client reshaped. Old: a client memoizes \|x\| x*x % 1000 and proves that two gets of one slot return equal values. New: frozen lookups(qs: &Vec<usize>, n) ensures out.len() == qs.len() and out[k] == (qs[k] % 1000) * 7 + 3, answered through one Memo of a total  |
| 2026-12-03 | H030 | reshaped | Policy trait: added two abstract spec fns, may_evict(slot) and recent(slot). touch now ensures final(self).recent(slot), and victim ensures old(self).may_evict(s). The catalog's trait had only wf, so the spec could not force get/put to call the policy at all. |
| 2026-12-03 | H033 | reshaped | run's signature changed from `-> (ok: bool) ensures ok` to `-> (r: Option<Vec<S::State>>)`. It ensures `r is Some`, `r->0.len() == choices.len() + 1`, `S::init(r->0[0])`, a `next` chain over neighbours and `safe` at every entry. The trace makes the runner's re |
| 2026-12-03 | H034 | reshaped | simp is defined through two frozen non-recursive spec fns, smart_add(x, y) and smart_mul(x, y). They rewrite on the right child only (y == Lit(0) / Lit(1)), and simp calls them on the simplified children. The rewrite rules are the catalog's. |
| 2026-12-03 | E095 | reshaped | E095 reshaped: added a third frozen fn `incr(p: PPtr<u64>, Tracked(perm): Tracked<&mut PointsTo<u64>>)` requires old(perm).pptr() == p, old(perm).is_init(), old(perm).value() < u64::MAX ensures final(perm).pptr() == p, final(perm).is_init(), final(perm).value( |
| 2026-12-03 | E096 | reshaped | Spec kept byte-for-byte as in the catalog (add_to with old(m)@.dom().contains(k) requires and the `as u64` ensures). |
| 2026-12-03 | M077 | reshaped | The helper is one-directional: ensures forall\|i\| 0 <= i < t.inorder().len() ==> t.keys().contains(#[trigger] t.inorder()[i]). The catalog planned an iff with choose witnesses, but no choose is needed. The learner writes the helper outside the spec regions; t |
| 2026-12-03 | M081 | reshaped | The list shape is now one frozen spec fn, chain3(a, pa, pb, pc): pa is for a, all three cells are init, a.next == Some(pb.pptr()), b.next == Some(pc.pptr()), c.next is None. build3, sum3 and unlink_middle all state their contracts through it. |
| 2026-12-03 | M084 | reshaped | Spec kept as cataloged: struct Chain { buckets: Vec<Vec<(u64, u64)>> }, a frozen well_formed (nb > 0, home clause, distinct keys per bucket), and has(k, v) as an exists over two indices (b, i). The bucket_has fallback was not needed. |
| 2026-12-03 | M085 | reshaped | no_gaps changed shape. It now quantifies over the slot and the key: forall\|j: int, k: u64\| 0 <= j < t.len() && #[trigger] has_key(t, j, k) ==> exists\|dk: int\| #[trigger] reached(t, k, j, dk). The probe chain moved into a new frozen spec fn reached(t, k, j, |
| 2026-12-03 | E097 | reshaped | Reshaped because the catalog spec repeated E071 (Tracked map of tokens). E071 already has the learner remove a token at `from` and insert it at an unused `to`, and its solution is the same two lines. E097 now drops `requires !old(m).contains_key(to)` and adds  |
| 2026-12-03 | M089 | reshaped | Client reshaped: the catalog's round_trip(d, c, Tracked(p), v) -> (u64, Tracked<PointsTo>) is replaced by run_again(d: &mut Dma, c: &PCell<u64>) -> (r: u64). It requires wf, busy and c.id() == buf@, and ensures wf, busy, buf unchanged, r == dev_result(old pend |
| 2026-12-03 | M090 | reshaped | alloc: dropped `requires cells.len() < usize::MAX`. vstd's Vec::push has no length precondition, and the returned index (the old length) always fits in usize. |
| 2026-12-03 | M092 | reshaped | Dropped `reset` (any state -> Reset). Its body is the same update plus register write as configure, with no precondition on the token, so it taught nothing new. The guide's W1 (`w1_switch_off`, any mode -> Off) shows that shape on placeholders instead. |
| 2026-12-03 | M094 | reshaped | I replaced the catalog's `copy(Tracked(r): Tracked<&P>) -> Tracked<P>` with `register_and_share(reg: &mut Registry, name, val) -> Option<(Tracked<P>, Tracked<P>)>`, where P = GhostPersistentPointsTo<u64,u64>. It calls register and then duplicates the receipt.  |
| 2026-12-03 | M095 | reshaped | The entry's methods (`new`, `acquire(&mut self)`, `release(&mut self, ..)`) are now free fns: `new_pool()`, `acquire(pool: &mut IdPool)` and `release(pool: &mut IdPool, id, Tracked(s))`, as in M087. The struct fields and the frozen `spec fn id(&self) -> Loc {  |
| 2026-12-03 | M097 | reshaped | new() is no longer a hole. It is given, with its body, inside the first frozen region as `fn new_pool() -> (pool: Pool) ensures pool.wf(), pool.avail == 3 { Pool { avail: 3, permits: Tracked(Resource::alloc(Tix { n: 3 })) } }`. Any stub that type-checks has to |
| 2026-12-03 | M098 | reshaped | M098: built as planned. The frozen carrier is the private `enum Once { Unit, Pending, Written(u64), Invalid }`, with no shared row (shared.md has no write_once entry). |
| 2026-12-03 | H043 | reshaped | Added a frozen `spec fn prov(&self) -> Provenance { self.rest@.provenance() }` plus provenance clauses. alloc ensures `chunk@.provenance() == old(self).prov()`. release_to requires `p.provenance() == old(self).prov()`. Every fn ensures prov, base and end are u |
| 2026-12-03 | H048 | reshaped | epoch_reclamation_sequential: the ghost retired_at: Map<nat, nat> became an exec `retired: Vec<Option<u64>>`, and the ghost freed: Set<nat> became an exec `freed: Vec<bool>`. reclaim is exec code and has to decide in exec which nodes to free. |
| 2026-12-03 | E106 | reshaped | Topic convention change (affects every 09 problem that uses walks): is_walk's edge clause is triggered on the whole edge term, `forall\|i: int\| 0 <= i < p.len() - 1 ==> #[trigger] edge(g, p[i], p[i + 1])`, not on `p[i]` as the Modeling rules say. Measured at  |
| 2026-12-03 | M113 | reshaped | Spec follows the catalog: spec fn same(id: Seq<usize>, x, y) = id[x] == id[y]; fn union(id: &mut Vec<usize>, a, b) requires a < old(id).len(), b < old(id).len(); ensures final(id).len() == old(id).len() and the two-variable <==> clause. The only addition is an |
| 2026-12-03 | M115 | reshaped | The bound lemma is now one frozen proof fn, lpmax_bound(g, u, k): it requires forward(g), 0 <= u < g.len() and 0 <= k <= g[u].len(), and ensures lpmax(g, u, k) < g.len() - u. Its decreases g.len() - u, k is lexicographic. It replaces the catalog's two learner- |
| 2026-12-03 | M117 | reshaped | R24 harmonization (shared.md): the empty slice is allowed. requires is now a.len() <= 0x7FFF_FFFF (the lower bound 1 <= a.len() is dropped), the ensures use 0 <= x <= k <= a.len(), and so r >= 0. An all-negative input returns 0, not its largest element. Header |
| 2026-12-03 | M111 | reshaped | The 'not placed yet' sentinel is m = ord.len() (pos = vec![m; n]), not n. With n, the slot invariant cannot tell an empty slot from position n when ord.len() > n, and ruling that out takes a pigeonhole argument. ord.len() is above every position. |
| 2026-12-03 | E108 | reshaped | RESHAPED: the catalog spec (lowest set bit of x via x.trailing_zeros()) duplicates the tour problem verus/easy/E049_lowest_set_bit: same title, same slug, same one-call solution. I probed it with the topic's bit(x, i: u64) and r as u64, and it still verifies w |
| 2026-12-03 | M122 | reshaped | The functions are renamed from test/set/clear to test_bit/set_bit/clear_bit, the Linux bitmap API names. The spec is otherwise as in the catalog: bits_view is frozen verbatim, and so are the requires i < w.len() * 64 and ensures with final(w).len() == old(w).l |
| 2026-12-03 | M126 | reshaped | Added a third frozen function, fn parse_header(s: &[u8], b: usize) -> (r: Option<Header>), with requires b + 7 <= s.len() and ensures (r matches Some(h) ==> ser(h) == s@.subrange(b as int, b + 7)), (r is None ==> s[b as int] > 2). It has its own SKELETON and h |
| 2026-12-03 | M128 | reshaped | Exec signatures and ensures are the catalog's, unchanged: encode_group -> (u8,u8,u8,u8) with r == enc_group(..); decode_group -> Option<(u8,u8,u8)> with a Some-soundness clause and an exact None <==> !(all is_b64) clause. The spec fns b64_char(v: u8) -> u8 (to |
| 2026-12-03 | M131 | reshaped | The check lemma is renamed from crc32_check to crc32_check_value, following the topic convention. Its body is already proved with two `by (compute)` asserts inside BEGIN SPEC, so the learner does not fill it in. The GOAL quotes both values: crc32("123456789")  |
| 2026-12-03 | H069 | reshaped | Frozen lemma_table_step generalized from byte-only to any table width k: catalog `lemma_table_step(c: u32, b: u8) ensures crc_byte(c, b) == crc_bits((c ^ (b as u32)) & 0xFF, 8) ^ (c >> 8)` became `proof fn lemma_table_step(c: u32, k: u32) requires k < 32, ensu |
| 2026-12-03 | H070 | reshaped | Added a third frozen spec region: proof fn lemma_chunk_combine(s, t), ensuring (sum_a(s) % 65521 + sum_bytes(t)) % 65521 == sum_a(s + t) % 65521 and (sum_b(s) % 65521 + t.len() * (sum_a(s) % 65521) + wsum(t)) % 65521 == sum_b(s + t) % 65521. Without it a learn |
| 2026-12-03 | E124 | reshaped | E124: dropped the precondition `base <= 0xFFFF_FFFF_FFFF_0000`. For a u64, `base & 0xFFFF == 0` already implies it, and the solution's bit-vector assert verifies without it. The frozen spec is now `requires base & 0xFFFF == 0; ensures base <= r < base + 0x1000 |
| 2026-12-03 | M181 | reshaped | Spec: no separate SecretIdx type. The index is a ct::SecretU64 too, so idx@ is its closed u64 view. Signature: fn ct_lookup(table: &Vec<u64>, idx: &ct::SecretU64) -> (r: ct::SecretU64) requires idx@ < table.len(); ensures r@ == table[idx@ as int]. |
| 2026-12-03 | M183 | reshaped | Spec kept as in the catalog: plain &mut [u8; 32], no BANNED line, no mod ct. A scalar is secret, but this problem proves values, not timing. The GOAL says the intended body is RFC 7748's two branch-free mask lines and points to M179 for constant time. |
| 2026-12-03 | M188 | reshaped | Spec: added a second frozen hole, fn is_beneath(dir: &Vec<Vec<u8>>, p: &Vec<Vec<u8>>) -> (b: bool) ensures b == is_prefix(dir.deep_view(), p.deep_view()). This is the exec component-prefix check. landlock_allowed calls it, so the nested loop (rules x component |
| 2026-12-04 | M194 | reshaped | mask_from_positions no longer takes the whole pos Seq with (1)'s forall as a requires. It takes the query's position id p with `requires p == i - cu[k]`. Reason: with the full forall the lemma verified with an EMPTY body, because pos being a function forces po |
| 2026-12-04 | M202 | reshaped | Kept the catalog spec as written. count(s, x) peels the last element, and rank(e, t) = count(e.subrange(0, t), e[t]). Both are private spec fns in the first spec region. assign requires e.len() <= 65536, ne <= 256, c >= 1 and every e[t] < ne. DROP is written d |
| 2026-12-04 | M203 | reshaped | RETIMED 40-70 min -> 15-20 min. The catalog time was left over from the hard tier and lies outside the medium band (5-20 min). shared.md's change log already records the hard -> medium retier. |
| 2026-12-04 | H107 | reshaped | Dropped `proof fn wf_implies_safe` as a frozen spec region. With the solution's invariant it verified with an empty body, so that region would pass on its own (§12 item 6a). Instead, `m.safe()` / `final(self).safe()` is now a frozen ensures of new, append_toke |
| 2026-12-04 | E113 | reshaped | Spec reshaped from the mixed-radix recombination (bounds plus va == r.0*2^39 + ... + r.4) to the topic's own arithmetic index fns from the Modeling rules. The frozen spec now has spec fn l4i/l3i/l2i/l1i(va: u64) -> nat { (va as nat / 2^k) % 512 } and offset(va |
| 2026-12-04 | M146 | reshaped | Spec as in the catalog, with the frozen M145 model text copied verbatim. `ro(t: Option<Tr>)` is a new frozen spec fn placed after wf. The rule "writes nothing else" is the ensures clause `final(mem)@ == old(mem)@.update(cr3 * 512 + i, final(mem)@[cr3 * 512 + i |
| 2026-12-04 | M147 | reshaped | Fixed the text of the topic add-ons, copied after M145's frozen model, which is unchanged and byte-identical (checked with diff). tree(mem, lvl) is stated over non-leaf entries only: two present non-leaf entries that name the same frame are the same entry. 'cr |
| 2026-12-04 | H078 | reshaped | Shared row R56: header tagged [R56]. To match the row's spec, the frozen safe(s) now has the coherence clause too (every tlb[c] entry equals pt, or its frame is pending with tag > done[c]), as well as the catalog's 'no pt/TLB entry maps a free frame'. |
| 2026-12-04 | H079 | reshaped | Spec as in the catalog: PageTable { mem, cr3, free, lvl: Ghost<Map<nat,nat>> }, frozen wf() = model wf + tree + isolation + permissive_upper + free-list clauses (no repeats, inside mem, not a table, all-zero, mapped by no leaf, 2 MiB ranges included). map_4k(v |
| 2026-12-04 | H082 | reshaped | Spec kept as the catalog describes: a 16-frame pool, MAX_ORDER 4, struct Buddy { free: Vec<(u64,u64)>, alloc: Ghost<Map<nat,nat>> }. wf() is a frozen pool_ok(fr, al) built from named spec fns block_ok, within, apart, buddy and covered. Its clauses: every block |
| 2026-12-04 | H083 | reshaped | Milestones reshaped: catalog milestones 2 (decomposition), 3 (free soundness) and 4 (disjointness) are automatic at the pin (measured: free's three Err returns and alloc's overlap clause verify with no proof, since / and % by literals are linear). They are rep |
| 2026-12-04 | H084 | reshaped | Tagged [R57] (shared row 'Copy-on-write fork refines eager copy'). The header and spec follow its language-neutral statement: an abstraction function from the concrete state to page contents, and write/fork equal to eager-copy semantics pointwise. |
| 2026-12-04 | M252 | reshaped | M252: the map-type test follows Linux, `flags & MAP_TYPE` (MAP_TYPE = 0xf) must equal MAP_SHARED (1) or MAP_PRIVATE (2), instead of 'exactly one of bits 0 and 1'. MAP_SHARED_VALIDATE (3) is left out, and the GOAL names the subset. |
| 2026-12-04 | M254 | reshaped | Added frozen upper(p) = p >> 24 (bits 24-31; x86 keeps PREEMPT_NEED_RESCHED in bit 31) and a frozen same_except_hardirq(a, b) (preempt, softirq, nmi, upper equal). This makes each result fully determined: without upper, a version that clears bits 24-31 would v |
| 2026-12-04 | M255 | reshaped | The frozen constant FIRST_EXTERNAL_VECTOR: u8 = 32 (Linux's name) replaces the bare literal 32 in wf and try_deliver. |
| 2026-12-04 | M259 | reshaped | Frozen names: PAGE = 4096, NPAGES = 16, NFRAMES = 32, and Linux's IOMMU_READ = 1 / IOMMU_WRITE = 2 (the catalog's READ/WRITE renamed). perm_ok(perms, write) is 'perms & bit == bit'. well_formed(table) means 16 entries and every frame < NFRAMES; it is a require |
| 2026-12-04 | H142 | reshaped | Safety predicate reshaped. The catalog's safety was 'every non-Free pid != 0 has a Running parent < NPROC'. Measured: that is already inductive (inv = safety verifies for every op), so nothing was left to find. Frozen safety is now 'NPROC slots, init Running,  |
| 2026-12-04 | H143 | reshaped | Added field num_free: u16 (Linux vq->vq.num_free) and a third safety conjunct num_free == driver_owned().len(); this is what makes the set-cardinality milestone necessary (num_free + 1 overflow, count-vs-set link). |
| 2026-12-04 | H144 | reshaped | H144: M260 (PT_LOAD header checks) is still a scaffold, so H144 freezes its own copy of valid(ph, file_len) from the catalog's M260 spec: seg_ok has 0 < p_memsz, p_filesz <= p_memsz, p_offset + p_filesz <= file_len, p_vaddr + p_memsz <= TASK_SIZE, p_vaddr % 40 |
| 2026-12-04 | H145 | reshaped | dma_access now handles one DMA address (Linux's iommu_iova_to_phys plus the permission check, i.e. M259's translate for each device) instead of a byte range. The spec is `r == translate_spec(dev, iova, write)` plus `r matches Some(pa) ==> isolated(dev, pa)`. T |
| 2026-12-04 | M240 | reshaped | spec_decode's u32 fields are now be(s.subrange(a, a + 4)) as u32, where be(s) = be(s.drop_last()) * 256 + s.last() is a frozen big-endian fold that peels off the last byte. The catalog had an inline b0 * 2^24 + b1 * 2^16 + b2 * 2^8 + b3. Reason: I probed the c |
| 2026-12-04 | M243 | reshaped | Bracket clauses restated without products of sums (equivalent over int). Buy: `t * tick <= px < t * tick + tick` (the catalog had `px < (t + 1) * tick`). Sell: `px <= t * tick < px + tick` (the catalog had `(t - 1) * tick < px <= t * tick`). This keeps the spe |
| 2026-12-04 | M249 | reshaped | Spec as in the catalog: frozen struct Ladder { qty: Vec<u64>, best: Option<usize> }, a frozen wf (written as a match on best), and update(&mut self, level, new_qty) with ensures final(self).wf() and final(self).qty@ == old(self).qty@.update(level, new_qty). Th |
| 2026-12-04 | E111 | reshaped | ensures is `p0 ^ (g5 << 1u32) == wrap(a + b)` with the frozen topic fn `spec fn wrap(x: int) -> u32 { (x % 0x1_0000_0000) as u32 }` in the spec region, not the catalog's `(a ^ b) ^ (g5 << 1u32) == (a + b) as u32`. This follows the topic's Modeling rule ('Modul |
| 2026-12-04 | M134 | reshaped | run is frozen with the cycle applied last: run(st, k) = if k == 0 { st } else { cycle(run(st, (k - 1) as nat)) }. The unfolding run(s, k+1) == cycle(run(s, k)) is then automatic, so the catalog's 'unfolding lemma' construct is dropped. The induction over cycle |
| 2026-12-04 | M135 | reshaped | Dropped vstd lemma_add_mod_noop from Constructs. Measured: wrap(A) == wrap(B) gives wrap(A + z) == wrap(B + z) automatically, because the modulus is the literal 2^32. Removing both lemma calls from the solution still verifies. This congruence is now guide entr |
| 2026-12-04 | M136 | reshaped | Frozen model as planned. struct Mul { acc: u64, mcand: u64, mplier: u32, i: u32 }. cycle(s) has the catalog's semantics, written with typed shifts (`<< 1u64`, `>> 1u32`) and `i: (s.i + 1) as u32`. run(s, k) = cycle(run(s, k - 1)), so the last clock is applied  |
| 2026-12-04 | M137 | reshaped | The bit read is frozen as `spec fn bit(y: u32, i: nat) -> bool { (y as nat / pow2(i)) % 2 == 1 }`, not `((y >> i) & 1) == 1`. The pilot fixed a local recursive pow2 for the topic, and vstd's lemma_u32_shr_is_div is stated over vstd's pow2. vstd's pow2 is opaqu |
| 2026-12-04 | M139 | reshaped | Spec kept as cataloged: frozen signed(), spec fn sra(x, k) = ((x as i32) >> k) as u32, proof fn sra_floor requires k < 32 ensures signed(sra(x, k)) == signed(x) / (pow2(k as nat) as int). pow2 is vstd's (word-level problem using the lemma_u32_shr_is_div family |
| 2026-12-04 | M140 | reshaped | The hardware formulas are frozen the way the catalog's second option suggests: as spec fns adds_hw/subs_hw. Exec adds/subs carry two ensures: `f == adds_hw(a, b)` pins the gates, and `f == adds_flags(a, b)` (likewise subs) needs the proof. No spec regions insi |
| 2026-12-04 | M141 | reshaped | field(w, lo, len) with mask 2^len - 1 became field(w, lo, mask) with a literal mask (0x3F, 0xF, 0xFF, 0x3FF), so no pow2 and no masks built from shifts. bit(w, i) is kept as ((w >> i) & 1) as int. The weights and both zero masks are as the catalog froze them;  |
| 2026-12-04 | M142 | reshaped | Two exec fns `div` and `rem` merged into one `fn div_rem(a: u32, b: u32) -> (r: (u32, u32))` with ensures r.0 == div_isa(a, b), r.1 == rem_isa(a, b). Reason: measured, the sign/magnitude `div` verifies with no proof text at all (the u32 magnitudes from 0u32.wr |
| 2026-12-04 | M143 | reshaped | The method is named `step` instead of `exec`. 'exec' is also the name of Verus's exec mode, and `step` matches the spec's `isa_step`. |
| 2026-12-04 | M144 | reshaped | Exec memory changed from Vec<u8> to a word-wide RAM: Vec<u32> of MEM / 4 = 1024 words, with a frozen byte view bytes(w) = Seq::new(4 * w.len(), \|i\| lane(w[i / 4], i % 4)), where lane(x, k) = ((x >> (8 * k) as u32) & 0xFF) as u8. The ISA-level specs are still |
| 2026-12-04 | H071 | reshaped | Added a frozen ks_carry(a, b, levels, i): the carry into bit i, i > 0 && ks(pg(a, b), levels)[i - 1].g. At i = a.len() it is the carry out. ks_sum's bit i is (a[i] ^ b[i]) ^ ks_carry(a, b, levels, i), which means the same as the catalog formula. The level-coun |
| 2026-12-04 | H077 | reshaped | Frozen theorems are stated on reachable states (pipe_run(p, dmem, init(rf), n)) instead of under the learner's inv: stutter (stall or nothing to fetch => flush unchanged) and commute (=> one isa_step of flush). Added a frozen end-to-end theorem refines: flush( |
| 2026-12-04 | E121 | reshaped | Reshaped the spec. The catalog version (fn seq_lt(a, b) -> bool, ensures r == (0 < (b - a) % 2^32 < 2^31)) is a strict subset of tour problem E084 (Wraparound-safe timer comparison), which already teaches wrapping_sub as a mod-2^w difference plus a half-range  |
| 2026-12-04 | M133 | reshaped | M133: added part (3) proof fn cout_concat(a1, a2, b1, b2, cin) requires a1.len() == b1.len(), a2.len() == b2.len() ensures ripple_cout(a1 + a2, b1 + b2, cin) == ripple_cout(a2, b2, ripple_cout(a1, b1, cin)). It is the payoff of (1) + (2) (carries chain across  |
| 2026-12-04 | M144 | reshaped | Exec memory is a word-wide RAM, not Vec<u8>: m: Vec<u32> of MEM / 4 = 1024 words. Two frozen spec fns give the byte view: lane(x: u32, k: int) -> u32 = (x >> (8 * k) as u32) & 0xFF, and bytes(w) -> Seq<nat> = Seq::new(4 * w.len(), \|i\| lane(w[i / 4], i % 4) a |
| 2026-12-04 | H077 | reshaped | The theorems quantify over reached states, pipe_run(p, dmem, init(rf), n), not over inv(ps). inv is learner-written and outside the spec (BUILD_SPEC §3.7, hard), so no frozen line can mention it. The milestones inv_step and run_inv tie inv to the reached state |
| 2026-12-04 | M176 | reshaped | Added a second frozen hole: `fn find(t: &Vec<(u64, u8)>, k: u64) -> (r: Option<usize>)`. Its ensures say: Some(i) means t[i].0 == k and lookup(t@, k) == Some(t[i].1); None means lookup(t@, k) is None and no entry has key k. handle calls it twice, once for src  |
| 2026-12-04 | H096 | reshaped | on_segment is a free fn `fn on_segment(r: &mut Rx, seq: u32, byte: u8)` with old(r)/final(r), not a method on &mut self. The ghost fields are `nxt: Ghost<nat>` and `sent: Ghost<Seq<u8>>`. |
| 2026-12-05 | E134 | reshaped | Spec reshaped (same meaning): the ensures uses a frozen `spec fn psn_add(p: int, k: int) -> int { (p + k) % 0x100_0000 }`, i.e. `(add(p, k) & 0xFF_FFFF) as int == psn_add(p as int, k as int)`, instead of writing `(p as int + k as int) % 0x100_0000` inline. Thi |
| 2026-12-05 | M218 | reshaped | Uses the frozen topic struct Mr { base, len, rkey: u32, remote_write } unchanged instead of the catalog's MrEntry { valid, key: u8, base, len, flags: u8 }. Each slot stores its full R_Key. The table is MrTable { mrs: Vec<Mr>, gens: Ghost<Seq<nat>> }. |
| 2026-12-05 | M219 | reshaped | Struct renamed from Sender to Credits and try_send renamed to try_consume, following the topic convention that M219 extends E135's Credits. The fields are sent: u64, limit: u64, posted: Ghost<nat>, and the frozen inv is sent <= limit && limit <= posted@. |
| 2026-12-05 | M222 | reshaped | M222: the wf ring-content clause is indexed by entry, not by slot: `forall\|l\| n - 8 <= l < n && 0 <= l ==> slots@[l % 8] == Cqe { wr_id: hist@[l], owner: ((l / 8) % 2) as u8 }` plus `forall\|i\| n <= i < 8 ==> slots@[i].owner == 1`. It is equivalent to the c |
| 2026-12-05 | M224 | reshaped | The ensures quantify over the distance d from the oldest outstanding packet, not over the unbounded PSN s: `forall\|d: int\| 0 <= d < nxt_g - una_g && psn_add(una_g, d) == a ==> una_g' == una_g + d + 1 && retired == d + 1`, plus the matching 'no such d ==> *fi |
| 2026-12-05 | M225 | reshaped | Renamed the exec fn from masked_fa to masked_fetch_add. The isolation proof fn is named lemma_lane_isolated(before, after, add_v, j). Its requires restate masked_fetch_add's forall ensures, add j < 4 and lane(add_v, j) == 0, and its ensures is lane(after, j) = |
| 2026-12-05 | M227 | reshaped | Writer reshaped: the header (line 0) now has a lock bit, and the writer is Lock, then WriteB (writes hist_b(ver+1) to line 1), then Commit. Commit is guarded by line 1 already holding the new b, and it writes the whole header at once: unlocked, ver+1, hist_a(v |
| 2026-12-05 | H121 | reshaped | Packets now carry a 24-bit wire PSN psn_add(isn, k), with isn the initial PSN (< 2^24 at init). Recv accepts only when pkt.psn == psn_add(isn, epsn). Pkt is {psn, num, data}, where num is the true number, used only by the proof; no step reads it. This makes H1 |
| 2026-12-05 | E131 | reshaped | Dropped part (b) (touch(s, w) >> 3 == s >> 3). It uses the same construct as (a), one bit_vector assert, and no later problem needs it. The GOAL still says bits 3-7 are unused and unchanged. The problem now has two holes: plru_protects_two (a) and plru_is_not_ |
| 2026-12-05 | M204 | reshaped | Dropped the exec join(tag, idx, off, ob, ib). The join direction is now the frozen spec fn addr_of. What exec join taught is still covered: shl_is_mul plus pow2_no_overflow in the mask helper, and the product bound idx*P + off < P*Q in split_join. With join ke |
| 2026-12-05 | M205 | reshaped | Dropped the exec encode. With encode_spec frozen as shift/mask code (the modeling rule for the HBM map), an exec encode would just copy it, and the verifier accepts the copy without any proof. |
| 2026-12-05 | M207 | reshaped | RESHAPED geometry: lines are now 8 words, not 1. There are 16 sets and memory is 1024 words; data is one flat Vec<u64> of 128 words, and word i copies address tags[i/8]*128 + i, so tag < 8. Reason: the catalog's one-word-line version verified with no proof at  |
| 2026-12-05 | M208 | reshaped | RESHAPED: the catalog version (one core, a 2-way L1 with l1_lru, plus a DM L2) was built and verified with NO proof annotations at all (measured: 1 verified, body only). So it was a coding exercise, not a verification medium. Now: 4 cores, each with a private  |
| 2026-12-05 | M211 | reshaped | Following BUILD_SPEC §3.7 (medium protocol: frozen Inv), the invariant is no longer only 'given in the SKELETON'. It is a frozen `pub open spec fn well_formed(&self)` with the conjuncts: equal Vec lengths, n <= 64, states <= 2, SWMR, every S/M copy == last, an |
| 2026-12-05 | M214 | reshaped | M214: frozen legal(acts) has two clauses, tRRD (acts[i-1] + 4 <= acts[i]) and tFAW (acts[i-4] + 16 <= acts[i]). The catalog's separate 'nondecreasing' clause is dropped because tRRD implies it, and the GOAL says so. |
| 2026-12-05 | M216 | reshaped | Request ids are u64, not nat: the spec queue is q: Seq<(u64, u64)> and the event is Ev::Arrive(u64, u64). This avoids nat casts in the view. |
| 2026-12-05 | H119 | reshaped | Milestones are now the three obligations plus the induction: init_inv, step_preserves, inv_safe and inv_at. This follows BUILD_SPEC §3.7's hard rule. The catalog's four invariant-clause milestones became the six conjunct groups (roles only, no formulas) in SKE |
| 2026-12-05 | M158 | reshaped | Spec follows the catalog entry. The ensures spells out the old-slot clause as a forall triggered on `#[trigger] slot_off(final(p)@, i)`, with three conjuncts: same off, same len, and equal record subranges. |
| 2026-12-05 | M159 | reshaped | Dropped the lower-bound binary search to fit the 15-20 min budget. range_scan now walks idx from the start with the guard `while j < idx.len() && idx[j].0 < hi` and stops at the first key >= hi, so the early stop is the access-path step that needs sortedness.  |
| 2026-12-05 | M161 | reshaped | The content predicate is named in_tree(t, k, v) (exists i, j with t.leaves[i][j] == (k, v), triggered on t.leaves[i][j]), not has. Verus parses `!has(...)` as its own `has` operator, and the build fails with rustc E0425 "cannot find function `hasnt`". |
| 2026-12-05 | H085 | reshaped | The live sum is two frozen spec fns: live_prefix(p, k), recursive over slots 0..k-1, and live_bytes(p) = live_prefix(p, nslots). wf_d is wf plus the off == 0 guard (the trigger is `#[trigger] slot_off(p, i) != 0`) plus `live_bytes(p) <= PAGE - (HDR + 4*nslots) |
| 2026-12-05 | H086 | reshaped | Shared row: the header is tagged [R40] (catalog/shared.md lists H086 `13/bptree_search_general` in R40's Verus column). |
| 2026-12-05 | H087 | reshaped | Spec as planned: M161's Tree2/in_child/wf copied verbatim. The frozen view is leaf_map(l) (drop_last, then Map::insert of the last pair) and tree_map(ls) (drop_last, then union_prefer_right of the last leaf's map), with view(t) = tree_map(t.leaves@). |
| 2026-12-05 | H089 | reshaped | Milestones changed. The catalog had four proof-style milestones: wf candidate, eviction lemma, miss path, and hit/write. They are now four exec helpers, each a hole: lookup (find the frame holding pid), victim (find any unpinned frame), evict (write back if di |
| 2026-12-05 | H091 | reshaped | Dropped log_ok (strictly increasing LSNs, every pid < 8) from the requires. The solution proves the theorem without it, so the catalog's claim that the statement fails without increasing LSNs is false at this redo_spec. The pageLSN test only ever raises a page |
| 2026-12-05 | E139 | reshaped | The lemma_sector_touched requires is written with the raw division, `base / 32 <= s <= (base + 32 * e - 1) / 32`, as the catalog words it, not as `sector(base) <= s <= sector(base + 32*e - 1)`. Measured: with sector(...) in the requires, the term sector(base)  |
| 2026-12-05 | M229 | reshaped | Spec as catalogued: gid(b, t, bd) = b * bd + t, cdiv(n, bd) = (n + bd - 1) / bd, then lemma_gid_bound, lemma_covered (exists with #[trigger] gid(b, t, bd)) and lemma_unique. lemma_unique keeps the catalog's b1, b2 >= 0 hypotheses. The proof does not need them, |
| 2026-12-05 | M230 | reshaped | Dropped the catalog's `n <= u32::MAX` requires. It is not needed: with blk < g and g == cdiv(n, 128), 128*g <= usize::MAX + 1 because 2^32 and 2^64 are both multiples of 128. Measured: the solution still verifies with the bound removed from the requires and fr |
| 2026-12-05 | M234 | reshaped | Replaced lemma_tail_empty with lemma_slice_len (slice s never ends before it starts and holds at most chunk elements). Measured: partial(s) == 0 under s*chunk >= K verifies with an EMPTY body, because k_start clamps both ends to K and dot(K, x<=K) unfolds to 0 |
| 2026-12-05 | H132 | reshaped | Kernel body frozen (it was a free fn): split spec regions around one invariant gap (`// TODO: invariant`, H127 style) and two proof slots, one in the loop before the mask test and one after the launch. Without this, a sequential write cursor would meet the sam |
| 2026-12-21 | E100 | reshaped | Reshaped because the catalog version (spawn_double returning JoinHandle<u64>) repeats E074. The thread now takes ownership of a cell's PointsTo permission, changes the cell in place and hands the permission back as its result. |
| 2026-12-21 | E101 | reshaped | `fn current(&self) -> r ensures r % 8 == phase@` became the free fn `current_phase(b: &Bump) -> (r: u64) ensures r == b.phase@` (one load, then `v % 8`). As written, `current` had the same one-line solution as entry R1 of E076's guide (an Even atomic). The new |
| 2026-12-21 | E103 | reshaped | E103 reshaped: the catalog's proof fn `bump` had the same signature and lesson as E073, and `agree` was not needed there because `update` already ensures the old values were equal. It is now an exec fn `withdraw(p: (u64, Tracked<GhostVarAuth<int>>), amt, Track |
| 2026-12-21 | M099 | reshaped | The lock stores a frozen struct Accounts { a: u64, b: u64, auth: Tracked<GhostVarAuth<(int, int)>> } instead of the tuple (u64, u64, Tracked<..>). Field names are easier to read, and M092's .borrow()/.borrow_mut() on a Tracked field carries over. The Bank pred |
| 2026-12-21 | M100 | reshaped | Three holes instead of one. The re-probe showed spawn_halves alone is an easy problem, so the learner now also does the overflow reasoning: spawn_halves, lemma_sum_bound (0 <= sum(s) <= s.len() * u32::MAX, by induction) and add_halves(a, b, Ghost(s)) (exec a + |
| 2026-12-21 | M101 | reshaped | alloc_id no longer promises only `id % 4 == lane`. That was E075's proof with 4 in place of 2, and a plain load satisfied it. It now returns `(u64, Tracked<GhostSingleton<nat>>)`: the id is `id_at(lane, n)` = (lane + 4n) mod 2^64, and the GhostSingleton is a r |
| 2026-12-21 | M102 | reshaped | The value/contribution part of the atomic's invariant is now a learner hole: `pub open spec fn tally(v: int, a: int, b: int) -> bool` (stub `true`). The two id clauses stay frozen in the struct. With a frozen invariant, inc and read_total are close to E076; fi |
| 2026-12-21 | M103 | reshaped | read now returns (u64, Tracked<Resource<Mono>>): the value read plus a new token reached(value), as well as proving that the old token's bound is <= the value. With the catalog's u64-only result, two successive reads could not be ordered, so 'monotonic reads'  |
| 2026-12-21 | M104 | reshaped | Added a fourth frozen client, new_rc (returns auth(1) and frag(1) at one loc). The catalog version accepted a wrong valid: `frags < n` passed the laws, clone_tok, drop_tok and no_third (measured). With new_rc it fails at the alloc. |
| 2026-12-21 | M107 | reshaped | no_early_exit restated about the state after a step: requires inv(s), step(s, t, i), t.pc[i] == 0; ensures forall j: t.phase[j] >= t.phase[i]. The catalog form (inv(s), pc[i] == 1, sense == ls[i]) verified with an empty body. The new form fails when empty, als |
| 2026-12-21 | H049 | reshaped | Time 15-20 min -> 30-60 min (the task's band). This is an estimate; no learner run has been done. |
| 2026-12-21 | H050 | reshaped | The atomic invariant is no longer frozen. The learner writes it as the hole `tally(v, g, ids, n)`: signature frozen, body `true // TODO`, following the rule that hard problems leave Inv as a hole and M102's `tally`. The frozen struct's `wf()` refers to it. |
| 2026-12-21 | H051 | reshaped | try_lock and lock_solo are merged. try_lock takes `Tracked(other): Tracked<Option<&Token>>` with `ensures other is Some ==> r is Ok`. In the catalog's design, `Err(Tracked(me))` for try_lock and a constant `false` for locked_inc both verified, so two holes wer |
| 2026-12-21 | H052 | reshaped | The ledger's rule is now a learner hole: `pub open spec fn books(total, reserve, a, b, bud0, bud1) -> bool` has a frozen signature, and the body is found by the learner (as `tally` is in M102). Ledger::inv is frozen and holds the four id equations plus books(. |
| 2026-12-21 | H053 | reshaped | The PCM is only half frozen: the carrier RcP { count, live, receipts, total } and op/unit are frozen, and the learner writes `valid`. With `valid` and the invariant both given, the rest was close to M104 plus one atomic block, too little for a hard problem. |
| 2026-12-21 | H054 | reshaped | Capacity is any N = buf.len() >= 1 instead of 4. With % 4 Verus closed init, step and safe with empty bodies once inv was right. With a variable N the learner must prove that two items less than N apart have different slots (new milestone slots_differ: lemma_f |
| 2026-12-21 | H055 | reshaped | Names follow the M108 draft in its scratch folder (M108 had no repo folder when I read it): struct Node { val, next } instead of a pair, and enum Local with PushNew{node,v} / PushLinked{node,v,seen} / PopSeen{h} / PopNext{h,n} / Done{ret} instead of one Push s |
| 2026-12-21 | H056 | reshaped | The atomic doorway is replaced by Lamport's real one: choosing[] flags, and the three loads of num[k] as three separate steps. With an atomic doorway every number is strictly larger than all others, so ties never happen, the (number, id) order is never needed, |
| 2026-12-21 | M263 | reshaped | Reason for the reshape: the catalog spec needs no proof steps at the pin. With a one-step valid_reset, the loop verifies from the three invariants alone (length, entries, `latched <==> tripped_since_reset(ins@, j - 1)`). The planned 25-line proof block with `c |
| 2026-12-21 | M264 | reshaped | The spec step `next` is `#[verifier::opaque]`. `step` must reveal it, and the slew bound over the trace needs one property of `next`, proved in a learner-written lemma or by a reveal in the loop. Without opacity, `run` was fragile: removing one invariant or th |
| 2026-12-21 | M266 | reshaped | `proof fn inv_safe` is replaced by a closed-loop theorem, to match shared row R68: frozen `run(s, props)` (a fold over Seq<int>, peeling the last proposal) and `never_passes(s, props)`, which ensures `brake_safe(run(s, props))` and `run(s, props).0 <= OBS` for |
| 2026-12-21 | M269 | reshaped | Frozen names fixed: `Pt3 { x, y, z: i32 }`, `VoxelMap { o: Pt3, res: i32, nx, ny, nz: usize }`, and spec fns `in_range`, `wf`, `key_of(m, p) -> (int, int, int)`, `in_map(m, k)`, `flat(m, k)`, `as_int(k)`. The dimensions are struct fields in 1..=512, not consta |
| 2026-12-21 | M273 | reshaped | Convexity precondition corrected: the catalog's 'every consecutive triple has cross > 0' also accepts a five-pointed star drawn in one stroke. Frozen convex_ccw now says every vertex not on edge k is strictly left of edge k, for every k (checked numerically: t |
| 2026-12-21 | M274 | reshaped | `new()` is given with its body inside the first frozen region, as in M268. Its only possible stub, `Schedule { plans: Vec::new() }`, already verifies, so it cannot be a hole. |
| 2026-12-21 | H147 | reshaped | The catalog's frozen corollary apply(t@, p) == apply(inv(to_root(target)), apply(to_root(source), p)) is replaced: it is a group law of the kind the catalog probes r04/r06 and guide probe R3 show verifying with an empty body, so its region would not fail on it |
| 2026-12-21 | H148 | reshaped | The recurrence milestone (pre(x+1,y+1) = pre(x,y+1) + pre(x+1,y) - pre(x,y) + cell) is dropped. build keeps a running total of the current row, so an entry is the entry above plus the total, which is one unfolding of rect. The textbook recurrence overflows u32 |
| 2026-12-21 | H149 | reshaped | path_to also ensures that every path point is in no obstacle (node_free) and that every consecutive pair is collision_free, not only edge_ok. The title's claim is now in the frozen contract, and the learner has to apply edge_ok_is_collision_free to every pair. |
| 2026-12-21 | H151 | reshaped | Two frozen functions instead of one loop: ray_cells(s, e) returns the cells of the ray in order (OctoMap's computeRayKeys), and integrate_beam(l, w, h, s, e) updates the map. The ordered list forces the walk itself to be specified. |
| 2026-12-21 | H152 | reshaped | The horizon K = 100 is gone from the spec. check(s, af) now quantifies over all k >= 0 (both cars brake forever), so the spec no longer depends on a horizon being long enough. The learner has to show that a finite simulation decides it (loop until the follower |
| 2026-12-21 | E149 | reshaped | Added a third spec region, `proof fn stream_never_zero(seed: u32, k: nat) requires seed != 0 ensures stream(seed, k) != 0 decreases k` (induction, two lemma calls). The catalog entry froze `stream` but no statement used it. The lemma gives it a purpose, proves |
| 2026-12-21 | M277 | reshaped | The bounds l <= 2^32 and \|x\|, \|dx\| <= 2^48 are dropped: wrap needs only l >= 1, and min_image only l >= 2 and l even. The specs hold for every i64 without overflow, so the bounds were not needed. The usual idiom (x % l + l) % l now really overflows for l > |
| 2026-12-21 | M278 | reshaped | Harmonized with R65: vstep and run take an arbitrary `f: spec_fn(u32) -> u32`, and verlet_reversible is proved for every f. The header is tagged [R65]. |
| 2026-12-21 | M279 | reshaped | Tagged [R62]. Added the shared row's equal-mass elastic clause to resolve's ensures: m1 == m2 && en == ed && p1 > p2 ==> r == (p2, p1). |
| 2026-12-21 | M280 | reshaped | Three holes, not two: the threshold computation is its own fn, rejection_threshold(n: u32) -> (t: u32) ensures t == threshold(n). draw_below calls it. |
| 2026-12-21 | H153 | reshaped | Time is 45-90 min instead of 1-2 h (author's estimate): the verifier closes the stop argument by itself, and the code is short. |
| 2026-12-21 | H155 | reshaped | Time: 45-90 min instead of 1-2 h (an estimate; no learner run yet). |
| 2026-12-21 | H156 | reshaped | age_and_cull now returns dead: Vec<u32>, the ids that died, each exactly once. New ensures: dead@.no_duplicates() and forall\|id\| dead@.contains(id) <==> old live && old val <= 1. Reason: the engine must know which handles it can reuse, and without it the loo |
| 2026-12-21 | H159 | reshaped | Time: 1-2 h -> 45-90 min (author's estimate; no learner has tried it). |
| 2026-12-21 | H160 | reshaped | Sim.wf is a learner hole outside the spec. To rule out a vacuous wf (`false`, or 'everything is empty'), the spec adds a frozen, fully given `Sim::new` (body inside the region) and a second learner method `Sim::schedule(t, kind)`, whose contract mirrors the qu |
| 2026-12-22 | M285 | added | Shared row R42 (`NEW:` in shared.md): `01_specs_and_proof_engineering/quorum_intersection`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M286 | added | Shared row R43 (`NEW:` in shared.md): `08_concurrency/two_phase_commit_model`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M287 | added | Shared row R44 (`NEW:` in shared.md): `08_concurrency/or_set_add_wins_model`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | M288 | added | Shared row R58 (`NEW:` in shared.md): `08_concurrency/seqlock_reader_model`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | H163 | added | Shared row R45 (`NEW:` in shared.md): `08_concurrency/paxos_agreement_model`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | H161 | added | Shared row R22 (`NEW:` in shared.md): `03_vec_and_slice_algorithms/heapsort`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | H162 | added | Shared row R29 (`NEW:` in shared.md): `06_heap_data_structures/expression_compiler`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | H164 | added | Shared row R49 (`NEW:` in shared.md): `18_rdma_and_interconnects/ring_allreduce`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | H165 | added | Shared row R66 (`NEW:` in shared.md): `23_simulation_engine_kernels/abelian_sandpile_least_action`. Supersedes any earlier note that dropped this problem or put it out of scope. |
| 2026-12-22 | E081–E152 | renumbered | Densify pass (BUILD_SPEC §3.2): E080 was dropped, so E081–E152 became E080–E151. Log rows above and the integration notes use the old numbers. |
| 2026-12-23 | H061 | spec extended | Shared row R28, so that all three languages state it: ranked() is frozen and ensured by new, find, link and union; wf() stays the learner's hole. |
| 2026-12-23 | H071 | spec extended | Shared row R34, so that all three languages state it: added a frozen sequential scan and ks_is_scan; associativity of comb is a frozen check. |
| 2026-12-23 | M210 | spec extended | Shared row R35, so that all three languages state it: load's ensures now say that r is the youngest buffered store to a, else mem[a]. |
| 2026-12-23 | H086 | spec extended | Shared row R40, so that all three languages state it: search's contract is now a full equivalence. |
| 2026-12-23 | M163 | spec extended | Shared row R41, so that all three languages state it: wf now says every set bit is a hash of an inserted key. |
| 2026-12-23 | M189 | spec extended | Shared row R52, so that all three languages state it: added the whole-stack form of 'adding a rule never revokes access'. |
| 2026-12-23 | M180 | spec extended | Shared row R54, so that all three languages state it: added a frozen early-exit compare trace and the proof fn that it leaks. |
| 2026-12-23 | H160 | spec extended | Shared row R64, so that all three languages state it: run_until and schedule now ensure that the queue stays well formed, so sorted. |
