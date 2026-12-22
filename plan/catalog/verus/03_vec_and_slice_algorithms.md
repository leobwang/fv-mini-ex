# Verus 03 · Vec and slice algorithms

Catalog section for `verus/medium|hard/03_vec_and_slice_algorithms/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E084, E085, E086 and M039. The learner solved M039 with no hints: it passed on verifier run 1, and runs 2-9 checked all five checkpoints)

- **Shape.** There is no state machine and no channel, crash or leakage model. Specs are about the contents of the sequence: `final(s)@` against `old(s)@`, plus `Seq`/`Multiset` facts. New problems take `&[u64]`/`&mut [u64]`. Absorbed M0xx/H0xx keep `&Vec`/`&mut Vec` and their frozen text. Reuse these frozen forms verbatim:
  - **Swap:** `ensures final(s)@ == old(s)@.update(i as int, old(s)@[j as int]).update(j as int, old(s)@[i as int])`, with body `let t = s[i]; s[i] = s[j]; s[j] = t;`. Use this hand-written swap in H019's partition too. `i == j` needs no special case.
  - **Split:** `r.0@ + r.1@ == s@`, from `s.split_at(m)` or `(&s[..m], &s[m..])`.
  - **Multiset of a split:** `lemma_split_multiset(s, k)` ensures `s.subrange(0, k).to_multiset().add(s.subrange(k, s.len() as int).to_multiset()) == s.to_multiset()`. Its body is `assert(s =~= front + back); vstd::seq_lib::lemma_multiset_commutative(front, back);`.
  - **Remove:** `spec fn remove_all(t, x)` peels `t.last()`/`t.drop_last()`. Every new recursive Seq spec fn peels from the right like this, with `decreases t.len()`.
  - **Sorted:** use the frozen `sorted` (i < j form) from Modeling rules.
- **Files.**
  - Only `use vstd::prelude::*;` and the `verus! { … } // verus!` wrapper, with fully qualified `vstd::seq_lib::…` calls. No `BANNED` line so far.
  - Easy problems go in `verus/easy/E0xx_<slug>/`. Mediums and hards go in `verus/{medium,hard}/03_vec_and_slice_algorithms/<ID>_<slug>/`. ANNOTATION_EFFECTS links use `../../` for easy and `../../../` for medium/hard.
  - Header line: `// ID | Title | time | constructs` (absorbed problems keep their `[Rnn]` tag). Then GOAL, which defines `old(s)`/`final(s)`, `update`, `+` and `remove_all` in words and states "`s.swap(i, j)` is not supported by Verus at this pin" wherever a swap is natural. Then the standard GUIDE block.
  - Each learner item has `/* SKELETON · <fn>` directly above `// BEGIN SPEC`. HINTS H1–H3 come after `verus!`, with H3 a near-solution. Solutions carry `// WHY:` comments.
- **Naming.** Exercise items are snake_case verbs or nouns (`swap_entries`, `halves`, `compact`, `lemma_split_multiset`). Problem spec fns are private `spec fn`; guide objects are `pub open spec fn`. Indices are `usize` in exec code and `as int` in specs. Loop variables are `r` (read) and `w` (write); a loop over a slice is `for r in 0..s.len()`.
- **SKELETON.**
  - Step 1 is "Read the contract": `requires` uses a bare `s` (the value on entry), `ensures` uses `old(s)`/`final(s)`, and in the body `s` is the current value.
  - Each numbered step ends with its right-aligned tag (`R2`, `R1 R3`, `W2`). For a medium, list the invariants as a table (clause, then a plain gloss, then the tag) and mark the creative one.
  - End with a `Checkpoints.` paragraph that quotes the Verus kind and the clause it points to ("invariant not satisfied at end of loop body" on the written-prefix invariant; "precondition not met: index in bounds for this access" on `s[w] = y`). Measure every checkpoint on the pin.
  - Add one sentence to Checkpoints: "recommendation not met" notes may appear next to these errors and are not extra errors. The M039 learner almost counted them.
- **Guide placeholders (never the exercise's objects; Part W names what it avoids):**
  - E084: a slice of sensor readings (`r1_clear`, `r2_move`, `r3_two_marks`, `w1_rotate_three`).
  - E085: bare slices and Seqs (`r1_split_at`, `r2_open_ranges`, `r3_concat`).
  - E086: `rotate1(s)` over `Seq<int>` (`r1_glue`, `r2_concat`, `w1_rotate1`).
  - M039: `evens(t)`, which peels from the right (`r1_write`, `r2_zero`, `r3_big_to_front`, `r4_shift_left`, `r5_unfold`, `r6_whole`, `w1_even_positions`, `w2_collect_evens`).
  - Later problems may reuse `evens`, `rotate1` and the readings slice. Each guide must still define its own objects.
- **Measured facts (pin 0.2026.09.27):**
  - **Index bounds:** `s[k]` and `s[k] = x` each add "index in bounds". After a failed bounds check Verus assumes it, so only that one error shows.
  - **Swap and set:** `s.swap`/`Vec::swap` give "`core::slice::impl&%0::swap` is not supported". `s.set` needs `SliceAdditionalExecFns` and is deprecated.
  - **Loops forget the slice:** a loop that writes `s` forgets `s.len()`. Every such loop carries `s.len() == old(s).len()`.
  - **Unread suffix:** in-place two-pointer loops need `w <= r` plus the suffix invariant `forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k]`.
  - **When `=~=` is needed:** an `==` between Seqs written directly in `ensures`, `assert` or an invariant is proved element by element with no help (split concatenation, `out.push`, `s[w] = y`). An `=~=` assert is needed only when the equality sits inside a function argument (`to_multiset(…)`, a spec fn). For spec fns: `assert(t.subrange(0, k + 1).drop_last() =~= t.subrange(0, k));` in the body, and `assert(t.subrange(0, t.len() as int) =~= t);` after the loop.
  - **Multisets:** `group_to_multiset_ensures` covers push, remove, insert and update, but not `+`. `+` needs `lemma_multiset_commutative(a, b)`, which gives the fact for exactly those arguments.
  - **Spec integers:** `r + 1` on a `usize` is already `int` in spec code, so write `subrange(0, r as int)` but `subrange(0, r + 1)`.
  - **Tree notation:** `mut_ref_current(old(s))` is `old(s)`, `mut_ref_future(…)` is `final(s)`, and `tmp%` is the checked index.
- **Learner friction to avoid:**
  - `tools/check-file` rejects scratch copies ("not a problem file"). Every later guide header should add the line "`tools/guide_sync.py --verify FILE` (or `--folder PATH`) verifies a scratch copy" and say that checkpoint experiments otherwise edit problem.rs in place.
  - SKELETONs quote invariant text verbatim, so a grep-based toggle hits the comment first. Toggle the last match.
  - Show each R entry at least once in the exercise's index form (`old(s)@`, `usize` index), as W2 does, not only on a plain `Seq t`.
- **Catalog drift:** the M039 card's Notes list `w <= r <= n` and a second "pushed prefix" `=~=` assert. The built solution uses `s.len() == old(s).len()` with `w <= r`, the `drop_last` assert, and the post-loop full-subrange assert. Fix the card before the batches.


**Scope:** Verified array algorithms on Vec and slices in Verus. Searching covers linear, last-occurrence, binary, lower bound and lower bound on a probe budget. Scans have optimality or exactness specs. In-place rearrangement covers reverse, rotate, compaction, partition and minimum-to-front. Then come merging and the full sorts: insertion, merge, quick and heap sort, plus a k-way merge of sorted runs. Boundary: data structures with struct invariants (ring buffer, linked lists, BST, a heap as an ADT) belong to the data-structure topic, and DP tables (LCS) and number theory (sieve, popcount) belong to their own topics. This topic uses `Vec` and slices only as arrays, and its specs are about the contents of the sequence.

**Libraries and features:** From vstd::prelude: Vec and slice views `v@`, plus `Seq` with `subrange`, `update`, `push`, `drop_last`, `filter` and `map_values`. From vstd::seq_lib: `group_to_multiset_ensures` (broadcast), `group_seq_properties` and `lemma_multiset_commutative`. From vstd::multiset::Multiset: `empty`, `add`, `insert`, `count`, `contains` and `len`. From vstd::slice: `slice_subrange` and `slice_to_vec` (`s.to_vec()` is unsupported). Std slice and Vec APIs that have vstd specs: `&s[a..b]`, `&mut s[a..b]`, `split_at`, `split_at_mut`, `s[i] = x`, `v[i] = x`, `as_slice`, `as_mut_slice`, `truncate`, `insert`, `pop`, `clone`, `extend_from_slice`, `append` and `vec![x; n]`. Note: `slice::swap` and `Vec::swap` are NOT supported. M42 uses vstd::arithmetic::div_mod. The probe-budget problem uses `Tracked<&mut T>`, a `pub tracked struct` and `pub closed spec fn` inside a `mod`.

**Modeling rules** (every problem in this topic states these):

- Elements are u64; i64 only where the sign matters, as in the absorbed M02/M03/M05/M28/M29/M44/H03. No floats anywhere. Index variables are usize in exec code and `as int` in specs.
- Sortedness for new problems is frozen as `spec fn sorted(s: Seq<u64>) -> bool { forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j] }`. The absorbed H01/H02 keep their `0 <= i <= j` form, because their specs are already frozen. Both forms are equivalent.
- Every sort or rearrangement spec states the result shape: sorted, or the region facts for a partition. It also states `final(x)@.to_multiset() == old(x)@.to_multiset()` and equal length. A partition spec gives every region plus the multiset.
- Every search spec covers both outcomes. A found index is a witness of the property, and the first or last one if the title says so. Not found means the property fails at every index. A lower bound pins r on both sides: everything in [0, r) is < key, and everything in [r, n) is >= key.
- `&mut` parameters follow the repo convention: in `requires` the parameter is written bare (`requires i < s.len()`, as in M29 and H01). `old(s)` is also accepted there at this pin. `ensures` always relates `old(x)` and `final(x)`. New problems take slices (`&[u64]`, `&mut [u64]`). The absorbed problems keep `&Vec`/`&mut Vec` and their frozen text.
- Swapping is written by hand, with two reads and two index assignments. `s.swap(i, j)` and `v.swap(i, j)` are unsupported at this pin, and every card that swaps says so.
- Complexity is not part of a spec, except where frozen code enforces it. In the probe-budget problem, the array sits behind a module boundary, and each read consumes one unit of an unforgeable `Tracked` budget. Everywhere else, GOAL may name the intended algorithm (two pointers, O(log n), cursor merge), but a slower correct solution is accepted, and the card says so.
- External-merge model (k-way merge). The runs are an in-memory `&Vec<Vec<u64>>`, and each run being sorted is the precondition. There is no I/O, no failure model and no buffer limit. The head of run k is `runs[k][pos[k]]`, read through a cursor vector `pos: Vec<usize>`. A linear scan over the heads stands in for a priority queue.
- Implicit binary heap model (heapsort). The heap is a max-heap on a prefix [0, end) of the slice, with parent(i) = (i - 1) / 2 and children 2i + 1 and 2i + 2. A frozen precondition `s.len() <= usize::MAX / 2` keeps child indices from overflowing.
- Safety only: there are no liveness properties. Termination comes only from `decreases` on loops and recursion: on `hi - lo`, on `old(s).len()`, or on a ghost measure. `#[verifier::exec_allows_no_decreases_clause]` is forbidden by tools/check.py. Without that ban, a non-terminating loop would verify `ensures false`.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E084 | Swap two slice entries | easy | 1-3 min |  |
| E085 | Split a slice into halves | easy | 1-2 min |  |
| E086 | Multiset of a split | easy | 2-3 min |  |
| M029 | Linear search | medium | 5-10 min | M02 |
| M030 | Last occurrence | medium | 5-10 min | M28 |
| M031 | Max element | medium | 5-10 min | M03 |
| M032 | Is sorted | medium | 5-10 min | M06 |
| M033 | Count occurrences | medium | 10-15 min | M04 |
| M034 | Palindrome check | medium | 10-15 min | M14 |
| M035 | Reverse in place | medium | 10-15 min | M05 |
| M036 | Rotate by k | medium | 15-20 min | M42 |
| M037 | Prefix sums | medium | 10-15 min | M15 |
| M038 | Filter evens | medium | 10-15 min | M38 |
| M039 | Remove a value in place | medium | 10-15 min |  |
| M040 | All distinct | medium | 10-15 min | M33 |
| M041 | Longest plateau | medium | 15-20 min | M44 |
| M042 | Binary search | medium | 10-15 min | M07 |
| M043 | Lower bound in a sorted slice | medium | 10-15 min |  |
| M044 | Common element of sorted Vecs | medium | 10-15 min | M45 |
| M045 | Merge two sorted Vecs | medium | 15-20 min | M12 |
| M046 | Dedup a sorted Vec | medium | 15-20 min | M13 |
| M047 | Minimum to front | medium | 10-15 min | M29 |
| M048 | Insert into sorted Vec | medium | 15-20 min | M36 |
| H014 | Two-sum on a sorted Vec | hard | 30-60 min | H09 |
| H015 | Lower bound on a probe budget | hard | 30-50 min |  |
| H016 | Dutch national flag | hard | 40-70 min | H03 |
| H017 | Insertion sort | hard | 45-75 min | H01 |
| H018 | Merge sort | hard | 1-2 h | H02 |
| H019 | Quicksort on a slice | hard | 1-1.5 h |  |
| H020 | K-way merge of sorted runs | hard | 1.5-2 h |  |
| H021 | Sieve of Eratosthenes | hard | 1-2 h | H07 |
| H161 | Heapsort on a slice | hard | 1.5-2 h |  |

#### E084 · Swap two slice entries

`swap_slice_entries` · easy · 1-3 min

- **Spec:** `fn swap_entries(s: &mut [u64], i: usize, j: usize)` requires `i < s.len()` and `j < s.len()`. It ensures `final(s)@ == old(s)@.update(i as int, old(s)@[j as int]).update(j as int, old(s)@[i as int])`. The stub body is `{ }`, which fails.
- **Constructs:** index assignment `s[i] = x` on `&mut [T]`, slice view `s@`, the `final(s)@` update chain
- **Notes:** This is different from E24 (swapping two `&mut u64`) and E31 (the multiset lemma on Seq). Here the new construct is writing into a slice. Card NOTE: `s.swap(i, j)` and `Vec::swap` are unsupported at this pin, and `s.set(i, x)` is deprecated. Read both values before writing. The spec also holds when i == j. This is the swap that H03, quicksort and heapsort reuse.

#### E085 · Split a slice into halves

`split_slice_in_halves` · easy · 1-2 min

- **Spec:** `fn halves(s: &[u64]) -> (r: (&[u64], &[u64]))` ensures `r.0@ + r.1@ == s@` and `r.0.len() == s.len() / 2`; together these pin both halves. The stub is `(s, s) // TODO`, which fails both postconditions.
- **Constructs:** range slicing `&s[a..b]`, `&s[..m]` and `&s[m..]`; `s.split_at(m)`; Seq `+` on slice views
- **Notes:** Re-probed: both slicing forms and split_at verify, and the stub fails. This introduces subslices before quicksort. The card also shows `split_at_mut` and `vstd::slice::slice_subrange`.

#### E086 · Multiset of a split

`multiset_of_a_split` · easy · 2-3 min

- **Spec:** `proof fn lemma_split_multiset(s: Seq<u64>, k: int)` requires `0 <= k <= s.len()` and ensures `s.subrange(0, k).to_multiset().add(s.subrange(k, s.len() as int).to_multiset()) == s.to_multiset()`.
- **Constructs:** `vstd::seq_lib::lemma_multiset_commutative`; rewriting `s` as `s.subrange(0, k) + s.subrange(k, n)` with an `=~=` assert
- **Notes:** Re-probed: an empty body fails even with `broadcast use group_to_multiset_ensures`. The two-line solution verifies. The fact is reused in H02 (its third milestone generalizes it to lo/mid/hi), in quicksort and in the k-way merge.

#### M029 · Linear search

`linear_search` · medium · 5-10 min, was M02

- **Spec:** `fn linear_search(v: &Vec<i64>, key: i64) -> (r: Option<usize>)`. If r is `Some(i)`, then `i < v.len()`, `v[i] == key`, and `v[j] != key` for all j < i (the first occurrence). If r is `None`, then `v[j] != key` for all j.
- **Constructs:** Option<usize> result, while + invariant, early return, forall [R04]
- **Notes:** Absorbed unchanged.

#### M030 · Last occurrence

`last_occurrence` · medium · 5-10 min, was M28

- **Spec:** `fn last_index(v: &Vec<i64>, key: i64) -> (r: Option<usize>)`. If r is `Some(i)`, then `i < v.len()`, `v[i] == key`, and no j with `i < j < v.len()` has `v[j] == key`. If r is `None`, key is absent.
- **Constructs:** backward scan, usize vs int, underflow on `i - 1`
- **Notes:** Absorbed unchanged. It teaches the usize decrement trap, which M02 does not.

#### M031 · Max element

`max_element` · medium · 5-10 min, was M03

- **Spec:** `fn max_element(v: &Vec<i64>) -> (r: i64)` requires `v.len() > 0`. It ensures `v[i] <= r` for all i, and `exists i. v[i] == r`.
- **Constructs:** for loop, forall + exists postcondition, ghost witness index [R05]
- **Notes:** Absorbed unchanged. It sits at the low end of medium and is the topic's first ghost-witness problem.

#### M032 · Is sorted

`is_sorted` · medium · 5-10 min, was M06

- **Spec:** `fn is_sorted(v: &Vec<i64>) -> (b: bool)` ensures `b <==> forall i < j < v.len(). v[i] <= v[j]`. The code checks adjacent pairs, and the proof bridges to all pairs.
- **Constructs:** <==>, pairwise invariant from adjacent checks, counterexample terms [R08]
- **Notes:** Absorbed unchanged.

#### M033 · Count occurrences

`count_occurrences` · medium · 10-15 min, was M04

- **Spec:** Frozen `spec fn count(s: Seq<i64>, x: i64) -> nat`, recursive on drop_last. `fn count_occurrences(v: &Vec<i64>, x: i64) -> (r: usize)` ensures `r == count(v@, x)`.
- **Constructs:** recursive spec on Seq, subrange invariant, =~= inside a spec call [R06]
- **Notes:** Absorbed unchanged.

#### M034 · Palindrome check

`palindrome` · medium · 10-15 min, was M14

- **Spec:** `fn is_palindrome(v: &Vec<u8>) -> (b: bool)` ensures `b <==> forall i < v.len(). v[i] == v[v.len() - 1 - i]`, with an explicit trigger on v[i].
- **Constructs:** two indices, <==>, assert forall with the mirror index, explicit #[trigger] [R17]
- **Notes:** Absorbed unchanged.

#### M035 · Reverse in place

`reverse_in_place` · medium · 10-15 min, was M05

- **Spec:** `fn reverse(v: &mut Vec<i64>)` ensures `final(v).len() == old(v).len()` and `final(v)[i] == old(v)[n - 1 - i]` for all i < n.
- **Constructs:** &mut Vec, two-index swap loop, old(v)/final(v), untouched-middle invariant [R07]
- **Notes:** Absorbed unchanged.

#### M036 · Rotate by k

`rotate_by_k` · medium · 15-20 min, was M42

- **Spec:** `fn rotate(v: &Vec<u64>, k: usize) -> (r: Vec<u64>)` requires `v.len() > 0`. It ensures `r.len() == v.len()` and `r[i] == v[(i + k) % n]` for all i. k may be any usize, so the code must not overflow.
- **Constructs:** % indexing, usize vs int, vstd::arithmetic::div_mod lemmas
- **Notes:** Absorbed unchanged. Needs `use vstd::arithmetic::div_mod::*;`.

#### M037 · Prefix sums

`prefix_sums` · medium · 10-15 min, was M15

- **Spec:** Frozen `spec fn sum(s: Seq<u32>) -> int`, recursive on drop_last. `fn prefix_sums(v: &Vec<u32>) -> (out: Vec<u64>)` requires `v.len() <= 0xFFFF_FFFF`. It ensures `out.len() == v.len() + 1` and `out[i] == sum(v@.subrange(0, i))` for all `i <= v.len()`.
- **Constructs:** recursive sum spec, subrange, =~=, overflow bound invariant [R18]
- **Notes:** Already in the folder format (problem/solution/guide/cheatsheet). Move the folder as is.

#### M038 · Filter evens

`filter_evens` · medium · 10-15 min, was M38

- **Spec:** `fn evens(v: &Vec<u64>) -> (r: Vec<u64>)` ensures `r@ == v@.filter(|x: u64| x % 2 == 0)`.
- **Constructs:** Seq::filter (opaque), reveal(Seq::filter), subrange invariant
- **Notes:** Absorbed unchanged. It is the out-of-place counterpart of the compaction problem that follows.

#### M039 · Remove a value in place

`compact_in_place` · medium · 10-15 min

- **Spec:** Frozen `spec fn remove_all(s: Seq<u64>, x: u64) -> Seq<u64>`, recursive on drop_last: empty for an empty s, otherwise `remove_all(s.drop_last(), x)` when `s.last() == x`, else `remove_all(s.drop_last(), x).push(s.last())`. `fn compact(s: &mut [u64], x: u64) -> (w: usize)` ensures `final(s).len() == old(s).len()`, `w <= final(s).len()` and `final(s)@.subrange(0, w as int) == remove_all(old(s)@, x)`. The stub is `0 // TODO`, which fails whenever old(s) has an element != x.
- **Constructs:** read/write two pointers on `&mut [u64]`; `s[w] = y`; an invariant relating the written prefix to the spec of the read prefix; the unread suffix unchanged
- **Notes:** Reviewer probe r4.rs: the solution verifies with invariants `w <= r <= n`, `s@.subrange(0, w) == remove_all(old(s)@.subrange(0, r), x)` and `forall k in [r, n). s[k] == old(s)[k]`, plus two `=~=` asserts: `old(s)@.subrange(0, r+1).drop_last() =~= old(s)@.subrange(0, r)` and the pushed prefix. Taking a slice forces the work in place. Cells from w on are unspecified, as in a stable `retain` without the truncate; the card says so. It differs from M38: writes trail the reads, and the unread-suffix frame is part of the invariant.

#### M040 · All distinct

`all_distinct` · medium · 10-15 min, was M33

- **Spec:** `fn all_distinct(v: &Vec<u64>) -> (b: bool)` ensures `b <==> forall i < j < v.len(). v[i] != v[j]`. Quadratic nested loops are fine.
- **Constructs:** nested loops, two-index invariant, inner loop restating outer facts, early return
- **Notes:** Absorbed unchanged.

#### M041 · Longest plateau

`longest_plateau` · medium · 15-20 min, was M44

- **Spec:** Frozen `spec fn is_run(s, i, len)`: a block of len >= 1 equal elements starting at i, inside s. `fn longest_plateau(v: &Vec<i64>) -> (r: usize)` requires `v.len() > 0`. It ensures `exists i. is_run(v@, i, r)` and `forall i, len. is_run(v@, i, len) ==> len <= r`.
- **Constructs:** optimality spec (exists + forall), ghost witness, current-run invariant
- **Notes:** Absorbed unchanged.

#### M042 · Binary search

`binary_search` · medium · 10-15 min, was M07

- **Spec:** `fn binary_search(v: &Vec<u64>, key: u64) -> (r: Option<usize>)` requires v sorted (`forall i < j. v[i] <= v[j]`). If r is `Some(i)`, then `i < v.len()` and `v[i] == key`. If r is `None`, key is absent.
- **Constructs:** half-open window invariant, overflow-safe midpoint, restating requires in the loop [R09]
- **Notes:** Absorbed unchanged. Complexity is not in the spec, so a linear scan passes. The probe-budget hard problem is the one that enforces O(log n).

#### M043 · Lower bound in a sorted slice

`lower_bound` · medium · 10-15 min

- **Spec:** Uses the frozen `sorted` (i < j form). `fn lower_bound(s: &[u64], key: u64) -> (r: usize)` requires `sorted(s@)`. It ensures `r <= s.len()`, `forall i in [0, r). s[i] < key` and `forall i in [r, s.len()). key <= s[i]`. The stub is `0 // TODO`.
- **Constructs:** partition-point invariant (no early exit), `&[u64]` slice parameter, overflow-safe midpoint, the sorted requires restated in the loop
- **Notes:** This differs from M07. There is no early exit, and the result is the insertion point: n when every element is smaller, 0 for an empty slice. Both sides are pinned, so r is unique. Invariants: `lo <= hi <= n`, everything left of lo is < key, everything from hi on is >= key. Write the trigger-friendly form `key <= s[i]`. A linear scan also passes, and the card says so. The probe-budget hard problem reuses this spec and enforces log time.

#### M044 · Common element of sorted Vecs

`common_element` · medium · 10-15 min, was M45

- **Spec:** `fn has_common(a: &Vec<u64>, b: &Vec<u64>) -> (r: bool)` requires `sorted(a@)` and `sorted(b@)`. It ensures `r <==> exists i, j. a[i] == b[j]`.
- **Constructs:** two pointers, pair-exclusion invariant, two-witness exists
- **Notes:** Absorbed unchanged. A quadratic scan also meets the spec; GOAL asks for one linear pass.

#### M045 · Merge two sorted Vecs

`merge` · medium · 15-20 min, was M12

- **Spec:** `fn merge(a: &Vec<u64>, b: &Vec<u64>) -> (r: Vec<u64>)` requires `sorted(a@)` and `sorted(b@)`. It ensures `sorted(r@)` and `r@.to_multiset() == a@.to_multiset().add(b@.to_multiset())`.
- **Constructs:** sorted + to_multiset, subrange push rewriting, broadcast use group_to_multiset_ensures [R15]
- **Notes:** Absorbed unchanged.

#### M046 · Dedup a sorted Vec

`dedup_sorted` · medium · 15-20 min, was M13

- **Spec:** `fn dedup(v: &Vec<u64>) -> (r: Vec<u64>)` requires `sorted(v@)`. It ensures r is strictly increasing and `forall x. r@.contains(x) <==> v@.contains(x)`.
- **Constructs:** strictly increasing output, Seq::contains, group_seq_properties [R16]
- **Notes:** Absorbed unchanged.

#### M047 · Minimum to front

`minimum_to_front` · medium · 10-15 min, was M29

- **Spec:** `fn min_to_front(v: &mut Vec<i64>)` requires `v.len() > 0`. It ensures the length is unchanged, `final(v)@.to_multiset() == old(v)@.to_multiset()`, and `final(v)[0] <= final(v)[i]` for all i.
- **Constructs:** to_multiset permutation, swap via set, update-chain view, ghost argmin
- **Notes:** Absorbed unchanged. It is the inner step of selection sort. Selection sort is deliberately not a separate problem: M29 + H01 + heapsort's extraction invariant cover it.

#### M048 · Insert into sorted Vec

`insert_sorted` · medium · 15-20 min, was M36

- **Spec:** `fn insert_sorted(v: &mut Vec<u64>, x: u64)` requires `sorted(v@)`. It ensures `sorted(final(v)@)` and `final(v)@.to_multiset() == old(v)@.to_multiset().insert(x)`.
- **Constructs:** Vec::insert and its Seq::insert view, index shifting, multiset insert
- **Notes:** Absorbed unchanged.

#### H014 · Two-sum on a sorted Vec

`two_sum_sorted` · hard · 30-60 min, was H09

- **Spec:** `fn two_sum(v: &Vec<u64>, t: u64) -> (r: Option<(usize, usize)>)` requires `sorted(v@)`. If r is `Some((i, j))`, then `i < j < v.len()` and `v[i] + v[j] == t` (in spec int arithmetic). If r is `None`, no pair i < j sums to t.
- **Constructs:** two pointers, multi-trigger, pair-exclusion invariant, overflow-safe comparison
- **Milestones:**
  1. spec fn no_pair_outside(s, t, lo, hi): every pair i < j with i < lo or j > hi misses t
  2. proof fn lemma_drop_lo: sorted(s), no_pair_outside(lo, hi), s[lo] + s[hi] < t ==> no_pair_outside(lo + 1, hi)
  3. proof fn lemma_drop_hi: symmetric, for s[lo] + s[hi] > t
- **Notes:** Absorbed unchanged, milestones as in the existing file. The quadratic solution also meets the spec; GOAL asks for O(n).

#### H015 · Lower bound on a probe budget

`lower_bound_probe_budget` · hard · 30-50 min

- **Spec:** Frozen `mod oracle`: `pub struct SortedArray { data: Vec<u64> }` with a private field, plus `pub closed spec fn view(&self) -> Seq<u64>`, `pub fn len(&self) -> (r: usize) ensures r == self.view().len()`, and `pub fn probe(&self, i: usize, Tracked(p): Tracked<&mut Probes>) -> (x: u64)`. probe requires `i < self.view().len()` and `old(p).left() > 0`, and it ensures `x == self.view()[i]` and `final(p).left() == old(p).left() - 1`. `Probes` is a `pub tracked struct` with a private ghost counter and a closed `left()`. Frozen `spec fn probes_needed(n: nat) -> nat`: 0 if n == 0, else `1 + probes_needed(n / 2)`, which is the bit length of n. `fn lower_bound(a: &SortedArray, key: u64, Tracked(p): Tracked<&mut Probes>) -> (r: usize)` requires `sorted(a.view())` and `p.left() >= probes_needed(a.view().len())`. It ensures the same two-sided partition-point spec as the medium lower bound, stated on `a.view()`.
- **Constructs:** cost as an unforgeable Tracked budget, passing `Tracked<&mut T>` in a loop, module privacy and closed spec, induction lemma on a halving recursion, window-size invariant
- **Milestones:**
  1. proof fn lemma_probes_mono(m: nat, w: nat) requires m <= w ensures probes_needed(m) <= probes_needed(w) (decreases w)
  2. proof fn lemma_halve(w: nat, m: nat) requires w >= 1, m <= w / 2 ensures probes_needed(m) + 1 <= probes_needed(w)
  3. loop invariant: p.left() >= probes_needed((hi - lo) as nat), plus the lo/hi partition facts of the medium lower bound
- **Notes:** Re-probed. Direct reads are blocked: `a.data` is a privacy error. A forged budget is blocked too: the constructor is disallowed, `Tracked::assume_new` is unsupported, moving out of `*p` is E0507, `proof_from_false` is private, and `exec_allows_no_decreases_clause` is forbidden by check.py. A linear scan runs out of budget for n >= 3. The probe must be at mid = lo + (hi - lo) / 2: the left window has size floor(w/2) and the right one w - floor(w/2) - 1 <= floor(w/2). Reviewer probe r8.rs: mono is a one-line induction (`if m > 0 { mono(m/2, w/2) }`) and halve is one call; the empty-body mono fails. Solution path: copy the medium invariant, add the budget invariant, prove the two lemmas (about 40 min). The oracle module lives inside the frozen region, bodies included. The stub `0 // TODO` fails.

#### H016 · Dutch national flag

`dutch_flag` · hard · 40-70 min, was H03

- **Spec:** `fn dutch_flag(v: &mut Vec<i64>, p: i64) -> (r: (usize, usize))` ensures the length and multiset are unchanged, `r.0 <= r.1 <= len`, `[0, r.0)` < p, `[r.0, r.1)` == p and `[r.1, len)` > p.
- **Constructs:** 3-way partition, swap, to_multiset, four-region invariant [R19]
- **Milestones:**
  1. proof fn lemma_swap_multiset(s, i, j): the swapped Seq has the same multiset
  2. fn swap(v: &mut Vec<i64>, i, j) with the update-update view and the multiset
- **Notes:** Absorbed unchanged. It prepares the quicksort partition.

#### H017 · Insertion sort

`insertion_sort` · hard · 45-75 min, was H01

- **Spec:** `fn insertion_sort(v: &mut Vec<u64>)` ensures `sorted(final(v)@)` (frozen in the i <= j form) and `final(v)@.to_multiset() == old(v)@.to_multiset()`.
- **Constructs:** in-place sort, adjacent swaps, to_multiset, nested loops [R14]
- **Milestones:**
  1. proof fn lemma_swap_multiset(s, i, j)
  2. fn insert_step(v, i): sorted_prefix(i) ==> sorted_prefix(i + 1), equal multiset, suffix beyond i unchanged
- **Notes:** Absorbed unchanged. Its sorted predicate uses i <= j, which is frozen.

#### H018 · Merge sort

`merge_sort` · hard · 1-2 h, was H02

- **Spec:** `fn merge_sort(v: &Vec<u64>) -> (r: Vec<u64>)` ensures `sorted(r@)` (i <= j form) and `r@.to_multiset() == v@.to_multiset()`. The recursion is top-down.
- **Constructs:** exec recursion with decreases, subrange, merge, multiset of a split [R20]
- **Milestones:**
  1. fn merge(a, b): sorted output, multiset sum
  2. fn sort_range(v, lo, hi) -> sorted copy of v[lo..hi) (decreases hi - lo)
  3. proof fn lemma_split_multiset(s, lo, mid, hi)
- **Notes:** Absorbed unchanged. The easy warm-up 'Multiset of a split' introduces its third milestone, and M12 is its first.

#### H019 · Quicksort on a slice

`quicksort` · hard · 1-1.5 h

- **Spec:** Uses the frozen `sorted` (i < j form). `fn quicksort(s: &mut [u64])` ensures `final(s).len() == old(s).len()`, `sorted(final(s)@)` and `final(s)@.to_multiset() == old(s)@.to_multiset()`. `decreases old(s).len()` is part of the frozen signature. The stub body is `{ }`.
- **Constructs:** Lomuto partition with a pivot index; recursion on disjoint subslices via `split_at_mut`; ghost snapshots of subslice views; transferring a bound through multiset equality; sorted concatenation
- **Milestones:**
  1. fn partition(s: &mut [u64]) -> (p: usize): requires s.len() > 0; ensures p < len, equal length and multiset, forall k < p. s[k] <= s[p], forall k > p. s[p] < s[k] (Lomuto, pivot = last element, hand-written swap)
  2. proof fn lemma_bound_by_multiset(a: Seq<u64>, b: Seq<u64>, x: u64): a.to_multiset() == b.to_multiset() and every element of a <= x ==> every element of b <= x (and the < version)
  3. proof fn lemma_sorted_concat(a, x, b): sorted(a), sorted(b), every element of a <= x, every element of b > x ==> sorted(a + seq![x] + b)
- **Notes:** Re-probed (r2.rs): a recursive fn on `&mut [u64]` with `decreases old(s).len()` recursing on both halves of `split_at_mut` verifies, and after the borrows end `s@ == left@ + rest@` is known. The classic trap: after sorting the left part, 'every element <= pivot' must be re-derived from multiset equality (milestone 2, via the contains chain t[i] -> t.to_multiset() -> s.to_multiset() -> s.contains). Solution path: a Lomuto loop with invariant [0,i) <= pivot < [i,j) (about 30 min), then `let (left, rest) = s.split_at_mut(p); let (_, right) = rest.split_at_mut(1); quicksort(left); quicksort(right);` with ghost views, bound transfer and the concat lemma (about 45 min). This is the only problem that recurses on mutable subslices.

#### H020 · K-way merge of sorted runs

`kway_merge_runs` · hard · 1.5-2 h

- **Spec:** Frozen: `sorted`; `spec fn views(runs: Seq<Vec<u64>>) -> Seq<Seq<u64>> = runs.map_values(|r: Vec<u64>| r@)`; and `spec fn all_ms(rs: Seq<Seq<u64>>) -> Multiset<u64>`, which is empty for an empty rs, else `all_ms(rs.drop_last()).add(rs.last().to_multiset())`. `fn merge_runs(runs: &Vec<Vec<u64>>) -> (r: Vec<u64>)` requires `forall k < runs.len(). sorted(runs[k]@)`. It ensures `sorted(r@)` and `r@.to_multiset() == all_ms(views(runs@))`. The stub is `Vec::new() // TODO`.
- **Constructs:** Vec<Vec<u64>> views; cursor vector `pos: Vec<usize>` updated by `pos[m] = pos[m] + 1`; a multiset fold over a family of runs; a frame lemma and a lemma for advancing one cursor; a ghost termination measure; argmin over run heads
- **Milestones:**
  1. spec fn consumed(rs: Seq<Seq<u64>>, pos: Seq<usize>) -> Multiset<u64> (empty, or consumed(rs.drop_last(), pos).add(rs.last().subrange(0, pos[rs.len()-1]).to_multiset())); proof fn lemma_consume_one(rs, pos, m): requires 0 <= m < rs.len() <= pos.len(), pos[m] < rs[m].len() <= usize::MAX; ensures consumed(rs, pos.update(m, (pos[m] + 1) as usize)) == consumed(rs, pos).insert(rs[m][pos[m]]) (needs a frame lemma: updating pos at an index >= rs.len() does not change consumed)
  2. proof fn lemma_all_consumed(rs, pos): forall k < rs.len(). pos[k] == rs[k].len() ==> consumed(rs, pos) == all_ms(rs)
  3. fn argmin_head(runs, pos) -> (m: Option<usize>): None iff every run is exhausted; Some(m) gives a non-exhausted run whose head is <= every other non-exhausted head
  4. loop invariant: pos.len() == runs.len(), pos[k] <= runs[k].len(), r@.to_multiset() == consumed(views(runs@), pos@), sorted(r@), and r.len() > 0 ==> r@.last() <= every remaining head (and so every remaining element, by sortedness of the runs)
- **Notes:** The frozen model: the 'external' runs are in-memory sorted Vecs. There is no I/O, failure or buffer model, and a linear head scan replaces the priority queue. Reviewer probe r9.rs: `consumed`, the frame lemma and lemma_consume_one verify in about 20 lines at rlimit 10. Without the `rs[m].len() <= usize::MAX` requires, the `(pos[m] + 1) as usize` cast makes the lemma fail; that trap goes on the card. Termination: `loop` with break when argmin_head returns None, with `decreases` on a ghost `remaining(rs, pos)` (sum of len - pos, which drops by one by the same induction shape as consume_one). Concatenating all runs and sorting also meets the spec; GOAL asks for the cursor merge. Solution path: the consumed lemmas (30-40 min), argmin_head (20 min), the main loop and measure (40-60 min).

#### H021 · Sieve of Eratosthenes

`sieve` · hard · 1-2 h, was H07, moved here from topic 02

- **Spec:** With frozen spec fns divides(d, m) (exists k, k*d == m) and is_prime(m): fn sieve(n: usize) -> (r: Vec<bool>) requires n < 1_000_000 ensures r.len() == n + 1 and forall m <= n, r[m] == is_prime(m). Multiples are marked starting at 2i.
- **Constructs:** nested loops, divides via exists + choose, nonlinear_arith, ghost loop counter, snapshot of r before set
- **Milestones:**
  1. spec fn no_div_below(m, i): m >= 2 and there is no divisor d with 2 <= d < i, d < m (outer invariant r[m] == no_div_below(m, i))
  2. proof fn lemma_divides_trans(a, b, c): divides(a, b) && divides(b, c) ==> divides(a, c)
  3. proof fn lemma_no_multiple_between(i, kj, m): i > 0, kj*i < m < (kj+1)*i ==> !divides(i, m)
  4. fn mark_multiples(r: &mut Vec<bool>, i, n): clears exactly the multiples 2i, 3i, ... <= n
- **Notes:** Existing; moves unchanged. Solution path: the outer invariant r[m] == no_div_below(m, i). If r[i] is set, mark its multiples; otherwise every multiple of i is already cleared by transitivity. It is arithmetic-light for this topic (see open questions).

#### H161 · Heapsort on a slice

`heapsort` · hard · 1.5-2 h

- **Spec:** Frozen: `spec fn parent(i: int) -> int { (i - 1) / 2 }`, `spec fn max_heap(s: Seq<u64>, end: int) -> bool` = `forall|i: int| 0 < i < end ==> #[trigger] s[parent(i)] >= #[trigger] s[i]` (a max-heap on the prefix [0, end)), and the topic's `sorted` (i < j form). Three frozen signatures, each a hole with stub body `{ }`:
  - `fn build_heap(s: &mut [u64])` requires `s.len() <= usize::MAX / 2`; ensures equal length, `max_heap(final(s)@, final(s).len() as int)` and `final(s)@.to_multiset() == old(s)@.to_multiset()`.
  - `fn pop_max(s: &mut [u64], end: usize)` requires `1 <= end <= s.len() <= usize::MAX / 2` and `max_heap(s@, end as int)`; ensures equal length, equal multiset, `final(s)[end - 1] == old(s)[0]`, `forall|k: int| 0 <= k < end ==> #[trigger] final(s)[k] <= final(s)[end - 1]`, `max_heap(final(s)@, end - 1)`, and the frame `forall|k: int| end <= k < final(s).len() ==> final(s)[k] == old(s)[k]`.
  - `fn heapsort(s: &mut [u64])` requires `s.len() <= usize::MAX / 2`; ensures equal length, `sorted(final(s)@)` and `final(s)@.to_multiset() == old(s)@.to_multiset()`.
- **Constructs:** max-heap on a prefix of a slice, sift-down with an end bound and a frame clause, `#[verifier::opaque]` with local `reveal`, step lemma about `Seq::update`, a bound carried by an ensures quantified over u64, extraction loop with a cross invariant (prefix <= sorted suffix), countdown loop, to_multiset, hand-written slice swap [R22]
- **Milestones:**
  1. proof fn lemma_sift_step(s, lo, k, c, end): requires 0 <= lo <= k < c < end <= s.len(), heap_except(s, lo, k, end), c a child of k, s[c] > s[k] and s[c] >= every child of k below end; ensures heap_except(s.update(k, s[c]).update(c, s[k]), lo, c, end). Its companion lemma_sift_done (k is >= its children below end ==> heap_from(s, lo, end)) is given, proved
  2. fn sift_down(s: &mut [u64], lo: usize, end: usize): requires lo < end <= s.len() <= usize::MAX / 2 and heap_from(s@, lo + 1, end); ensures equal length and multiset, heap_from(final(s)@, lo, end), cells at or after end unchanged, and for every b: u64, below(old(s)@, end, b) ==> below(final(s)@, end, b)
  3. proof fn lemma_root_max(s, end, i): max_heap(s, end) and 0 <= i < end <= s.len() ==> s[i] <= s[0], by recursion on parent(i)
- **Notes:** Re-added for R22 (removed earlier as a near-duplicate of 06/heap_pop_and_heapify, H038). To keep it different, the sift-down invariant, which is H038's lesson, is GIVEN complete outside the spec: `heap_except(s, lo, k, end)` (opaque; every edge with parent >= lo holds except those out of k, and if k > lo then s[parent(k)] >= every child of k), `heap_from(s, lo, end)`, and `below(s, end, b)` (every cell of the prefix is <= b). The learner's new work is what H038 does not have: a heap that shares its slice with a sorted suffix, the frame, the bound that must survive the sift-down, and the extraction loop. H038 is a min-heap on a whole Vec, has no `end`, and never sorts. The swap is E084's; GOAL says that `s.swap` is unsupported. The contracts do not force the algorithm: a slower body is accepted (a descending sort is a valid build_heap, and heapsort could be another in-place sort). As the topic's complexity rule asks, GOAL names the algorithm and the card says that slower solutions pass.
  - Probed: a full solution of this shape (about 130 lines of code outside the frozen part, given items and lemmas included) verifies at rlimit 10, at the strict 5, and at 1. With each of the three bodies empty in turn and the other two solved, the file fails ("postcondition not satisfied").
  - Trap measured: with heap_except transparent and no step lemma, sift_down's loop verifies at rlimit 10 but gives "Resource limit (rlimit) exceeded" at 5. Either change alone repairs it at 5: the step lemma with a transparent predicate, or the opaque predicate with one `reveal` after the swap. The problem uses both.
  - Checkpoints measured: without sift_down's `below` ensures, "postcondition not satisfied" on pop_max's `final(s)[k] <= final(s)[end - 1]`; without its frame ensures, the same error on `final(s)[end - 1] == old(s)[0]` and on pop_max's frame; without the `if end > 1` guard, "precondition not satisfied" on sift_down; without lemma_root_max, "assertion failed"; without `assert(below(s@, end - 1, b))` before the sift_down call (it is the trigger of the quantified bound), "postcondition not satisfied" in pop_max. Without the cross invariant in heapsort (measured on the transparent version): "invariant not satisfied at end of loop body" and "postcondition not satisfied" on sorted.
  - Solution path: lemma_sift_step by reveal; sift_down as a `loop` with two breaks and a loop `ensures`; build_heap counts i down from n / 2 with heap_from(s@, i, n); pop_max swaps cells 0 and end - 1, then sifts [0, end - 1) with the old root as the bound b; heapsort loops `while end > 1` with max_heap(s@, end), the suffix sorted, and prefix <= suffix. The whole-slice multiset alone does not say which values are in the prefix, which is why sift_down must carry the bound (or a split-multiset argument with the frame).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| index assignment on &mut slice | yes | `fn sw(s: &mut [u64], i, j) requires i < s.len(), j < s.len() ensures final(s)@ == old(s)@.update(i, old(s)@[j]).update(j, old(s)@[i]) { let a = s[i]; let b = s[j]; s[i] = b; s[j] = a; }` verified (reviewer r2.rs). |
| bare parameter vs old(s) in requires of a &mut fn | yes | Both `requires i < s.len()` (r2.rs) and `requires i < old(s).len()` (r3.rs, req_old) verify. The repo uses the bare form (M29, H01 insert_step). |
| slice swap / Vec swap | **no** | Re-verified with r1.rs: `s.swap(i, j)` gives error: `core::slice::impl&%0::swap` is not supported (the suggested fix is assume_specification, which is forbidden). |
| slice to_vec | **no** | From the draft probe: `s.to_vec()` gives `alloc::slice::impl&%0::to_vec` is not supported. Use `vstd::slice::slice_to_vec(s)`, whose ensures `r@ == s@` verified. |
| vstd::slice::slice_subrange | yes | From the draft probe p2.rs: `use vstd::slice::*; slice_subrange(s, i, j)` with `r@ == s@.subrange(i, j)` verified. |
| range slicing and split_at for the halves easy | yes | Re-ran p9.rs: `(&s[0..m], &s[m..s.len()])`, `(&s[..m], &s[m..])` and `s.split_at(s.len()/2)` all prove `r.0@ + r.1@ == s@, r.0.len() == s.len()/2`. The stub `(s, s)` fails both postconditions (also r3.rs). |
| split_at_mut / &mut s[i..j] write-back | yes | Re-ran p6.rs: 2 verified. Reviewer r2.rs: `let (left, rest) = s.split_at_mut(n/2); rec(left); rec(rest);` then `assert(s@ == left@ + rest@)` after the borrows end, plus the composed multiset, verified at rlimit 10. |
| recursive exec fn on &mut [u64] with `decreases old(s).len()` | yes | Reviewer r2.rs: `fn rec(s: &mut [u64]) ensures final(s).len() == old(s).len(), final(s)@.to_multiset() == old(s)@.to_multiset() decreases old(s).len()` with recursion on both split_at_mut halves and `lemma_multiset_commutative` verified. |
| broadcast use vstd::seq_lib::group_to_multiset_ensures; lemma_multiset_commutative | yes | A file-level `broadcast use vstd::seq_lib::group_to_multiset_ensures;` together with `vstd::seq_lib::lemma_multiset_commutative(a, b)` verified (r2.rs). For the split-multiset easy, the EMPTY body fails ('postcondition not satisfied', r3.rs), so the easy is not free. |
| Vec::as_slice / as_mut_slice, truncate, pop, clone, extend_from_slice, append, vec![x; n] | yes | From the draft probes p2.rs and p3.rs (not re-run by the reviewer): view specs as stated in the draft, e.g. `vec![0usize; k]@ == Seq::new(k as nat, \|i\| 0usize)`. |
| Multiset spec folds over Vec<Vec<u64>>; nested indexing; pos[m] = pos[m] + 1 | yes | Re-ran p7.rs: 5 verified. Reviewer r9.rs: `spec fn consumed(rs: Seq<Seq<u64>>, pos: Seq<usize>) -> Multiset<u64> decreases rs.len()`, with lemmas `frame` and `consume_one` (pos.update(m, pos[m]+1) inserts rs[m][pos[m]]), verified in about 20 lines. It needs the extra requires `rs[m].len() <= usize::MAX` for the `(pos[m] + 1) as usize` cast: a trap to put on the card. |
| module-sealed oracle with a Tracked<&mut Probes> budget, used in a loop | yes | Re-ran p8.rs (4 verified), p8b (E0616 field `data` is private), p8c ('disallowed: constructor for an opaque datatype') and p8d (E0603 `proof_from_false` is private). Reviewer r2.rs: passing `a.probe(i, Tracked(p))` each iteration of a while loop with invariant `p.left() >= n - i` verified. |
| budget forgery attempts | yes | Reviewer r5.rs: `Tracked::<Probes>::assume_new()` gives error `verus_builtin::impl&%6::assume_new` is not supported. Reviewer r6.rs: moving `*p` out of the tracked &mut gives E0507. Reviewer r7.rs: `#[verifier::exec_allows_no_decreases_clause] fn f() ensures false { loop {} }` VERIFIES, but tools/check.py line 104 forbids that attribute, so the gate holds. |
| probes_needed lemmas (probe-budget hard) | yes | Reviewer r8.rs: `proof fn mono(m, w) requires m <= w ensures probes_needed(m) <= probes_needed(w) decreases w { if m > 0 { mono(m/2, w/2); } }` and `halve(w, m)` (one call to mono) verify. The empty-body mono fails, so the milestones are not free. |
| heap predicate on a prefix with a lower parent bound; root-is-max lemma | yes | Reviewer r8.rs: `spec fn heap_above(s, lo, n) = forall\|i\| 0 < i < n && lo <= (i-1)/2 ==> s[(i-1)/2] >= #[trigger] s[i]` with `proof fn root_max(..) decreases i { if i > 0 { root_max(s, n, (i-1)/2); } }` verified. |
| in-place compaction (medium tier check) | yes | Reviewer r4.rs: a full solution of `compact(s: &mut [u64], x) -> w` with a recursive `remove_all` spec verifies. It needs three invariants (w <= r, written prefix == remove_all of the read prefix, unread suffix unchanged) and two `=~=` asserts. That is real medium work, not free for SMT. |
| absorbed problems at the pin | yes | Spec regions read from verus/medium/M02..M45 *.rs, verus/medium/M15_prefix_sums/problem.rs and verus/hard/H01/H02/H03/H09. Titles match verus/INDEX.md. Status OK per verus/SYLLABUS.md; not re-run by the reviewer. |

**Open questions for the topic pilot:**

- Counts: 3 easy, 20 medium (18 absorbed + 2 new) and 8 hard (4 absorbed + 4 new), against targets of about 12 and 7. The absorbed mediums alone exceed the medium target. Should some absorbed scans (M04 count, M14 palindrome, M15 prefix sums, M38 filter, M44 plateau) move to a 'specs on sequences' topic instead? They are scans more than array algorithms.
- Should the absorbed problems be converted from `&Vec`/`&mut Vec` to slices? That would change frozen spec text and the specs.json hashes. As drafted, they stay unchanged and only the new problems use slices.
- Sorted predicates are inconsistent: H01, H02 and E45 freeze `0 <= i <= j < len`, the others `i < j`. Both are correct; harmonizing needs a refreeze.
- Complexity is enforced only in the probe-budget problem. M07, M45, H09, lower_bound and kway_merge_runs accept slower correct solutions. Is the GOAL wording plus a card note enough?
- The probe-budget oracle module, bodies included, sits inside the frozen region because the checker checks single files. Is a frozen region that contains exec bodies acceptable to tools/check.py --freeze? This was not tested by the reviewer.
- Heapsort at 1.5-2 h is at the top of the band even with the sift_down invariant given verbatim. If authoring shows it runs longer, split sift_down out as its own hard problem and keep heapsort with sift_down's contract as a frozen helper.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped selection_sort (hard). Its inner step is M29 (Minimum to front), H01 is already an in-place swap sort, and its partitioned-prefix invariant reappears as heapsort's extraction invariant (prefix <= suffix + sorted suffix). The quality bar says no duplicates. Hard is now 8 (4 absorbed + 4 new), closer to the target of 7.
- Heapsort milestones fixed: the draft's sift_down required 'heap everywhere except at start', which build_heap cannot satisfy, because edges above start do not hold during construction. Replaced with `heap_above(s, lo, n)` (edges whose parent is >= lo), the sift_down contract `heap_above(lo+1, end) -> heap_above(lo, end)`, and the hole-k loop invariant. Added a bound-preservation ensures so the extraction loop keeps prefix <= suffix without a multiset bound transfer. Probed heap_above + root_max.
- K-way merge: probed the cursor multiset lemma (r9.rs). It verifies, but only with an extra `rs[m].len() <= usize::MAX` requires for the `(pos[m] + 1) as usize` cast, and it needs a frame lemma. Both were added to the milestone and the notes. A `pos.len() == runs.len()` / `pos[k] <= len` invariant and a concrete termination measure were added.
- Modeling rule corrected: the draft said `requires` uses `old(x)`. The repo convention (M29, H01) is the bare parameter in requires, and both forms compile at the pin (r2.rs, r3.rs). New statements now use the bare form, and the rule says so.
- Added a modeling rule that `exec_allows_no_decreases_clause` is forbidden by tools/check.py. Without the ban, r7.rs shows that a non-terminating loop verifies `ensures false`, which would void every postcondition in the topic, including the probe budget.
- compact_in_place retiered from 15-20 to 10-15 min: a full solution verifies with three invariants and two `=~=` asserts (r4.rs). It stays medium, because the read/write-pointer frame invariant is real work. The stub-failure condition is stated.
- Probe-budget lower bound: re-verified the oracle with a Tracked<&mut> budget passed in a loop. Added further forgery checks: `Tracked::assume_new` is unsupported, moving out of `*p` is E0507, and the no-decreases attribute is banned. Re-verified that the empty-body mono lemma fails and that the one-line induction works, so the milestones are honest.
- Quicksort: re-verified the recursive split_at_mut recursion with `decreases old(s).len()` and view composition after the borrows end (r2.rs). Milestone 3 now says 'every element of b > x' to match the Lomuto spec (s[p] < s[k] on the right).
- Easy warm-ups re-probed: the swap/slice/split stubs fail and the split-multiset empty body fails (r3.rs). Noted how swap_slice_entries differs from E24 (swap two cells) and E31 (swap keeps the multiset).
- Moved H09 and the probe-budget problem to the front of the hard tier, so the hard tier goes from two-pointer and search work to partition and then the sorts. All 22 absorbed problems are present with the correct existing_id and their INDEX titles.

</details>
