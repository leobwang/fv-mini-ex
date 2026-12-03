# Dafny 02 · Arrays: search, sort, partition

Catalog section for `dafny/medium|hard/02_arrays_search_sort_partition/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E079, E080, E081 and M024. The learner solved M024 in 6 runs with no hints, and all 4 checkpoints it tested matched.)

- **Model shape:** there is no state machine and no channel, crash or leakage model. Data is `array<int>` with unbounded `int`. Copy these frozen names and contract texts verbatim from the pilot files, not from the catalog's prose:
  - `predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }`
  - `CompEx(a, i, j)` with its 4 ensures (E079)
  - `MinIndex(a, lo) returns (m)` (E080, frozen again in M030)
  - `FirstAtLeast(a, key) returns (i)` with `requires Sorted(a[..])` (E081). The catalog line still shows an inline forall. M025's `LowerBound` copies the file text.
  - `function Pow2(k: nat): nat { if k == 0 then 1 else 2 * Pow2(k - 1) }` (M024)
- **Complexity model (oracle):**
  - The first spec region holds all of `module ProbeOracle { export provides Oracle.Contents, Oracle.Repr, Oracle.Valid, Oracle.Probes, Oracle.Len, Oracle.Get reveals Oracle  class Oracle {…} }`. The fields `probes` and `data` are hidden. `Contents` and `Repr` are ghost consts. `Probes()` is a ghost function. `Get` ensures `Probes() == old(Probes()) + 1`.
  - The second spec region opens `module Client { import opened ProbeOracle`, then `Sorted`, `Pow2` and the method contract. The body, the helper lemmas and Client's closing `}` come after `// END SPEC`.
  - The budget is always `o.Probes() >= old(o.Probes())` plus `Pow2(o.Probes() - old(o.Probes())) <= …`. A learner-owned counter is never trusted.
- **Files:**
  - Warm-ups go in flat `dafny/easy/E0NN_<slug>/`; the others go in `dafny/medium|hard/02_arrays_search_sort_partition/<ID>_<slug>/`.
  - A problem has no `module` and no `import` unless it has an oracle.
  - Each method gets its own `BEGIN SPEC`/`END SPEC` region, with its `/* SKELETON · <Name>` directly above it.
  - Header: `// ID | Title | <catalog time range verbatim> | tags`. M024 says "20 min" but the catalog says "15-20 min", so fix it. Then GOAL, then `BANNED: :|` only where a `:|` cheat verifies (M023, M026). In E080 and E081 it fails on its own, so they have no ban and the case goes in a Traps bullet.
  - The GUIDE line names every entry, W included ("R1–R4 and W1"). M024's says only "R1–R5", so fix it.
  - HINTS H1–H3 come last, and H3 is a near-solution. Solutions put `// WHY:` on every non-obvious line, such as the lemma call.
- **Cheatsheet:**
  - The `ANNOTATION_EFFECTS.md` link is `../../` for easy and `../../../` for medium/hard.
  - After **Assumed/New here**, add a `**Modeling (topic 02):**` paragraph (E081 has one; M024 calls it "The model."). It states the rules that apply: unbounded int, all-pairs Sorted, the two-sided insertion point (no -1), and sorted AND multiset for sorts. E079 and E080 lack this paragraph, so add it when you next touch them.
- **SKELETON phrasing:**
  - Number the steps, with the entry tags (`R2`, `R4, R5`) right-aligned.
  - List invariants in the order they must appear, with the right-hand side elided (`lo <= m < …`, `forall k :: lo <= k < j ==> …`). Say why the order matters ("put it FIRST: … Pow2 takes a nat").
  - Name where a helper lemma goes. M024's "yours, after LowerBound" made the learner work out "inside module Client". Write it out: "after LowerBound's body, before Client's closing brace".
  - State the step arithmetic. For halving: `lo := mid+1` leaves width ⌈w/2⌉−1 and `hi := mid` leaves ⌊w/2⌋, so `2 * w2 <= w`.
  - The `Checkpoints.` paragraph quotes the exact message and where it points, and every checkpoint is measured.
- **Guide placeholders (never the exercise's objects):**
  - Each guide is `module <ID>Guide`. It uses `b`/`s`/`t` instead of `a`/`o`, and usually the mirrored order: `Desc`/`MaxFirst(b,p,q)` (E079), `Down` with `W1_first_at_most` (E081).
  - E080 works on sequences only: `Even`, the longest row in `rows: seq<seq<int>>`, and a counter.
  - The oracle's stand-in is the nested `module Meter { class Tally { asked; Count(); Ask() } }`. Each client sits in its own nested module (`R1_client` …) that imports Meter. Halving becomes thirds: `module Thirds { Pow3; lemma R5_third }`.
  - The exercise is then "W1 mirrored" or "W1 with halves". Say which one in the cheatsheet.
- **Guide header:** add the topic 01 lines about `tools/guide_sync.py --verify <copy>.dfy` (verifies a scratch copy; `check-file` accepts only the 4 folder files). None of the 4 pilot guides has them.
- **Measured facts:**
  - **Inline compare-exchange runs out of resource:** 3 inline compare-exchange `if`s against a multiset ensures give "Verification out of resource" at 10M. Calls to a contract-specified helper verify with no hints, so use a frozen step method.
  - **All-pairs `Sorted` needs no extra proof:** for 3 elements the two neighbour facts give the (0,2) pair automatically. A tail fact follows after the loop from one element plus `requires Sorted(..)`, with no invariant. An adjacent-pairs precondition breaks this, because it needs an induction.
  - **Invariant order:** a range invariant must precede any invariant that reads `a[m]` ("index out of range"). `Probes() >= old(Probes())` must precede invariants that pass the difference to `Pow2` ("value does not satisfy the subset constraints of 'nat'", on the invariant and on the lemma call).
  - **Guard order:** the guard `a[i] < key && i < a.Length` gives 2 index errors plus "cannot prove termination" (the decreases guess comes from the left conjunct). `for j := lo+1 to n` needs `lo+1 <= n` beforehand ("lower bound must not exceed upper bound").
  - **Products of unknowns** in a loop (`(hi - lo) * Pow2(s)`) make the whole method run out of resource ("Client.LowerBound"), not "invariant not maintained". A lemma over plain variables (`old values + step ==> new values`) with body `{}` closes them. Snapshot `ghost var w, s := …` before `Get`, and call the lemma after moving lo/hi.
  - **The final bound needs its own invariant:** the width invariant is vacuous at width 0. `(hi-lo+1)*Pow2(s) <= n+1` is not an invariant.
  - **Ghost reads in compiled code:** reading `o.Contents[mid]` in code makes the branch ghost ("assignment to non-ghost variable … ghost context").
- **Avoid:** nothing misled the learner on M024. Keep checkpoints exact, as M024's were. The only gaps were the lemma placement and the halving arithmetic above, so state both outright.


**Scope:** Dafny topic 02 covers verified algorithms on arrays and sequences. Search: linear, binary, lower bound and equal range, two pointers, and a lower bound under a probe budget. In-place rearrangement: reverse, partition, Dutch flag, transpose. Sorting: selection, insertion, merge, bottom-up merge over runs, quick, heap, counting, LSD radix, plus quickselect. Every sort is specified as sorted AND a permutation, and every "not found" as absence. For each named algorithm, its characteristic step is frozen (Partition, PopMax, Emit, DistributePass, MergePass), so pasting a generic sort cannot replace the lesson. Out of scope (neighbouring topics): class and dynamic-frame structures (H04 circular buffer, H05 BST, H06 heap insert), DP tables (H10), and pure seq/datatype lemma practice. M02, M13, M33 and M39 are here only because the brief absorbs them.

**Libraries and features:** Dafny 4.11.0 core only (no standard library): array<T>, array2, seq/multiset/set, multiset multiplicity m[x], datatype + match, ghost functions and predicates (to block exec shortcuts), opaque ghost predicates with reveal, ghost snapshots, lemmas with {:induction false}, explicit {:trigger}, module export sets (provides/reveals) for one oracle problem (precedent: M31 already freezes several modules with an export set), for/while/downto loops, new T[n](init). Checker card line BANNED: ':|' (substring match, verified against tools/check.py).

**Modeling rules** (every problem in this topic states these):

- Integers are unbounded int: no overflow, no reals, no floats. Arrays are array<int> (mutable heap). Functional variants use seq<int>.
- Sortedness is always the all-pairs form `predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }`, defined inside each file's spec region (no shared module). Every sort spec states Sorted AND `multiset(out) == multiset(in)`; in place, that is `multiset(a[..]) == multiset(old(a[..]))`.
- Search specs: an index result proves its hit, and a not-found result (-1 or found == false) proves absence (`key !in a[..]` or the forall form). Insertion-point specs (lower bound) state both sides: everything below i is < key, everything from i on is >= key.
- A method on a range [lo, hi) states three things: the range is permuted (`multiset(a[lo..hi]) == multiset(old(a[lo..hi]))`), everything outside is unchanged (`forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])`), and `modifies a`.
- Complexity appears in a spec only as a probe counter inside a frozen oracle module: the counter field and the data are not exported, and the bound uses a frozen `Pow2`. There is never a wall-clock or asymptotic claim, and a learner-owned ghost counter is never trusted, since it can be forged by never incrementing it.
- Spec functions an exec method could call to skip the work are `ghost function` (Count, Sum, Pos, Bucket, Pass). Calling one from compiled code fails at resolution ('a call to a ghost function is allowed only in specification contexts').
- A sort problem named after an algorithm freezes that algorithm's characteristic step with its own contract and a hole body: Partition (quickselect), PopMax and BuildHeap (heapsort), Emit-from-counts (counting sort), DistributePass with `r == Pass(..)` (radix), MergePass (external merge). The top-level sorted+permutation method alone cannot tell a heapsort from a pasted quicksort.
- Exec shortcuts: Dafny compiles bounded quantifiers, `:|` over bounded ints, aggregate `forall` statements and array initializer lambdas. A spec whose ensures can be computed by one such expression gets `BANNED: :|` where that suffices, plus a card NOTE. Otherwise it is recorded as an open question for a checker rule.
- Bounded-key sorts fix the key domain in a precondition: counting sort takes keys in [0, K), with K: nat a parameter. Radix sort is the fixed small instance of 4-bit keys in [0, 16) with two base-4 digits, Lo(x) = x % 4 and Hi(x) = x / 4, frozen as `datatype Digit = Lo | Hi` and `Dig`.
- External-sort model: disk contents are `seq<seq<int>>` runs, and `Flatten` gives the data. Memory holds M elements. Run formation cuts s into runs of exactly M elements, the last of length 1..M. Sorting a run in memory is out of scope (the merge phase requires `AllSorted(rs)`). One merge pass merges adjacent pairs and yields (|rs| + 1) / 2 runs. There is no I/O cost model beyond that count.
- Helpers reused from earlier problems (MinIndex, LowerBound, Merge, Partition) appear with the same contract text. They are frozen with a hole body when the problem is about them, otherwise they are a MILESTONE (H02's copy of M10's Merge is the precedent). The checker has no cross-problem duplicate-spec rule, only duplicate IDs.
- Absorbed problems keep their frozen spec text byte-identical, except for the measured one-keyword hardening `function` -> `ghost function` in M02 (Count), M13 (Sum) and M37 (Pos), which leaves their existing solutions verifying unchanged. They also take the folder conversion of DESIGN section 13 and new IDs and paths; refreeze after the move.
- Resource discipline at 10M (learner) / 5M (solution): a quantifier over a parent index `s[(j - 1) / 2]` needs an explicit `{:trigger s[j]}`, since the matching-loop warning fails the checker. Large structural invariants (heap-except, the extraction invariant) are `opaque` and handled through lemmas. Cards warn where a monolithic body runs out of resource.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E079 | Sort three by compare-exchange | easy | 2-3 min |  |
| E080 | Index of the minimum of a suffix | easy | 2-3 min |  |
| E081 | Insertion point by linear scan | easy | 2-3 min |  |
| M014 | Linear search | medium | 5-8 min | M01 |
| M015 | Is sorted | medium | 5-10 min | M04 |
| M016 | Count occurrences | medium | 10-15 min | M02 |
| M017 | All distinct | medium | 10-15 min | M45 |
| M018 | Elements to set | medium | 8-12 min | M39 |
| M019 | Reverse in place | medium | 10-15 min | M03 |
| M020 | Prefix sums | medium | 8-12 min | M13 |
| M021 | Filter into a fresh array | medium | 15-20 min | M37 |
| M022 | Matrix transpose | medium | 15-20 min | M33 |
| M023 | Binary search | medium | 10-15 min | M05 |
| M024 | Lower bound within a probe budget | medium | 15-20 min |  |
| M025 | Equal range and multiplicity | medium | 10-15 min |  |
| M026 | Two-sum on a sorted array | medium | 15-20 min | M36 |
| M027 | Dedup a sorted sequence | medium | 10-15 min | M11 |
| M028 | Merge two sorted sequences | medium | 15-20 min | M10 |
| M029 | Partition evens first | medium | 10-15 min | M38 |
| M030 | Selection sort | medium | 10-15 min |  |
| H008 | Dutch national flag | hard | 30-60 min | H03 |
| H009 | Insertion sort | hard | 45-75 min | H01 |
| H010 | Merge sort | hard | 30-60 min | H02 |
| H011 | External merge sort over runs | hard | 45-90 min |  |
| H012 | Quicksort | hard | 60-120 min | H09 |
| H013 | Quickselect | hard | 40-75 min |  |
| H014 | Heapsort | hard | 90-120 min |  |
| H015 | Counting sort | hard | 35-60 min |  |
| H016 | LSD radix sort on 4-bit keys | hard | 60-120 min |  |
| H017 | Binary heap insert | hard | 45-90 min | H06 |

#### E079 · Sort three by compare-exchange

`sort_three_compare_exchange` · easy · 2-3 min

- **Spec:** Spec: `predicate Sorted(s: seq<int>)` (all-pairs); `method CompEx(a: array<int>, i: int, j: int)` requires 0 <= i < j < a.Length, modifies a, ensures a[i] <= a[j], (a[i] == old(a[i]) && a[j] == old(a[j])) || (a[i] == old(a[j]) && a[j] == old(a[i])), forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k]), multiset(a[..]) == multiset(old(a[..])); `method Sort3(a: array<int>)` requires a.Length == 3, modifies a, ensures Sorted(a[..]) and multiset(a[..]) == multiset(old(a[..])). The learner writes both bodies: one conditional swap, then three CompEx calls (0,1), (1,2), (0,1).
- **Constructs:** a helper method's contract as the unit of verification, conditional parallel-assignment swap, the sorted + permutation spec shape
- **Notes:** Card NOTE (measured, reverified): three inline conditional swaps against Sorted(a[..]) run out of resource at 10M; through CompEx it verifies with no hints. This is the topic's first sorted + permutation spec. It differs from E14 (swap, multiset) in that the lesson is modular verification through a contract.

#### E080 · Index of the minimum of a suffix

`min_index_of_suffix` · easy · 2-3 min

- **Spec:** `method MinIndex(a: array<int>, lo: int) returns (m: int)` requires 0 <= lo < a.Length; ensures lo <= m < a.Length and forall k :: lo <= k < a.Length ==> a[m] <= a[k]. One for-loop over [lo + 1, a.Length).
- **Constructs:** argmin returning an index, a spec quantified over a suffix range, for-loop invariant 'm is an argmin of [lo, j)'
- **Notes:** Close to E25 (max element VALUE with a ghost witness). The difference: the index is the exec result and the range starts at lo. It is kept because selection sort freezes this exact contract. A `m :| ...` cheat fails (existence not provable, measured).

#### E081 · Insertion point by linear scan

`insertion_point_linear_scan` · easy · 2-3 min

- **Spec:** `method FirstAtLeast(a: array<int>, key: int) returns (i: int)` requires forall p, q :: 0 <= p < q < a.Length ==> a[p] <= a[q]; ensures 0 <= i <= a.Length, forall k :: 0 <= k < i ==> a[k] < key, forall k :: i <= k < a.Length ==> a[k] >= key. Scan while i < a.Length && a[i] < key.
- **Constructs:** two-sided insertion-point spec (no -1 sentinel), loop guard with short-circuit &&, sortedness used at loop exit
- **Notes:** Verifies with only the scan invariant (p12). It fixes the insertion-point spec shape that lower bound and equal range reuse. Its body is a valid paste for the LowerBound hole in equal range. A `:|` cheat fails (measured).

#### M014 · Linear search

`linear_search` · medium · 5-8 min, was M01

- **Spec:** `method LinearSearch(a: array<int>, key: int) returns (idx: int)` ensures -1 <= idx < a.Length; idx >= 0 ==> a[idx] == key && forall j :: 0 <= j < idx ==> a[j] != key; idx == -1 ==> key !in a[..].
- **Constructs:** array loop, first-occurrence invariant, -1 sentinel, early return [R04]
- **Notes:** Absorbed unchanged. A loop-free `:|` shortcut fails, because existence of a first occurrence is not provable (r09).

#### M015 · Is sorted

`is_sorted` · medium · 5-10 min, was M04

- **Spec:** `method IsSorted(a: array<int>) returns (b: bool)` ensures b <==> forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]; one pass over adjacent pairs.
- **Constructs:** pair quantifier vs adjacent check, all-pairs invariant on the scanned prefix [R08]
- **Notes:** Absorbed unchanged. It introduces the all-pairs Sorted form. MEASURED WEAKNESS: `b := forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j];` verifies (compiled bounded quantifier). BANNED cannot target it without banning invariants. Add a card NOTE ('write the one-pass loop; the one-line quantifier is legal but skips the exercise') pending the checker rule in the open questions.

#### M016 · Count occurrences

`count_occurrences` · medium · 10-15 min, was M02

- **Spec:** Spec function `Count(s: seq<int>, x: int): nat` (recursion from the front, made `ghost function`); `method CountOccurrences(a: array<int>, x: int) returns (c: nat)` ensures c == Count(a[..], x).
- **Constructs:** spec-level count, snoc helper lemma by induction, prefix extensionality [R06]
- **Notes:** Absorbed. Measured: with the compiled `function Count`, `c := Count(a[..], x);` solves it in one line. Harden to `ghost function Count` (the only spec change; the existing solution still verifies, r08). Refreeze.

#### M017 · All distinct

`all_distinct` · medium · 10-15 min, was M45

- **Spec:** `method AllDistinct(a: array<int>) returns (b: bool)` ensures b <==> forall i, j :: 0 <= i < j < a.Length ==> a[i] != a[j]; two nested loops, O(n^2).
- **Constructs:** nested for-loops, pair invariants, early exit from both loops
- **Notes:** Absorbed unchanged. MEASURED WEAKNESS, as in M04: `b := forall i, j :: ... a[i] != a[j];` verifies. Card NOTE pending the checker rule.

#### M018 · Elements to set

`elements_to_set` · medium · 8-12 min, was M39

- **Spec:** `method ToSet(a: array<int>) returns (s: set<int>)` ensures s == set i | 0 <= i < a.Length :: a[i] and |s| <= a.Length.
- **Constructs:** set accumulation, set comprehension over indices, cardinality bound
- **Notes:** Absorbed unchanged; a loose fit (array scan into a set). Measured: `s := set i | ... :: a[i];` meets the first ensures, but `|s| <= a.Length` still fails, so the cardinality argument (a loop invariant |s| <= i) remains the real work. The card should say so.

#### M019 · Reverse in place

`reverse_in_place` · medium · 10-15 min, was M03

- **Spec:** `method Reverse(a: array<int>)` modifies a; ensures forall i :: 0 <= i < a.Length ==> a[i] == old(a[a.Length - 1 - i]).
- **Constructs:** two-index loop, old(a[k]) in invariants, swap, three-zone invariant [R07]
- **Notes:** Absorbed unchanged. MEASURED WEAKNESS: `var s := a[..]; forall i | 0 <= i < a.Length { a[i] := s[a.Length - 1 - i]; }` verifies (copy + aggregate forall statement). The spec cannot require O(1) extra space. Card NOTE pending the checker rule.

#### M020 · Prefix sums

`prefix_sums` · medium · 8-12 min, was M13

- **Spec:** Spec `Sum(s: seq<int>): int` (recursion on the last element, made `ghost function`); `method PrefixSums(a: array<int>) returns (p: array<int>)` ensures fresh(p) && p.Length == a.Length and forall i :: 0 <= i < a.Length ==> p[i] == Sum(a[..i]).
- **Constructs:** new array + fresh, running-total invariant, slice extensionality step [R18]
- **Notes:** Absorbed; already in folder format (the section 13 pilot), so move the folder as is. Measured: with the compiled `function Sum`, `p := new int[a.Length](i reads a requires 0 <= i <= a.Length => Sum(a[..i]));` solves it in one line. Harden to `ghost function Sum` (the existing solution verifies, r08). The guide uses its own objects, so it is unaffected; refreeze.

#### M021 · Filter into a fresh array

`filter_positives` · medium · 15-20 min, was M37

- **Spec:** Spec `Pos(s: seq<int>): seq<int>` (positives in order, recursion on the last element, made `ghost function`); `method FilterPositives(a: array<int>) returns (b: array<int>)` ensures fresh(b) && b[..] == Pos(a[..]); count first, then allocate exactly and fill.
- **Constructs:** two passes, new array of computed size, prefix-count lemma |Pos(s[..i])| <= |Pos(s)|
- **Notes:** Absorbed. Measured: with the compiled Pos, `var s := Pos(a[..]); b := new int[|s|](i requires 0 <= i < |s| => s[i]); assert b[..] == s;` solves it. Harden to `ghost function Pos` (the existing solution verifies, r08). Refreeze.

#### M022 · Matrix transpose

`matrix_transpose` · medium · 15-20 min, was M33

- **Spec:** `method Transpose(m: array2<int>) returns (t: array2<int>)` ensures fresh(t) && t.Length0 == m.Length1 && t.Length1 == m.Length0 and forall i, j :: 0 <= i < m.Length0 && 0 <= j < m.Length1 ==> t[j, i] == m[i, j]; `method TransposeInPlace(m: array2<int>)` requires m.Length0 == m.Length1, modifies m, ensures forall i, j :: ... ==> m[i, j] == old(m[j, i]).
- **Constructs:** array2, Length0/Length1, nested loops, in-place 2-D swap with a done/untouched cell invariant
- **Notes:** Absorbed unchanged; the topic's only 2-D problem. MEASURED WEAKNESS: both methods have loop-free solutions (an array2 initializer lambda `new int[m.Length1, m.Length0]((j, i) reads m requires ... => m[i, j])`, and a copy + aggregate `forall i, j | ... { m[i, j] := c[j, i]; }`). Card NOTE pending the checker rule.

#### M023 · Binary search

`binary_search` · medium · 10-15 min, was M05

- **Spec:** `method BinarySearch(a: array<int>, key: int) returns (idx: int)` requires forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]; ensures -1 <= idx < a.Length, idx >= 0 ==> a[idx] == key, idx == -1 ==> key !in a[..].
- **Constructs:** sorted precondition, half-open window [lo, hi), midpoint, discard-a-half invariant [R09]
- **Notes:** Absorbed; spec unchanged. Measured: `if key in a[..] { idx :| 0 <= idx < a.Length && a[idx] == key; } else { idx := -1; }` verifies. Add `BANNED: :|` to the card (checker match verified; the existing solution has no `:|`). A linear scan still meets the spec; the probe-budget problem below is where logarithmic cost is checked.

#### M024 · Lower bound within a probe budget

`lower_bound_probe_budget` · medium · 15-20 min

- **Spec:** One spec region holds the whole frozen `module ProbeOracle { export provides Oracle.Get, Oracle.Contents, Oracle.Valid, Oracle.Repr, Oracle.Len, Oracle.Probes reveals Oracle ... }`, closing brace included. Class Oracle has a hidden `var probes: nat`, a hidden `const data: array<int>`, `ghost const Contents: seq<int>`, `ghost const Repr: set<object>`, `ghost predicate Valid()`, `ghost function Probes(): nat`, `function Len(): nat` (requires Valid(), ensures Len() == |Contents|), and `method Get(i: nat) returns (x: int)` (requires Valid() && i < |Contents|, modifies this, ensures Valid(), x == Contents[i], Probes() == old(Probes()) + 1). In `module Client` (header in a second region): frozen `function Pow2(k: nat): nat`, and `method LowerBound(o: Oracle, key: int) returns (i: int)`, which requires o.Valid() and Contents sorted (all-pairs), modifies o, and ensures o.Valid(), 0 <= i <= |o.Contents|, Contents[k] < key for k < i, Contents[k] >= key for k >= i, o.Probes() >= old(o.Probes()), and Pow2(o.Probes() - old(o.Probes())) <= 2 * |o.Contents| + 1 (at most floor(log2 n) + 1 probes).
- **Constructs:** query-complexity model via a probe oracle with hidden state (module export sets), ghost snapshot of the oracle contents, halving invariant (hi - lo) * Pow2(probes) <= n, nonlinear helper lemma
- **Notes:** Model: Get is the only way to read the array, and its counter cannot be reset because the field is not exported. Reviewer-measured: an exported field CAN be reset (p15); `o.data[0]` and `o.probes := 0` are rejected at resolution; a compiled `i :| ...` over the ghost Contents is rejected ('depends on a ghost'); an empty stub fails. A linear scan cannot meet the budget for n >= 3. M31 is the precedent for modules + export sets in spec regions. Measured traps: the naive invariant (hi - lo + 1) * Pow2 <= n + 1 is false for even widths; inline nonlinear steps run out of resource, so H3 gives `lemma HalvingStep(w, w2, s, n) requires 1 <= w && 0 <= w2 && 2 * w2 <= w && w * Pow2(s) <= n ensures w2 * Pow2(s + 1) <= n && Pow2(s + 1) <= 2 * n + 1` (proved by two MulMono calls). The guide needs entries for export/provides and for a ghost snapshot of a ghost const.

#### M025 · Equal range and multiplicity

`equal_range_count` · medium · 10-15 min

- **Spec:** Spec: `method LowerBound(a: array<int>, key: int) returns (i: int)` (sorted precondition, two-sided insertion-point ensures exactly as FirstAtLeast; body a hole, paste the warm-up or a binary search); `method EqualRange(a: array<int>, key: int) returns (lo: int, hi: int)` requires a sorted; ensures 0 <= lo <= hi <= a.Length, a[k] < key for k < lo, a[k] == key on [lo, hi), a[k] > key for k >= hi, and hi - lo == multiset(a[..])[key].
- **Constructs:** multiset multiplicity m[x], upper bound as LowerBound(key + 1) on integers, three-way split a[..] == a[..lo] + a[lo..hi] + a[hi..], constant-run multiplicity lemma by induction, ordering of two call results
- **Notes:** Measured (p13, reverified): lo <= hi is not automatic; it needs `if hi < lo { assert a[hi] < key && a[hi] >= key + 1; }`. The helper is lemma ConstRun ({:induction false}: all elements == v ==> multiset(s)[v] == |s|). This introduces multiplicity before counting sort uses it.

#### M026 · Two-sum on a sorted array

`two_sum_sorted` · medium · 15-20 min, was M36

- **Spec:** `method TwoSum(a: array<int>, target: int) returns (found: bool, i: int, j: int)` requires a sorted; ensures found ==> 0 <= i < j < a.Length && a[i] + a[j] == target; !found ==> forall p, q :: 0 <= p < q < a.Length ==> a[p] + a[q] != target.
- **Constructs:** two pointers moving inward, pair-elimination invariant, several out-parameters
- **Notes:** Absorbed; spec unchanged. Measured: `found := exists p, q :: ...; i, j := 0, 0; if found { i, j :| ... }` verifies. Add `BANNED: :|` to the card (the existing solution has none). With `:|` banned, a compiled `exists` still gives `found`, but i and j need a loop.

#### M027 · Dedup a sorted sequence

`dedup_sorted` · medium · 10-15 min, was M11

- **Spec:** `method Dedup(a: seq<int>) returns (r: seq<int>)` requires Sorted(a); ensures forall i, j :: 0 <= i < j < |r| ==> r[i] < r[j] and forall x :: x in r <==> x in a.
- **Constructs:** strictly increasing output, element-set equality invariant, last-element relation [R16]
- **Notes:** Absorbed unchanged.

#### M028 · Merge two sorted sequences

`merge_sorted` · medium · 15-20 min, was M10

- **Spec:** `method Merge(a: seq<int>, b: seq<int>) returns (c: seq<int>)` requires Sorted(a) && Sorted(b); ensures Sorted(c) and multiset(c) == multiset(a) + multiset(b).
- **Constructs:** two-pointer merge, multiset + sortedness invariants, 'c below the next heads' invariant [R15]
- **Notes:** Absorbed unchanged. Merge sort (milestone) and external merge (frozen helper or paste) reuse its contract.

#### M029 · Partition evens first

`partition_evens` · medium · 10-15 min, was M38

- **Spec:** `method PartitionEvens(a: array<int>) returns (k: int)` modifies a; ensures 0 <= k <= a.Length, forall i :: 0 <= i < k ==> a[i] % 2 == 0, forall i :: k <= i < a.Length ==> a[i] % 2 != 0, multiset(a[..]) == multiset(old(a[..])).
- **Constructs:** in-place swaps, two growing zones, multiset invariant
- **Notes:** Absorbed unchanged. It is the predicate-partition warm-up for Dutch flag and Lomuto partition.

#### M030 · Selection sort

`selection_sort` · medium · 10-15 min

- **Spec:** Spec: `predicate Sorted`; `method MinIndex(a: array<int>, lo: int) returns (m: int)` (frozen, same contract as the easy warm-up, body a hole); `method SelectionSort(a: array<int>)` modifies a, ensures Sorted(a[..]) and multiset(a[..]) == multiset(old(a[..])). For each i, swap a[i] with a[MinIndex(a, i)].
- **Constructs:** sorted prefix + cross-partition invariant (forall p, q :: 0 <= p < i <= q < a.Length ==> a[p] <= a[q]), calling a contract-specified helper inside a loop, a swap preserves the multiset automatically
- **Notes:** Probe p12 (reverified): verifies with only the three outer invariants and no asserts, so it is honestly medium. The new idea against insertion sort (H01) is the cross-partition invariant, which makes the prefix final. Any sort meets the top-level spec, but the frozen MinIndex must still be implemented, and insertion sort comes later (hard), so the shortcut is not attractive. The card steers.

#### H008 · Dutch national flag

`dutch_flag` · hard · 30-60 min, was H03

- **Spec:** `datatype Color = Red | White | Blue`; `method DutchFlag(a: array<Color>) returns (r: int, w: int)` modifies a; ensures 0 <= r <= w <= a.Length, a[i] == Red on [0, r), White on [r, w), Blue on [w, a.Length), multiset(a[..]) == multiset(old(a[..])); one pass.
- **Constructs:** four-zone invariant, datatype enumeration, swaps with a multiset invariant, decreases b - w [R19]
- **Milestones:**
  1. ghost predicate Zones(s, r, w, b): the four-zone loop invariant
  2. method Swap(a, i, j) with an exchange + frame + multiset contract
- **Notes:** Absorbed unchanged. Solution path: Dijkstra's three pointers with the Zones invariant (the existing solution).

#### H009 · Insertion sort

`insertion_sort` · hard · 45-75 min, was H01

- **Spec:** `method InsertionSort(a: array<int>)` modifies a; ensures Sorted(a[..]) and multiset(a[..]) == multiset(old(a[..])).
- **Constructs:** nested loops, 'sorted except at j' inner invariant, sorted + permutation [R14]
- **Milestones:**
  1. ghost predicate SortedExcept(s, hi, j)
  2. lemma ExceptToSorted(s, hi, j): SortedExcept + left neighbour ordered ==> Sorted(s[..hi+1])
  3. method InsertOne(a, i): Sorted(a[..i]) ==> Sorted(a[..i+1]), multiset preserved
- **Notes:** Absorbed unchanged. Solution path: an adjacent-swap inner loop with SortedExcept (the existing solution).

#### H010 · Merge sort

`merge_sort` · hard · 30-60 min, was H02

- **Spec:** `method MergeSort(s: seq<int>) returns (r: seq<int>)` ensures Sorted(r) and multiset(r) == multiset(s); decreases |s|.
- **Constructs:** recursion on seq halves, method-level decreases, multiset split of s[..k] + s[k..] [R20]
- **Milestones:**
  1. method Merge(a, b) (M10 contract)
  2. lemma MultisetSplit(s, k): multiset(s) == multiset(s[..k]) + multiset(s[k..])
- **Notes:** Absorbed unchanged. Solution path: split at |s| / 2, recurse, Merge, and one assert s == s[..mid] + s[mid..].

#### H011 · External merge sort over runs

`external_merge_of_runs` · hard · 45-90 min

- **Spec:** Spec: `predicate Sorted`; `function Flatten(rs: seq<seq<int>>): seq<int>` (if |rs| == 0 then [] else rs[0] + Flatten(rs[1..])); `predicate AllSorted(rs)` (every run Sorted); `method CutRuns(s: seq<int>, M: nat) returns (rs: seq<seq<int>>)` requires M >= 1, ensures Flatten(rs) == s, forall i :: 0 <= i < |rs| ==> 1 <= |rs[i]| <= M, and forall i :: 0 <= i < |rs| - 1 ==> |rs[i]| == M (full memory loads, short last run); `method MergePass(rs: seq<seq<int>>) returns (out: seq<seq<int>>)` requires AllSorted(rs), ensures AllSorted(out), |out| == (|rs| + 1) / 2, multiset(Flatten(out)) == multiset(Flatten(rs)); `method ExternalMerge(rs: seq<seq<int>>) returns (r: seq<int>)` requires AllSorted(rs), ensures Sorted(r) and multiset(r) == multiset(Flatten(rs)).
- **Constructs:** seq<seq<int>> as disk runs, a Flatten append lemma (seq equality, not just multiset), a loop stepping by 2 with an odd leftover run, an outer loop decreasing the number of runs, chunking with slices s[i..e]
- **Milestones:**
  1. lemma FlattenAppend(xs, ys): Flatten(xs + ys) == Flatten(xs) + Flatten(ys)
  2. method Merge(a, b) (M10 contract; paste)
  3. MergePass loop invariants: AllSorted(out), |out| == (i + 1) / 2, multiset(Flatten(out)) == multiset(Flatten(rs[..i])), (i % 2 == 0 && i <= |rs|) || i == |rs| (parenthesize: mixing && and || unparenthesized is a parse error)
- **Notes:** Solution path (probed: p11 reverified, and r10 for the strengthened CutRuns, ~75 lines): FlattenAppend by induction on xs; MergePass merges rs[i] and rs[i+1] or copies the last run; ExternalMerge loops `while |cur| > 1 decreases |cur|` over MergePass; CutRuns appends s[i..min(i + M, |s|)] and breaks after the short run. CutRuns' 'exactly M' clause rules out the degenerate cut into singletons. Measured traps: a multiset-only FlattenAppend does not verify, and `Flatten([x]) == x + Flatten([])` must be asserted. Caveat for the card: ExternalMerge could fold Merge over the runs one by one instead of calling MergePass; that is legal, but MergePass is frozen, so it must be proved anyway.

#### H012 · Quicksort

`quicksort` · hard · 60-120 min, was H09

- **Spec:** `method QuickSort(a: array<int>)` modifies a; ensures Sorted(a[..]) and multiset(a[..]) == multiset(old(a[..])); Lomuto partition and recursion on index ranges.
- **Constructs:** recursion on array ranges with range-multiset + frame contracts, Lomuto partition, ghost slice snapshots, permutation-preserves-bounds lemma
- **Milestones:**
  1. method Swap(a, i, j, ghost lo, ghost hi) with a range-multiset contract
  2. method Partition(a, lo, hi) returns p (pivot placed, <= left, > right, range permuted, outside unchanged)
  3. lemma PermBound(s, t, b)
  4. lemma Combine(L, pivot, R): Sorted(L + [pivot] + R)
  5. method QS(a, lo, hi) decreases hi - lo
- **Notes:** Absorbed unchanged. Its Partition milestone text is what quickselect freezes. Its Swap needs no extensionality assert at 4.11 (p12 SwapIn verified without one).

#### H013 · Quickselect

`quickselect` · hard · 40-75 min

- **Spec:** Spec: `method Partition(a: array<int>, lo: int, hi: int) returns (p: int)`, frozen with exactly H09's milestone contract (requires 0 <= lo < hi <= a.Length; modifies a; ensures lo <= p < hi, a[k] <= a[p] on [lo, p), a[k] > a[p] on (p, hi), range multiset, outside unchanged; body a hole); `method QuickSelect(a: array<int>, k: int)` requires 0 <= k < a.Length, modifies a, ensures forall i :: 0 <= i < k ==> a[i] <= a[k], forall i :: k < i < a.Length ==> a[k] <= a[i], multiset(a[..]) == multiset(old(a[..])). Iterative: narrow a window [lo, hi) containing k.
- **Constructs:** a loop narrowing a window around a target index, 'fenced window' invariants (everything left of lo <= everything from lo on; everything before hi <= everything from hi on), the values-come-from-the-window argument after an opaque call (ghost snapshot + :| witness), loop decreases hi - lo with early return
- **Milestones:**
  1. ghost predicate Fenced(s, lo, hi): forall i, j :: 0 <= i < lo <= j < |s| ==> s[i] <= s[j], and the same split at hi
  2. lemma PermBound(s, t, b) (as in H09): a permutation keeps an upper/lower bound
  3. after Partition(a, lo, hi): every a[j] with lo <= j < hi equals some before[j'] with lo <= j' < hi
- **Notes:** Solution path (probed: p10 reverified, ~30 lines on top of Partition): `while true` with invariant 0 <= lo <= k < hi <= n, both fences and the multiset; snapshot before := a[..] and mid := a[lo..hi]; split a[..] == a[..lo] + a[lo..hi] + a[hi..]; then p == k returns, k < p sets hi := p, else lo := p + 1. The time includes writing or pasting Partition. Do NOT ban `:|` here, since the solution uses a ghost `:|` witness. Caveat: a full sort also meets QuickSelect's ensures (expected linear time is not checkable), and H09 comes earlier, so pasting its QS is a legal shortcut. The frozen Partition must still be implemented; the card steers to the fenced-window loop.

#### H014 · Heapsort

`heapsort` · hard · 90-120 min

- **Spec:** Spec: `predicate Sorted`; `function Parent(j: int): int { (j - 1) / 2 }`; `ghost predicate Heap(s: seq<int>, n: int) requires 0 <= n <= |s| { forall j {:trigger s[j]} :: 0 < j < n ==> s[Parent(j)] >= s[j] }`; `method BuildHeap(a: array<int>)` modifies a, ensures Heap(a[..], a.Length) and multiset(a[..]) == multiset(old(a[..])); `method PopMax(a: array<int>, e: int)` requires 1 <= e <= a.Length && Heap(a[..], e), modifies a, ensures a[e - 1] == old(a[0]), forall k :: 0 <= k < e ==> a[k] <= a[e - 1], Heap(a[..], e - 1), multiset(a[..e]) == multiset(old(a[..e])), forall k :: e <= k < a.Length ==> a[k] == old(a[k]); `method HeapSort(a: array<int>)` modifies a, ensures Sorted(a[..]) and multiset(a[..]) == multiset(old(a[..])). Max-heap in a[0..e), sorted suffix a[e..n).
- **Constructs:** implicit binary tree by index arithmetic, sift-down with a 'heap except at k' invariant (plus the grandparent bridge), opaque ghost predicates + reveal in lemmas, explicit {:trigger} against matching loops, root-is-max lemma by induction along parents, extraction loop with an opaque sorted-suffix + cross-partition invariant, permutation-preserves-bound after an opaque call
- **Milestones:**
  1. opaque ghost predicate HeapExcept(s, lo, k, n): every pair (Parent(j), j) with lo <= Parent(j) and Parent(j) != k holds, and if k > 0 && lo <= Parent(k), s[Parent(k)] >= every child of k (with lemmas ToHeap/FromHeap bridging to Heap)
  2. method SiftDown(a, lo, k, n): HeapExcept(a[..], lo, k, n) ==> HeapExcept(a[..], lo, -1, n); multiset(a[..n]) preserved; cells outside [lo, n) unchanged (via SiftStep/SiftDone lemmas)
  3. lemma RootMax(s, n, i): HeapExcept(s, 0, -1, n) ==> s[0] >= s[i] (decreases i, recurse on Parent(i))
  4. opaque ghost predicate Done(s, e) := Sorted(s[e..]) && forall p, q :: 0 <= p < e <= q < |s| ==> s[p] <= s[q], with lemma ExtractStep(pre, post, e) taking PopMax's ensures to Done(post, e - 1)
- **Notes:** Reshaped from the draft: PopMax is frozen so that the extraction phase cannot be replaced by a pasted quicksort (BuildHeap alone forced only the build). Solution path (probed, r18, ~200 lines, '43 verified' at 5M): the p06 sift machinery; BuildHeap with i from n/2 down to 1 (StartBuild/Widen lemmas); PopMax = RootMax over a forall statement, AfterSwapRoot, swap a[0] and a[e-1], SiftDown(a, 0, 0, e - 1), PermBoundIdx on a ghost snapshot; HeapSort's loop `while e > 1` with opaque HeapExcept and Done invariants plus the ExtractStep and MsJoin lemmas. Measured traps for the card: without {:trigger s[j]} the matching-loop warning fails the checker; a non-opaque HeapExcept runs out of resource in SiftDown; build + extract in one method runs out of resource; a plain Heap or Sorted+cross-partition invariant in the HeapSort loop runs out of resource at 10M (passes at 40M). At the top of the hard band; distinct from H06 heap insert (sift-up, another topic).

#### H015 · Counting sort

`counting_sort` · hard · 35-60 min

- **Spec:** Spec: `predicate Sorted`; `method CountPhase(a: array<int>, K: nat) returns (c: array<nat>)` requires forall i :: 0 <= i < a.Length ==> 0 <= a[i] < K, ensures fresh(c), c.Length == K, forall v :: 0 <= v < K ==> c[v] == multiset(a[..])[v]; `method Emit(c: array<nat>) returns (r: seq<int>)` ensures Sorted(r), forall v :: 0 <= v < c.Length ==> multiset(r)[v] == c[v], forall x :: multiset(r)[x] > 0 ==> 0 <= x < c.Length (emit c[v] copies of v for v = 0..K-1); `method CountingSort(a: array<int>, K: nat) returns (b: array<int>)` requires all a[i] in [0, K), ensures fresh(b), b.Length == a.Length, Sorted(b[..]), multiset(b[..]) == multiset(a[..]).
- **Constructs:** multiset multiplicity as an array of counts, a multiplicity-shaped nested-loop invariant (forall x :: multiset(r)[x] == if 0 <= x < v then c[x] else if x == v then t else 0), out-of-range values have multiplicity 0, multiset extensionality, a length from multiset equality (|multiset(s)| == |s|), copying a seq into a fresh array
- **Milestones:**
  1. CountPhase loop invariant: forall v :: 0 <= v < K ==> c[v] == multiset(a[..i])[v] (with the a[..i+1] == a[..i] + [a[i]] step)
  2. Emit inner invariant: forall x :: multiset(r)[x] == (if 0 <= x < v then c[x] else if x == v then t else 0), plus Sorted(r) and every r[k] in [0, v]
  3. out-of-range lemma: forall x :: multiset(a[..])[x] > 0 ==> 0 <= x < K (assert x in a[..])
- **Notes:** Reshaped from the draft: Emit takes the counts, not the data, so a comparison sort cannot satisfy it, and the lesson (counts -> output) is enforced. The draft's version let a sorted copy meet the whole spec. Solution path (probed, r12, ~45 lines, '7 verified' at 5M): CountPhase as in p14; Emit with nested for/while loops appending v to r; CountingSort = CountPhase + Emit + the out-of-range forall + `b := new int[|r|](i requires 0 <= i < |r| => r[i]); assert b[..] == r;`. The draft's exact-length array emission (SubCard trap) is no longer needed.

#### H016 · LSD radix sort on 4-bit keys

`lsd_radix_sort_4bit` · hard · 60-120 min

- **Spec:** Spec: `predicate Sorted`; `datatype Digit = Lo | Hi`; `function Dig(d: Digit, x: int): int` (Lo => x % 4, Hi => x / 4); `predicate InRange(s: seq<int>)` (all in [0, 16)); `ghost function Bucket(s: seq<int>, d: Digit, h: int): seq<int>` (stable filter of the elements whose digit d is h, recursion on the last element); `ghost function Pass(s, d) = Bucket(s,d,0) + Bucket(s,d,1) + Bucket(s,d,2) + Bucket(s,d,3)`; `method DistributePass(s: seq<int>, d: Digit) returns (r: seq<int>)` ensures r == Pass(s, d) (one scan into four bucket accumulators); `method RadixSort(a: array<int>) returns (r: seq<int>)` requires InRange(a[..]), ensures r == Pass(Pass(a[..], Lo), Hi), Sorted(r), multiset(r) == multiset(a[..]).
- **Constructs:** stability as an order-preserving filter, sorting by a digit key (SortedBy), digit decomposition x == 4 * (x / 4) + x % 4, ghost functions that exec code cannot call, a chain of induction lemmas over snoc-defined filters, splitting a proof to stay under the resource limit
- **Milestones:**
  1. lemma BucketSortedBy(s, d, e, h): SortedBy(s, e) ==> SortedBy(Bucket(s, d, h), e) (stability)
  2. lemma PassMultiset(s, d): InRange(s) ==> multiset(Pass(s, d)) == multiset(s)
  3. lemma BucketSorted(t, h): SortedBy(t, Lo) ==> Sorted(Bucket(t, Hi, h)) (through x == 4 * Hi + Lo)
  4. lemma GlueBuckets(t): every Bucket(t, Hi, h) Sorted ==> Sorted(Pass(t, Hi))
  5. lemma RadixCorrect(s): InRange(s) ==> Sorted(Pass(Pass(s, Lo), Hi)) && multiset(Pass(Pass(s, Lo), Hi)) == multiset(s)
- **Notes:** Reshaped from the draft: there is now an exec RadixSort whose ensures pins the LSD two-pass algorithm (r == Pass(Pass(..))) as well as sorted + permutation. RadixCorrect becomes a milestone instead of a frozen ghost-only lemma, and DistributePass takes a seq so the second pass composes. Solution path (probed, r05, '15 verified' at 5M): the p09 lemma chain (BucketMem, BucketSortedBy, BucketMultiset, PassSortedBy, BucketSorted, GlueBuckets, RadixCorrect); DistributePass is a for-loop with b_h == Bucket(s[..i], d, h) and an `s[..i + 1][..i] == s[..i]` step; RadixSort = two DistributePass calls + RadixCorrect(a[..]). Measured: a monolithic RadixCorrect runs out of resource. Bucket and Pass must stay ghost (ghost-call rejection measured). This is a fixed small instance (4-bit keys, base 4); general width or base is out of scope.

#### H017 · Binary heap insert

`binary_heap_insert` · hard · 45-90 min, was H06, moved here from topic 03

- **Spec:** Existing H06, unchanged. a[0..n) is a max-heap stored in an array (the parent of i is (i - 1) / 2). `method HeapInsert(a, n, x)` writes x at n and sifts it up so that IsHeap(a[..n + 1]), `multiset(a[..n + 1]) == multiset(old(a[..n])) + multiset{x}`, and `a[n + 1..]` is unchanged.
- **Constructs:** array method with modifies, a 'heap except at k' loop invariant, {:trigger} against matching loops, multiset of a slice
- **Milestones:**
  1. HeapExcept(s, k): every edge but (parent(k), k) is ordered, and parent(k) dominates k's children
  2. HeapExceptDone: HeapExcept plus the last edge ordered gives IsHeap
  3. SwapStep: one swap moves the hole from k to parent(k)
- **Notes:** Absorbed as this task instructs; passes at 5M (re-run). PLACEMENT CONFLICT: plan/catalog/dafny.md already maps H06 to H017 in 02_arrays_search_sort_partition ('moved after spec review'), and the topic 02 catalog lists it with the heapsort entry. Exactly one topic may build it. If the old-to-new table stands (BUILD_SPEC calls it authoritative), drop this entry here. It is the only imperative, array-backed heap, the contrast to the leftist and binomial heaps.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| (re-verified) Sort three inline runs out of resource; through a compare-exchange helper with a contract it verifies | yes | Reviewer rerun at 10M: p01_easy.dfy -> '6 verified, 0 errors, 1 out of resource' (Sort3, three inline conditional swaps); p02_sort3.dfy -> '7 verified, 0 errors'. |
| (re-verified) A module export set hides the oracle's data array and probe-counter field | yes | Reviewer rerun: p16_oracle2.dfy -> '11 verified, 0 errors'; p17_cheat.dfy `o.probes := 0;` -> 'member 'probes' has not been imported in this scope'. New r03_cheat_data.dfy `x := o.data[0];` -> 'member 'data' has not been imported in this scope'. |
| Oracle cheat via compiled assign-such-that over the ghost Contents is rejected; an empty stub fails | yes | r02_cheat_suchthat.dfy `i :\| 0 <= i <= n && (forall k :: ... o.Contents[k] < key) && ...` -> 'non-ghost variable cannot be assigned a value that depends on a ghost'. r04_linear.dfy with an empty body -> '2 verified, 5 errors' (postconditions fail; i might be uninitialized). |
| Several modules with an export set inside frozen spec regions are supported by the checker | yes | Precedent dafny/medium/M31_modules.dfy: spec regions hold `module MathLib { export provides Abs, ... }`, `module Client1 { import opened MathLib ...` and `module Client2 { import M = MathLib ...`. The draft's open question about two-module spec regions is resolved: put the whole ProbeOracle module, closing brace included, in one region. |
| (re-verified) A ghost function blocks the trivial exec answer | yes | p18_ghostfn.dfy -> '4 verified'. r07_trivial_absorbed.dfy with Count/Pos/Sum made ghost: `c := Count(a[..], x);` -> 'a call to a ghost function is allowed only in specification contexts'; `var s := Pos(a[..]); b := new int[\|s\|](...)` -> 'ghost variables such as s are allowed only in specification contexts'. |
| Absorbed M02, M13 and M37 have one-line solutions through their compiled spec functions | yes | r07_trivial_absorbed.dfy (spec text copied verbatim): `c := Count(a[..], x);`, `var s := Pos(a[..]); b := new int[\|s\|](i requires 0 <= i < \|s\| => s[i]); assert b[..] == s;` and `p := new int[a.Length](i reads a requires 0 <= i <= a.Length => Sum(a[..i]));` -> '9 verified, 0 errors'. |
| Hardening M02, M13 and M37 with ghost function keeps the existing solutions verifying | yes | r08_m02_ghost.dfy (solutions/medium/M02 with `ghost function Count`) -> '4 verified, 0 errors'; r08_m37_ghost.dfy -> '5 verified, 0 errors'; r08_m13_ghost.dfy (M13_prefix_sums/solution.dfy) -> '3 verified, 0 errors', all at 5M. |
| Loop-free shortcuts for absorbed M04, M45, M05, M36, M03 and M33 | yes | r09_loopfree.dfy at 10M: `b := forall i, j :: ... a[i] <= a[j];` (M04), the same for M45, `if key in a[..] { idx :\| ... } else { idx := -1; }` (M05), `found := exists p, q :: ...; if found { i, j :\| ... }` (M36), `var s := a[..]; forall i \| ... { a[i] := s[a.Length-1-i]; }` (M03), and an array2 initializer lambda + aggregate forall (M33, both methods) all verify. M01's first-occurrence `:\|` fails ('cannot establish the existence of LHS values'). M39's `s := set i \| ...` passes the first ensures but not `\|s\| <= a.Length`. |
| BANNED: :\| is matched by the checker in learner code | yes | python3 with tools/check.py: banned_names('// BANNED: :\|') == [':\|']; banned_hits on `{ if 1 in a[..] { i :\| ... } }` -> ['line 5: banned for this problem: :\|']. M05 and M36 solutions contain no `:\|`. |
| --enforce-determinism as an alternative gate | **no** | r09_loopfree.dfy with --enforce-determinism: only 'assign-such-that statement forbidden by the --enforce-determinism option' (M05, M01, M36). Compiled quantifiers, aggregate forall and initializer lambdas still pass, and the checker does not pass this flag anyway. Not used. |
| (re-verified) A heap predicate over a parent index needs {:trigger}; the warning fails the checker | yes | r06_trigger.dfy `forall j :: 0 < j < n ==> s[(j - 1) / 2] >= s[j]` -> '1 verified, 0 errors' then 'Compilation failed because warnings were found and --allow-warnings is false'. p04_heapsort.dfy rerun: '7 verified, 0 errors, 2 out of resource'. |
| Heapsort with frozen Heap, BuildHeap and PopMax (structure enforced) | yes | r18_heapsort_popmax5.dfy -> '43 verified, 0 errors' at 5M. It uses opaque HeapExcept + SiftDown/SiftStep/SiftDone/RootMax (from p06), ToHeap/FromHeap bridges, PermBoundIdx, and an opaque `Done(s, e)` = Sorted(s[e..]) && cross-partition, with ExtractStep, DoneStart and DoneAll lemmas. Measured traps: a plain (non-opaque) Heap or Sorted+cross-partition invariant in the HeapSort loop -> 'Verification out of resource (HeapSort)' at 5M and 10M (r14-r17; passes at 40M, and with --isolate-assertions). |
| (re-verified) Draft heapsort path without PopMax | yes | p06_heapsort_full.dfy -> '24 verified, 0 errors' at 5M. |
| Counting sort with a frozen Emit-from-counts (a comparison sort cannot satisfy it) | yes | r12_counting_emit.dfy: CountPhase (from p14) + `method Emit(c: array<nat>) returns (r: seq<int>) ensures Sorted(r), forall v :: 0 <= v < c.Length ==> multiset(r)[v] == c[v], forall x :: multiset(r)[x] > 0 ==> 0 <= x < c.Length` (nested loops with a multiplicity-shaped invariant) + CountingSort composing them, with `forall x \| multiset(a[..])[x] > 0 ensures 0 <= x < K { assert x in a[..]; }` and `assert b[..] == r;` -> '7 verified, 0 errors' at 5M. |
| (re-verified) Counting sort into a fresh array of exact length (draft version) | yes | p14_counting_array.dfy -> '6 verified, 0 errors' at 5M. p08_mscard.dfy rerun: the empty-body SubCard fails ('2 verified, 1 error'). SubCard is no longer needed after the Emit reshape. |
| Radix sort with an exec RadixSort composing two seq-based DistributePass calls | yes | r05_radix_exec.dfy (p09 lemmas with Bucket/Pass made ghost, `DistributePass(s: seq<int>, d)` with `assert s[..i + 1][..i] == s[..i];`, `RadixSort(a)` ensures r == Pass(Pass(a[..], Lo), Hi) && Sorted(r) && multiset(r) == multiset(a[..]) via two calls + RadixCorrect) -> '15 verified, 0 errors' at 5M. |
| CutRuns strengthened to full runs of exactly M except the last | yes | r10_cutruns_full.dfy: ensures `forall i :: 0 <= i < \|rs\| - 1 ==> \|rs[i]\| == M` added to p19's contract -> '4 verified, 0 errors' at 5M (loop with a break after the short last run). |
| (re-verified) External merge: Flatten, FlattenAppend, MergePass, ExternalMerge | yes | p11_extmerge.dfy -> '8 verified, 0 errors'; p19_cutruns.dfy -> '4 verified, 0 errors' at 5M. |
| (re-verified) Quickselect reusing H09's Partition contract | yes | p10_quickselect.dfy -> '7 verified, 0 errors' at 5M. Its Partition and Swap contracts match the MILESTONE text in dafny/hard/H09_quicksort.dfy lines 27-46 exactly. |
| (re-verified) Selection sort, equal range, oracle lower bound, count array | yes | p12_selection.dfy '9 verified', p13_equalrange.dfy '6 verified', p03_lowerbound.dfy '9 verified', p16_oracle2.dfy '11 verified', all 0 errors at 5M. |
| Assign-such-that cheats on the easy warm-ups fail | yes | r11_firstatleast_cheat.dfy: `i :\| 0 <= i <= a.Length && (forall ...) && (forall ...)` (FirstAtLeast) and `m :\| lo <= m < a.Length && forall k :: ... a[m] <= a[k]` (MinIndex) -> both 'cannot establish the existence of LHS values that satisfy the such-that predicate'. |
| Insertion-into-sorted-seq lemma as an easy stub | **no** | p01_easy.dfy: lemma InsertSorted verifies with an EMPTY body (part of the '6 verified' in the rerun). Not used. |
| Multiset multiplicity, extensionality, {:induction false} ConstRun | yes | p03_lowerbound.dfy (draft): Ext with an empty body, and ConstRun {:induction false} with an explicit recursive call, verified; reviewer rerun of p03 -> '9 verified, 0 errors'. |

**Open questions for the topic pilot:**

- Hard count is 9 against a target of about 7 (4 absorbed + 5 new). Each new one is now structurally distinct (frozen PopMax / Emit / DistributePass / MergePass / Partition). If it must shrink, cut quickselect first (it reuses H09's Partition, and a pasted H09 QS meets its top-level spec), then external merge (it reuses M10's Merge).
- Medium count is 17 against about 12: the 14 absorbed problems alone pass the target. M39, M33, M13 and M02 are only loosely about search/sort/partition and could move to a seq/set or 2-D topic, if the topic plan allows.
- Default taken: harden M02/M13/M37 by `function` -> `ghost function` (one keyword in each frozen spec; existing solutions measured to still verify; closes measured one-line solutions). This changes their frozen hashes, and M13 is the section 13 pilot and R18. Confirm, or keep them byte-identical and accept the shortcut.
- Loop-free shortcuts that BANNED cannot stop (measured): M04 and M45 (`b := forall ...`), M03 (copy + aggregate forall statement), M33 (array2 initializer lambda; copy + aggregate forall). Options: (a) a new checker card line, e.g. `EXEC: no-shortcuts`, that rejects compiled quantifier expressions on an assignment/return, aggregate `forall` statements and initializer lambdas outside spec regions; (b) accept with a card NOTE. M05 and M36 are handled by `BANNED: :|` (verified against check.py). `--enforce-determinism` only blocks `:|` and is not a general fix.
- Top-level shortcuts accepted with card steering: in selection sort, quickselect and ExternalMerge, any correct sort or fold meets the top-level method. The frozen helper (MinIndex, Partition, MergePass) still has to be proved. Is that enough, or should quickselect be reordered before H09 (so H09 is not available to paste, at about +30 min for writing Partition from scratch)?
- New IDs and numbering for the topic folder (dafny/medium|hard/02_arrays_search_sort_partition/), and whether the three easy warm-ups sit flat in dafny/easy/ (as in the Lean v2 layout), are not assigned here.

<details><summary>Reviewer's changes to the draft</summary>

- Re-verified 15 draft probes at the checker's flags (p01, p02, p03, p04, p06, p08, p10, p11, p12, p13, p14, p16, p17, p18, p19). All match the draft's claims. Probes of this review are r01-r18 in the scratch dir catalog/dafny_02/.
- NEW FINDING (absorbed M02, M13, M37): measured one-line solutions through their compiled spec functions (Count, Sum, Pos). Changed the modeling rule and those entries to harden them with `ghost function`, measured to keep the existing solutions verifying. The draft had noted only M37.
- NEW FINDING (absorbed M04, M45, M05, M36, M03, M33): measured loop-free solutions (compiled quantifiers, `:|`, aggregate forall, array2 initializer lambdas). Added `BANNED: :|` to M05 and M36 (verified against check.py's banned_hits), card NOTEs to the others, a modeling rule, and an open question for a checker rule. Checked that the new easy entries and the oracle are not open to `:|` cheats.
- Heapsort reshaped: frozen `PopMax(a, e)` added, because with only BuildHeap frozen a pasted quicksort could replace the whole extraction phase. Probed a full solution (r18, 43 verified at 5M) and recorded the new trap: the extraction-loop invariant must be opaque (`Done`), or HeapSort runs out of resource at 10M. Time raised to 90-120 min and milestones revised.
- Counting sort reshaped: frozen `Emit(c)` from the count array replaces the in-CountingSort emission, so a comparison sort into a copy no longer meets the spec. Probed (r12, 7 verified). The SubCard exact-length trap is dropped. Time lowered to 35-60 min.
- Radix sort reshaped: added an exec `RadixSort(a)` whose ensures pins `r == Pass(Pass(a[..], Lo), Hi)` plus sorted + permutation. RadixCorrect moved to a milestone, and DistributePass now takes a seq so the two passes compose. Probed (r05, 15 verified).
- External merge: CutRuns strengthened to 'every run except the last has exactly M elements' (rules out the degenerate singleton cut). Probed (r10). Added a card caveat that ExternalMerge may fold Merge; the parse-trap invariant is shown with parentheses.
- Lower bound oracle: re-verified the hiding and added two cheat probes (`o.data[0]` rejected; compiled `:|` over the ghost Contents rejected). Resolved the draft's open question about two modules in spec regions with the M31 precedent. Time stays 15-20 min, with H3 giving the HalvingStep statement.
- Resolved the draft's open question about duplicated helper contracts: check.py has no cross-problem duplicate-spec rule, and H02 already repeats M10's Merge. Added a rule for when a helper is frozen and when it is a milestone.
- Quickselect: noted that `:|` must not be banned there (its solution uses a ghost witness), and that a pasted H09 QS is a legal shortcut. Added an open question about reordering.
- MinIndex warm-up: noted its closeness to E25 and why it is kept. Equal range: noted that FirstAtLeast's body can be pasted for the LowerBound hole.
- Confirmed all 18 absorbed IDs are present, with titles matching dafny/INDEX.md and spec statements matching the files (M02 Count recursion from the front, M13/M37 recursion on the last element, H09 Partition text). No duplicates against INDEX: H06 heap insert (sift-up, another topic) is distinct from heapsort (sift-down + PopMax).

</details>
