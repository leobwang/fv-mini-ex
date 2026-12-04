# Dafny 13 · Storage engines and indexes

Catalog section for `dafny/medium|hard/13_storage_engines_and_indexes/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E113, E114, E115, M149; learner on M149: solved, 7 verifier runs, no hints, no misleading checkpoints)

- **Frozen names, repeat verbatim.** `datatype Option<T> = None | Some(value: T)` and `datatype Entry = Put(v: int) | Del`, each defined in the file because there is no stdlib. Use `Row(key: int, val: int)` and `StrictlySorted(s)` (all pairs, `ghost predicate`). The slotted page is `const PageSize: nat := 32`, `datatype Slot = Live(off: nat, len: nat) | Dead` and `datatype Page = Page(data: seq<int>, slots: seq<Slot>, free: nat)`, with ghost `InRecordArea`, `Disjoint`, `PageOk` (2*|slots| <= free <= PageSize; live slots in [free, 32) and pairwise disjoint) and `Read(p, i)`. M150 must copy these and only add its `LiveBytes` conjunct. Bloom: `const M: nat := 16`, `const K: nat := 3`, `H(i, key)` with a body.
- **M149 as built differs from its catalog card.** It has Live/Dead slots, reuses the first `Dead` entry (otherwise it appends), and has a third result `ok` with `ok <==> 2*(entries after insert) + |rec| <= p.free` and `!ok ==> p' == p`. Update the card. Later page problems follow the built version.
- **Semantics shape.** Operations are pure functions, or methods returning a new value (`returns (p', slot, ok)`); no heap except the Bloom `array<bool>`. A newer layer is tested first (`if k in mem then match mem[k] … else …`), and `Del` stops the read. Results are pinned by one `ensures` per case, or by a per-element `<==>`. Frame clauses are written as `forall k :: … && !(lo <= k < hi) ==> new[k] == old[k]`. Crash problems (none in the pilot) use a frozen `Crash(s)` that keeps the durable fields and empties the volatile ones, and state `Recover(Crash(s))` per §13.
- **Layout.** Problem files are top-level with no module. Header: `// ID | Title | time | tags`, then GOAL, then GUIDE (fixed three-line text), then `/* SKELETON · <Fn> … */`, then `// BEGIN SPEC … // END SPEC`, then the body (`// TODO` stub: an empty `{}` for methods, a wrong value for functions), then HINTS H1–H3. The solution carries one `// WHY:` comment. The guide is `module <ID>Guide { … }` with Part R (one construct per entry, `// ◀ Rk` step lines and `// ? ` probes) and Part W (combined).
- **GOAL** defines every domain term (memtable, tombstone, copy-up, RowId, Dead = unused) and states which functions are ghost ("PageOk and Read are ghost: code cannot call them").
- **SKELETON.** Numbered steps, with the entry IDs right-aligned on the step line. It names invariants in words plus a code shape, never the full answer. It says explicitly which ensures need "no step"; the learner said this was the one non-obvious point. Then a `Checkpoints.` paragraph: each wrong variant quotes the exact Dafny message and the ensures it points to ("a postcondition could not be proved on this return path", related location …). Every checkpoint must be re-run; all M149 ones were confirmed by the learner.
- **Guide placeholder objects** (never reuse the names Entry/Option/Page/Slot/Row/H in a guide):
  - E113: an office directory `Status = Desk(room) | Away` plus `Maybe<T> = Nothing | Just(x)`
  - E114: an 8-slot occupancy map, `Slot(i, x) = (x + 3i) % 8`. Avoid `Slot` from now on: it collides with the page datatype.
  - E115: `Ascending` plus a B-tree `Node` (push-up, as the contrast to copy-up)
  - M149: theatre seats `Seat = Taken(guest) | Open`, plus a plain `seq<int>` buffer
  
  Later guides pick fresh everyday objects of the same shape: seats, shelves, lockers, badges.
- **Measured automation (no step needed):**
  - `%` with a literal is in range even for negative keys.
  - Chained `s[i := v]` updates give the per-bit `<==>` ensures.
  - Slices: `s[..k] + s[k..] == s` and `s[k..][0] == s[k]`.
  - All-pairs `StrictlySorted` gives `x in s[..k] ==> x < s[k]`.
  - `if j < |s| then s[j := v] else s + [v]`: `t[j]` and the other elements are known; the length is known only per case.
  - Slice assembly `d[..a] + r + d[b..]` gives the length, `t[a..b] == r`, the cell-wise frame below `a` and from `b` on, and the slice-wise frame. So M149's frame ensures and "old live slots read the same" verify with no assert or lemma.
  - A search loop needs both `i <= |s|` and `forall k < i` invariants. The bound is never inferred from the guard.
- **Recurring traps, each with its exact message:**
  - `m[k]` without `k in m`: "element might not be in domain"
  - Field read on the wrong constructor: "destructor 'v' can only be applied…"
  - A missing `match` case: "missing case in match expression"
  - A nat field built from a possibly negative int before the fit check: "value does not satisfy the subset constraints of 'nat'"
  - Branching on a ghost predicate in code: "return statement is not allowed in this context (because it is guarded by a specification-only expression)"
  - A tuple `ensures var (l, sep, r) := F(..); A && B && …` reports only the first failing conjunct.
  - Probes are cumulative: a passing assert is assumed afterwards. Every cheatsheet repeats this trap.
- **Learner friction to avoid.** `tools/check-file` rejects files outside a problem folder ("not a problem file"). Every guide's HOW TO USE block must carry M149's line: for a scratch copy, run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`. E113–E115 guides still lack it; add it there too.
- **Cheatsheet.** Sections in this order: Assumed / New here, a domain paragraph (M149 cites PostgreSQL `LP_UNUSED`), How to read an entry, Reading the verifier output (a table of message, meaning and fix), `Part 1 · \`Fn\``, `###` subsections per entry with Experiment/Verifier tables, Worked combination, Traps, then `## Cheatsheet` (a Need / Write / Entry table). The M149 learner's measured time matched the stated 10–15 min, mostly spent reading the cheatsheet, so keep medium cheatsheets at about M149's length.

Files read:
- /home/leobwang/code/learn/fv-mini-ex/dafny/medium/13_storage_engines_and_indexes/M149_slotted_page_insert/{problem,solution,guide}.dfy, cheatsheet.md
- /home/leobwang/code/learn/fv-mini-ex/dafny/easy/E113_tombstone_read, E114_bloom_insert, E115_bplus_leaf_split
- /home/leobwang/code/learn/fv-mini-ex/plan/catalog/dafny/13_storage_engines_and_indexes.md


**Scope:** How storage engines lay data out and find it again: slotted pages, sorted and hash secondary indexes, Bloom filters, fan-out-3 B+-trees, extendible hashing, LSM read and compaction paths, a buffer pool with a page table, pins, LRU and write-back, a log-structured hash store with crash recovery, and the relational operators built on them (nested-loop, hash, grace hash and sort-merge join, two-phase aggregation). Each structure is proved to refine a frozen logical model: a map, a map<K, set<RowId>>, an exact output sequence, or a multiset. Boundaries: transactions, isolation and WAL/ARIES recovery belong to topic 14. Generic cache policies (write-back cache refining memory, the LRU recency list, CLOCK) belong to topic 17. External merge sort over runs is topic 02's H011. In-heap hash tables with frames belong to topic 04. The only crash models here lose volatile state (buffer frames, page table, memtable, keydir) and rebuild it.

**Libraries and features:** Dafny 4.11.0 core language only. The checker does not pass --standard-libraries, so each file defines its own Option and similar types. Constructs used: datatypes and match; seq/set/multiset/map with comprehensions; map override `m1 + m2` and removal `m - {k}`; tuples with `var (a, b, c) := e`; ghost functions as abstraction functions; lemmas with {:induction false}; `array<bool>` with `modifies`; assign-such-that `:|` over a finite key set in methods.

**Modeling rules** (every problem in this topic states these):

- Keys and values are int. A RowId is a nat index into the table `seq<Row>`, with `datatype Row = Row(key: int, val: int)`. Floats are never used. AVG is carried as an exact (sum, count) pair and is never divided: two averages are compared by cross-multiplying.
- Every abstraction or spec function (Interp, Abs, Logical, View, LogMap, Find, Join, Part, Agg, ...) is a `ghost function`, so an implementation cannot return the spec value directly. Dafny rejects that with 'a call to a ghost function is allowed only in specification contexts'.
- Logical models are frozen per problem. A KV store refines map<int, int> and a secondary index refines map<int, set<nat>>. A relational operator produces an exact seq: Join(R, S) in nested-loop order (for each r in R, then for each s in S), with bag semantics, so duplicates are kept. An operator that reorders its output (grace hash join) is specified by exact output structure plus multiset equality with Join.
- Deletion is a tombstone: `datatype Entry = Put(v: int) | Del`. LSM runs are ordered newest first (runs[0] is newest). The logical map folds from the oldest run to the newest, so the newest entry for a key shadows every older one.
- Hash functions are fixed total functions with bodies, since bodyless functions are rejected. Bloom filter: M = 16 bits, K = 3 hashes, H(i, k) = (k*(2i+1) + 5i) % 16. Hash index and grace-join partitions: P(k) = k % 4. Extendible hashing: a 4-bit hash H(k): seq<bool>, the bits of k % 16 with the least-significant bit first. Dafny's % is Euclidean, so it is non-negative for negative keys.
- Fixed small instances come first. B+-tree fan-out 3: internal nodes have 2-3 children and 1-2 separators, leaves hold 1-2 entries, data lives only in leaves, and a leaf split copies the separator up. Slotted page: 32 cells, and each slot entry costs 2 header cells. Buffer pool: 3 frames in the medium, F >= 1 frames in the hard. Extendible hashing: bucket capacity 2, global depth <= 4. B+-tree keys lie in [0, KeyMax) with KeyMax = 2^32, so root bounds are finite.
- Durable and volatile state are plain values, not heap objects. The disk is a map<nat, int> from PageId to page content, with a page abstracted to one int. A log is a seq of records and runs are a seq of maps. An operation is a function or method that returns the new state. The only heap object is the Bloom filter's array<bool>.
- The buffer pool has a page table pt: map<nat, nat> from PageId to frame index, as real pools do. Pool lookup goes through pt, never through a scan of the frames.
- Crash model, frozen: a crash resets volatile state (buffer frames, page table, memtable, keydir) to empty and leaves durable state (disk map, log, runs) unchanged. Each page write and log append is atomic. There are no torn writes and no reordering.
- Time is a nat logical clock that advances by one on each page access, with lastUse := clock on each access. The LRU victim is the unpinned frame with the minimum lastUse, and ties go to the lowest frame index. Free frames are used before any eviction.
- Safety properties only, with no liveness. Efficiency claims are encoded as exact output structure. The range scan returns a contiguous slice of the index. Hash lookup returns the filtered contents of one bucket. Extendible-hash Get reads the bucket the directory names. Grace hash join returns the concatenation of the per-partition joins. Self-reported cost counters are never used, because a learner can set them to anything.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E113 | Read through a memtable | easy | 2-3 min |  |
| E114 | Bloom filter insert | easy | 1-3 min |  |
| E115 | B+-tree leaf split (copy-up) | easy | 1-2 min |  |
| M149 | Slotted page insert | medium | 10-15 min |  |
| M150 | Slotted page compaction keeps RowIds stable | medium | 15-20 min |  |
| M151 | Range scan on a sorted secondary index | medium | 8-12 min |  |
| M152 | Hash index refines map<K, set<RowId>> | medium | 15-20 min |  |
| M153 | Bloom filter: exact bits, no false negatives | medium | 15-20 min |  |
| M154 | B+-tree search (fan-out 3) refines a sorted map | medium | 10-15 min |  |
| M155 | LSM read path: newest run wins | medium | 10-15 min |  |
| M156 | LSM merge of two sorted runs with shadowing | medium | 15-20 min |  |
| M157 | Buffer pool: page table and frames stay in sync | medium | 10-15 min |  |
| M158 | Nested-loop join equals the relational join | medium | 12-18 min |  |
| M159 | Hash join: build on S, probe with R | medium | 15-20 min |  |
| M160 | Two-phase GROUP BY with AVG partials | medium | 15-20 min |  |
| H089 | B+-tree insert with splits (fan-out 3) | hard | 75-120 min |  |
| H090 | Extendible hashing: bucket split under a directory | hard | 60-100 min |  |
| H091 | LSM write path and compaction refine a map | hard | 45-75 min |  |
| H092 | Log-structured hash store: keydir, recovery, compaction | hard | 60-90 min |  |
| H093 | Buffer pool with LRU, pins and crash safety | hard | 45-90 min |  |
| H094 | Grace hash join: partition, then join each partition | hard | 60-100 min |  |
| H095 | Sort-merge join with duplicate keys | hard | 60-90 min |  |

#### E113 · Read through a memtable

`tombstone_read` · easy · 2-3 min

- **Spec:** The file gives datatype Entry = Put(v: int) | Del, Option<T>, a memtable mem: map<int, Entry> and a disk table disk: map<int, int>. Write function Read(mem, disk, k): Option<int>. Its frozen ensures say: a Put(v) in mem gives Some(v); a Del in mem gives None (the tombstone hides the disk value); if k is not in mem, the result is Some(disk[k]) when k is in disk and None otherwise.
- **Constructs:** map membership `k in m`, datatype discriminator `.Put?` / match, user-defined Option
- **Notes:** The stub body `None // TODO` fails the Put case. Trap: checking disk before mem returns stale values. The four ensures pin the function completely.

#### E114 · Bloom filter insert

`bloom_insert` · easy · 1-3 min

- **Spec:** With M = 16, K = 3 and a given H(i, key) = (key*(2i+1) + 5i) % 16 (which ensures H < 16), write function Insert(bits: seq<bool>, key: int): seq<bool>, requiring |bits| == 16. Frozen ensures: |Insert(bits, key)| == 16, and for every j < 16, Insert(bits, key)[j] <==> bits[j] || j == H(0, key) || j == H(1, key) || j == H(2, key). So all K bits are set, no bit is cleared and no extra bit is set.
- **Constructs:** seq update `s[i := v]`, chained updates
- **Notes:** Probed: the chained-update body verifies. The <==> clause rules out returning seq(16, _ => true).

#### E115 · B+-tree leaf split (copy-up)

`bplus_leaf_split` · easy · 1-2 min

- **Spec:** A fan-out-3 leaf holds at most 2 sorted keys. Write function SplitLeaf(keys: seq<int>): (seq<int>, int, seq<int>) for an overflowing leaf, requiring |keys| == 3 and keys strictly sorted. Frozen ensures, via `var (l, sep, r) := SplitLeaf(keys);`: l + r == keys, 1 <= |l| <= 2, 1 <= |r| <= 2, sep == r[0] (the separator is copied up and also stays in the right leaf), and every x in l is < sep.
- **Constructs:** seq slices `s[..i]`, `s[i..]`, tuple return
- **Notes:** Probed: the stub ([], 0, []) fails and (keys[..2], keys[2], keys[2..]) passes. The card contrasts copy-up (B+-tree, sep stays in r) with push-up (B-tree). The hard insert problem uses both.

#### M149 · Slotted page insert

`slotted_page_insert` · medium · 10-15 min

- **Spec:** A page is Page(data: seq<int>, slots: seq<Slot>, free: nat), with Slot(off: nat, len: nat) and PageSize = 32. PageOk says: |data| == 32; the slot header 2*|slots| <= free <= 32; every slot satisfies free <= off and off + len <= 32; and slots are pairwise disjoint. Read(p, i) = p.data[off..off+len]. Write method Insert(p, rec) returns (p', slot), requiring PageOk(p), |rec| > 0 and 2*(|p.slots| + 1) + |rec| <= p.free. Ensures: PageOk(p'); slot == |p.slots|; |p'.slots| == |p.slots| + 1; p'.free == p.free - |rec|; Read(p', slot) == rec; and Read(p', i) == Read(p, i) for every old slot i (existing RowIds stay valid).
- **Constructs:** datatype record update, seq slice assembly `data[..s] + rec + data[free..]`, slice-equality reasoning, pairwise-disjoint invariant
- **Notes:** Records grow down from the end and the slot directory grows up from the front. The key fact is that only cells in [free - |rec|, free) change, and every old slot lies at or above free. The added clause p'.free == p.free - |rec| rules out wasting space. Trap: forgetting the header growth (2 cells per new slot) in the fit check. The method returns a new value; there is no heap.

#### M150 · Slotted page compaction keeps RowIds stable

`slotted_page_compaction` · medium · 15-20 min

- **Spec:** Slots are Slot = Live(off: nat, len: nat) | Dead. Ghost LiveBytes(s: seq<Slot>) sums the live lengths and recurses on the last element. PageOk is as in the insert problem restricted to live slots, plus the frozen accounting conjunct LiveBytes(slots) <= 32 - free. Write method Compact(p) returns (p'), requiring PageOk(p). Ensures: PageOk(p'); |p'.slots| == |p.slots|; p'.free == 32 - LiveBytes(p.slots); for every i, p'.slots[i].Dead? == p.slots[i].Dead?; and for every live i, p'.slots[i] == Live(32 - LiveBytes(p.slots[..i+1]), p.slots[i].len) and Read(p', i) == Read(p, i). Slot numbers, and so RowIds, stay the same while the bytes move into one packed region.
- **Constructs:** building a fresh page by prepending records, ghost sum over a seq with a prefix/monotonicity lemma, invariant relating processed slots to offsets measured from the end, the slot-indirection lesson
- **Notes:** The layout is frozen (live slot i packed below slot i-1, starting from 32). That rules out `p' := p` and leaves no design guessing. The accounting conjunct is in PageOk so the learner never has to prove 'disjoint intervals in [free, 32) have total length <= 32 - free', a pigeonhole lemma that would blow the budget. Card H2: build acc by `acc := Read(p, i) + acc` for live i, then data' := seq(32 - |acc|, _ => 0) + acc. Prepending keeps offsets measured from the end stable. Disjointness of the new slots needs one lemma: LiveBytes(s[..i]) is monotone in i.

#### M151 · Range scan on a sorted secondary index

`sorted_index_range_scan` · medium · 8-12 min

- **Spec:** The table is t: seq<Row>. A secondary index idx: seq<nat> satisfies IndexOk: every entry is < |t|; entries are distinct; every row id r < |t| is in idx; and t[idx[i]].key is non-decreasing in i. A verified method LowerBound(t, idx, x) returns (b: nat) and is given: b <= |idx|, keys before b are < x, keys from b on are >= x. Write method RangeScan(t, idx, lo, hi) returns (out: seq<nat>), requiring IndexOk(t, idx) and lo <= hi. Ensures, with the existential parenthesised: exists b, e :: (0 <= b <= e <= |idx| && out == idx[b..e] && every entry before b has key < lo && every entry from e on has key >= hi). Also ensures forall r :: r in out <==> 0 <= r < |t| && lo <= t[r].key < hi, so the scan agrees with a full table scan.
- **Constructs:** calling a contract-only method, existential ensures with witnesses, coverage argument with `r in idx` and `:|` to get the position, slice indexing `idx[b..e][p-b]`
- **Notes:** Probed (r1b.dfy): two LowerBound calls plus about 6 proof lines verify. The learner needs one assert for b <= e and a forall statement for completeness: `assert r in idx; var p :| ...; assert idx[b..e][p-b] == r;`. The slice clause forces the index to be used, because a table scan cannot produce index order without sorting. LowerBound is given because binary search is topic 02. The spec must parenthesise the multi-line exists, or the 'unusual indentation' warning becomes an error.

#### M152 · Hash index refines map<K, set<RowId>>

`hash_index_buckets` · medium · 15-20 min

- **Spec:** There are B = 4 buckets b: seq<seq<(int, nat)>>. BucketsOk says |b| == 4 and every entry (k, rid) in bucket i has k % 4 == i. Ghost Entries(b) is the set of all entries, Rids(b, k) is the set of rids paired with k, Abs(b) = map k | k in Keys(b) :: Rids(b, k), and Get(m, k) is m[k] if k is in m, else {}. Write method Insert(b, k, rid) returns (b'), requiring BucketsOk(b). It ensures BucketsOk(b') and, for all q, Get(Abs(b'), q) == Get(Abs(b), q) + (if q == k then {rid} else {}). Write method Lookup(b, k) returns (out: seq<nat>), requiring BucketsOk(b). It ensures out == Filter(b[k % 4], k) (the rids of bucket k % 4 whose key is k, in bucket order) and (set r | r in out) == Get(Abs(b), k).
- **Constructs:** nested set comprehension as abstraction function, bucket invariant, pointwise map refinement, set-of-seq accumulation, 'only one bucket matters' lemma
- **Notes:** Probed in the draft: the Insert refinement needs an Entries(b') == Entries(b) + {(k, rid)} step via two forall-ensures with `:|`, then pointwise Rids; it verifies at 5M. The Filter clause pins Lookup to one bucket. The lesson is that BucketsOk implies keys equal to k occur only in bucket k % 4. Distinct from topic 04's hash_table_chaining: this one is a multi-valued secondary index (key to set of RowIds) on values, with no heap frames. Cross-check with topic 04's author.

#### M153 · Bloom filter: exact bits, no false negatives

`bloom_filter_build` · medium · 15-20 min

- **Spec:** M = 16, K = 3 and H(i, k) are as in the easy warm-up. Exact(bits, keys) means |bits| == 16 and, for all j < 16, bits[j] <==> exists n, i :: 0 <= n < |keys| && 0 <= i < K && H(i, keys[n]) == j. Write method Build(keys: seq<int>) returns (bits: array<bool>), ensuring fresh(bits), bits.Length == 16 and Exact(bits[..], keys). Write method Query(bits: array<bool>, x) returns (maybe: bool), requiring bits.Length == 16 and ensuring maybe == MayContain(bits[..], x), where MayContain means forall i :: 0 <= i < K ==> bits[H(i, x)]. Prove lemma {:induction false} Union: Exact(a, k1) && Exact(c, k2) ==> Exact(seq(16, j requires 0 <= j < 16 => a[j] || c[j]), k1 + k2). The frozen corollary NoFalseNegatives (Exact(bits, keys) && x in keys ==> MayContain(bits, x)) is stated as a test lemma.
- **Constructs:** array<bool> with modifies, nested loop over keys and K, an exists-valued <==> invariant with a lexicographic progress bound, witnesses across k1 + k2, seq comprehension for bitwise OR
- **Notes:** Probed: NoFalseNegatives verifies with an empty body (r2), so it is a frozen corollary and not a hole. Union fails empty, and Build is feasible with invariant bits[j] <==> exists n', i' :: (n' < n || (n' == n && i' < i)) && ... plus two bridging asserts (r3). Exact rules out the all-true filter, which trivially has no false negatives. Query must not mention keys, so false positives remain possible; say so on the card. The lexicographic invariant goes in H3.

#### M154 · B+-tree search (fan-out 3) refines a sorted map

`bplus_tree_search` · medium · 10-15 min

- **Spec:** The file gives datatype Node = Leaf1(k1, v1) | Leaf2(k1, v1, k2, v2) | Int2(c1, s1, c2) | Int3(c1, s1, c2, s2, c3) and predicate InRange(t, lo, hi). InRange says all keys lie in [lo, hi), separators are strictly ordered, and each child is bounded by its neighbouring separators (keys < s go left, keys >= s go right). Ghost Interp(t): map<int, int> is the union of the leaf maps. Write function Search(t, k): Option<int>, which descends by the separators. Prove lemma {:induction false} SearchCorrect(t, k, lo, hi): InRange(t, lo, hi) ==> Search(t, k) == (if k in Interp(t) then Some(Interp(t)[k]) else None).
- **Constructs:** structural recursion on a multi-constructor datatype, bound-parameterised invariant, helper lemma 'keys of a child lie in its range', map union reasoning
- **Notes:** Probed in the draft: SearchCorrect with an empty body fails, so the tier is honest. The helper KeysInRange is auto-proved but must be called per child, and that is the lesson: the not-found case needs 'k is not in the other children', which comes from the ranges. The solution is 6 lines of lemma body at 5M.

#### M155 · LSM read path: newest run wins

`lsm_read_path` · medium · 10-15 min

- **Spec:** The runs are runs: seq<map<int, Entry>>, with runs[0] newest. Ghost Apply(m, run) overlays one run on a map: a Put sets the key and a Del removes it. Ghost Logical(runs) is map[] for empty runs and Apply(Logical(runs[1..]), runs[0]) otherwise, so it folds from the oldest run. Write method Get(runs, k) returns (r: Option<int>), which scans newest to oldest and stops at the first run containing k. Ensures: r == (if k in Logical(runs) then Some(Logical(runs)[k]) else None).
- **Constructs:** loop running opposite to the spec's fold, 'k absent from runs[..i]' invariant, induction lemma: absent from the newer runs ==> Logical(runs) agrees with Logical(runs[i..]) at k, tombstone case
- **Notes:** Logical is ghost, so `return Logical(runs)[k]` is rejected (probed error). Trap: treating Del as 'keep looking' resurrects an older value. The lemma needs induction on i.

#### M156 · LSM merge of two sorted runs with shadowing

`lsm_merge_two_runs` · medium · 15-20 min

- **Spec:** A sorted run is seq<(int, Entry)> with strictly increasing keys. Ghost Find(r, k): Option<Entry> is a front-recursive lookup. Write method Merge(newer, older) returns (out), requiring StrictlySorted(newer) and StrictlySorted(older). It ensures StrictlySorted(out) and, for all k, Find(out, k) == (if Find(newer, k).Some? then Find(newer, k) else Find(older, k)). Tombstones are kept, because this is not the bottom level.
- **Constructs:** two-pointer merge with an equal-key case, strict sortedness invariant 'every out key < both heads', append-then-Find lemma, 'key below head is absent' lemma from sortedness
- **Notes:** This differs from topic 02's sorted merge (old M10): on equal keys it emits only the newer entry and advances both pointers, and it refines a map instead of a multiset. The pointwise Find spec is easier than map equality and means the same. Trap: dropping Del entries here is wrong, and the spec catches it.

#### M157 · Buffer pool: page table and frames stay in sync

`buffer_pool_page_table_invariant` · medium · 10-15 min

- **Spec:** F = 3 frames, Frame = Free | Holds(pid: nat, data: int, dirty: bool, pins: nat), and Pool(disk: map<nat, int>, frames: seq<Frame>, pt: map<nat, nat>). The frozen ghost predicate WF(p) says |frames| == 3 and every q in pt is in disk, with pt[q] < 3 and frames[pt[q]] == Holds(q, ...). Frozen ghost View(p) (requires WF) = map q | q in disk :: if q in pt then frames[pt[q]].data else disk[q]. The steps are frozen functions. Load(p, i, q) puts page q into Free frame i as clean and pinned, and adds pt[q := i]. Write(p, q, v) requires q in pt and pins > 0, and sets data := v, dirty := true. Unpin(p, q) requires pins > 0. Evict(p, i) requires pins == 0, writes back only if dirty, frees the frame and removes pt[pid]. The learner writes ghost predicate Inv(p) (the body is the hole) so that the frozen lemmas verify: InvWF (Inv ==> WF); Init (empty pt, all Free) ==> Inv; Inv is preserved by Load, Write, Unpin and Evict under their requires; View is unchanged by Load, Unpin and Evict; View(Write(p, q, v)) == View(p)[q := v]; and Evict of a clean frame leaves disk unchanged.
- **Constructs:** learner-designed data invariant over two redundant indexes (page table and frame array), state-machine steps as functions, abstraction function through the page table, map extensionality
- **Notes:** RESHAPED from 'evict writes back dirty pages'. With a frozen Inv, EvictOk and LoadOk verify with EMPTY bodies (probed r5_bp.dfy), and the same theorem is topic 17's M154. Here the work is finding Inv: WF alone fails EvictOk (probed r5c.dfy). Inv also needs the frame-to-pt back-pointer (no pid in two frames) and 'a clean frame equals disk'. The frozen InvWF and Init lemmas rule out Inv := false. Once Inv is right the lemmas are expected to go through with little or no help. The card should say that the lesson is the invariant. Victim choice (LRU, pins) is left to the hard problem.

#### M158 · Nested-loop join equals the relational join

`nested_loop_join` · medium · 12-18 min

- **Spec:** Relations are R, S: seq<(int, int)> of (key, payload) pairs. Ghost Matches(r, S) is the triples (r.0, r.1, s.1) for s in S with s.0 == r.0, in S order, defined front-recursively. Ghost Join(R, S) = Matches(R[0], S) + Join(R[1..], S). Write method NLJoin(R, S) returns (out), ensuring out == Join(R, S) exactly: the same tuples, the same multiplicities, in nested-loop order.
- **Constructs:** doubly nested while loops, outer invariant out == Join(R[..i], S), inner invariant on Matches(R[i], S[..j]), two concatenation lemmas proved by induction
- **Notes:** Probed: the concat lemmas Join(R1 + R2, S) and Matches(r, S1 + S2) are not automatic. Both are needed because the specs recurse from the front while the loops extend at the back. Bag semantics: duplicate rows must yield duplicate outputs.

#### M159 · Hash join: build on S, probe with R

`hash_join` · medium · 15-20 min

- **Spec:** Join and Matches are as in the nested-loop problem. Ghost PayloadsOf(S, k) is the payloads of S with key k, in S order. Write method HashJoin(R, S) returns (out). It first builds ht: map<int, seq<int>> from S, then probes ht with each r in R. It ensures out == Join(R, S) exactly.
- **Constructs:** map<int, seq<int>> build-phase invariant (ht lookup == PayloadsOf(S[..i], k), absent means empty), lemma Matches(r, S) == Pair(r, PayloadsOf(S, r.0)), probe-phase invariant
- **Notes:** Exact order equality holds because each bucket list keeps S order. The spec uses Join, not a multiset, so the learner sees that hash join reproduces nested-loop order. This differs from word frequency (old M40) in the probe lemma that links the table to the relational spec. It also differs from the grace hash join hard, where partitioning breaks the order.

#### M160 · Two-phase GROUP BY with AVG partials

`two_phase_aggregation` · medium · 15-20 min

- **Spec:** Input rows are seq<(int, int)> of (group, value). Ghost SumCount(t, g): (int, nat) folds over the last element and gives the sum and count of g's values. Ghost Agg(t) = map g | g in Groups(t) :: SumCount(t, g). Write function Combine(a, b: map<int, (int, nat)>), which adds partial (sum, count) pairs per group over a.Keys + b.Keys, with a missing group counted as (0, 0). Prove lemma {:induction false} TwoPhase(x, y): Agg(x + y) == Combine(Agg(x), Agg(y)). Prove lemma {:induction false} Parallel(parts: seq<seq<(int, int)>>): Agg(Flatten(parts)) == CombineAll(seq(|parts|, i requires 0 <= i < |parts| => Agg(parts[i]))). Prove lemma AvgNotDecomposable: exists x, y such that the average of the two partial averages differs from the true average of x + y, compared on integers by cross-multiplication.
- **Constructs:** seq induction on the right operand, map extensionality over a key union, induction over a seq of partitions, existential counterexample lemma
- **Notes:** Probed: the SumCount concat lemma is not automatic. Integers only: averages are compared as s1*c2 vs s2*c1 and never divided. The lesson is decomposability (why engines ship (sum, count) to the combiner), which is distinct from word frequency. The hash-aggregation loop itself is not asked, since it duplicates word frequency in topic 07. The Combine signature should take the frozen Combine as a function with its body as the hole, so the lemmas pin it down.

#### H089 · B+-tree insert with splits (fan-out 3)

`bplus_tree_insert` · hard · 75-120 min

- **Spec:** Node, InRange and Interp are as in the search problem, plus Balanced (all leaves at equal Height) and Tree = Empty | Root(Node). Valid(t) means Empty or (InRange(n, 0, KeyMax) && Balanced(n)), with KeyMax = 2^32. Write function Insert(t, k, v): Tree, requiring Valid(t) && 0 <= k < KeyMax. A leaf overflows at 3 entries and splits by copy-up. An Int3 whose child splits becomes two Int2 nodes, pushing the middle separator up. A root split adds a level. Prove lemma InsertCorrect: Valid(Insert(t, k, v)) && TInterp(Insert(t, k, v)) == TInterp(t)[k := v] && TreeHeight(Insert(t, k, v)) <= TreeHeight(t) + 1.
- **Constructs:** learner-designed intermediate result datatype (Fit(t) | Split(l, sep, r)), nested match on recursive results, per-case lemmas, map-update algebra over disjoint unions, balance invariant
- **Milestones:**
  1. lemma KeysInRange(t, lo, hi): InRange(t, lo, hi) ==> forall k :: k in Interp(t) ==> lo <= k < hi
  2. map lemmas: k !in B ==> (A + B)[k := v] == A[k := v] + B; (A + B)[k := v] == A + B[k := v]; (A + B) + C == A + (B + C)
  3. leaf insert: InsLeaf(leaf, k, v) is Fit(valid leaf) or Split(l, sep, r) with InRange(l, lo, sep), InRange(r, sep, hi), and interpretation Interp(leaf)[k := v]
  4. inner lemma InsCorrect(t, k, v, lo, hi): the result keeps Height(t), and InsInterp(Ins(t, k, v)) == Interp(t)[k := v]. It is proved by one lemma per case (Int2, Int3 left/mid/right), each calling InsCorrect on the child
- **Notes:** Solution path (probed, about 150 lines): Ins returns Fit or Split, and the mutually decreasing lemmas InsCorrect (decreases t, 1) and the per-case lemmas (decreases t, 0) use the map lemmas. Measured trap: a single monolithic InsCorrect runs out of resource at 5M, and even the Int3-middle case needed explicit Assoc/UpdMid calls. The card must say 'one lemma per child case'. Balance comes for free once the result carries the height.

#### H090 · Extendible hashing: bucket split under a directory

`extendible_hashing` · hard · 60-100 min

- **Spec:** The file gives a 4-bit hash H(k): seq<bool> (bits of k % 16, LSB first) and AllBits(d), the verified set of all length-d bitstrings. The state is St(gd: nat, dir: map<seq<bool>, nat>, buckets: seq<Bucket>), with Bucket(depth: nat, prefix: seq<bool>, items: map<int, int>). The frozen Inv says: gd <= 4; dir.Keys == AllBits(gd); every dir target is < |buckets|; for every s in dir, buckets[dir[s]].depth <= gd and buckets[dir[s]].prefix == s[..depth]; every item key k of bucket b has dir[H(k)[..gd]] == b; and every bucket has |items| <= 2. Ghost Abs(st) is the union of all bucket items, and Target(st, k) = buckets[dir[H(k)[..gd]]]. Write Get(st, k), ensuring the result is the lookup of k in Target(st, k).items, which equals the lookup in Abs(st). Write Insert(st, k, v) returns (st', ok), which makes at most one directory doubling and one split of the target bucket by bit H(k)[depth]. It ensures Inv(st'); ok ==> Abs(st') == Abs(st)[k := v]; !ok ==> Abs(st') == Abs(st); and !ok ==> (k !in Target(st, k).items && |Target(st, k).items| == 2 && (Target(st, k).depth == 4 || forall q :: q in Target(st, k).items ==> H(q)[Target(st, k).depth] == H(k)[Target(st, k).depth])). So Insert fails only when one split cannot make room.
- **Constructs:** bitstring-indexed directory (map over AllBits), map comprehension repointing, seq<Bucket> with fresh id |buckets|, partition of a map by a bit, multi-part data invariant, refinement of map update
- **Milestones:**
  1. lemma DoubleKeepsInv: Inv(st) && gd < 4 ==> Inv of (gd + 1, Double(dir, gd), buckets) and Abs unchanged (uses the given DoublePreservesLookup)
  2. lemma SplitPreservesAbs: splitting bucket b (depth < gd) into b with prefix + [false] and a new bucket |buckets| with prefix + [true], repointing exactly the dir entries s with s[..depth] == prefix && s[depth], keeps Inv and Abs
  3. lemma InsertRoom: inserting into Target when k is already present or |items| < 2 refines Abs[k := v] and keeps Inv
  4. lemma SplitTarget: after the split, Target(st', k) has room unless every key in the old bucket agrees with k on bit depth
- **Notes:** Reshaped after probing: a low-bits-as-integer directory needs nonlinear mod lemmas, and (x + m) % m and (k % 2m) % m run out of resource even at 10M (re-probed f3). Decision taken now (the draft's fallback): the stub GIVES AllBits, Double and DoublePreservesLookup, all verified (draft probe p6b). The hard part is the split, the Inv conjuncts and the Abs refinement. FIX: the draft let Insert return (st, false) always. The new !ok clause allows failure only when the bucket is full, k is new, and the split bit cannot separate the keys (or depth == 4). The Target clause in Get pins directory use. Solution path: Get by Inv; Insert = (double if depth == gd) ; split ; insert-or-fail, each step an Inv- and Abs-preserving lemma.

#### H091 · LSM write path and compaction refine a map

`lsm_write_path_compaction` · hard · 45-75 min

- **Spec:** The state is LSM(mem: map<int, Entry>, runs: seq<map<int, Entry>>), with runs[0] newest. Apply and Logical are as in the read-path problem, Abs(s) = Logical([s.mem] + s.runs), and Live(run) keeps only the Put entries. Write functions: Put(s, k, v); Delete(s, k); Flush(s), where mem becomes the new runs[0] and mem := map[]; Compact(s, i), which requires i + 1 < |runs| and replaces runs i and i+1 by the single run runs[i+1] + runs[i] (map override, so the newer run wins); and CompactBottom(s), which requires |runs| >= 2, merges the last two runs and applies Live. Prove: Abs(Put(s, k, v)) == Abs(s)[k := v]; Abs(Delete(s, k)) == Abs(s) - {k}; Abs is unchanged by Flush, Compact and CompactBottom. Prove lemma MidGCUnsound: there exist s and i with i + 2 < |s.runs| + 1 (a pair that is not at the bottom) such that applying Live to the merged run changes Abs.
- **Constructs:** state machine of map-valued runs, induction over a seq of runs at an arbitrary position, seq slicing algebra (runs[..i] + [x] + runs[i+2..]), overlay associativity, counterexample by explicit witness
- **Milestones:**
  1. lemma ApplyAssoc: Apply(Apply(m, older), newer) == Apply(m, older + newer) (auto-proved, probed)
  2. lemma CompactAt(runs, i): Logical(runs[..i] + [runs[i+1] + runs[i]] + runs[i+2..]) == Logical(runs), by induction on i with {:induction false} (probed: not automatic)
  3. lemma BottomGC(runs): |runs| >= 1 ==> Logical(runs[..|runs|-1] + [Live(runs[|runs|-1])]) == Logical(runs)
  4. lemma ApplyPut / ApplyDel: Apply(m, run[k := Put(v)]) == Apply(m, run)[k := v] and the Del analogue
- **Notes:** Solution path: each op body is one line. The proofs are the CompactAt and BottomGC inductions, plus a witness for MidGCUnsound (an older run map[1 := Put(5)] under a newer map[1 := Del], probed). The domain lesson is that tombstones may be dropped only when nothing older exists. The read path is lsm_read_path and is not repeated here. State MidGCUnsound concretely in the frozen spec as `i + 2 < |s.runs|` (a run older than the merged pair exists).

#### H092 · Log-structured hash store: keydir, recovery, compaction

`log_structured_hash_recovery` · hard · 60-90 min

- **Spec:** The durable log is an append-only seq<(int, Entry)>, and the volatile keydir is kd: map<int, nat>. Ghost LogMap(log) folds the records from first to last. Ghost LastIndex(log, k): int is the position of k's last record, or -1 if there is none. KeydirOk(log, kd) means: for all k, k in kd <==> k in LogMap(log); and k in kd ==> kd[k] == LastIndex(log, k) && log[kd[k]] == (k, Put(LogMap(log)[k])). Write methods: Put(log, kd, k, v) and Delete(log, kd, k), which append one record, update kd, and ensure KeydirOk plus LogMap updated or with k removed; Get(log, kd, k), requiring KeydirOk and ensuring the result is the LogMap lookup; Recover(log) returns kd, which scans the log after a crash has lost kd and ensures KeydirOk(log, kd); Compact(log, kd) returns (log', kd'), which writes one Put per live key and ensures LogMap(log') == LogMap(log), KeydirOk(log', kd') and |log'| == |LogMap(log)|.
- **Constructs:** append-only log as seq, index as derived state, snoc lemmas for a left fold, last-occurrence function, iteration over a map's keys with `:|`, crash model (volatile index rebuilt from the durable log)
- **Milestones:**
  1. lemma LogMapSnoc: LogMap(log + [(k, e)]) == (if e.Put? then LogMap(log)[k := e.v] else LogMap(log) - {k})
  2. lemma LastIndexSnoc: LastIndex(log + [(k, e)], q) == (if q == k then |log| else LastIndex(log, q))
  3. lemma KeydirSnoc: KeydirOk(log, kd) ==> KeydirOk(log + [(k, Put(v))], kd[k := |log|]) and KeydirOk(log + [(k, Del)], kd - {k})
  4. Recover loop invariant: KeydirOk(log[..i], kd)
- **Notes:** Solution path: Recover is a loop using KeydirSnoc, and Put/Delete are one KeydirSnoc call each. Compact drains kd.Keys with `var k :| k in rest` (probed), appending (k, Put(v)). Its invariants: LogMap(log') == the restriction of LogMap(log) to the drained keys, and KeydirOk(log', kd'). The crash model (volatile kd, durable atomic appends) is frozen in the header. Get's 'one log read' is not enforced, since any correct scan also satisfies the spec; the card says so and does not claim it. The lesson differs from the LSM problems: an index is derived state, and recovery must rebuild exactly the same index. It does not overlap with topic 14, which recovers page state from a WAL and not an index.

#### H093 · Buffer pool with LRU, pins and crash safety

`buffer_pool_lru_crash` · hard · 45-90 min

- **Spec:** The state is Pool(disk: map<nat, int>, frames: seq<Frame>, pt: map<nat, nat>, clock: nat), with F = |frames| >= 1 and Frame = Free | Holds(pid, data, dirty, pins, lastUse). The frozen Inv is the reference invariant of the page-table medium generalised to F frames (pt and frames agree both ways, clean frames equal disk, held pids are in disk) plus 'every lastUse < clock'. View is as in the medium. Write function Victim(frames): int, which returns the first Free frame, else the lowest-index unpinned frame with minimal lastUse, else -1. Write Fetch(p, pid) returns (p', r: Option<nat>), requiring Inv and pid in disk. On a hit (pid in pt) it pins and stamps. On a miss it takes Victim, evicts with write-back if dirty, then loads. It returns None only when Victim is -1. Write Write(p, i, v) (frame i held and pinned), Unpin(p, i), FlushAll(p) (writes back every dirty frame and marks it clean) and Crash(p) (all frames Free, pt empty, disk kept). Prove: Inv is preserved by every op; View is unchanged by Fetch, Unpin and FlushAll; View(Write(p, i, v)) == View(p)[frames[i].pid := v]; r == Some(i) ==> frames'[i] holds pid with pins >= 1 and lastUse == p.clock; the Fetch victim on a miss without a Free frame is unpinned with lastUse minimal among unpinned frames (lowest index on ties); r == None ==> every frame is Holds with pins > 0; View(Crash(FlushAll(p))) == View(p); and for every page q not held by a dirty frame, View(Crash(p))[q] == View(p)[q] (a crash loses at most dirty pages).
- **Constructs:** general-F state machine, argmin with a filter (unpinned) and tie-break, logical clock, composition of verified steps, crash as a state reset, durability theorem, loop over frames (FlushAll)
- **Milestones:**
  1. lemma VictimSpec: Victim(frames) == -1 ==> every frame is Holds with pins > 0; otherwise it is Free, or unpinned with minimal lastUse among unpinned frames and no lower-index frame tied
  2. lemma EvictOk / LoadOk generalised to F frames: Inv preserved, View unchanged (automatic at F = 3 given Inv, probed; at general F expect a few asserts)
  3. lemma FlushAllClean: after FlushAll every held frame is clean and disk == View(p) on every page, hence View(Crash(FlushAll(p))) == View(p)
  4. lemma CrashKeepsClean: q not held by a dirty frame ==> View(p)[q] == p.disk[q]
- **Notes:** Builds on buffer_pool_page_table_invariant, whose answer it freezes as Inv. That keeps the hard about policy and durability, not about finding the invariant again. Distinct from topic 17 (LRU recency list, write-back cache): the new content here is pins, the page table, the logical clock with tie-break, and the crash theorems. Solution path: Fetch = pt hit-check ; Victim ; EvictOk ; LoadOk ; stamp with clock and increment; FlushAll is a loop with invariant 'View unchanged and frames[..j] clean'. Retimed from 75-120 to 45-90 min, because the per-step refinement lemmas are close to automatic once Inv is given (r5_bp.dfy). Safety only: there is no claim that a fetch eventually succeeds.

#### H094 · Grace hash join: partition, then join each partition

`grace_hash_join` · hard · 60-100 min

- **Spec:** Join and Matches are as in the nested-loop problem, with P(k) = k % 4. Ghost Part(R, p) is the order-preserving subsequence of R whose keys have P(key) == p. Write method GraceJoin(R, S) returns (out). Phase 1 partitions R and S into four partitions each. Phase 2 joins partition p of R with partition p of S by nested loop or hash join. Frozen ensures: out == Join(Part(R, 0), Part(S, 0)) + Join(Part(R, 1), Part(S, 1)) + Join(Part(R, 2), Part(S, 2)) + Join(Part(R, 3), Part(S, 3)) (exact output structure), and multiset(out) == multiset(Join(R, S)). The output is in partition order, not nested-loop order, so only bag equality with the relational join holds.
- **Constructs:** partition loop building seq<seq<(int,int)>> with a snoc lemma for a front-recursive filter, 'matching tuples land in the same partition' lemma, multiset reasoning over a fixed 4-way split, reuse of a per-partition join loop
- **Milestones:**
  1. lemma MatchesPart(r, S): Matches(r, S) == Matches(r, Part(S, P(r.0)))
  2. lemma JoinPart(R, S, p): Join(Part(R, p), S) == Join(Part(R, p), Part(S, p))
  3. lemma BagSplit(R, S): multiset(Join(R, S)) == multiset(Join(Part(R, 0), S)) + multiset(Join(Part(R, 1), S)) + multiset(Join(Part(R, 2), S)) + multiset(Join(Part(R, 3), S))
  4. lemma PartSnoc(R, x, p): Part(R + [x], p) == Part(R, p) + (if P(x.0) == p then [x] else []) (for the partition loop)
- **Notes:** NEW, replacing external_merge_sort, which duplicated topic 02's H011 'External merge sort over runs'. Probed (r4b.dfy): MatchesPart, JoinPart and BagSplit fail with empty bodies and verify at the strict 5M in about 45 lines. Solution path: the partition loop with PartSnoc, then four calls to a per-partition NL join (the nested-loop medium's loop and its concat lemmas, about 40 lines), then JoinPart + BagSplit to get the multiset clause. Domain lesson: partitioning on the join key is sound because matching tuples share a partition, and the price is losing output order. The exact-structure clause forces the partitioned algorithm, since a plain NLJ output would not match it.

#### H095 · Sort-merge join with duplicate keys

`sort_merge_join` · hard · 60-90 min

- **Spec:** Join and Matches are as in the nested-loop problem. R and S are both sorted by key, non-strictly, so either side may contain duplicate keys. Write method SortMergeJoin(R, S) returns (out), using two pointers. When the keys are equal, it finds both equal-key groups, emits the cross product (for each r in the R-group, for each s in the S-group) and advances past both groups. It ensures out == Join(R, S) exactly.
- **Constructs:** two-pointer loop with group boundaries, three nested loops, sortedness-based skipping lemmas, Join distributing over prefix/suffix splits, Matches restricted to a key group
- **Milestones:**
  1. lemma JoinConcat / MatchesConcat: Join(R1 + R2, S) == Join(R1, S) + Join(R2, S) and Matches(r, S1 + S2) == Matches(r, S1) + Matches(r, S2)
  2. lemma SkipSmaller: sorted S and r.0 < S[j].0 ==> Matches(r, S[j..]) == []; and every key of S[..j] < r.0 ==> Matches(r, S[..j]) == []
  3. lemma GroupMatches: if S[a..b] is exactly the run of keys equal to r.0 in sorted S, then Matches(r, S) == Matches(r, S[a..b])
  4. outer invariant: out == Join(R[..i], S) && every key of S[..j] < key of R[i] (when i < |R|)
- **Notes:** Solution path: the outer loop over i keeps the invariant above. On a key match it computes the group ends ie and je and emits Join(R[i..ie], S[j..je]) by a nested loop (the NLJ shape), then rewrites that to Join(R[i..ie], S) via GroupMatches. Exact equality with Join holds because sort-merge emits in R order. This is the one join where skipping must be justified by sortedness.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| map override m1 + m2 (right operand wins), Keys union, key removal m - {k} | yes | Re-verified (f3_maps.dfy) with empty bodies: lemma MapPlus ensures k in m2 ==> (m1 + m2)[k] == m2[k]; ensures (m1 + m2).Keys == m1.Keys + m2.Keys; ensures k !in m1 - {k}. |
| Euclidean % on negative keys | yes | Re-verified (f3_maps.dfy): lemma ModNeg() ensures (-3) % 16 == 13 && (-16) % 16 == 0 && (-1) % 4 == 3 {}. |
| nonlinear mod lemmas with a variable modulus (why extendible hashing uses bitstrings) | **no** | Re-verified (f3_maps.dfy): AddM ((x + m) % m == x % m) and ModSplit ((k % (2*m)) % m == k % m), each with requires m > 0 and an empty body, give 'Verification out of resource' even at the 10M learner limit. The bitstring reshape stands. |
| ghost function stops shortcut implementations | yes | Re-verified (f1_ghost.dfy): r := if k in G(m) then G(m)[k] else 0 in a method gives 'Error: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)'. |
| let-such-that inside a compiled function | **no** | Re-verified (f2_letst.dfy): function Pick(s: set<int>): int requires s != {} { var x :\| x in s; x } gives 'Error: to be compilable, the value of a let-such-that expression must be uniquely determined'. The buffer pool uses a page table instead. |
| existential ensures spanning several lines needs parentheses (warnings are errors) | yes | r1_range.dfy: `ensures exists b, e :: 0 <= b <= e <= \|idx\| && ...` continued on the next lines warns 'unusual indentation in body of exists ... do you perhaps need parentheses?', which the checker treats as an error. Writing `exists b, e :: (... )` gives no warning (r1b.dfy). |
| tier honesty: range scan on the sorted index is not automatic, but its proof is short | yes | r1_range.dfy: the body that makes two LowerBound calls and returns out := idx[b..e] fails two checks (slice bounds and the coverage postcondition). r1b.dfy needs one assert for b <= e plus a forall ... ensures r in out with `assert r in idx; var p :\| ...; assert idx[b..e][p-b] == r;`. With those it gives 5 verified, 0 errors at 10M. That is about 6 lines, so the problem is retimed to 8-12 min. |
| Bloom lemmas: which are automatic | yes | r2_bloom.dfy: NoFalseNegatives (Exact && x in keys ==> MayContain) verifies with an EMPTY body. Union (Exact(seq(16, j requires 0 <= j < 16 => a[j] \|\| c[j]), k1 + k2)) fails with an empty body. Neither should be the main work. |
| Bloom Build loop with an exists-valued invariant (feasibility) | yes | r3_build.dfy: new bool[16](_ => false), a nested while over keys and K, and invariants of the form bits[j] <==> Set(j, keys, n, i), where Set is a lexicographic (n' < n \|\| (n' == n && i' < i)) exists. Two bridging asserts give 5 verified, 0 errors at 10M. |
| buffer pool with a page table: refinement lemmas are automatic once Inv is right | yes | r5_bp.dfy: with the full Inv (pt -> frame holds pid, frame -> pt points back, clean frame == disk), EvictOk and LoadOk (Inv preserved, View unchanged) verify with EMPTY bodies: 8 verified. r5c.dfy: with Inv := WF only (the pt -> frame direction), EvictOk fails. So the honest medium task is to write Inv. The proofs are not the task. |
| grace hash join partition lemmas (feasibility and tier) | yes | r4_grace.dfy: MatchesPart (Matches(r, S) == Matches(r, Part(S, P(r.0)))), JoinPart and BagSplit (multiset(Join(R, S)) == the sum over p < 4 of multiset(Join(Part(R, p), S))) all fail with empty bodies under {:induction false}. r4b.dfy proves all three in about 45 lines (induction, plus `assert T[1..] == Part(R[1..], p)` style unfoldings): 8 verified, 0 errors at the strict 5M. |
| filtered map comprehension over a datatype-valued map | yes | Draft probe, not re-run: map k \| k in m && m[k].Put? :: m[k].v resolved and verified. |
| tuple return and tuple-let in statements and in ensures | yes | Draft probe p9_misc.dfy, not re-run: var (l, sep, r) := SplitLeaf(keys) in ensures verified. The stub ([], 0, []) fails. |
| nested set comprehension over seq<seq<(int, nat)>> without trigger warning; hash-index insert refinement | yes | Draft probes p8b.dfy, not re-run: set i, j \| 0 <= i < \|b\| && 0 <= j < \|b[i]\| :: b[i][j] gives no warning. The Insert refinement gives 5 verified at 5M. |
| multiset of a tuple seq, concatenation | yes | Draft probe: multiset(a + b) == multiset(a) + multiset(b) {} verified for seq<(int,int,int)>. It is used again in r4b BagSplit. |
| array<bool> allocation with an initializer | yes | Re-confirmed in r3_build.dfy: bits := new bool[16](_ => false); ensures fresh(bits) && bits.Length == 16 verified. |
| user-defined datatype Option<T> (no stdlib clash) | yes | Draft probe: datatype Option<T> = None \| Some(value: T) resolves without --standard-libraries. |
| tier honesty: B+-tree search lemma not proved with an empty body | yes | Draft probe p2b.dfy, not re-run: SearchAuto {} fails with 'a postcondition could not be proved'. The 6-line solution verifies at 5M. |
| B+-tree insert with splits, fan-out 3, within the strict limit | yes | Draft probe p3h.dfy, not re-run: the monolithic proof runs out of resource at 5M. The per-case lemmas give 22 verified, 0 errors at 5M. |
| tier honesty: join and aggregation concat lemmas are not automatic | yes | Draft probe p7_auto.dfy: Join(R1 + R2, S), Matches(r, S1 + S2) and SumCount concat with empty bodies give 3 errors. This is consistent with r4_grace.dfy, where the related partition lemmas also fail empty. |
| LSM overlay lemmas: which are automatic | yes | Draft probe p11_lsm.dfy, not re-run: ApplyAssoc and BottomGC verify with {}. CompactAt with {:induction false} fails. |
| bitstring directory: AllBits(d) + map comprehension + doubling | yes | Draft probe p6b.dfy, not re-run: AllBits with a forall-by proof, Double = map s \| s in AllBits(d + 1) :: dir[s[..d]], and DoublePreservesLookup with one slice assert give 9 verified at 5M. |
| assign-such-that over a map's key set in a compiled method | yes | Draft probe p12_iter.dfy: while rest != {} { var k :\| k in rest; ... rest := rest - {k}; } verified. |

**Open questions for the topic pilot:**

- External merge sort: topic 02 already plans H011 'External merge sort over runs' (CutRuns, MergePass, ExternalMerge), so it was removed here. If the orchestrator would rather have it in 13 (it is a storage-engine classic), move H011 here and add the draft's pass-trace clause (|trace| == 1 + CeilLog2(R)) to it instead of keeping two problems.
- Hash index vs topic 04's hash_table_chaining: topic 04's notes ask topic 13 to add open addressing or persistence instead. Kept here as a multi-valued secondary index (key to set<RowId>, functional buckets) because the abstraction differs. If the overlap still seems too large, replace it with linear probing with tombstones (no empty slot between home and position), which would need a hard slot.
- Shared definitions (Option, Entry, Row, Apply/Logical, Join/Matches, Part) recur in 3-5 problems. This catalog assumes each file stays self-contained and copies them, since the checker verifies one file per problem.
- B+-tree insert sits close to the 5M solution limit (the monolithic proof ran out of resource, the per-case version passes). Re-run on the build machine and keep the card's 'one lemma per child case' advice.
- The buffer-pool medium is an 'invariant-finding' problem. The frozen lemmas are expected to verify with empty bodies once Inv is right (probed). Confirm that stub-checking fails with the hole `true // TODO` as Inv: InvWF fails, because WF is not implied. That is the intended stub failure.
- Buffer-pool page content is abstracted to one int per PageId. Making a page a fixed seq<int> of size 4 would connect it to the slotted-page problems, at the cost of slower map extensionality.
- Zone-map pruning could be added as a medium if the topic needs one more. The draft dropped it, but soundness can be forced by exact output structure: out == the concatenation of Filter(block b) over the blocks whose [min, max] meets [lo, hi], plus out == Filter(table).

<details><summary>Reviewer's changes to the draft</summary>

- Dropped external_merge_sort (hard): it duplicates topic 02's planned H011 'External merge sort over runs'. Its ghost pass trace is too thin a difference to justify a second problem.
- Added grace_hash_join (hard) in its place. It teaches partitioning on the join key and why only bag equality holds. All three partition lemmas were probed: they fail empty and verify at 5M in about 45 lines (r4b.dfy).
- Reshaped buffer_pool_evict_writeback into buffer_pool_page_table_invariant (medium). With a given Inv, Evict/Load refinement verifies with an empty body (probed r5_bp.dfy), so the draft medium was trivial for SMT, and the same theorem is topic 17's M154. Now the pool has a real page table, the learner writes Inv, WF-only fails (r5c.dfy), and frozen InvWF/Init lemmas rule out Inv := false.
- buffer_pool_lru_crash: reworked onto the page table, with the medium's Inv frozen. Fetch postconditions are made precise (returned frame holds pid, pinned, stamped). Retimed 75-120 to 45-90 min, because the per-step lemmas are near-automatic.
- extendible_hashing: fixed a trivial solution, since Insert could always return (st, false). Added a frozen !ok clause allowing failure only when the target is full, k is new, and the split bit cannot separate the keys (or depth == 4). Get now ensures it reads Target(st, k), which pins directory use. Took the draft's fallback now: the stub gives Double and DoublePreservesLookup proved. Retimed 90-120 to 60-100 min, and replaced the milestones with DoubleKeepsInv and SplitTarget.
- sorted_index_range_scan: probed. The body is two calls plus about 6 proof lines (r1b.dfy), so retimed 12-18 to 8-12 min. Noted that the multi-line exists must be parenthesised, or the 'unusual indentation' warning fails the warnings-as-errors check.
- bloom_filter_build: probed. NoFalseNegatives verifies with an empty body, so it is now a frozen corollary rather than a hole. Union needs work (marked {:induction false}). Build was proved feasible with a lexicographic exists invariant (r3_build.dfy), which goes in H3. Query now takes an array with requires Length == 16. Retimed to 15-20 min.
- slotted_page_insert: added p'.free == p.free - |rec| so space cannot leak, and made the 'slot lies in [free, 32)' bounds explicit.
- slotted_page_compaction: froze the packed layout (live slot i at 32 - LiveBytes(slots[..i+1])) and added the accounting conjunct LiveBytes(slots) <= 32 - free to PageOk. Without it, PageOk(p') would need a pigeonhole lemma on disjoint intervals that blows the medium budget. Gave the prepend-building hint that keeps it at 15-20 min.
- hash_index_buckets: Lookup's set equality is written as `(set r | r in out)`, BucketsOk is added to the requires, and the overlap with topic 04's hash_table_chaining is recorded.
- two_phase_aggregation: the lemmas are now explicitly {:induction false}, and the Parallel statement has a well-formed seq comprehension.
- lsm_write_path_compaction: stated MidGCUnsound concretely as needing a run older than the merged pair (i + 2 < |runs|), and spelled out the witness.
- log_structured_hash_recovery: LastIndex now returns -1 when the key is absent. Removed the unenforceable 'one log read' claim for Get. Noted why it does not overlap topic 14.
- Scope and modeling rules updated: boundaries with topics 02, 04 and 17 are named, the page-table rule is added, the partition hash P(k) = k % 4 is added, and the external-sort instance size is removed.
- Re-verified 6 feature claims myself (map override, Euclidean %, nonlinear mod running out of resource even at 10M, the ghost-call error, compiled let-such-that, array<bool> init). Added 6 new probe results (range scan, Bloom automation, Bloom build, page-table automation, the weak-Inv failure, grace-join lemmas). Claims from the draft that were not re-run are marked as such.
- Counts: 3 easy, 12 medium, 7 hard, matching the target. No existing problems are absorbed (none were assigned).

</details>
