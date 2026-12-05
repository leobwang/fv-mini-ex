# Verus 13 · Storage engines

Catalog section for `verus/medium|hard/13_storage_engines/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (verus 13, fixed by the pilot E116, E117, E118, E119 and M157. Learner on M157: solved on verifier run 1 of 6 with no hints, in about 8-10 min. Runs 2-6 tested the three checkpoints, and all three matched.)**

- **Copy the frozen page vocabulary verbatim from M157.** `const PAGE: usize = 128;` and `const HDR: usize = 4;` are plain exec consts. The spec fns are `spec fn le16(p: Seq<u8>, off: int) -> int { p[off] + 256 * p[off + 1] }`, `nslots(p) = le16(p, 0)`, `free_end(p) = le16(p, 2)`, `slot_off(p, i) = le16(p, HDR + 4 * i)` and `slot_len(p, i) = le16(p, HDR + 4 * i + 2)`. `wf(p)` is the three-conjunct `&&&` block, and its forall is triggered on `#[trigger] slot_off(p, i)`. M158 and H085 copy all of this. H085 adds only the `off == 0` deleted-slot rule.
- **Exec field access is E116's.** Decode with `p[s] as usize + 256 * (p[s + 1] as usize)`. Encode with `p.set(off, (x % 256) as u8); p.set(off + 1, (x / 256) as u8);`. Any writer that keeps the rest of the page states E116's frame clause: `forall|i: int| 0 <= i < old(p).len() && i != off && i != off + 1 ==> final(p)[i] == old(p)[i]`. `&mut` specs use `old(p)` / `final(p)`.
- **Copy these other frozen names verbatim:**
  - E118: `#[derive(Clone, Copy, PartialEq, Eq, Structural)] enum Entry { Put(u64), Del }` and `spec fn visible(e: Option<Entry>) -> Option<u64>`. Ensures clauses are shape tests: `mem matches Some(Entry::Put(v)) ==> …`, `mem == Some(Entry::Del) ==> r is None`, `mem is None ==> …`.
  - E117: separators use strict `<`, so a key equal to a separator goes to the right child. `route3(s0, s1, k)` uses `r == c <==> range` clauses. M161, H086 and H087 keep this convention.
  - E119: `torn(old, new, mask) = Seq::new(4, |i: int| if mask[i] { new[i] } else { old[i] })` over sectors `Seq<(u8, u64)>` = (stamp, payload). Also `stamped(p, g)`, `uniform(p)` and `g < 255`.
- **How the crash model is written.**
  - The crash scenario (old, new, mask, generation) is passed as `Ghost(x): Ghost<T>` parameters and tied to exec data by a `requires` (`p@ == torn(...)`). The reader's code never reads a ghost value.
  - The pilot built no `crash`/`recover` state machine. Later problems follow the catalog's Modeling rules literally:
    - lowercase spec fns `crash(s)` and `recover(s)`;
    - a frozen state struct, `enum Step`, and `init`/`next`/`safety` spec fns;
    - no `state_machine!`.
  - The first problem that introduces the struct (M165) fixes its field names, and later problems copy them.
- **File layout.**
  - The header is `// ID | Title | time | constructs`, and the time equals the catalog's Time column.
  - Next comes the GOAL, which defines every domain term at first use (LSM, memtable, tombstone, frame clause, `old`/`final`, ghost).
  - Then the GUIDE block: "Entries R1–Rn [and worked combination W1]".
  - The only import is `use vstd::prelude::*;`.
  - Frozen defs go in their own `// BEGIN SPEC`/`// END SPEC` block. The `/* SKELETON · <fn> */` comes right before the fn's own BEGIN SPEC.
  - Stub bodies are `0 // TODO`, `None // TODO` or `Vec::new() // TODO`, and `{ }` for unit fns.
  - HINTS H1–H3 go after the macro, and H3 is the answer. `// WHY:` comments appear only in solution.rs.
  - Easy problems sit in `verus/easy/`; mediums and hards sit in `verus/<tier>/13_storage_engines/`.
  - Use plain `spec fn` (no `pub open`), with snake_case domain names.
- **SKELETONs.**
  - Numbered steps, with the entry tags right-aligned.
  - Loop invariants are listed one per line with a role comment. Leave a bound as `…` when working it out is part of the exercise.
  - End with "Checkpoints." Give the exact Verus string and the clause or expression it points at.
  - Errors raised before verification are labelled as such: rustc E0004, "integer literal out of range U(8)", "cannot use `vstd::prelude::spec_chained_cmp` in executable context".
  - Close with "(Try a checkpoint on a copy of this file: tools/check-file <copy>.)"
- **Two gaps the M157 learner found. Avoid them in later problems:**
  1. When a checkpoint drops an invariant that a `subrange` depends on, also name the extra "note: recommendation not met" at the subrange.
  2. Say in the cheatsheet row itself, not only in Traps, which int casts are needed. In `p@.subrange(off as int, off + j)`, only the first bound needs `as int`, because `off + j` in spec code is already int.
- **Guide placeholders. Never use the slotted page, `Entry`, `torn` or `redo_spec` in a guide.**
  - E116: a single byte, a directory end `4 + 4 * n`, splitting into hundreds, a flag byte, two decimal digits (an RTC).
  - E117: page fill levels, buffer-frame hit counts, a node with one separator.
  - E118: an overlay FS `enum Upper { File(u32), Whiteout }` with upper/lower layers.
  - E119: a value copied to 3 servers, `spread(a, b, sel)` and `settled`.
  - M157: big-endian `be16`, and a 64-byte table `t` with `ent(t, k) = t[1 + k]` and `good(t)`.
  - Later guides pick sibling domains: other endianness or widths, overlay/replica/table analogues, a different `Option`-of-enum.
- **Measured facts: arithmetic and casts.**
  - le16 read and write verify with no proof steps.
  - `x as u8` has an unknown value ("value may be out of range of the target type"). Write `(x % 256) as u8`.
  - `<<`, `>>`, `|` and `&` mean nothing arithmetically outside `by (bit_vector)`.
  - `HDR + 4 * i + 3 < PAGE` comes from linear arithmetic on `i < nslots` and wf's header bound, with no step.
- **Measured facts: foralls, loops and sequence equality.**
  - wf's forall fires only on the term `slot_off(p@, i as int)`. The one step is `assert(free_end(p@) <= slot_off(p@, i as int));`. Without it you get "invariant not satisfied before loop" on both invariants.
  - Byte copies are push loops, because slice `to_vec` is unsupported. Restate `off + len <= p.len()` as an invariant.
  - `r@ == p@.subrange(off as int, off + j)` closes with no `=~=`. A Seq `==` written directly in an assert, ensures or invariant is proved element by element.
  - A Seq `==` inside `<==>` or inside a spec fn body is not compared element by element. It needs `assert(x =~= y)` (E119).
- **Measured facts: ghost code, enums and loops.**
  - A branch on a ghost value in exec code is a compile error (E0608). Put it in `proof { }`.
  - Exec chained comparisons are rejected.
  - With a plain `derive(PartialEq)`, the verifier knows nothing about an exec `==`. `Structural` fixes that. In guides it goes on a separate derive line so it can be toggled on its own.
  - Write match arms out rather than using `_ =>`, so that a missing shape is reported as E0004.
  - Avoid loops over the 4 fixed sectors: a loop needs the requires restated as invariants (probes r07-r09). E119's false branch closes automatically. `assert(r ==> (p@ =~= old || p@ =~= new));` also verifies.


**Scope:** Verus 13 teaches how storage engines keep on-page and on-disk structures consistent. It covers slotted-page byte layouts, index structures (sorted secondary index, B+-tree with fan-out 3 and at any height, extendible-hash directory, Bloom filter), LSM runs with tombstones, a buffer pool with dirty pages, and crash consistency: torn writes, the WAL rule with pageLSN redo, restartable redo, and a shadow-paging commit with a one-sector commit record. It does not cover generic Box trees and hash maps (06), byte codecs, CRCs and bitmaps as encodings (10), replacement policies such as LRU or CLOCK (17), or file-system journaling (21). Verus has no transactions topic, so WAL redo and commit-record recovery live here, in safety-only form.

**Libraries and features:** vstd::prelude (Vec, Seq, finite Set and Map, Ghost, Option); vstd::seq_lib broadcast groups (group_seq_properties, group_to_multiset_ensures); Map::restrict with Set::filter, Map::union_prefer_right, Map::insert; by (bit_vector) for u64/u32 bit masks; #[verifier::type_invariant] with use_type_invariant; #[derive(PartialEq, Eq, Structural)] for exec equality on enums; Ghost parameters; a recursive enum with Vec<Box<Node>> children and lexicographic decreases; Vec::insert/remove/split_off/truncate/clone, std::mem::swap; plain spec-level state machines (a struct, an enum Step, and init/next/safety spec fns). Not used: verus_state_machines_macros::state_machine! (rejected under --no-cheating), slice to_vec, std::mem::replace, Set::new as a Set (it returns Option at this vstd).

**Modeling rules** (every problem in this topic states these):

- Pages: a page is a Vec<u8> of PAGE = 128 bytes, an exec const (`const PAGE: usize = 128;`) that specs can use. Integer fields are little-endian u16, read through the frozen spec fn le16(p, off) = p[off] + 256 * p[off+1].
- Slotted layout (frozen): bytes 0..2 hold nslots, bytes 2..4 hold free_end, and slot i sits at HDR + 4*i with HDR = 4, stored as (off: u16, len: u16). Records grow down from PAGE. Problems without deletion require every slot to be live (free_end <= off). Problems with deletion freeze off == 0 as the mark of a deleted slot.
- Keys and values: keys and values are u64, record ids (rids) are u32, and nothing uses floats. A sorted run is a Vec<(u64, V)> whose keys strictly increase. A secondary index is a Vec<(u64, u32)> of (key, rid) pairs strictly increasing in lexicographic (key, rid) order, so keys may repeat but pairs may not.
- Heap file (frozen, shared by the index problems): heap: Vec<Option<(u64, u64)>>, where rid = position and Some((key, payload)) is a live row. consistent(heap, idx) holds when, for every (k, r), idx contains (k, r) <==> r < heap.len() && heap[r] is Some && heap[r]->0.0 == k.
- LSM entries: entries use the frozen enum Entry { Put(u64), Del } with #[derive(PartialEq, Eq, Structural)]. A plain derive(PartialEq) does not connect exec == to spec ==. Levels are ordered newest first, and the first level holding a key decides the result: Put(v) gives Some(v), Del gives None.
- Content specs: mediums state content relationally, as has(s, k, v) = exists j with s[j] == (k, v), together with sortedness. Hards may use a frozen Map view instead (run_map, a tree view, a page map).
- Finite sets and maps at this vstd: Set and Map are finite, Set::new returns Option<Set>, and Map::new takes a Set as its domain. Specs state domains with forall (forall|p: u32| m.dom().contains(p) <==> p < 8) and restrict maps with m.restrict(m.dom().filter(|k| ...)). ISet exists but is not used.
- Crash model (frozen in every crash problem): crash(s) keeps the durable state (the disk Vec or Seq, the durable log prefix, the commit sector) and drops everything volatile (buffer frames, the memtable, pending writes). 'Recovers' means recover(crash(s)) equals the abstract state of the committed prefix. Idempotence is stated over a crash during recovery.
- Torn-write model (frozen): a block is 4 sectors. A single-sector write is atomic. A multi-sector write that a crash interrupts leaves torn(old, new, mask) = Seq::new(4, |i| if mask[i] { new[i] } else { old[i] }) for an arbitrary mask: Seq<bool> of length 4. Checksums are never used to detect tearing; detection uses per-sector stamps or ordering with a barrier.
- Redo (frozen, shared by the redo medium and the two recovery hards): redo_spec(s, log) is recursive on drop_last. It applies the last record (lsn, pid, val) when pid < s.len() and lsn > t[pid].0, where t = redo_spec(s, log.drop_last()), setting page pid to (lsn, val), and skips it otherwise (the ARIES pageLSN test). The medium uses exec types (Seq<(u64, u64)> pages, Seq<(u64, u32, u64)> log). The hards use the same body over spec types (Seq<(nat, int)> pages, Seq<(nat, nat, int)> log).
- Fixed small instances first: fan-out 3 means at most 3 children per internal node and at most 3 entries per leaf. Only bptree_search_general is height-general. The buffer pool has 4 frames over 8 disk pages, and a buffered page's contents are one u64 (the lesson is residence and dirtiness, not bytes). The Bloom filter has 256 bits in 4 u64 words with K = 2 frozen hashes h1(k) = k % 256 and h2(k) = (k / 256) % 256. The extendible hash has global depth d < 8 over u32 hashes. The WAL machine has 4 pages, the redo problems 8, and the shadow-paging machine 6 blocks and 2 logical pages.
- Time and LSNs: LSNs are integers (u64 in exec code, nat in specs) that strictly increase along the log. In the WAL machine, a record's LSN is its log index + 1. There are no wall clocks.
- Protocol problems are plain spec state machines: a frozen state struct, a frozen enum Step, and frozen init/next/safety spec fns. The state_machine! macro is unusable because --no-cheating rejects it. Per BUILD_SPEC §3.7, a medium protocol problem freezes Inv, and a hard one declares inv outside the spec with a hole (`true // TODO`) and makes the three obligations (init ==> inv, inv && next ==> inv', inv ==> safety) its milestones. The SKELETON names the roles of inv's conjuncts, never their formulas. This topic has no medium protocol problem: the frozen-Inv WAL medium closed with empty bodies (probe r04).
- Safety only: no liveness and no 'eventually'. Replacement-policy quality (LRU, CLOCK) belongs to topic 17. Here eviction may pick any unpinned frame.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E116 | Little-endian page header field | easy | 2-3 min |  |
| E117 | Route a key in a fan-out-3 node | easy | 1-2 min |  |
| E118 | A tombstone hides the older value | easy | 2-3 min |  |
| E119 | Detect a torn page by sector stamps | easy | 2-3 min |  |
| M157 | Read a record through the slot directory | medium | 8-12 min |  |
| M158 | Insert a record into a slotted page | medium | 15-20 min |  |
| M159 | Index range scan returns the table-scan rows | medium | 15-20 min |  |
| M160 | Keep a secondary index consistent on delete | medium | 15-20 min |  |
| M161 | Search a two-level B+-tree of fan-out 3 | medium | 15-20 min |  |
| M162 | Point lookup across LSM levels | medium | 15-20 min |  |
| M163 | Bloom filter has no false negatives | medium | 15-20 min |  |
| M164 | Directory doubling in extendible hashing | medium | 15-20 min |  |
| M165 | Flush dirty frames, then a crash loses nothing | medium | 15-20 min |  |
| M166 | Redo replay with the pageLSN test | medium | 10-15 min |  |
| H085 | Slotted page delete and compaction | hard | 1-1.5 h |  |
| H086 | B+-tree search at any height | hard | 45-90 min |  |
| H087 | B+-tree insert with leaf split (height 2, fan-out 3) | hard | 1-2 h |  |
| H088 | LSM compaction merge with tombstones | hard | 1-1.5 h |  |
| H089 | Buffer pool refines a page map | hard | 1-2 h |  |
| H090 | The WAL rule makes redo recovery correct | hard | 1-1.5 h |  |
| H091 | Redo is idempotent under a crash during recovery | hard | 1-2 h |  |
| H092 | Shadow-paging commit survives torn writes | hard | 30-60 min |  |

#### E116 · Little-endian page header field

`le16_header_field` · easy · 2-3 min

- **Spec:** Given the frozen spec fn le16(p: Seq<u8>, off: int) = p[off] + 256*p[off+1], write `fn read_u16(p: &Vec<u8>, off: usize) -> (r: u16)`, requiring off + 1 < p.len() and ensuring r as int == le16(p@, off). Also write `fn write_u16(p: &mut Vec<u8>, off: usize, x: u16)`, requiring off + 1 < p.len() and ensuring the length is unchanged, le16(final(p)@, off) == x, and every byte other than off and off+1 unchanged. These are how a slotted page stores nslots, free_end and slot entries.
- **Constructs:** u8 to u16 widening casts, % 256 and / 256 as u8 narrowing, frame clause with forall over other bytes
- **Notes:** Probe p01 shows both verify with no proof steps, so this is easy by design. Trap: `(x % 256) as u8` is known only because the value fits (tour E44). The frame forall in write_u16 makes it about a page layout, so keep it in the spec.

#### E117 · Route a key in a fan-out-3 node

`fanout3_child_route` · easy · 1-2 min

- **Spec:** An internal B+-tree node of fan-out 3 has two separators s0 < s1, and child i holds the keys in [s(i-1), s(i)), unbounded at the ends. Write `fn route3(s0: u64, s1: u64, k: u64) -> (r: usize)`, requiring s0 < s1 and ensuring r < 3, (r == 0 <==> k < s0), (r == 1 <==> s0 <= k < s1) and (r == 2 <==> s1 <= k).
- **Constructs:** if-else chains, <==> postconditions, the half-open separator convention
- **Notes:** Introduces the separator convention that bptree_search_height2 and bptree_insert_leaf_split freeze: a key equal to a separator goes right. The three <==> clauses rule out a constant return. It is deliberately tiny, since its job is to fix the convention.

#### E118 · A tombstone hides the older value

`tombstone_shadowing` · easy · 2-3 min

- **Spec:** With the frozen enum Entry { Put(u64), Del } (derive PartialEq, Eq, Structural), write `fn get2(mem: Option<Entry>, disk: Option<Entry>) -> (r: Option<u64>)` for a two-level LSM, where the memtable is newer than disk. It ensures: mem == Some(Put(v)) ==> r == Some(v); mem == Some(Del) ==> r is None; mem is None ==> r == visible(disk), where the frozen visible(Some(Put(v))) = Some(v) and visible otherwise = None.
- **Constructs:** enum with payload, nested match on Option<Entry>, matches/is in ensures, #[derive(PartialEq, Eq, Structural)]
- **Notes:** The warm-up for Entry and newest-wins semantics, which lsm_point_lookup and lsm_compaction_merge reuse. The card must say that a plain derive(PartialEq) does not link exec == to spec == (review/r01: postcondition not satisfied) and that Structural does.

#### E119 · Detect a torn page by sector stamps

`torn_page_stamp_check` · easy · 2-3 min

- **Spec:** A page is 4 sectors (stamp: u8, payload: u64), and a write stamps every sector with generation g+1 over a page stamped g. The frozen torn(old, new, mask) is the per-sector mix a crash leaves (torn-page detection as in SQL Server), stamped(p, g) means all 4 stamps equal g, and uniform(p) means all stamps equal p[0]'s. Write `fn is_whole(p: &Vec<(u8, u64)>, Ghost(old), Ghost(new), Ghost(mask), Ghost(g): Ghost<u8>) -> (r: bool)`, requiring p.len() == 4, mask.len() == 4, stamped(old, g), stamped(new, g+1), g < 255 and p@ == torn(old, new, mask). It ensures r == uniform(p@) and r <==> (p@ == old || p@ == new).
- **Constructs:** extensional equality =~= with a case split on mask[0], Ghost parameters carrying the crash scenario, the frozen torn-write model
- **Notes:** Introduces the topic's torn-write model. No loop: compare the four stamps directly. Probe review/r10: it verifies with exactly one step, `if r { if mask[0] { assert(p@ =~= new); } else { assert(p@ =~= old); } }`, and fails without it (r11). The false branch closes automatically. A loop version also needs the requires restated as loop invariants (r07-r09), so the card should steer away from a loop. Keep g < 255 so the u8 stamp does not wrap.

#### M157 · Read a record through the slot directory

`slotted_page_get` · medium · 8-12 min

- **Spec:** The frozen slotted layout: PAGE = 128, HDR = 4, le16 fields nslots (bytes 0..2) and free_end (bytes 2..4), and slot i = (off, len) at HDR + 4*i. The frozen wf(p): p.len() == PAGE, HDR + 4*nslots <= free_end <= PAGE, and every slot i < nslots has free_end <= off and off + len <= PAGE. Write `fn get(p: &Vec<u8>, i: u16) -> (r: Vec<u8>)`, requiring wf(p@) and i < nslots(p@), and ensuring r@ == p@.subrange(slot_off(p@, i), slot_off(p@, i) + slot_len(p@, i)).
- **Constructs:** le16 decode in usize, instantiating a wf forall with a trigger assert, a byte copy loop with a subrange invariant, index-bound reasoning from wf
- **Notes:** Probe p12 verified a solution. It needed `assert(free_end(p@) <= slot_off(p@, i as int));` to fire the wf trigger, which makes a good SKELETON checkpoint. slice to_vec is unsupported, so the copy is a push loop. Trap: overflow in HDR + 4*i, which wf bounds. A constant result fails the subrange ensures.

#### M158 · Insert a record into a slotted page

`slotted_page_insert` · medium · 15-20 min

- **Spec:** Same frozen layout and wf as slotted_page_get. Write `fn insert(p: &mut Vec<u8>, rec: &Vec<u8>) -> (s: u16)`, requiring wf(old(p)@), 1 <= rec.len() and rec.len() + 4 <= free_end - (HDR + 4*nslots). It ensures wf(final(p)@), s == old nslots, nslots(final) == old nslots + 1, slot s has len == rec.len() and record bytes equal to rec@, and every old slot i < old nslots keeps the same (off, len) and the same record bytes.
- **Constructs:** le16 encode (write_u16 shape), a copy loop writing below free_end, frame reasoning that old records lie at or above free_end, restating wf with the new free_end
- **Notes:** Rules out the trivial solutions: overwriting an old record breaks the old-slot clause, and not updating the header breaks the nslots clause. The SKELETON gives the order: copy the bytes to [free_end - len, free_end), write slot nslots, then write free_end and nslots. Trap: the new slot entry [HDR+4n, HDR+4n+4) must lie below the new free_end, which is why the precondition reserves rec.len() + 4.

#### M159 · Index range scan returns the table-scan rows

`index_range_scan_matches_table_scan` · medium · 15-20 min

- **Spec:** With the frozen heap file and consistent(heap, idx), where idx: &Vec<(u64, u32)> is strictly sorted by (key, rid), and the frozen scan(s, lo, hi), which is recursive on drop_last and appends s.last().1 when lo <= s.last().0 < hi, write `fn range_scan(heap: &Vec<Option<(u64, u64)>>, idx: &Vec<(u64, u32)>, lo: u64, hi: u64) -> (r: Vec<u32>)`. It requires consistent(heap@, idx@) and ensures r@ == scan(idx@, lo, hi) and, for every rid: u32, r@.contains(rid) <==> (rid < heap.len() && heap[rid] is Some && lo <= heap[rid]->0.0 < hi). That is, the index access path finds exactly the rows a full table scan would.
- **Constructs:** lower-bound binary search on key, a recursive filter spec, a lemma that scan distributes over concatenation (induction on Seq), lemmas that a sorted prefix below lo and a suffix at or above hi contribute nothing, a scan-membership lemma joined to consistency
- **Notes:** Reshaped from the draft. The second ensures (index rows == table-scan rows, via consistent) is the domain lesson. The first pins order and multiplicity. Feasibility caveat: the spec cannot force the access path, so a linear filter over idx also passes the first clause. That is acceptable, and the SKELETON leads with the lower bound so the proof matches a real index scan. A heap scan cannot easily produce index order, so it is not a shortcut. Shares the heap/consistent definitions with secondary_index_delete.

#### M160 · Keep a secondary index consistent on delete

`secondary_index_delete` · medium · 15-20 min

- **Spec:** With the frozen heap file and an index strictly sorted by (key, rid), write `fn delete(heap: &mut Vec<Option<(u64, u64)>>, index: &mut Vec<(u64, u32)>, rid: u32)`, requiring consistent(old heap, old index), rid < heap.len() and heap[rid] is Some. It ensures final heap == old heap.update(rid, None), the final index stays strictly sorted, and consistent(final heap, final index).
- **Constructs:** two &mut Vec parameters, finding the (key, rid) entry by search with an exists witness from consistency, the Vec::remove spec, <==> over pairs, strict sortedness preserved by removal
- **Notes:** Strict sortedness plus consistency pin the final index as a sequence, so removing the wrong entry or leaving a dangling entry fails. Probe p04 confirms the Vec::remove spec. Trap: the search must prove the found position holds exactly (key, rid), which takes strict sortedness for uniqueness and consistency for existence.

#### M161 · Search a two-level B+-tree of fan-out 3

`bptree_search_height2` · medium · 15-20 min

- **Spec:** The frozen Tree2 { seps: Vec<u64>, leaves: Vec<Vec<(u64, u64)>> } has wf: 1 <= leaves.len() <= 3, seps.len() == leaves.len() - 1, seps strictly increasing, each leaf at most 3 entries with strictly increasing keys, and the keys of leaf i in [seps[i-1], seps[i]) (unbounded at the ends). Write `fn search(t: &Tree2, k: u64) -> (r: Option<u64>)`, requiring wf. r == Some(v) ensures some leaves[i][j] == (k, v). r is None ensures no leaves[i][j].0 == k.
- **Constructs:** routing over seps (the route3 convention), scan of one leaf, proof that the other leaves cannot hold k (bounds from wf), nested Vec views, exists witness for Some
- **Notes:** The fixed-height instance of bptree_search_general and the shared definition for bptree_insert_leaf_split. Returning None always fails, because it would need k absent everywhere. Scanning every leaf also passes, so the SKELETON leads with routing. The draft's fence_index_block_lookup was dropped as a duplicate of this lesson (route to one partition, exclude the others).

#### M162 · Point lookup across LSM levels

`lsm_point_lookup` · medium · 15-20 min

- **Spec:** levels: &Vec<Vec<(u64, Entry)>> is ordered newest first, and each level is a strictly sorted run. The frozen recursive spec lsm_get(levels, k, i) (decreases levels.len() - i) returns the decision of the first level at or after i that contains k (Put(v) gives Some(v), Del gives None), or None if no level does. Write `fn get(levels: &Vec<Vec<(u64, Entry)>>, k: u64) -> (r: Option<u64>)`, requiring every level strictly sorted and ensuring r == lsm_get(levels@, k, 0).
- **Constructs:** outer loop over levels with invariant lsm_get(levels, k, 0) == lsm_get(levels, k, i), an inner binary search returning Option<index> with a not-found exclusion, the Entry match, unfolding a recursive spec indexed from the front
- **Notes:** The trap: a Del in a newer level must stop the search. A solution that skips tombstones and keeps going returns an older Put and fails. A linear in-level search also passes, and the card says binary search is the intended access path.

#### M163 · Bloom filter has no false negatives

`bloom_filter_no_false_negatives` · medium · 15-20 min

- **Spec:** struct Bloom { words: Vec<u64>, keys: Ghost<Set<u64>> } is a 256-bit filter in 4 words with the frozen hashes h1(k) = k % 256 and h2(k) = (k / 256) % 256, and has_bit(i) = (words[i/64] >> (i%64)) & 1 == 1. The frozen wf: words.len() == 4 and every key in keys has both of its bits set. Write new() (all words 0, keys empty, wf), insert(&mut self, k), which requires wf and ensures wf and keys == old keys.insert(k), and may_contain(&self, k) -> bool, which requires wf and ensures r == (has_bit(h1(k)) && has_bit(h2(k))) and keys.contains(k) ==> r.
- **Constructs:** by (bit_vector) set-bit and keep-other-bits lemmas, Ghost<Set> field (finite Set), assert forall .. implies .. by to maintain wf across a Vec::set, word/bit index split i/64 and i%64
- **Notes:** Probe p02 verified a full solution (re-run: 7 verified). The r == bit-test clause stops may_contain from always returning true, which would otherwise satisfy no-false-negatives trivially. The hashes are deliberately simple, and the card says only bit positions matter. Trap: bit_vector cannot see spec fns, so the bit lemma must inline has_bit's formula.

#### M164 · Directory doubling in extendible hashing

`extendible_hash_directory_doubling` · medium · 15-20 min

- **Spec:** An extendible-hash directory dir: Vec<u32> of bucket ids has global depth d < 8 with dir.len() == 1 << d, and a u32 hash h maps to bucket dir[h & ((1 << d) - 1)]. Write `fn double(dir: &Vec<u32>, d: u32) -> (r: Vec<u32>)`, requiring d < 7 and dir.len() == 1 << d, and ensuring r.len() == 1 << (d+1) and, for every h: u32, r[h & ((1 << (d+1)) - 1)] == dir[h & ((1 << d) - 1)], so every key still reaches the same bucket.
- **Constructs:** by (bit_vector) mask lemma with variable shifts and as u32 casts, a copy loop building dir + dir, assert forall over all u32 hashes calling the lemma
- **Notes:** Probe p08 verified the mask lemma and the doubling loop. Trap: spec `-` on u32 yields int, so masks need `(((1u32 << d) - 1) as u32)` and shift amounts `(d + 1) as u32`. Quantifying over all h pins r fully (take h = i), so any other layout fails. The precondition is d < 7 so that d+1 stays within the topic's d < 8.

#### M165 · Flush dirty frames, then a crash loses nothing

`buffer_pool_flush_then_crash` · medium · 15-20 min

- **Spec:** A frozen buffer pool: frames: Vec<Frame { valid: bool, pid: u32, data: u64, dirty: bool }> (4 frames) over disk: Vec<u64> (8 pages). The frozen wf: frames.len() == 4, disk.len() == 8, valid pids < 8 and pairwise distinct, and a valid clean frame has data == disk[pid]. The frozen logical(frames, disk) overlays the valid frames onto disk (recursive on frames.drop_last). The frozen crash keeps disk and drops frames. Write `fn flush_all(frames: &mut Vec<Frame>, disk: &mut Vec<u64>)`, requiring wf. It ensures wf(final), no valid frame dirty, logical(final) == logical(old), and final disk@ == logical(old frames, old disk), so recovery from the durable disk alone is the logical database.
- **Constructs:** a loop over frames writing back dirty ones, an invariant relating the processed prefix to the logical view, distinct-pid reasoning so one write-back does not disturb another resident page, a recursive overlay spec
- **Notes:** The last ensures is the crash statement. Writing every frame back, dirty or not, also passes, which is fine. Leaving a dirty frame unwritten fails. The overlay is order-independent only because pids are distinct, and that lemma is the creative step. Probe p11 confirmed the struct-literal rebuild via Vec::set. Its argument is no longer repeated in the buffer-pool hard (crash_flush was removed there).

#### M166 · Redo replay with the pageLSN test

`redo_with_page_lsn` · medium · 10-15 min

- **Spec:** pages: Vec<(u64, u64)> holds (pageLSN, value) for 8 pages, and the log is &Vec<(u64, u32, u64)> of (lsn, pid, value). With the frozen redo_spec (apply a record only when its lsn > the page's pageLSN, else skip), write `fn redo(pages: &mut Vec<(u64, u64)>, log: &Vec<(u64, u32, u64)>)`, requiring pages.len() == 8 and every pid < 8, and ensuring final(pages)@ == redo_spec(old(pages)@, log@).
- **Constructs:** a loop over the log with invariant pages@ == redo_spec(old, log@.subrange(0, i)), subrange/drop_last =~= unfolding, conditional Vec::set of a tuple, the pageLSN skip
- **Notes:** Applying every record unconditionally fails whenever a page is already newer than a record, and redo_spec's skip makes that observable. The loop pattern is M15's, but the content (conditional idempotent apply) is new. It is the exec prerequisite for wal_redo_recovery and redo_idempotent_under_crash, which reuse the same redo_spec body over spec types.

#### H085 · Slotted page delete and compaction

`slotted_page_delete_and_compact` · hard · 1-1.5 h

- **Spec:** Slotted layout as before, but slot off == 0 now marks a deleted slot. The frozen wf_d: header bounds as in wf, live slots (off != 0) lie in [free_end, PAGE), and live_bytes(p) (the recursive sum of live slot lens over slots [0, nslots)) <= PAGE - (HDR + 4*nslots). Write `fn delete(p: &mut Vec<u8>, i: u16)`, requiring wf_d and slot i live. It marks slot i deleted, ensures wf_d, and leaves every other slot and its record bytes unchanged. Also write `fn compact(p: &Vec<u8>) -> (q: Vec<u8>)`, requiring wf_d(p). It ensures wf_d(q), the same nslots, deleted slots still deleted, every live slot keeps its len and its record bytes (slot ids stable), and free_end(q) == PAGE - live_bytes(p), so the free space is one contiguous maximal gap.
- **Constructs:** le16 writes into a fresh page buffer, a slot loop with a moving write cursor, a recursive live_bytes sum over a prefix, frame lemmas for byte ranges below the cursor, nested copy loops
- **Milestones:**
  1. Write lemma: writing bytes [a, b) of a page leaves le16(q, off) unchanged for off+1 < a or off >= b.
  2. live_bytes prefix lemma: live_bytes over slots [0, i+1) == live_bytes over [0, i) plus (len_i if slot i is live), every prefix is <= the total, and marking one live slot deleted lowers the total by its len.
  3. Loop invariant for compact: after slots [0, i), cursor == PAGE - live_bytes over [0, i), cursor >= HDR + 4*nslots, and every processed live slot j < i has new off_j' >= cursor with q[off_j'..off_j'+len_j] equal to p's record bytes.
  4. Copying one record into [cursor - len, cursor) preserves all earlier copied records and slot entries (they lie at or above cursor, or in the header below HDR + 4*nslots).
- **Notes:** Solution path: build q as vec![0u8; PAGE], copy the header and slot directory, walk the slots placing each live record just below the cursor (milestones 3 and 4), and write free_end last. A live record's new off is >= HDR + 4*nslots >= 4, so it never collides with the deleted mark 0. The free_end equality rules out a 'compaction' that just copies p. Keeping live_bytes in wf_d avoids an interval-packing lemma that would be too hard for the tier.

#### H086 · B+-tree search at any height

`bptree_search_general` · hard · 45-90 min

- **Spec:** The frozen recursive enum Node { Leaf { keys: Vec<u64>, vals: Vec<u64> }, Internal { seps: Vec<u64>, children: Vec<Box<Node>> } } has spec flat(n), the in-order sequence of (key, value) pairs over all leaves, and bounded(n, lo, hi) with lo, hi: int. bounded holds for a leaf when keys.len() == vals.len() and its keys are strictly increasing within [lo, hi). It holds for an internal node when children.len() == seps.len() + 1, seps are strictly increasing within (lo, hi), and child i is bounded by [seps[i-1], seps[i]), with lo and hi at the ends. Write `fn search(&self, k: u64, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>) -> (r: Option<u64>)`, requiring bounded(self, lo, hi) and decreasing self. It ensures r == Some(v) ==> flat contains (k, v), and r is None ==> no pair in flat has key k.
- **Constructs:** recursive exec fn with decreases self, lexicographic spec recursion over a Vec<Box<Node>> (decreases self, 0int, nkids(self) - i), bound-propagation lemma by structural induction, Seq concatenation membership
- **Milestones:**
  1. Bounds lemma: bounded(n, lo, hi) and (k, v) in flat(n) ==> lo <= k < hi (induction on n and on flat_from's index).
  2. Concat membership: (k, v) in flat_from(n, i) <==> exists j >= i with (k, v) in children[j].flat().
  3. Routing lemma: if i is the number of separators <= k and j != i, then no pair in children[j].flat() has key k (milestone 1 with child j's bounds).
  4. Leaf case: a scan of keys returns vals[j] for keys[j] == k, else k is absent from the leaf.
- **Notes:** Probe p03 verified the enum, the lexicographic decreases for flat and flat_from, and a terminating recursive search. Plain `decreases self, 0nat` fails termination, a trap for the card. Solution path: milestones 1-3 as induction lemmas, then search recurses on children[route(k)] with the routing lemma. The general version of bptree_search_height2.

#### H087 · B+-tree insert with leaf split (height 2, fan-out 3)

`bptree_insert_leaf_split` · hard · 1-2 h

- **Spec:** Tree2 and wf from bptree_search_height2 (at most 3 leaves, at most 3 entries per leaf), with the frozen view(t): Map<u64, u64> of all leaf pairs (recursive over leaves, then over entries). Write `fn insert(t: &mut Tree2, k: u64, v: u64) -> (ok: bool)`, requiring wf. It inserts or overwrites in the routed leaf. If that leaf would hold 4 entries, it splits the leaf 2+2, inserts the separator (the right half's first key) into seps, and inserts the new leaf after the old one. It returns false and changes nothing only when a split is needed but the root already has 3 leaves. ok ensures wf(final) and view(final) == view(old).insert(k, v). !ok ensures final == old, k not in view(old).dom(), and old leaves.len() == 3 with the routed leaf holding 3 entries.
- **Constructs:** Vec::insert into a nested Vec<Vec<..>>, split_off or truncate on the leaf, Map view of a sequence of runs with Map::insert, separator bounds after a split, reuse of the memtable upsert pattern
- **Milestones:**
  1. Leaf upsert: inserting or overwriting (k, v) in a strictly sorted leaf keeps it sorted, and its map view becomes old.insert(k, v).
  2. Split lemma: for a strictly sorted leaf of 4 entries, left = [0, 2) and right = [2, 4) are sorted, left keys < right[0].0 <= right keys, and view(left) union view(right) == view(leaf).
  3. Separator insertion: inserting sep at seps position i and the right leaf at leaves position i+1 keeps every leaf within its new [seps[j-1], seps[j]) bounds.
  4. Tree view lemma: view(t) is the union of leaf views, leaf key sets are disjoint by bounds, and replacing one leaf's view changes only that leaf's keys.
- **Notes:** Solution path: route with the route3 convention, upsert the leaf (milestone 1), and if it has 4 entries split it (milestone 2) and splice it into seps/leaves (milestone 3), proving the view with milestone 4. Probe p07 confirmed in-place leaves[i] mutation, mem::swap, split_off and truncate (mem::replace is unsupported). The !ok clause stops a solution from refusing inserts it could do. A general-height insert with root split is out of budget (see open questions).

#### H088 · LSM compaction merge with tombstones

`lsm_compaction_merge` · hard · 1-1.5 h

- **Spec:** Given strictly sorted runs newer and older of (u64, Entry) and a flag bottom (compacting into the last level), write `fn compact(newer: &Vec<(u64, Entry)>, older: &Vec<(u64, Entry)>, bottom: bool) -> (out: Vec<(u64, Entry)>)`. It ensures out is strictly sorted and run_map(out) == if bottom { live(m) } else { m }, where m = run_map(older).union_prefer_right(run_map(newer)), run_map is the frozen recursive Map view of a run (drop_last, then insert last), and the frozen live(m) = m.restrict(m.dom().filter(|k| m[k] is Put)). When bottom holds, out also contains no Del.
- **Constructs:** two-pointer merge with three cases (newer key smaller, older key smaller, equal: newer wins), Map::union_prefer_right, Map::restrict with Set::filter, run_map lemmas over push, strict-sortedness invariant against the next unread keys
- **Milestones:**
  1. Push lemma: for a strictly sorted run s and k greater than every key of s, run_map(s.push((k, e))) == run_map(s).insert(k, e) and k is not in run_map(s).dom().
  2. Lookup lemma: for a strictly sorted run s, run_map(s).dom().contains(k) <==> exists j with s[j].0 == k, and then run_map(s)[k] == s[j].1.
  3. Merge invariant: run_map(out) agrees with the target map on every key below min(next newer key, next older key), has no key at or above it, and every out key is below both next keys.
  4. Tombstone rule: on bottom, skipping a Del entry keeps the invariant because live(m) has no such key.
- **Notes:** Solution path: prove milestones 1 and 2 by induction on drop_last, then merge with the milestone 3 invariant and a final =~= on maps. Keeping a key only from older on a tie, or keeping tombstones on bottom, fails the map ensures. live(m) uses restrict + filter because Map::new needs a Set domain and Set::new returns Option at this vstd (probes r12, r13).

#### H089 · Buffer pool refines a page map

`buffer_pool_refines_page_map` · hard · 1-2 h

- **Spec:** struct Pool { frames: Vec<Frame { valid, pid: u32, data: u64, dirty: bool, pin: u32 }>, disk: Vec<u64>, logical: Ghost<Map<u32, u64>> } has 4 frames over 8 pages, and the learner writes wf. new(disk: Vec<u64>), requiring disk.len() == 8, ensures wf, every frame invalid, and logical's domain == {p | p < 8} (stated with forall) with logical[p] == disk[p]. fetch(&mut self, pid), requiring wf and pid < 8, returns Option<usize>. Some(f) ensures frame f valid with that pid and pin incremented. On a miss it evicts an unpinned frame, writing it back if dirty, and it returns None only if every frame is pinned. write(&mut self, f, v) requires frame f valid and pin > 0, and ensures logical == old logical.insert(pid, v). read(&self, f), requiring a valid frame, ensures r == logical[pid]. unpin(&mut self, f) requires pin > 0. fetch and unpin leave logical unchanged, every method preserves wf, and fetch never changes a frame whose pin > 0.
- **Constructs:** learner-written struct invariant (wf) with a Ghost Map, pin counters with u32 overflow preconditions, write-back on eviction, distinct-residence invariant, frame-preservation clauses, refinement to an abstract Map
- **Milestones:**
  1. wf candidate: logical[p] == data of the frame holding p if resident, else disk[p]; valid clean frames match disk; resident pids are distinct; pids < 8; logical's domain is exactly p < 8.
  2. Eviction lemma: writing back a dirty unpinned frame f and invalidating it preserves wf and logical (uses distinct residence).
  3. Miss path: after eviction, loading disk[pid] into frame f (clean, pin 1) preserves wf and logical.
  4. Hit path and write: incrementing a pin or overwriting a resident frame's data (dirty := true) preserves wf, with logical updated by insert.
- **Notes:** Solution path: fix wf as milestone 1, then each method is a short case analysis using milestones 2-4. read's r == logical[pid] and new's logical == disk tie the ghost view to the real data, so neither a wf of false nor a decoupled logical can pass. The victim is any unpinned frame (replacement policy belongs to topic 17). The draft's crash_flush was removed because it repeated buffer_pool_flush_then_crash. Domains are stated with forall because Set::new returns Option at this vstd.

#### H090 · The WAL rule makes redo recovery correct

`wal_redo_recovery` · hard · 1-1.5 h

- **Spec:** A frozen spec state machine over 4 pages. log: Seq<(nat, nat, int)> holds (lsn, pid, value) records, flushed: nat is the durable log prefix, and buf and disk: Seq<(nat, int)> hold (pageLSN, value) per page. Update(p, v) appends (log.len()+1, p, v) and sets buf[p] = (log.len()+1, v). FlushLog sets flushed = log.len(). FlushPage(p) is allowed only if buf[p].0 <= flushed (the WAL rule) and copies buf[p] to disk[p]. Crash keeps disk, sets log = log.take(flushed), and runs recovery: buf = redo_spec(disk, the new log). The frozen page_at(log, p) is (lsn, value) of the last record for p, or (0, 0). The safety property is forall p < 4: buf[p] == page_at(log, p), so after any crash, reads see exactly the latest update of the durable log. The learner writes inv and proves init ==> inv, inv && next ==> inv', and inv ==> safety.
- **Constructs:** plain spec state machine with a frozen recovery-in-crash step, learner-found inductive invariant (the on-disk page is the page as of its own pageLSN, which is at most flushed), induction over a recursive redo spec, Seq::take/push =~= reasoning
- **Milestones:**
  1. init ==> inv.
  2. Redo lemma: if d.len() == 4, log[j].0 == j+1 for all j, d[p].0 <= log.len() and d[p] == page_at(log.take(d[p].0), p), then redo_spec(d, log)[p] == page_at(log, p). (Prove it by first showing that records at positions < d[p].0 are all skipped.)
  3. inv && next ==> inv' (the Crash case uses milestone 2; the FlushPage case needs page_at(log.take(L), p) == page_at(log, p) for L = page_at(log, p).0).
  4. inv ==> safety.
- **Notes:** New hard, replacing the draft's wal_rule_state_machine medium. With the draft's inv frozen (as BUILD_SPEC §3.7 requires for a medium), all three obligations closed with empty bodies (probe review/r04). Here safety is recovery correctness. Probe review/r05: with the intended inv, init and inv ==> safety close empty but next_inv fails, so the Crash case needs the induction. Solution path: inv = lens, flushed <= log.len(), lsn == index+1, safety, and the disk clause from milestone 2; then prove milestone 2 by two inductions on the log and case-split next. The card should include a probe that drops the FlushPage guard and shows the counterexample (a page on disk ahead of the durable log).

#### H091 · Redo is idempotent under a crash during recovery

`redo_idempotent_under_crash` · hard · 1-2 h

- **Spec:** With the frozen redo_spec over spec types (pages Seq<(nat, int)>, log Seq<(nat, nat, int)> of (lsn, pid, val)) and log_ok(log): strictly increasing lsns and every pid < 8. A crash during recovery leaves mix(s, redo_spec(s, log.take(i)), mask) = Seq::new(8, |p| if mask[p] { partially recovered page } else { pre-recovery page }), because pages flush independently. Prove `proof fn redo_restart(s, log, i: int, mask: Seq<bool>)`, requiring log_ok(log), 0 <= i <= log.len() and s.len() == mask.len() == 8, and ensuring redo_spec(mix(s, redo_spec(s, log.take(i)), mask), log) == redo_spec(s, log).
- **Constructs:** induction over a recursive Seq spec, composition lemma over concatenation, a per-page decomposition, generalizing the induction hypothesis, Seq::take/skip/=~= reasoning
- **Milestones:**
  1. Composition: redo_spec(s, a + b) == redo_spec(redo_spec(s, a), b).
  2. Per-page: redo_spec(s, log)[p] depends only on s[p] and the records of log with pid p, so a pointwise mix commutes with redo.
  3. Domination: if s[p].0 >= the lsn of every record for p in log, then redo_spec(s, log)[p] == s[p].
  4. After a prefix: with log_ok, redo_spec(s, log.take(i))[p] is either s[p] or (lsn_j, val_j) for the last record j < i for p with lsn_j > s[p].0, and in both cases replaying the full log from it ends where a fresh run does.
- **Notes:** Solution path: milestones 1 and 2 by induction on the log, then for each page split log = take(i) + skip(i) and use milestones 3 and 4 on the mask-true pages. The mask-false pages are immediate. Full idempotence, redo(redo(s, log), log) == redo(s, log), is the corollary with i = log.len() and mask all true, and the card should name it. Without log_ok's increasing lsns the statement fails, and the card should give that counterexample as a probe. Overlap with wal_redo_recovery is limited to the skip lemma; the per-page decomposition and the mix are new here. Pure proof problem, so its tier rests on the inductions, not on SMT.

#### H092 · Shadow-paging commit survives torn writes

`shadow_paging_commit_torn_write` · hard · 30-60 min

- **Spec:** A frozen spec state machine. blocks: Seq<Seq<u64>> holds 6 durable blocks of 4 sectors. pending: Map<nat, Seq<u64>> holds volatile block writes. root: nat is the durable one-sector commit record naming the table block, whose sectors 0 and 1 name the physical blocks of 2 logical pages. pending_root: Option<nat> is a volatile commit write. Ghost committed and intended are the abstract states named by root and pending_root. The frozen view_at(blocks, r) = [blocks[blocks[r][0]], blocks[blocks[r][1]]]. Write(b, data) is allowed only to a block that is not live (not r, blocks[r][0] or blocks[r][1]) for root, nor for pending_root if any. Barrier applies all pending writes and the pending root. Commit(r) requires no pending writes and a good table r, and sets pending_root = Some(r) and intended = view_at(blocks, r). Crash(masks, keep) turns each pending write into torn(old, new, masks[b]), keeps the pending root only if keep (a one-sector write is atomic), and drops the rest. Safety is view_at(blocks, root) == committed. The learner writes inv and proves init ==> inv, inv && next ==> inv', and inv ==> safety.
- **Constructs:** plain spec state machine with a frozen torn-write crash step and an atomic one-sector commit record, a learner-found inductive invariant over Map and Seq state, struct update syntax, Option matches in spec
- **Milestones:**
  1. init ==> inv.
  2. inv && next ==> inv' for Write, Barrier and Commit (the step that needs the conjunct about blocks live under the pending root).
  3. inv && next ==> inv' for Crash(masks, keep): torn blocks are never live under root or pending_root, so either view is unchanged.
  4. inv ==> safety.
- **Notes:** Reshaped with an explicit pending commit sector, so the 'single commit record survives a torn write' is modeled as old-or-new atomicity of root (keep) while data writes may tear. Probe review/r06: with the intended inv (well-formed blocks and table, safety, every pending block < 6 with len 4 and not live under root or pending_root, and pending_root's table good with view == intended), all three obligations verify with EMPTY bodies, while safety alone is not inductive. So the only work is discovering inv. The budget is honest at 30-60 min, not the draft's 1-1.5 h. Per §3.7 the SKELETON names the conjuncts' roles only.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| le16 decode/encode on Vec<u8> (u8 to u16 widening, % 256 and / 256 as u8, frame property for other bytes) | yes | Drafter's p01_le16.rs re-run: 6 verified, 0 errors. read_u16 `(p[off] as u16) + 256 * (p[off + 1] as u16)`, write_u16 with `p.set(off, (x % 256) as u8); p.set(off + 1, (x / 256) as u8);`. |
| slotted-page get with exec consts PAGE/HDR in spec fns and a le16-based wf | yes | Drafter's p12_const.rs re-run: 4 verified. It needs `assert(free_end(p@) <= slot_off(p@, i as int));` to fire the wf trigger, plus a push copy loop with invariant `r@ == p@.subrange(off as int, (off + j) as int)`. |
| slice .to_vec() | **no** | Drafter's probe: error: `alloc::slice::impl&%0::to_vec` is not supported. Use a push loop or p.clone(). |
| exec == on an enum with plain derive(PartialEq, Eq) | **no** | review/r01_feat.rs: `#[derive(Clone, Copy, PartialEq, Eq)] pub enum E1 { Put(u64), Del }` then `fn eq1(a: E1, b: E1) -> (r: bool) ensures r == (a == b) { a == b }` gives: error: postcondition not satisfied. |
| #[derive(Clone, Copy, PartialEq, Eq, Structural)] enum equality | yes | review/r01_feat.rs: the same eq2 on `#[derive(Clone, Copy, PartialEq, Eq, Structural)] pub enum E2` verified (5 verified in that file apart from eq1). |
| Set::new as a Set value | **no** | review/r02_set.rs: `let s: Set<u32> = Set::new(\|p: u32\| p < 8);` gives E0308: expected `Set<u32>`, found `Option<Set<u32>>`. Set is finite at this vstd. `Set::empty().insert(3u32)` with `.contains` and `.finite()` verified (r01). ISet::new(\|p: u32\| p < 8) and Set::range(0u32, 8u32) also compile (r03, r14). |
| Map::new signature | **no** | review/r12_map.rs: `Map::new(\|k: u64\| k < 8, \|k: u64\| Entry::Del)` gives E0308: expected `Set<u64>`, found `FnSpec<(u64,), bool>`. Map::new takes a finite domain Set: `Map::new(m.dom(), \|k: u64\| Entry::Del)` compiles (r13). |
| live(m) via Map::restrict + Set::filter (for LSM bottom-level compaction) | yes | review/r13_map.rs: `m.restrict(m.dom().filter(\|k: u64\| m[k] is Put))`. A Put key is in live(m) with the same value, and a Del key is absent. Both proved with empty bodies (3 verified). |
| Map::union_prefer_right, Map::remove, Map::restrict | yes | review/r12_map.rs: `m.restrict(ks)`, `m.union_prefer_right(m)`, `m.remove(3u64)` all type-check. The drafter's p04 lookup lemma `a.union_prefer_right(b)[k] == b[k]` re-run verified. |
| by (bit_vector) set/test of a bit in a u64 word (Bloom filter) | yes | Drafter's p02_bloom.rs re-run: 7 verified, a full Bloom solution with `assert(bit_set(w \| (1u64 << b), b)) by (bit_vector) requires b < 64;` and the other-bit preservation, a Ghost<Set<u64>> keys field, and assert forall .. implies .. by across Vec::set. |
| extendible-hash mask lemmas by (bit_vector) with u32 casts; directory doubling loop | yes | Drafter's p08_exthash.rs re-run: 6 verified. Spec `-` on u32 yields int, so masks are written `(((1u32 << d) - 1) as u32)` and shift amounts `(d + 1) as u32`. |
| recursive enum with Vec<Box<Node>> children, lexicographic spec recursion, recursive exec search | yes | Drafter's p03_btree.rs re-run: 6 verified. flat uses `decreases self, 1int`, flat_from uses `decreases self, 0int, nkids(self) - i`, and exec search recurses on `children[i].search(k)`. With plain `decreases self, 0nat` the drafter saw: could not prove termination. |
| Vec::insert/remove, split_off, truncate, in-place leaves[i].push, std::mem::swap; std::mem::replace | yes | Drafter's p04_misc.rs (10 verified) and p07_nested.rs (4 verified) re-run. std::mem::replace is not supported (drafter: `core::mem::replace` is not supported), so use mem::swap. |
| #[verifier::type_invariant] with use_type_invariant under --no-cheating; Ghost<Map<u32,u64>> field rebuilt via Vec::set | yes | Drafter's p04_misc.rs and p11_pool.rs re-run: verified (p11: 1 verified). |
| verus_state_machines_macros::state_machine! | **no** | Drafter's p10_smmacro.rs re-run. With --no-cheating: error: external_body/assume_specification not allowed with --no-cheating. Without --no-cheating the same file gives 3 verified, so the macro expands but the checker's flag forbids it. Use plain spec fns. |
| plain spec state machine with struct update, enum Step, Map pending writes, torn crash step (shadow paging) | yes | review/r06_shadow.rs: struct D { blocks: Seq<Seq<u64>>, pending: Map<nat, Seq<u64>>, root, pending_root: Option<nat>, committed, intended }, steps Write/Barrier/Commit/Crash(masks, keep). TIER: with the right inv, init_inv, next_inv and inv_safe all close with EMPTY bodies, while `safety(d) && next(d,e,st) ==> safety(e)` fails. So all the difficulty is finding inv (a hard per §3.7), and the budget is 30-60 min. |
| WAL-rule state machine with a frozen Inv (tier check of the draft medium) | **no** | review/r04_wal.rs: with the drafter's inv (buffer clause + safety) frozen, `init_inv`, `next_inv` (all 4 steps) and `inv_safe` all verify with EMPTY bodies (3 verified, 0 errors). As a §3.7 medium with a frozen Inv it is trivial, so it was reshaped. |
| WAL + redo recovery state machine (Crash runs redo_spec over the durable log) | yes | review/r05_walredo.rs: with safety `buf[p] == page_at(log, p)` and an inv adding `disk[p].0 <= flushed && disk[p] == page_at(log.take(disk[p].0), p)`, init_inv and inv_safe close empty, but next_inv fails (postcondition not satisfied), since the Crash case needs a redo induction lemma. So it is a real hard. |
| torn-page stamp check (tier check) | yes | Drafter's p06 lemma re-run: 4 verified with an empty body. review/r10_torn.rs: loop-free `let r = p[0].0 == p[1].0 && p[1].0 == p[2].0 && p[2].0 == p[3].0;` with Ghost old/new/mask/g params and ensures `r == uniform(p@), r <==> (p@ == old \|\| p@ == new)` verifies with one step, `if r { if mask[0] { assert(p@ =~= new); } else { assert(p@ =~= old); } }`. Without that step it fails (r11_torn_nohint.rs). The loop version (r07-r09) also needs the requires carried into loop invariants, which is too much for an easy. |

**Open questions for the topic pilot:**

- Extendible-hashing bucket split (local depth ld < d; redirect directory entries whose bit ld is set to a new bucket and partition the bucket by bit ld of each hash; prove every stored hash still routes to the bucket holding it, with the key set preserved) would be a real further hard with a feasible bit_vector path (the lemma: bit ld of h & mask(d) equals bit ld of h when ld < d). Hards are already at 8 against a target of 7, so it was not added. Add it, or is the doubling medium enough?
- Verus has no transactions topic, so the WAL rule, pageLSN redo, redo correctness and redo idempotence live here (1 medium + 2 hards). They overlap Dafny 14 (WAL redo/undo, idempotent recovery). Should redo_with_page_lsn / redo_idempotent_under_crash become shared Rnn problems with Dafny 14, or stay Verus-only?
- shadow_paging_commit_torn_write: with the right inv, every obligation closes with an empty body (probe r06), so the problem is purely inv discovery, now budgeted 30-60 min. Accept it as a hard (§3.7 forbids a frozen-Inv medium, which would be trivial), or enrich it (for example, two-transaction pipelining) to reach a 1 h+ budget?
- index_range_scan_matches_table_scan cannot force the lower-bound access path: a linear filter over the index also satisfies the spec. Forcing it would need a frozen read-counting accessor behind module privacy. Is the SKELETON-led approach acceptable?
- The easy count is 4 (target 3): le16 field, fan-out-3 route, tombstone shadowing, torn-stamp check. Each introduces a convention used later, and route3 is the most expendable. Keep all 4?
- bptree_insert_leaf_split is limited to height 2 (it returns false when the root is full). Is a general-height insert with root split wanted later as a larger capstone? It likely exceeds the 2 h budget.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped the medium wal_rule_state_machine as it stood. BUILD_SPEC §3.7 requires a medium protocol problem to freeze Inv, and with the draft's Inv frozen all three obligations verify with empty bodies (probe review/r04_wal.rs: 3 verified, 0 errors). Its WAL rule now lives in a new hard, wal_redo_recovery, whose safety is recovery correctness (Crash runs redo_spec over the durable log). With the intended inv, next_inv does not close empty (review/r05_walredo.rs), so the hard needs a redo induction lemma.
- Dropped fence_index_block_lookup. It taught the same thing as bptree_search_height2: route to one partition by separators or fences, then prove the key cannot be in any other partition. Keeping the B+-tree one preserves the fixed-instance-first path to the general search and insert hards.
- Reshaped index_range_scan_matches_table_scan so it really compares an index scan with a table scan. It now takes the heap and a consistent (key, rid)-sorted index, and adds the ensures r@.contains(rid) <==> the table predicate on heap[rid]. The heap/consistent definitions are frozen as a shared modeling rule with secondary_index_delete, and the index is now strictly sorted by (key, rid), not merely nondecreasing in key.
- Reshaped torn_page_stamp_check. Ghost parameters (old, new, mask, g) replace the ensures that quantified over a crash scenario, the check is loop-free, and the ensures is r <==> (p@ == old || p@ == new). Probe review/r10: it needs exactly one =~= case split on mask[0] (it fails without it, r11), which is an honest one-construct easy. The loop version also needed the requires carried into loop invariants (r07-r09).
- Rewrote shadow_paging_commit_torn_write with a precise frozen model: an explicit pending commit sector (pending_root) with atomic keep-or-lose on crash, Write forbidden on blocks live under root or pending_root, and Commit requiring no pending writes. Re-tiered it to 30-60 min, because with the right inv all obligations close empty (r06) and only inv discovery remains. Milestones now follow §3.7 (the obligations), not step lemmas.
- Removed crash_flush from buffer_pool_refines_page_map, since it repeated buffer_pool_flush_then_crash. Added a hit-path/write milestone, and stated logical's domain with forall, because Set::new returns Option<Set> at this vstd (review/r02).
- Corrected the Set::new feature claim with an exact probe (expected Set<u32>, found Option<Set<u32>>) and added that Map::new takes a Set domain (r12), with Map::restrict + Set::filter as the working way to state live(m) (r13). lsm_compaction_merge now freezes live(m) = m.restrict(m.dom().filter(|k| m[k] is Put)).
- Unified redo_spec into one frozen modeling rule shared by redo_with_page_lsn (exec u64 types) and the two recovery hards (spec nat/int types with an explicit lsn in each record). The draft gave the idempotence hard a different record type than the medium it claimed to reuse.
- Fixed the protocol modeling rule to match BUILD_SPEC §3.7 (medium: frozen Inv; hard: inv with a hole, milestones = the obligations, the SKELETON names conjunct roles only). The draft said mediums give the invariant's shape in the SKELETON.
- Tightened specs: requires added to write_u16 and to bptree_search_general's Ghost lo/hi parameters; double requires d < 7 so that d+1 stays below 8; slotted_page_insert ensures the new slot's len; secondary_index_delete requires rid < heap.len(). Re-tiered slotted_page_get to 8-12 min (one trigger assert plus a copy loop).
- Re-verified features: re-ran all drafter probes (p01-p12 pass; p10's state_machine! fails only under --no-cheating and verifies without it), and independently probed the Structural derive (r01), Set and Map finiteness (r02, r03, r12-r14), the WAL tiers (r04, r05), shadow paging (r06) and the torn-stamp easy (r07-r11). All new probes are in /private/tmp/claude-501/-Users-psixyzt-code-learn-fv-mini-ex/ddbeac06-29d7-4ce7-87d4-522fbd965e93/scratchpad/catalog/verus_13/review/.
- Final counts: 4 easy, 11 medium, 8 hard (targets 3/12/7). The medium shortfall comes from removing a duplicate and a trivial problem rather than padding. No existing Verus problems are absorbed, and none duplicate INDEX.md entries (memtable_upsert differs from M36, compaction from M12, the B+-tree from H06).

</details>
