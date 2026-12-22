# Dafny 17 · Memory hierarchy and caching

Catalog section for `dafny/medium|hard/17_memory_hierarchy/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E126, E127, E128, M197. Learner on M197: solved in 2 verifier runs with no hints, about 15–20 min. The learner did not test the checkpoints.)

- **Frozen names: repeat them verbatim.**
  - Address and memory: use M197's form, `const N: int := 16`, `const CAP: int := 4`, `type Addr = a: int | 0 <= a < N`, `ghost predicate Full(m: map<Addr, int>) { forall a: Addr :: a in m }`. E127's inline `type Addr = x: int | 0 <= x < 16` and `requires forall x: Addr :: x in mem` stay only in E127.
  - Lines and ops: `datatype Line = Line(v: int, dirty: bool)`, `datatype Option<T> = None | Some(val: T)` (no Std), `datatype Op = Read(a: Addr) | Write(a: Addr, v: int) | Fill(a: Addr) | Evict(a: Addr)` (the victim is named in the label).
  - CPU view: E127's `Overlay(mem, dirty)` = `map x: Addr | x in mem :: if x in dirty then dirty[x] else mem[x]`. A problem with a `Line` cache writes `View(s)` as the same overlay over the dirty lines.
  - DRAM: E128's untyped `const tRP := 4`, `const tRC := 12` (add tRCD/tRAS/tRRD/tFAW the same way), `datatype Bank = Bank(lastAct: nat, lastPre: nat)` (extend it by adding fields and keep these two names), and `CanAct(b, now, t)` written as leading-`&&` lines, one rule per line, so the related location names the rule.
  - Const typing is inconsistent: E126's cheatsheet says geometry consts are "typed `nat`", but M197 has `CAP: int` and E128 has untyped consts. Either fix E126's cheatsheet line or keep to these three forms exactly.
- **Machine shape (M197):**
  - The state is a datatype record (`WB(mem, cache: map<Addr, Line>)`, `WT(mem, cache: map<Addr, int>)`).
  - `ghost predicate Enabled(keys: set<Addr>, op)` takes the cache's key set, not the state. It is a full `match` with no `case _`. Fill needs `a !in keys && |keys| < CAP`.
  - The step is `ghost function NextX(s, op): (s': X) requires Full(s.mem) && Enabled(s.cache.Keys, op) ensures Full(s'.mem)`. The output is `OutX(s, op): Option<int>`.
  - Runs are `RunsX(s, ops)` and `OutsX(s, ops)`, recursive on `ops[0]`/`ops[1..]` with `decreases |ops|`.
  - Start states are inline (`WB(m, map[])`), with no `Init` predicate. Eviction and writeback are steps the CPU does not see (stutters).
  - The learner writes the body of a frozen-signature `ghost predicate Rel`/`Inv`, with `requires Full(..)` so that lookups in `mem` are safe. The frozen lemmas (`InitRel`, `Sim`, `Inv` preservation) have EMPTY bodies.
  - Catalog drift: M197 as built has no `View`/`RelView`/`FlushAll`. It has `WBRunsLikeWT` plus a learner helper `SimRun` instead. Update the M197 card.
- **Channel and crash model:** none in the pilot. There are no crash steps in this topic. The first channel problems (M202, H119) must use the Modeling rules' wording verbatim: a per-client FIFO `seq<Msg>` from server to client, and an unordered `set<CMsg>` from client to server with at most one message of each kind in flight.
- **Layout:**
  - Problem files are top level, with no module.
  - Header line: `// ID | Title | time | tags…, memory hierarchy`. Then GOAL (it defines every hardware term and says "scaled-down cycle counts, not real DDR4/HBM values" when timing appears). Then the fixed GUIDE lines, then `/* SKELETON · Fn */` before each learner body, then `// BEGIN SPEC … // END SPEC` (the frozen lemmas go in a second SPEC block), then the stub (`0 // TODO`, `true // TODO`, `{}`), then HINTS H1–H3.
  - A prerequisite construct is cited by ID, e.g. "ghost predicate (E046)".
  - The guide is `module <ID>Guide`. Medium links use `../../../ANNOTATION_EFFECTS.md`.
- **SKELETON:**
  - Numbered steps with the entry IDs right-aligned.
  - A relation is given as conjuncts in words, key-set equality first. M197 spelled out every guard and the order, and the learner said almost nothing was left to discover. Later mediums give the count and the purpose of each line, and leave at least one line to be found from the failing step ("ask what Evict does").
  - Say which binders need a type. Only a binder whose guard does not mention a `map<Addr,_>` key needs `: Addr` (`forall a: Addr :: a !in s.cache ==> …`). Binders guarded by `a in s.cache` verify untyped; the learner asked about this.
  - `Checkpoints.` quotes the exact message, the number of errors and the related location, then ends "Try a checkpoint on a copy: tools/check-file <copy>."
- **Guide placeholders already used (do not reuse them; never use the frozen names in a guide):**
  - E126: stopwatch `MIN`/`HOUR`.
  - E127: config `file`/`flags`/`Effective`.
  - E128: `Ok(a, x, t)`, pedestrian `Light(lastRed)`/`CLEAR`/`CanWalk`.
  - M197: `Idx` 0..3/`Total4`, `Twin(p, q)`, counters `Two(cur, back)`/`One(n)`/`Act = Bump | Restore`/`RunTwo`/`RunOne`, `Direct`/`Staged`/`TOp = Set | Commit | Get`.
  - Frozen names to keep out of guides: Addr, Line, Op, WB, WT, Full, Enabled, Overlay, View, Bank, CanAct, Rel, Sim, mem, cache.
- **Measured automation (no step needed):**
  - Euclidean `/`/`%` recomposition (E126).
  - Map extensionality: Overlay equations and `m[k := v]`/`m - {k}` facts (E127).
  - The optimality postcondition, given a running max built with separate `if`s (E128).
  - `Sim` and `InitRel` with the 5-conjunct Rel.
  - `SimRun` verifies with just `Sim(s, t, ops[0])` and then the recursive call, even while Rel is still the stub.
- **Traps to keep in mind:**
  - `&` and `>>` on `nat` are rejected; use `%` and `/`.
  - A ghost predicate (e.g. `CanAct`) in a compiled loop gives "statement is in a ghost context".
  - After a failed ensures clause, the verifier assumes it, which hides later clauses.
  - A run lemma without `{:induction false}` is proved by Dafny's own induction with an EMPTY body. Every run or induction helper therefore carries `{:induction false}` and `decreases |ops|`; the default measure starts with the state and fails.
  - Induction straight from the start states fails; state the lemma for every related pair.
  - Rel needs the "write-through line equals WT memory" and "clean WB line equals WB memory" lines. Without them, Evict breaks the uncached-memories line, and the error points at that line, not at the missing one.


**Scope:** Topic 17 teaches verified models of the memory hierarchy as Dafny state machines and small implementations. It covers cache policies (write-back vs write-through, store buffer, MSHRs, LRU, CLOCK, tree-PLRU), look-aside and distributed caching (leases, consistent hashing, invalidation over channels), address translation (ASID TLB, TLB shootdown), and DRAM controllers (bank timing, tRRD/tFAW, open-page policy, refresh, FR-FCFS), all with safety properties only. Neighbouring topics own the rest: direct-mapped cache refinement and MSI/MESI coherence go to topic 10 (computer architecture), the buffer pool (LRU by lastUse stamps, dirty-page eviction, M113/H063) to topic 13 (storage), persistence and RDMA to topic 18, and performance bounds (competitive ratios, Belady, roofline) to Lean topic 21.

**Libraries and features:** Dafny 4.11.0 core only (no --standard-libraries). The topic uses datatype state records with update syntax; map/set/seq with comprehensions and key removal `m - {k}`; top-level `const` hardware parameters; subset types (`Addr`, `Pos`, `Way`); `ghost predicate` Init/Step/Inv/Rel; ghost next-state functions; lemmas with `{:induction false}`; `forall` statements; datatype states with ghost traces; `array<bool>`/`array<Entry>` with `modifies`/`old`; ghost out-parameters; compiled `:|` over map keys and sets; existential witness lemmas; a user-defined `Option<T>`; and a recursive `Tree` datatype.

**Modeling rules** (every problem in this topic states these):

- Time is an integer cycle counter (`now: nat`) in the state. Every DRAM command is stamped with its issue cycle. The command bus carries at most one command per cycle, so issue times strictly increase. There is no real time.
- JEDEC is reduced to a named, frozen subset given as top-level consts in cycles: tRCD = 4 (ACT to RD, same bank), tRAS = 8 (ACT to PRE, same bank), tRP = 4 (PRE to ACT, same bank), tRC = 12 = tRAS + tRP (ACT to ACT, same bank), tRRD = 2 (ACT to ACT, any bank), tFAW = 10 (at most 4 ACTs in any window of tFAW cycles), tREFI = 8 (nominal REF interval) and MaxOwed = 3 (postponed REFs). The only commands are ACT(bank,row), RD(bank), PRE(bank) and REF. Out of scope: WR, tWR, tWTR, tCCD, tRFC, bank groups, more than one rank, and auto-precharge. Each GOAL says which subset it uses. These are scaled-down cycle counts, not real DDR4/HBM values, and each GOAL says so.
- Fixed small instances come first: 16 addresses (`Addr = a: int | 0 <= a < 16`), word-sized lines (one int per line), cache capacities 2 and 4, 8 CLOCK frames, 4-way PLRU, 64 ring positions, 3 cores, 3 clients, 4 banks, 8 rows, 4 MSHRs and a request queue of length 4. General versions appear only as hard problems (PLRU of height h, LRU with any capacity).
- Memory is a total map over the finite address type (stated as `forall a: Addr :: a in mem` or `mem.Keys == set a: Addr | true`) with int values. Caches are partial maps from address to `Line(v: int, dirty: bool)`. No floats or reals appear anywhere.
- Protocols are `datatype` states with `ghost predicate Init(s)` and either `ghost predicate Step(s, op, s')` over a labeled `Op` datatype or a ghost `Next(s, op)` function with an `Enabled` guard. Concurrency is an interleaving of atomic steps. A multi-step action (page walk, DB read then fill) is split into separate steps so the race is visible. The learner writes the body of a frozen-signature `ghost predicate Inv(s)` (or `Rel(s, t)`) and proves the frozen triple: Init implies Inv, Inv and Step imply Inv in the next state, and Inv implies Safety.
- Refinement is either an abstraction function `View(s)` to the abstract memory or map, or a simulation relation between two concrete machines. Each concrete step either equals one abstract step (a Read returns View(s)[a], a Write gives View(s)[a := v]) or stutters (View unchanged). Eviction, writeback and drain are stutter steps.
- Safety only, no liveness. Bounded-response claims (the FR-FCFS starvation cap, refresh retention) are invariants over cycle counters (`now - arrival <= bound`), never 'eventually'.
- Crash model: this topic has no crash steps. Caches are volatile, but persistence and crash recovery belong to topics 13, 14 and 18.
- Channel model (only where messages appear): server-to-client channels are reliable per-client FIFO `seq<Msg>` (no loss, duplication or reordering). Client-to-server messages form an unordered `set<CMsg>`, and each client has at most one message of each kind in flight. Each GOAL freezes and names this model.
- Implementation problems carry the abstract state as ghost fields (`ghost var trace`, a ghost page table, a ghost `latest` map) updated in the same method. A spec never uses the implementation's own data structure as its spec.
- Keys, VPNs, PFNs, request ids and values are `int`. A ghost generic function declared `<K(==)>` triggers the warning 'declared (==), which is unnecessary', and warnings are errors. If a generic is ever needed, drop `(==)` on ghost functions (equality still works there).
- Sets of cores are written as literals (`{0, 1, 2} - {c}`). A comprehension such as `set x: Core | x != c` raises a 'Could not find a trigger' warning, even with explicit range bounds.
- Ring distance on the consistent-hash ring is frozen in case-split form `if n >= h then n - h else n - h + R`, not `(n - h) % R`. With `%`, Z3 runs out of resources on the arc lemma.
- Each 'X is not Y' fact (PLRU is not LRU, no lease means stale reads) is an existential lemma over concrete states or access sequences, and the learner supplies explicit witnesses.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E126 | Cache address split | easy | 2-3 min |  |
| E127 | Flush one dirty line | easy | 1-3 min |  |
| E128 | Earliest legal ACT | easy | 2-3 min |  |
| M197 | Write-back simulates write-through | medium | 12-18 min |  |
| M198 | Non-blocking cache MSHRs | medium | 12-18 min |  |
| M199 | Tree-PLRU, 4 ways | medium | 6-10 min |  |
| M200 | CLOCK eviction | medium | 15-20 min |  |
| M201 | LRU cache: map plus recency list | medium | 15-20 min |  |
| M202 | Look-aside cache with leases | medium | 10-15 min |  |
| M203 | Consistent hashing: a join moves only the new arc | medium | 15-20 min |  |
| M204 | ASID-tagged TLB | medium | 15-20 min |  |
| M205 | Single-bank DRAM timing | medium | 15-20 min |  |
| M206 | tRRD and tFAW | medium | 15-20 min |  |
| M207 | Open-page command sequences | medium | 15-20 min |  |
| M208 | SECDED memory ECC | medium | 12-18 min |  |
| M291 | Store buffer forwarding | medium | 12-18 min |  |
| H116 | LRU refines most-recent-k | hard | 75-120 min |  |
| H117 | Tree-PLRU protects the last h accesses | hard | 60-100 min |  |
| H118 | Inclusive two-level write-back hierarchy | hard | 60-100 min |  |
| H119 | Invalidation protocol over FIFO channels | hard | 75-120 min |  |
| H120 | TLB shootdown on three cores | hard | 60-100 min |  |
| H121 | Four-bank DRAM controller timing | hard | 90-120 min |  |
| H122 | Refresh within the retention window | hard | 45-90 min |  |
| H123 | FR-FCFS with a starvation cap | hard | 60-100 min |  |
| H162 | LRU inclusion: one more frame never misses more | hard | 45-75 min |  |

#### E126 · Cache address split

`cache_address_split` · easy · 2-3 min

- **Spec:** Fixed geometry: `const LINE: nat := 64` (bytes per line) and `const SETS: nat := 64`. The learner writes the bodies of `function Offset(a: nat): (o: nat) ensures o < LINE`, `function Index(a: nat): (i: nat) ensures i < SETS` and `function Tag(a: nat): nat`. The frozen lemma `Recompose(a)` states `Tag(a) * (LINE * SETS) + Index(a) * LINE + Offset(a) == a`. Together with the two range ensures, it pins all three functions (uniqueness of the mixed-radix representation).
- **Constructs:** integer `/` and `%` in functions, function postconditions; introduces tag/index/offset
- **Notes:** Stub bodies `0 // TODO` fail Recompose. With natural bodies, Recompose and injectivity are automatic (draft probe p9/p13), so injectivity is not a hole. Topic 10's catalog run failed, so the overlap is unknown. If topic 10 later adds its own split, keep this one here as the topic's warm-up.

#### E127 · Flush one dirty line

`flush_dirty_line` · easy · 1-3 min

- **Spec:** `Addr = a: int | 0 <= a < 16`. Memory `mem: map<Addr,int>` has the full key set, dirty lines are `dirty: map<Addr,int>`, and the frozen `Overlay(mem, dirty)` is the memory the CPU sees (dirty values on top). The learner writes the body of `method Flush(mem, dirty, a) returns (mem', dirty')`, which requires `a in dirty`. It ensures: `a !in dirty'`; dirty' keeps every other dirty line with its value; mem' equals mem except `mem'[a] == dirty[a]`; and `Overlay(mem', dirty') == Overlay(mem, dirty)` (a writeback is invisible).
- **Constructs:** map update `m[k := v]` and key removal `m - {k}`; introduces the overlay view used by the write-back problems
- **Notes:** Map extensionality is automatic (draft probe p1), so no assert is needed. The card shows the `m - {k}` syntax. Unassigned out-parameters make the stub fail. Topic 13's M113 proves the frame-level version for a buffer pool, so this stays a one-construct warm-up.

#### E128 · Earliest legal ACT

`earliest_activate` · easy · 2-3 min

- **Spec:** Frozen consts `tRP := 4` (PRE to ACT) and `tRC := 12` (ACT to ACT, same bank), and `datatype Bank = Bank(lastAct: nat, lastPre: nat)`. The frozen `ghost predicate CanAct(b, now, t)` holds when `t >= now && t >= b.lastPre + tRP && t >= b.lastAct + tRC`. The learner writes `method EarliestAct(b, now) returns (t: nat)` with ensures `CanAct(b, now, t)` and `forall u :: now <= u < t ==> !CanAct(b, now, u)` (no earlier legal cycle).
- **Constructs:** optimality postcondition (legal and minimal), max of constraints; introduces cycle-counter timing
- **Notes:** Reviewer probe r6_early.dfy: the natural body verifies with no hints, which is right for easy. The optimality clause rules out 'wait forever'.

#### M197 · Write-back simulates write-through

`write_back_simulates_write_through` · medium · 12-18 min

- **Spec:** There are two frozen cache machines over Addr 0..15 with CAP := 4 and the same labeled ops: Read(a) and Write(a, v) on hits, Fill(a) when a is absent and |cache| < CAP, and Evict(a) with the victim named in the label. Both use a ghost `Enabled(keys, op)` and ghost functions `Next`/`Out`. The write-back machine `WB(mem, cache: map<Addr, Line(v, dirty)>)` sets the line dirty on Write and writes back on Evict only if dirty. The write-through machine `WT(mem, cache: map<Addr,int>)` updates cache and mem on every Write. The frozen `View(s)` is WB mem overlaid with dirty lines. The learner writes `ghost predicate Rel(s: WB, t: WT)` and proves the frozen lemmas. InitRel: equal full memories and empty caches are related. Sim: if Rel(s, t) and op is enabled on s.cache.Keys, then op is enabled on t.cache.Keys, Rel(NextWB(s, op), NextWT(t, op)) holds, and OutWB(s, op) == OutWT(t, op) (same hits, same values read). RelView: Rel(s, t) implies View(s) == t.mem. The learner also writes `method FlushAll(s) returns (s')`, a loop that writes back every dirty line. It ensures the same keys and line values, no dirty line, and `s'.mem == View(s)`.
- **Constructs:** simulation relation between two concrete machines, refinement via abstraction function, loop over a shrinking set with compiled `:|`, map extensionality
- **Notes:** Reshaped from the draft's 'write-back cache refines memory', which duplicated topic 13 M113 (buffer pool eviction writes back, View preserved). Reviewer probe r9c_wbwt.dfy: Sim and RelView are automatic once Rel has its 5 conjuncts (same keys; equal line values; clean WB lines equal WB mem; uncached addresses agree; WT cache equals WT mem). Without the last conjunct they fail. Rel = true fails Sim's output equality and Rel = false fails InitRel. FlushAll (r9e_flush.dfy) needs the invariant `todo == set a | a in s'.cache && s'.cache[a].dirty` and a post-loop forall statement. TRAP: forgetting that WT keeps its cache equal to its memory.

#### M198 · Non-blocking cache MSHRs

`mshr_merge` · medium · 12-18 min

- **Spec:** Backing memory `mem: map<int,int>` (line to data) is read-only, and there are 4 MSHRs (miss status holding registers). The state has `mshr: map<int, seq<int>>` (line to waiting request ids), `memQ: set<int>` (lines requested from memory) and `resp: map<int,int>` (answered ids). The learner writes `Valid` and the bodies of `Miss(s, id, line) returns (s', accepted: bool)` and `FillReturn(s, line) returns (s')`. Miss requires a fresh id (not in resp and not waiting). It merges into an existing entry (a secondary miss, accepted), or allocates an entry and adds exactly that line to memQ (accepted), or stalls when all 4 are busy (not accepted, state unchanged). FillReturn requires `line in memQ`, answers every merged id with `mem[line]` and frees the entry. Proved: `memQ == mshr.Keys` (no duplicate fetch); `|mshr| <= 4`; each id waits in at most one entry and is never both waiting and answered; every response equals mem of its line (a ghost `lineOf` map records each id's line); a secondary miss leaves memQ unchanged; and `accepted == false` only when |mshr| == 4 and line is not in mshr.
- **Constructs:** data invariant over nested map/seq, map key removal, set equality, quantified uniqueness across entries
- **Notes:** The 'stall only when full' clause rules out a Miss that always stalls. Memory may return lines in any order (memQ is a set, not FIFO). There is no timing.

#### M199 · Tree-PLRU, 4 ways

`tree_plru_four_way` · medium · 6-10 min

- **Spec:** The state is `P(b0, b1, b2: bool)` with `Way = w: int | 0 <= w < 4`. The frozen `Victim(p)` follows the bits: b0 false means the victim is in {0,1}, b1 false means way 0 (else 1), and b2 false means way 2 (else 3). The learner writes `function Access(p, w)`, which points the two bits on w's path away from w and leaves the off-path bit unchanged. The learner proves these frozen lemmas: AccessLocal (the off-path bit is unchanged); four sweep tests (for example, after accessing 0, 1, 2, 3 from any p the victim is 0); `ProtectsLastTwo` (the victim after accessing a then b is neither a nor b); `EveryWayEvictable` (for every p and w there are a, b with `Victim(Access(Access(p, a), b)) == w`); and `NotLRU` (some p and distinct a, b, c give victim a after a, b, c, although a is the least recently used of the three).
- **Constructs:** datatype update in a function, existential witnesses (one built from w, one concrete counterexample)
- **Notes:** Low end of medium, kept because the witness lemmas need non-empty bodies. Draft probe p2: ProtectsLastTwo and the sweeps are automatic once Access is right. Reviewer r11_plru.dfy: EveryWayEvictable with an empty body fails, and the witness a = sibling of w, b = a way in the other half verifies with one assert. If testers finish in under 5 min, move it to easy. The general height-h theorem is the hard tree_plru_height_h.

#### M200 · CLOCK eviction

`clock_second_chance` · medium · 15-20 min

- **Spec:** There are 8 frames (`const N := 8`), reference bits `ref: array<bool>` (Length N) and a hand `0 <= hand < N`; the frozen `Fwd(h, d) = (h + d) % N`. The learner writes `method Evict(ref, hand) returns (victim: int, ghost d: int)` (modifies ref), which sweeps from the hand, clearing set bits, until it meets a clear bit. Ensures: `0 <= d <= N` and `victim == Fwd(hand, d % N)`. Every frame at offset `e < d` had its bit set and now has it clear. Every frame at offset `d <= e < N` keeps its old bit. If `d < N`, the victim's bit was clear on entry. If `d == N` (every bit was set), all bits are now clear and victim == hand.
- **Constructs:** array `modifies` + `old`, modular index, loop invariants with a frame condition, `decreases`, ghost out-parameter assigned from a compiled counter
- **Notes:** Draft probe p10 proved this spec with 4 invariants plus `assert i == Fwd(hand, (i - hand) % N)` at d == N. TRAP: a ghost loop counter cannot index the array, so use a compiled k and set `d := k` at the end (reviewer r4_choose.dfy confirms this pattern). The frame clause rules out clearing all bits.

#### M201 · LRU cache: map plus recency list

`lru_map_and_list` · medium · 15-20 min

- **Spec:** `CAP := 4`. The state is `LRU(data: map<int,int>, order: seq<int>)`, most recent first. The frozen `Valid` says order is duplicate-free, its element set equals data.Keys and `|order| <= CAP`. The frozen spec function `Without(s, k)` is s with k removed. The learner writes `Get(c, k) returns (c', r: Option<int>)` and `Put(c, k, v) returns (c', ghost evicted: Option<int>)`. On a Get hit, `r == Some(data[k])`, data is unchanged and `order' == [k] + Without(order, k)`; a miss returns None and leaves c unchanged. After Put, `data'[k] == v`, order' is k followed by the other surviving keys in their old relative order, and surviving keys keep their values. Eviction happens exactly when k was absent and |order| == CAP, and then the evicted key is the old last element (least recently used) and is absent from data'. Valid is preserved.
- **Constructs:** seq removal with distinctness/element-set lemmas, map removal, multiple returns with a ghost out-parameter
- **Notes:** Uses int keys. This checks the data structure's own consistency. The declarative 'most recent CAP keys' claim is the hard lru_refines_most_recent_k. It is distinct from topic 13's buffer pool, which picks the LRU victim by lastUse stamps over frames with pins, not by a recency list.

#### M202 · Look-aside cache with leases

`lease_guarded_fill` · medium · 10-15 min

- **Spec:** The frozen machine is `S(db, ver: map<int,nat>, cache: map<int,int>, pend: map<int, Pend(k, v, tok)>)`. Write(k, v) updates db, bumps ver[k] and deletes cache[k]. MissRead(r, k) records reader r's pending fill `Pend(k, db[k], ver[k])`. Fill(r) installs the pending value only if `tok == ver[k]`, then drops the pending entry. Hit(k) returns cache[k]. The learner writes `Inv` and proves that Init implies Inv, that every step preserves Inv, and that every Hit returns `db[k]`. In the frozen variant `StepNoLease`, Fill installs unconditionally. For it the learner proves `NoLeaseIsStale`: from an initial state, 3 steps (MissRead, Write, Fill) reach a cache entry that differs from db, with explicit witness states.
- **Constructs:** inductive invariant over in-flight operations (token == version implies value current), split read/fill steps to expose the race, witness execution
- **Notes:** This is memcache's lease idea (delete-on-write and the fill race) reduced to version tokens. Draft probe p6: the invariant `cache agrees with db && (tok == ver[k] ==> v == db[k])` makes preservation automatic, and the witness needs explicit states plus one `assert StepNoLease(...)` per step. Inv = true fails (p6_true).

#### M203 · Consistent hashing: a join moves only the new arc

`consistent_hash_join_arc` · medium · 15-20 min

- **Spec:** The ring has `R := 64` positions with `Pos = p: int | 0 <= p < R`. Frozen definitions: the clockwise distance `Dist(h, n) = if n >= h then n - h else n - h + R`; `IsOwner(S, h, n)` (n in S and n minimizes Dist(h, ·) over S, the first node clockwise); and `InArc(lo, m, h) = 0 < Dist(lo, h) <= Dist(lo, m)` (h is on the arc (lo, m]). The learner implements two methods for a nonempty, strictly increasing `nodes: seq<Pos>`. `Lookup(nodes, h) returns (n)` wraps around to nodes[0] and ensures `IsOwner(Elems(nodes), h, n)`. `Join(nodes, m) returns (nodes', lo)` requires m not in nodes and ensures: nodes' is strictly increasing with `Elems(nodes') == Elems(nodes) + {m}`; `lo in Elems(nodes)`; and for all h, a, b with `IsOwner(Elems(nodes), h, a)` and `IsOwner(Elems(nodes'), h, b)`, `(b == m <==> InArc(lo, m, h)) && (b != m ==> b == a)`. So lo must be m's ring predecessor, and exactly the keys on (lo, m] move, all of them to m.
- **Constructs:** sorted insertion into a seq with an element-set proof, predecessor with wraparound, quantified movement postcondition discharged by a lemma in a forall statement
- **Notes:** Reshaped: the draft's Lookup plus movement lemmas were all automatic. Reviewer r7_ring.dfy shows Lookup verifies with a natural invariant, so it is only the warm-up part now. Reviewer r8d/r8e_arc.dfy: with the case-split Dist, the arc lemma proves itself once the predecessor property `forall n :: n in S ==> Dist(n, m) >= Dist(lo, m)` holds. The work is the sorted insert (Elems forall with a case split on j < i) and proving lo is the predecessor from Incr. With `(n - h) % R`, the arc lemma runs out of resources (r8c), so the spec freezes the case-split Dist. Keys arrive as positions (the hash is abstract). The probabilistic load balance is Lean topic 21 (its M301 proves the abstract join lemma in Lean).

#### M204 · ASID-tagged TLB

`asid_tlb_array` · medium · 15-20 min

- **Spec:** The TLB is `tlb: array<Entry>` of length 8 with `Entry(valid: bool, asid: int, vpn: int, pfn: int)`, and the ghost page tables are `pt: map<int, map<int,int>>` (ASID to VPN to PFN). The frozen `Valid(tlb, pt)` says every valid entry agrees with pt (its asid in pt, its vpn in pt[asid], pfn equal) and no two valid entries share an (asid, vpn) pair. The learner writes three methods. `Lookup(tlb, asid, vpn) returns (hit, pfn)`: a hit returns pt[asid][vpn], and a miss means no valid entry matches (asid, vpn). `InvalidatePage(tlb, ghost pt, ghost pt', asid, vpn)` (modifies tlb): given that pt' differs from pt only at (asid, vpn), as in an unmap or remap, it ensures Valid(tlb, pt'), invalidates exactly the matching valid entries, and leaves every other entry unchanged. `RecycleAsid(tlb, ghost pt, asid)` (modifies tlb): it invalidates exactly the entries of that ASID so that `Valid(tlb, pt[asid := map[]])` holds.
- **Constructs:** array of datatypes with `modifies`/`old`, loop invariants with per-entry frame conditions, ghost parameters for the before/after page table
- **Notes:** Single core. The frame clauses (only matching entries change) rule out flushing the whole TLB. The domain point for the card: entries are tagged, so a context switch needs no flush and only ASID reuse does. Multi-core coherence is the hard tlb_shootdown_three_cores.

#### M205 · Single-bank DRAM timing

`dram_bank_timing` · medium · 15-20 min

- **Spec:** One bank takes commands ACT(row), RD and PRE under the frozen subset tRCD = 4, tRAS = 8 and tRP = 4, at most one command per cycle. The frozen `Legal(trace: seq<Issued(t, cmd)>)` has three parts: strictly increasing t; state legality through the frozen open-row replay `OpenAfter` (ACT only when closed, RD and PRE only when open); and pairwise constraints over all i < j (ACT then RD at least tRCD apart, ACT then PRE at least tRAS, PRE then ACT at least tRP). Controller registers are `Ctl(open: Option<int>, lastAct, lastPre, lastCmd: int)` plus a ghost trace. The learner writes `Valid` (the registers summarize the trace) and `Issue(c, cmd) returns (c', t)`. Issue requires Valid and a state-legal cmd, and ensures `c'.trace == c.trace + [Issued(t, cmd)]`, `Legal(c'.trace)`, `Valid(c')`, and that no u with `c.lastCmd < u < t` makes `c.trace + [Issued(u, cmd)]` legal.
- **Constructs:** ghost trace, summary-register invariant ('latest ACT/PRE time in the trace'), pairwise-from-latest via monotone time, optimality
- **Notes:** Builds on earliest_activate. The constraints are pairwise over all i < j (the JEDEC-table reading), not adjacent, so the proof must use monotone time to reduce to the latest ACT/PRE. Initial registers need a convention for 'no ACT yet' (e.g. Option or a trace-empty case), and the frozen Init fixes it.

#### M206 · tRRD and tFAW

`four_activate_window` · medium · 15-20 min

- **Spec:** A rank-level ACT scheduler uses the frozen tRRD = 2 and tFAW = 10. The ghost `acts: seq<nat>` holds the ACT issue times, and the compiled register `last4: seq<nat>` holds up to four of the most recent. The frozen spec `ActsOK(acts)` requires consecutive gaps of at least tRRD, plus `forall i :: 0 <= i && i + 4 < |acts| ==> acts[i+4] - acts[i] >= tFAW` (index form of 'at most 4 ACTs in any tFAW window'). The learner writes `Valid` (ActsOK(acts) and last4 is the suffix of acts of length min(4, |acts|)) and `Activate(s, req) returns (s', t)`, which issues at the earliest `t >= req` that keeps ActsOK when appended. Ensures: `s'.acts == s.acts + [t]`, Valid(s'), and `forall u :: req <= u < t ==> !ActsOK(s.acts + [u])`.
- **Constructs:** sliding-window (bounded history) invariant as a seq suffix, append-characterization lemma, max of several constraints, optimality
- **Notes:** Reviewer probes: the natural body and Valid run out of resources (r5_faw). They verify with an AppendOK lemma (ActsOK(acts + [u]) iff the last-gap and fourth-back checks, using two forall statements) plus two slice asserts (r5c_faw, 6 verified). The JEDEC window/counting form is derived from this index form in the hard dram_four_bank_controller.

#### M207 · Open-page command sequences

`open_row_batch` · medium · 15-20 min

- **Spec:** There are 4 banks, with open rows `open: seq<Option<int>>` (length 4). The frozen `Run(open, cmds): Option<(seq<Option<int>>, seq<(int,int)>)>` replays ACT(b,row)/RD(b)/PRE(b). It returns the final open rows and the (bank, row) pairs read by each RD in order, or None if a command is illegal (ACT on an open bank, RD or PRE on a closed one). The learner writes `ServeAll(open, reqs: seq<(int,int)>) returns (cmds)` (banks in range) under the open-page policy: a row hit gets RD, a closed bank gets ACT, RD, and a conflict gets PRE, ACT, RD. It ensures that Run succeeds, that the read log equals reqs exactly, and that `|cmds| == Cost(open, reqs)`. Cost is the frozen count (1 per hit, 2 per miss, 3 per conflict, tracking open rows), which rules out precharging every time.
- **Constructs:** partial replay function with Option, append lemma `Run(o, a + b)` by induction, loop accumulating a command list
- **Notes:** Draft probe p11: unfolding Run over a 3-command literal needs slice-equality asserts such as `[PRE(b), ACT(b, r), RD(b)][1..] == [ACT(b, r), RD(b)]`, and the card says so. Timing is ignored here, since it belongs to the timing problems.

#### M208 · SECDED memory ECC

`secded_ecc` · medium · 12-18 min, moved here from topic 10

- **Spec:** DRAM-style SECDED (8,4) code in a bv8: bit 0 is overall parity, bits 1..7 are Hamming(7,4) positions (parity at 1, 2, 4; data at 3, 5, 6, 7). Encode(d) for d < 16 is a frozen ghost function; OneHot(e) means e has exactly one bit set. Implement `function Decode(w: bv8): Result` with `datatype Result = Ok(d: bv8) | Uncorrectable`, satisfying frozen lemmas NoError: d < 16 ==> Decode(Encode(d)) == Ok(d); Single: d < 16 && OneHot(e) ==> Decode(Encode(d) ^ e) == Ok(d); and Double: d < 16 && OneHot(e1) && OneHot(e2) && e1 != e2 ==> Decode(Encode(d) ^ e1 ^ e2) == Uncorrectable (double errors are never silently miscorrected).
- **Constructs:** bv8 bit extraction, syndrome computation, quantified error patterns, result datatype
- **Notes:** Probe p27 (5M): a syndrome decoder (s1, s2, s4, overall parity; syndrome != 0 with even overall parity => Uncorrectable) verifies with empty lemma bodies. The work is designing the decoder, so the card must give the bit layout precisely. A learner who re-implements Encode and decodes by nearest codeword also solves it; that is still a correct ECC decoder, so no ban. Distinct from M30 bit tricks: about error models.

#### M291 · Store buffer forwarding

`store_buffer_forwarding` · medium · 12-18 min

- **Spec:** One core with a FIFO store buffer in front of memory. Frozen: `Addr` (0..15), `Full(m)` and N from M197; `datatype W = W(a: Addr, v: int)`; `datatype Core = Core(mem: map<Addr, int>, buf: seq<W>)`, oldest store first; `const CAP: int := 4` (buffer entries here); `ghost predicate Valid(c) { Full(c.mem) && |c.buf| <= CAP }`. `ghost function Apply(m, buf)` (requires and ensures Full) applies the buffer oldest first by peeling the FRONT: `if |buf| == 0 then m else Apply(m[buf[0].a := buf[0].v], buf[1..])`. `ghost function View(c) = Apply(c.mem, c.buf)`. `ghost predicate Youngest(buf, a, i)`: `0 <= i < |buf|`, `buf[i].a == a`, and no j with `i < j < |buf|` has `buf[j].a == a`. Three frozen method contracts, each body a hole; all require `Valid(c)`. (1) `Store(c, a, v) returns (c')` requires `|c.buf| < CAP`; ensures `Valid(c')`, `c'.mem == c.mem`, `c'.buf == c.buf + [W(a, v)]`, `View(c') == View(c)[a := v]`. (2) `Drain(c) returns (c')` requires `|c.buf| > 0`; ensures `Valid(c')`, `c'.mem == c.mem[c.buf[0].a := c.buf[0].v]`, `c'.buf == c.buf[1..]`, `View(c') == View(c)`. (3) `Load(c, a) returns (v: int)` ensures `(exists i :: Youngest(c.buf, a, i) && v == c.buf[i].v) || ((forall i :: 0 <= i < |c.buf| ==> c.buf[i].a != a) && v == c.mem[a])`, and `v == View(c)[a]`. The learner also writes a helper lemma outside the spec, named only by its role in the SKELETON (a younger store on the end of the buffer updates Apply's result at its address).
- **Constructs:** snoc lemma for a fold that peels the front, sequence extensionality asserts, backward-scan loop with early return, loop invariant over the unscanned prefix `buf[..i]`, existential postcondition, ghost view of an executable state [R35]
- **Notes:** Shared row R35. H072 (topic 10) proves forwarding and drain as pure lemmas, with an Apply that peels the YOUNGEST store and a recursive Lookup. Here Apply peels the oldest store, so the difficulty moves: Drain needs no proof (one unfolding), and forwarding needs the snoc lemma. New over H072 are the executable backward scan and the declarative Youngest clause. Apply and View are ghost, so Load cannot return `View(c)[a]`. The outputs of Store and Drain are pinned, so doing nothing, or draining inside Store, fails. Probed (sb.dfy, 12 verified at 5M; stable under `measure-complexity --mutations 8`): helper `ApplySnoc(m, buf, w): Apply(m, buf + [w]) == Apply(m, buf)[w.a := w.v]`, by the recursive call at `buf[1..]` plus `(buf + [w])[1..] == buf[1..] + [w]`. Load keeps `Apply(c.mem, c.buf[..i])[a] == View(c)[a]` and "no store to a from i on", with `c.buf[..i + 1] == c.buf[..i] + [c.buf[i]]` and one ApplySnoc call per pass. The helper with an empty body fails, with and without {:induction false}. Store without the helper call fails its View clause; Load without it fails the View invariant and the View ensures. Load without the two invariants fails. The Youngest clause needs no witness assert. TRAP: scanning from the OLDEST store fails both clauses of Load (probed). No other cores, no fences and no TSO litmus test (H072 and M125 have those).

#### H116 · LRU refines most-recent-k

`lru_refines_most_recent_k` · hard · 75-120 min

- **Spec:** A map plus recency-list LRU with any capacity `cap > 0` carries ghost `trace: seq<int>` (keys touched by Get hits and Puts, in order) and ghost `latest: map<int,int>` (last value Put per key). Frozen spec functions: `LastUse(t, k)` (last index of k in t, with ensures) and `MostRecent(t, cap) = set k | k in t && |Elems(t[LastUse(t, k) + 1..])| < cap`, the keys with fewer than cap distinct keys used after their last use. The learner writes the Get/Put bodies and the representation invariant. The learner proves that after every operation `data.Keys == MostRecent(trace, cap)` and `forall k :: k in data ==> data[k] == latest[k]`, and that a Get miss changes nothing (trace included).
- **Constructs:** two-layer refinement (implementation to recursive Recency(t) to the declarative counting spec), set cardinality of seq elements, index/prefix reasoning, induction on append
- **Milestones:**
  1. Recency(t), defined by Recency([]) == [] and Recency(t + [k]) == [k] + Without(Recency(t), k), is duplicate-free and Elems(Recency(t)) == Elems(t)
  2. Truncation commutes: for duplicate-free R, Top([k] + Without(Top(R, cap), k), cap) == Top([k] + Without(R, k), cap), where Top(s, n) == s[..min(n, |s|)]
  3. For k in t, the keys before k in Recency(t) are exactly Elems(t[LastUse(t, k) + 1..])
  4. A duplicate-free seq s has |Elems(s)| == |s|
- **Notes:** Solution path: the invariant order == Top(Recency(trace), cap) gives the per-step proof by milestone 2. Milestones 3 and 4 turn 'index < cap' into the counting spec, about 6 short inductions. Draft probe p3 verified the spec is well-formed (LastUse needs its ensures for the slice). Use int keys.

#### H117 · Tree-PLRU protects the last h accesses

`tree_plru_height_h` · hard · 60-100 min

- **Spec:** `datatype Tree = Leaf | Node(b: bool, l: Tree, r: Tree)` with the frozen `Complete(t, h)`. Ways are paths `w: seq<bool>` of length h (false = left). The frozen `Access(t, w)` points every bit on w's path away from w, `Victim(t)` follows the bits, and `AccessAll(t, ws)` folds Access left to right. Theorem 1: for every complete t of height h and every ws whose elements have length h with `|ws| <= h`, `Victim(AccessAll(t, ws)) !in ws`. Theorem 2, for height 3: some complete tree and 4 distinct ways ws give `Victim(AccessAll(t, ws)) == ws[0]` (the least recently used is evicted only by accident here; Theorem 2 shows the guarantee stops at h).
- **Constructs:** structural recursion on a bit tree, induction on height generalized over the access list, filter/projection lemma, concrete witness
- **Milestones:**
  1. Access preserves Complete(t, h), and |Victim(t)| == h for complete t
  2. Projection: the left (right) child of AccessAll(t, ws) equals AccessAll(t.l, tails of the ws that go left), and the same for right
  3. If the last access goes right, the left-going sublist is shorter than ws (and symmetrically)
  4. Main induction on h: the victim lies in the subtree away from the last access, and the induction hypothesis applies there to the shorter sublist
- **Notes:** Draft brute force (plru.py) confirms both theorems for h = 1..3. Solution path: induction on h with milestone 2 as the key lemma, about 60 lines. This is the general version of tree_plru_four_way and the 8th hard (the target is 7). Drop it first if the topic must shrink.

#### H118 · Inclusive two-level write-back hierarchy

`inclusive_two_level_writeback` · hard · 60-100 min

- **Spec:** An L1 (capacity 2) and an L2 (capacity 4), both write-back and write-allocate, sit over a full memory on Addr 0..15. Both are `map<Addr, Line(v, dirty)>`, and the hierarchy is inclusive (L1.Keys <= L2.Keys). The frozen `View(s)` gives L1 dirty values over L2 dirty values over mem. The learner writes `Valid` and the bodies of `Read(s, a) returns (s', v)` and `Write(s, a, v) returns (s')`, which make room as needed. An L1 victim is written into its L2 line if dirty. An L2 victim (never a) back-invalidates its L1 copy, merging a dirty L1 value, and is written back to mem if dirty. Proved: Valid (capacities and inclusion) is preserved, `v == View(s)[a]`, `View(s') == View(s)` for Read and `View(s') == View(s)[a := v]` for Write, and after either operation a is in L1.
- **Constructs:** composed abstraction functions, inclusion invariant, back-invalidation, stutter lemmas for internal evictions, `:|` victim choice
- **Milestones:**
  1. Valid as a conjunction: capacities, inclusion, every clean L1 line equals its L2 line's value, every clean L2 line equals mem
  2. EvictL1(s, x) preserves Valid and View
  3. EvictL2(s, x) with back-invalidation preserves Valid and View
  4. FillL2 then FillL1 on a miss preserves Valid and View and installs View(s)[a]
- **Notes:** The 'a is in L1 afterwards' clause rules out a Read/Write that bypasses the caches. Single-level automation (reviewer r9c_wbwt.dfy) shows that the stutter-lemma style is automatic once the invariant is right. The work here is the back-invalidation merge, the extra invariant layer, and choosing an L2 victim distinct from a. Solution path: prove the three eviction/fill lemmas, then Read/Write are case splits that call them. Distinct from topic 13's single-level buffer pool.

#### H119 · Invalidation protocol over FIFO channels

`kv_invalidation_fifo` · hard · 75-120 min

- **Spec:** One key, 3 clients. The server holds `val` (committed value), `holders: set<int>` and `pend: Option<PW(v, waiting: set<int>)>`. Each client has `cache[c]: Option<int>` and an outstanding-request flag. Channels: server-to-client `toC: seq<seq<SMsg>>` with SMsg = Reply(v) or Inv, per-client FIFO and reliable; client-to-server `toS: set<CMsg>` with FillReq(c) or Ack(c), unordered. The frozen steps are: client miss (sends FillReq, sets the flag); server fill, only when no write is pending (adds c to holders, appends Reply(val)); client receive Reply (installs it, clears the flag); client receive Inv (drops the cache entry and sends Ack); silent client evict; server write, only when no write is pending (starts pend with waiting = holders, appends Inv to each holder via a seq comprehension, clears holders); server receive Ack (removes c from waiting); and server commit when waiting == {} (sets val := v, pend := None). The learner writes Inv and proves that Init implies Inv, that each step preserves it, and that every cache hit returns val.
- **Constructs:** multi-party protocol invariant over message channels, position facts in FIFO seqs (Inv is last), seq comprehension broadcast, set-of-messages reasoning
- **Milestones:**
  1. Every Reply(v) in toC[c] has v == val, and c is in holders or (c in waiting and Inv is the last message of toC[c])
  2. Inv occurs at most once in toC[c], only as its last element, only while c is in waiting, and never together with Ack(c) in toS
  3. c in waiting implies exactly one of: Inv queued to c, or Ack(c) in toS; and while pend is Some, holders == {}
  4. cache[c] == Some(x) implies x == val and (c in holders or Inv is queued to c)
- **Notes:** Draft probe p11b verified the broadcast `seq(NC, i requires 0 <= i < NC => ...)`. Use the literal `{0, 1, 2}` (comprehension trigger warning, reviewer r1). Safety needs server-to-client FIFO: a Reply overtaken by its Inv installs a stale value. A witness for that is an optional extension. This is a look-aside KV invalidation (memcache/TAO style), not a hardware MSI directory, which belongs to topic 10. Solution path: 4 invariant groups, then a case split per step with a forall statement over clients.

#### H120 · TLB shootdown on three cores

`tlb_shootdown_three_cores` · hard · 60-100 min

- **Spec:** 3 cores share a page table `pt: map<int,int>` (VPN to PFN) and a free-frame set `free`, and each core has `tlb[c]: map<int,int>` and at most one in-flight walk `walk[c]: Option<(int,int)>`. A page walk is two steps: WalkStart(c, v), with v in pt and no walk in flight, records `(v, pt[v])`, and WalkFinish(c) installs it in tlb[c]. Shootdowns run one at a time through `sd: Option<Shoot(v, p, pending: set<int>)>`. StartUnmap(c0, v) requires no shootdown, v in pt and no in-flight walk on c0. It removes v from pt, flushes v from the initiator's TLB and marks the other two cores pending (`{0, 1, 2} - {c0}`). Ack(c), the IPI handler, is allowed only when c is pending and has no in-flight walk (interrupts at instruction boundaries), and flushes v from tlb[c]. Finish adds p to free when no core is pending. Map(v, p) needs v not in pt and p in free, and takes p from free. Drop(c, v) is a silent TLB eviction. The learner writes Inv and proves Init implies Inv, preservation, and Safety: no TLB entry and no in-flight walk maps to a free frame, and every TLB entry is current (equals pt) or is (sd.v, sd.p) on a core still pending.
- **Constructs:** IronFleet-style invariant over per-core state, injectivity invariant, disjunctive 'current or pending-stale' entries, forall statements over cores
- **Milestones:**
  1. pt is injective and its range is disjoint from free
  2. During a shootdown, its frame p is not free and not in pt's range, the initiator is not pending, and pending is a subset of {0, 1, 2}
  3. Every TLB entry and every in-flight walk is current, or is (sd.v, sd.p) on a pending core
  4. Inv implies Safety (a forall statement with a case split on the disjunction)
- **Notes:** Draft probe p7_tlb3 verified the version without walks. pt injectivity was the non-obvious conjunct (StartUnmap fails without it), and InvSafe needed a forall statement. Reviewer fix: StartUnmap now also requires no in-flight walk on the initiator. Otherwise a walk started on c0 before the unmap installs (v, p) after the initiator's flush, c0 is never pending, and Finish frees p: a real violation. The two-step walk plus both guards is what makes this hard. Without the Ack guard, the buggy variant fails (optional witness). Lean topic 25 has a 2-CPU single-step version (M341), so this one's distinct content is the walk race.

#### H121 · Four-bank DRAM controller timing

`dram_four_bank_controller` · hard · 90-120 min

- **Spec:** 4 banks run under the frozen subset tRCD = 4, tRAS = 8, tRP = 4, tRRD = 2 and tFAW = 10, one command per cycle, with ghost `trace: seq<Issued(t, cmd)>`. The frozen `Legal(trace)` requires: strictly increasing t; state legality via the open-row replay; same-bank pairwise constraints ACT to RD at least tRCD, ACT to PRE at least tRAS, PRE to ACT at least tRP; any-bank ACT to ACT at least tRRD; and the JEDEC window form `forall w :: |ActsIn(trace, w)| <= 4`, where `ActsIn(trace, w)` is the set of ACT indices with `w <= t < w + tFAW`. The learner writes the controller registers' `Valid` and `Issue(s, cmd) returns (s', t)`. Issue requires cmd to be state-legal, issues at the earliest legal cycle after the last command, and ensures Legal of the extended trace, Valid, and optimality (no earlier u after the last command is legal).
- **Constructs:** per-bank summary registers, monotone-time pairwise lemma, sliding window of last 4 ACTs, set cardinality (min index, subset cardinality by induction)
- **Milestones:**
  1. Per-bank registers equal the latest ACT/PRE time to that bank in the trace, and lastCmd is the last issue time
  2. Latest-only checks plus strictly increasing times imply the pairwise same-bank and tRRD constraints
  3. The last-four-ACT register is the suffix of the ACT times, so the index form acts[i+4] - acts[i] >= tFAW holds
  4. Index form implies the window form |ActsIn(trace, w)| <= 4 (via the minimum index lo and ActsIn <= {lo, .., lo+3})
- **Notes:** Capstone: milestones 1 to 3 lift dram_bank_timing and four_activate_window to 4 banks and an interleaved trace. The new content is the cross-bank composition and the window-form cardinality proof. Subset cardinality is NOT automatic (reviewer r3: prove it by induction with `var x :| x in A; SubCard(A - {x}, B - {x})`), while literal set cardinality is. Draft p8b's window lemma took about 25 lines. Solution path: milestones 1 to 3 give the step proof, and milestone 4 is a standalone lemma.

#### H122 · Refresh within the retention window

`refresh_with_postponement` · hard · 45-90 min

- **Spec:** 8 rows run under the frozen tREFI = 8 and MaxOwed = 3 (the JEDEC 'postpone' subset). The state is `R(now, ptr, owed, lastRef: seq<int>)`, starting with every row refreshed at cycle 0 (now = 0, ptr = 0, owed = 0). Tick advances now by one and adds one owed REF when now + 1 is a multiple of tREFI. It is not enabled if owed would exceed MaxOwed. REF requires owed > 0, sets lastRef[ptr] := now, advances ptr round-robin and decrements owed. The learner writes Inv and proves that it holds initially and is inductive, and that it implies `forall r :: 0 <= r < 8 ==> now - lastRef[r] < (8 + 3) * 8` (88 cycles, the frozen retention window).
- **Constructs:** counter arithmetic invariant with `/` and `%` by consts, derived ghost count of issued REFs (now / tREFI - owed), round-robin index reasoning, witness index in a lemma
- **Milestones:**
  1. With Issued(s) == now / tREFI - owed: ptr == Issued(s) % 8 and 0 <= owed <= MaxOwed
  2. For every REF index i with Issued - 8 <= i < Issued and i >= 0: lastRef[i % 8] >= (i + 1) * tREFI (REF i needs now / tREFI >= i + 1)
  3. Bound lemma: from milestones 1 and 2 and now / tREFI <= Issued + MaxOwed, conclude now - lastRef[r] < (8 + 3) * tREFI, using the index i := Issued - 8 + (r - ptr) % 8 (rows never refreshed use lastRef = 0 and Issued < 8)
- **Notes:** Draft brute force (sim.py) shows the bound (N + MaxOwed) * tREFI is tight (max age = bound - 1). Draft probe p12 verified the bound lemma with the witness index. Safety only: the Tick guard forces a refresh. Solution path: the 3 milestones, then per-step preservation, mostly automatic with const parameters.

#### H123 · FR-FCFS with a starvation cap

`fr_fcfs_starvation_cap` · hard · 60-100 min

- **Spec:** A single bank has `openRow` and a queue of at most Q = 4 requests `Req(id, row, arrival)` in arrival order. Arrive(r) appends with arrival = now when |q| < Q. Cycle runs when the queue is nonempty: it serves q[0] if `now - q[0].arrival >= CAP` (CAP = 6), else the oldest request with row == openRow, else q[0]. openRow becomes the served row, the served request is removed, and now increments. The learner writes Inv and proves that it holds initially and is inductive, and that every queued request satisfies `now - arrival <= CAP + Q - 1`, so no request waits more than 9 cycles. The GOAL states that the bound holds but is not tight (the worst served age is CAP + Q - 2).
- **Constructs:** strengthened inductive invariant indexed by queue position, seq removal with index shift, policy case analysis, bounded-response as a safety invariant
- **Milestones:**
  1. The queue is sorted by arrival, every arrival <= now, and |q| <= Q
  2. Removing index j: (q[..j] + q[j+1..])[k] is q[k] for k < j and q[k+1] for k >= j
  3. Strengthening: now - q[k].arrival <= CAP + Q - 1 - k for every k (the plain bound is not inductive)
  4. If the forced case does not fire, every queued age is < CAP
- **Notes:** Draft sim.py checked the strengthened invariant in every reachable state for CAP, Q in 1..4. DRAM timing is abstracted away (one service per cycle), and the GOAL names that simplification. Time passes only through Cycle, so an empty queue makes no progress and the claim stays a safety property.

#### H162 · LRU inclusion: one more frame never misses more

`lru_inclusion_property` · hard · 45-75 min

- **Spec:** Paging with k frames; pages are ints and a state is the recency list `s: seq<int>`, most recent first. Frozen: `NoDup(s)` and `Without(s, x)` as in M201, `Top(s, n)` (the first n entries, or all of s if shorter) as in H116. `function Step(s, x, k: nat): seq<int>` is LRU as the hardware does it: a hit gives `[x] + Without(s, x)`; a miss with `|s| < k` gives `[x] + s`; a miss on a full list drops the last (least recently used) page, `[x] + Top(s, k - 1)`, or `[]` when k == 0. `Run(t, k, s)` is the state after trace t from s, and `Misses(t, k, s)` counts the requests of t that are not resident when they arrive; both peel `t[0]` and continue from the stepped state. Holes: (1) `lemma Inclusion(t: seq<int>, k: nat) ensures Run(t, k, []) == Top(Run(t, k + 1, []), k)` (Mattson's inclusion property: LRU is a stack algorithm). (2) `lemma MoreFramesNeverMissMore(t: seq<int>, k: nat) ensures Misses(t, k + 1, []) <= Misses(t, k, [])` (no Belady anomaly). (3) The contrast: with the frozen `FifoStep(s, x, k) = if x in s then s else Top([x] + s, k)` and `FifoRun`, `lemma FifoIsNotAStack() returns (t: seq<int>, k: nat, x: int) ensures x in FifoRun(t, k, []) && x !in FifoRun(t, k + 1, [])` (with one frame more, FIFO can lose a page that it held). Outside the spec, `ghost predicate Rel(small, big, k)` is a hole (`true // TODO`), and the milestones are stated over it.
- **Constructs:** simulation relation between two runs of one machine with different capacities, induction on the trace generalized over both start states, NoDup and slice reasoning, snoc lemma, one lemma carrying both the state and the counting claim, counterexample by a run written out step by step [R39]
- **Milestones:**
  1. WithoutFacts (M201's helper), for NoDup(s): Without(s, x) has no duplicates, holds exactly the other pages, equals s when x is not in s, and is one shorter when it is
  2. WithoutSnoc: `Without(s + [y], x) == Without(s, x) + (if y == x then [] else [y])`
  3. StepRel: the learner's `Rel(small, big, k)` is kept when small steps with k frames and big with k + 1 on the same request
  4. RunRel: from any related pair, induction on t gives both `Run(t, k, small) == Top(Run(t, k + 1, big), k)` and `Misses(t, k + 1, big) <= Misses(t, k, small)`
- **Notes:** Shared row R39. The statements start from [], but the induction reaches non-empty states, so finding Rel and generalizing is the lesson. The solution's Rel is `NoDup(big) && |big| <= k + 1 && small == Top(big, k)`; the SKELETON gives the three roles in words, never the formulas, and H3 gives them. Each conjunct matters: Rel left `true`, or without NoDup, or without the length bound, fails (probed). Differs from H116, which relates one LRU cache to a declarative spec: here two caches run side by side and misses are counted. H116's TopCommutes is a close relative of milestone 3, but Step here is a hit / room / full case split and big is at most one page longer than small, so the one-element snoc lemma replaces the general split of Without. Probed end to end (lru4e.dfy, 21 verified at 5M and at 10M; stable under `measure-complexity --mutations 8`). StepRel is WithoutFacts at big and at small, and, when |big| == k + 1, the assert `big == big[..k] + [big[k]]` and WithoutSnoc there; removing the assert, the snoc call or either WithoutFacts call fails. RunRel is StepRel plus the recursive call; `decreases |t|` is optional, because t is the first parameter. The two main lemmas are one call to RunRel at [], []. They fail with empty bodies with and without {:induction false}, so they do not need the attribute. Milestones 1, 2 and 4 keep it, as in M201 and H116, although their empty bodies fail without it too. FIFO witness (an addition to the row, as the topic's rule for 'X is not Y' facts asks): t = [1, 2, 3, 1, 4], k = 2, x = 1 (2 frames end at [4, 1], 3 frames at [4, 3, 2]). The witness alone fails; a helper that takes one FIFO step, called 5 times per run, verifies. This shows that inclusion fails for FIFO, not that it misses more. The miss-count anomaly is only mentioned in the GOAL: an exhaustive search over the joint cache states finds none for 2 vs 3 frames in up to 400 requests, and for 3 vs 4 frames the shortest trace has 12 requests. TRAP: do not start the induction at [].

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| map key removal `m - {k}`, map update, map comprehension, automatic map extensionality | yes | Draft probe p1_features.dfy: `dirty' := dirty - {a}; mem' := mem[a := dirty[a]]` proves `Overlay(mem', dirty') == Overlay(mem, dirty)` with no asserts (21 verified, 0 errors). |
| datatype update syntax `b.(open := Some(row), lastAct := now)` | yes | Draft probe p1_features.dfy, method Act verified. |
| top-level `const` and subset types bounded by a const (`type Addr = a: int \| 0 <= a < N`) | yes | Reviewer probes r9c_wbwt.dfy, r10_sb.dfy and r8d_arc.dfy use `const N: int := 16; type Addr = a: int \| 0 <= a < N` and `type Pos = p: int \| 0 <= p < R`. All verified. |
| set comprehension over cores `set x: Core \| x != c` in a ghost function | **no** | Reviewer r1_trigger.dfy: 'Warning: Could not find a trigger for this quantifier' (a warning, so it fails). r1b_trigger.dfy: `set x: Core \| 0 <= x < NC && x != c` gives the same warning. The literal `{0, 1, 2} - {c}` gives none. |
| `(==)` on type parameters of ghost generic functions | **no** | Reviewer r2_eqeq.dfy: 'Warning: type parameter K of ghost function LastUse is declared (==), which is unnecessary'. r2b_eqeq.dfy: a ghost `LastUse<K>` without (==) and a compiled `CLastUse<K(==)>` both verify with no warning (2 verified). |
| subset cardinality `A <= B ==> \|A\| <= \|B\|` | **no** | Reviewer r3_subcard.dfy with an empty body: 1 error, so it is not automatic. r3b_subcard.dfy, `if A != {} { var x :\| x in A; SubCard(A - {x}, B - {x}); }`: 1 verified. Put this helper on the card for the tFAW window milestone. |
| compiled `:\|` over map keys plus map cardinality after removal; ghost out-parameter assigned from a compiled counter | yes | Reviewer r4_choose.dfy: `x :\| x in cache; c' := cache - {x};` ensures `\|c'\| == \|cache\| - 1`, and `ghost d` set from a compiled loop counter `d := k` (2 verified, 0 errors). |
| write-back simulates write-through: relation lemmas automatic once Rel is right | yes | Reviewer r9c_wbwt.dfy: Sim (enabledness, Rel preserved, equal outputs) and RelView (View(s) == t.mem) verify with empty bodies given the 5-conjunct Rel (same keys, equal line values, clean lines equal WB mem, uncached addresses agree, WT cache equals WT mem): 11 verified. r9_wbwt.dfy without the WT conjunct: 2 errors. So the work is finding Rel. |
| FlushAll loop over dirty keys with `set a \| a in cache && cache[a].dirty` and `:\|` | yes | Reviewer r9e_flush.dfy: 13 verified. It needs a post-loop `forall a \| a in s'.cache ensures !s'.cache[a].dirty { if s'.cache[a].dirty { assert a in todo; } }`. Without it (r9d_flush.dfy) there is 1 error. |
| store-buffer Apply by last-element recursion: backward Load loop and DrainOldest induction | yes | Reviewer r10_sb.dfy: 7 verified. Load needs `assert buf[..i] == buf` on entry and `assert buf[..i][..i-1] == buf[..i-1]` in the body. DrainOldest is a direct induction on `buf[..\|buf\|-1]` with `assert buf[1..][..\|buf[1..]\|-1] == b[1..]`. No generalization lemma is needed (the draft's note was wrong). |
| tFAW sliding-window register (last4 suffix of acts) with optimality | yes | Reviewer r5_faw.dfy with natural body and Valid: 'Verification out of resource (Activate)'. r5c_faw.dfy: verified (6) after an AppendOK lemma (ActsOK(acts + [u]) iff the two last-element checks, via two forall statements) plus slice asserts `s.last4[0] == s.acts[n-4]` and `l == a[\|a\| - \|l\|..]`. An honest medium. |
| earliest legal ACT (max of constraints plus optimality) is automatic | yes | Reviewer r6_early.dfy: a natural body of two `if t < ... { t := ...; }` verifies with no hints (4 verified). Fits easy. |
| consistent-hash Lookup with wraparound, `(n - h) % R`, R = 64 | yes | Reviewer r7_ring.dfy: a linear scan with invariant `forall j :: 0 <= j < i ==> nodes[j] < h` and fallback `nodes[0]` proves `IsOwner(Elems(nodes), h, n)` automatically (5 verified). Lookup alone is easy-level, which is why the medium was reshaped to Join plus the arc. |
| consistent-hash Join: sorted insert, predecessor lo, owner changes exactly on the arc (lo, m] | yes | Reviewer r8c_arc.dfy with `%` Dist: Join verifies but ArcMove is 'out of resource'. r8d_arc.dfy and r8e_arc.dfy with `Dist(h, n) = if n >= h then n - h else n - h + R`: ArcMove verifies with an EMPTY body, and Join (needing an Elems forall and a predecessor forall) verifies: 5 verified, 0 errors. |
| tree-PLRU 4-way: protection automatic, witness lemmas not | yes | Draft p2_plru.dfy: ProtectsLast and ProtectsTwo verify with empty bodies. Reviewer r11_plru.dfy: EveryWayEvictable with an empty body gives 1 error. r11b_plru.dfy with `a := sibling of w, b := a way in the other half` and one assert: 4 verified. |
| existential witness lemma needs explicit witnesses | yes | Draft p6_lease.dfy: NoLeaseStale proved with explicit `var s0 := S(...)` states plus one `assert StepNL(...)` per step. With an empty body the postcondition fails. |
| look-aside cache with lease tokens: inductive invariant | yes | Draft p6_inv.dfy: 9 verified. p6_true.dfy (Inv = true): 2 errors. |
| TLB shootdown machine on 3 cores with seq of maps `tlb[c := tlb[c] - {v}]` | yes | Draft p7_tlb3.dfy: 6 verified, after adding pt injectivity to Inv and a `forall c, v \| ... ensures ...` statement in InvSafe. The walk steps were not probed (see notes). |
| LRU declarative spec well-formed (LastUse with ensures, MostRecent by distinct-key count) | yes | Draft p3_lru_spec.dfy after removing (==): 4 verified, 0 errors. |
| tFAW window form from index form (Min of a set, literal set card) | yes | Draft p8b_card.dfy: Window lemma verified (6 verified) in about 25 lines with recursive Min, a forall statement and SubCard. Reviewer r3b_subcard.dfy confirms the SubCard proof. |
| recursive Tree datatype, `Complete(t, h)`, path-indexed Access with `{:induction false}` lemma | yes | Draft p11b_misc.dfy: AccessComplete verified. |
| partial command replay `Run(open, cmds)` over 4 banks | yes | Draft p11b_misc.dfy: unfolding a 3-command literal needs `assert [PRE(2), ACT(2, 7), RD(2)][1..] == [ACT(2, 7), RD(2)];`. Without it (p11_misc.dfy) the postcondition fails. |
| seq comprehension broadcast to per-client FIFOs `seq(NC, i requires 0 <= i < NC => ...)` | yes | Draft p11b_misc.dfy: Bcast verified. |
| refresh bound arithmetic with const N = 8, tREFI = 8, MaxOwed = 3, `/` and `%` by consts | yes | Draft p12_refresh.dfy: the bound lemma with witness index `i := R - N + (r - ptr) % N` verified (4 verified). sim.py: the bound (N+M)*tREFI is tight (max age = bound - 1). |
| FR-FCFS strengthened invariant inductive | yes | Draft sim.py: age(q[k]) <= CAP + Q - 1 - k holds in every reachable state for CAP, Q in 1..4. The worst served age is CAP + Q - 2. |
| address split: div/mod with const geometry, recomposition automatic | yes | Draft p9_easy.dfy: Recompose `Tag(a) * (LINE * SETS) + Index(a) * LINE + Offset(a) == a` verified with an empty body given natural function bodies. |
| class with ghost var, constructor, modifies this; opaque + reveal | yes | Draft p1_features.dfy: class Ctl and UseBig with `reveal Big();` verified. |

**Open questions for the topic pilot:**

- Topic 10 (computer architecture) has no catalog yet (its run failed). It is meant to own direct-mapped cache refinement, MSI/MESI and TSO. When it is drafted, check cache_address_split, store_buffer_forwarding (single-thread only here) and kv_invalidation_fifo (a look-aside KV protocol, not a hardware directory) against it.
- The hard count is 8 against a target of 7. tree_plru_height_h is the most droppable, since its 4-way version stays as a medium. Keep it if a general-instance hard is wanted for the PLRU line.
- tree_plru_four_way (6-10 min) sits at the bottom of the medium band. Re-time it with a tester and move it to easy if it takes under 5 min.
- fr_fcfs_starvation_cap: should the spec state the tight bound CAP + Q - 2 (for Q >= 2)? That needs a different, harder invariant. The proposal keeps CAP + Q - 1 and says in the GOAL that it is not tight.
- Concrete JEDEC numbers (tRCD = 4, tRAS = 8, tRP = 4, tRC = 12, tRRD = 2, tFAW = 10, tREFI = 8) are scaled-down cycle counts chosen for fast verification. Confirm this, or pick ratios closer to real parts (e.g. tFAW about 4-5 x tRRD) at the same small scale.
- Easy warm-ups go flat in dafny/easy/ under the new easy IDs (after the tour, in topic order), while medium/hard go to dafny/medium|hard/17_memory_hierarchy/. Confirm the IDs at integration.

<details><summary>Reviewer's changes to the draft</summary>

- Reshaped write_back_cache into write_back_simulates_write_through. The old version (fully associative write-back cache, View preserved by eviction, Write with victim writeback) duplicated topic 13 M113/H063 (buffer pool eviction writes back dirty pages, View == disk overlaid with frames). The new one is the brief's 'write-back refines write-through': a learner-written simulation relation between two concrete machines (same hits, same values) plus a FlushAll loop. Probed: r9c_wbwt.dfy (Sim and RelView automatic once Rel is right, failing without the WT conjunct) and r9e_flush.dfy (the loop needs an exit forall).
- Reshaped consistent_hash_ring into consistent_hash_join_arc. Reviewer probe r7_ring.dfy showed Lookup verifies with only the natural loop invariant, and the draft's movement lemmas were automatic, so the old medium was easy-level. The new spec asks for Join (sorted insert plus predecessor lo) with the postcondition 'owner changes exactly on (lo, m], and only to m', which is the brief's 'moves only the new arc'. Dist is frozen in case-split form, because with `%` the arc lemma runs out of resources (r8c) while the case-split version is automatic (r8d/r8e).
- tlb_shootdown_three_cores: added the guard 'no in-flight walk on the initiator' to StartUnmap, plus explicit Map/Drop/WalkStart preconditions. Without that guard, a walk started on c0 before the unmap installs a stale entry after the initiator's flush, c0 is never pending, and Finish frees the frame, so Safety would be false.
- store_buffer_forwarding: corrected the note. Reviewer probe r10_sb.dfy shows DrainOldest is a direct induction on the prefix with one slice assert (no generalization lemma), and Load needs two slice asserts. Added a frozen ApplyFull helper and retimed to 12-18 min.
- four_activate_window: confirmed it is a real medium. The natural solution runs out of resources (r5_faw) and verifies with an append-characterization lemma plus slice asserts (r5c_faw). Recorded both in features_checked and notes.
- Added tRC = 12 (= tRAS + tRP) to the frozen JEDEC subset in modeling_rules, since earliest_activate uses it and it was missing from the named subset.
- Modeling rules: corrected the generic-keys rule. Only `(==)` on ghost generics warns; ghost generics without (==) and compiled functions with (==) are fine (r2b). Added the core-set literal rule: even a bounded `set x: Core | 0 <= x < NC && x != c` warns (r1b). Added the case-split ring distance rule.
- mshr_merge: added a stall condition ('not accepted only when full and the line is not tracked') so an always-stall Miss fails, plus a ghost lineOf map so 'response equals mem of its line' is stateable.
- clock_second_chance: made victim == Fwd(hand, d % N) explicit so the d == N case is well-formed. lru_map_and_list: made eviction 'exactly when' rather than 'only when', and required the evicted key to be absent. inclusive_two_level_writeback: added 'a is in L1 afterwards' to rule out bypassing, and 'the L2 victim is never a'.
- tree_plru_four_way retimed to 6-10 min after confirming (r11/r11b) that only the witness lemmas and Access carry work. It is kept as a low medium, with a re-time note.
- Reordered mediums into teaching order (cache policies, then replacement, then distributed caching, then translation, then DRAM). Re-verified the riskiest draft feature claims myself: trigger warning, (==) warning, subset cardinality, compiled `:|` with a ghost counter, PLRU witness. All draft claims held except the store-buffer generalization note.

</details>
