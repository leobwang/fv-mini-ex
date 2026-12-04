# Dafny 14 · Transactions and recovery

Catalog section for `dafny/medium|hard/14_transactions_and_recovery/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E116–E119 and M161; learner on M161: solved, 4 runs, no hints, 10–15 min)

- **Op datatype, copied verbatim.** Constructors are spelled `Read`/`Write`/`Commit`/`Abort` in the files. The catalog's `R`/`W` is shorthand only. Fields are `.t`, `.k`, `.v`. Two forms exist:
  - Data-only histories (M162, M163, H096, H098) use M161's `datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int)` with `predicate Conflict(a: Op, b: Op) { a.t != b.t && a.k == b.k && (a.Write? || b.Write?) }`.
  - Histories with endings add `Commit(t)`/`Abort(t)` as in E116. Conflict then needs E117's guard first: `&& (a.Read? || a.Write?) && (b.Read? || b.Write?) && a.t != b.t && a.k == b.k && (a.Write? || b.Write?)`.
  - `type TxId = nat` / `type Key = nat` aliases (E117) only where a frozen type names them (LockTable in M164, M165, H097). Otherwise use plain `nat`.
- **History and edges.** `h: seq<Op>`, where index = time. The edge type is `set<(nat, nat)>`. The edge is `(h[i].t, h[j].t)` for `i < j`. Re-declare `ghost function PrecEdges(h)` exactly as in M161: `set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)`.
- **Compiled vs ghost.** Conflict, Compatible and Inv are compiled `predicate`s. Spec sets and anything that quantifies over TxId are `ghost`, as with `Started` and `PrecEdges`.
- **Locks.** `datatype Mode = S | X` and `predicate Compatible(held: Mode, req: Mode) { held == S && req == S }` (E118). The single-key holder list is `seq<(nat, Mode)>`, read with `.0`/`.1`. A txn's own entries are ignored, so it never waits for itself.
- **SI / write skew** (E119). Use a subset type `type DB = m: map<nat, int> | 0 in m && 1 in m witness map[0 := 1, 1 := 1]`. Writes are a `map<nat, int>` merged with `+`. FCW is the `!!` of the write-set `.Keys`. Write skew uses fixed names: `Writes(i, snap)`, `SerialRun(first, db)`, `SIRun(db)`, `FCWAllows(db)`, `Inv(db)`. Inv bounds each value to 0..1, or serial runs also break it.
- **Crash model: no pilot evidence yet.** E116 only says "crashes after h". The recovery problems (M169–M171, H101–H102) must follow the catalog Modeling rules and BUILD_SPEC §13:
  - a frozen `Crash(s)` that keeps the durable log, disk and acked, and drops the cache;
  - the pageLSN `n` convention, with no -1 sentinel;
  - "recovers" means `Recover(Crash(s)) == CommittedState(...)`.
- **File layout.**
  - No imports. `problem.dfy` and `solution.dfy` have no module and declare everything themselves.
  - Header line: `// ID | Title | time | tags`. Then `GOAL`, then `GUIDE` (entries R1–Rn), then `/* SKELETON · <Name> */`, then `// BEGIN SPEC … // END SPEC`.
  - Stub body: `{}`, `{} // TODO` or `false // TODO`.
  - The HINTS block is H1–H3 after the `─── HINTS (spoilers below) ───` rule.
  - Solution comments are `// WHY:` lines. Frozen lemmas with empty bodies go in a second BEGIN/END SPEC block.
- **SKELETON style.** Numbered steps, each with its entry refs (`R2`, `R1, W1`) right-aligned. The block ends with a `Checkpoints.` paragraph that quotes exact verifier strings and names the clause each error lands on.
  - The learner reproduced 3 of 3 M161 checkpoints exactly, so keep measuring every one.
  - E118 adds "Try a checkpoint on a copy: tools/check-file <copy>". Later problems should include that line.
- **Learner confusion to avoid: helpers after END SPEC.** M161 asks for a ghost helper (`Into`) "below the method (outside the spec)", and the learner wondered whether `./check` accepts code after END SPEC. It does. Every problem that wants a learner helper must say so plainly: "./check accepts your own declarations after END SPEC".
- **Reward hacks.** If the spec is a position-bounded comprehension, a compiled copy of it verifies without loops. Put a `REVIEW RULE (./check cannot enforce it)` line in the GOAL and a matching Traps bullet (M161).
- **Guide shape.**
  - Wrapped in `module <ID>Guide`. HOW TO USE header, Part R (one entry per construct), Part W (combinations).
  - `// ◀ Rk` marks a step, `// ? ` a probe.
  - A "the guide's own objects" block comes first.
- **Guide placeholder objects.** Never use Op, txn, key or lock in a guide. The pilot used:
  - E116: a ping/ack network log, `Ev = Ping(id) | Ack(id)`.
  - E117: a parking garage, `Ev = Park(car, spot) | Leave(car, spot) | Honk(car)`, where the shared field is `car` and the partial field is `spot`.
  - E118: sensor readings `seq<(nat, int)>`.
  - E119: register stores `Reg`/`Pair`, subset types of `map<nat, int>`, with `Dec`, `Halve` and a swap.
  - M161: integer sequences with `Pos(s)`, `Cross(s, u)` and `R3_Above(s, i, j)`.
- **Cheatsheet shape.** How to read an entry, then Reading the verifier output (a table), then Part 1 (domain paragraph and entries with experiment tables), then Traps (always ending with the two stock bullets: a passing assert is a fact; "could not be proved" ≠ false), then `## Cheatsheet` (a Need/Write/Entry table).
- **Measured facts** (Dafny 4.11):
  - Set comprehensions over positions split at the last index by themselves, so position-set loops need no asserts:
    - `g == Spec(h[..j])` and `h[..|h|] == h` are known after the loop;
    - nested-loop seams are known;
    - this differs from recursive Sum (M020) and from seqs built at the back (M158).
  - Compiled `set t: nat | …` fails with "the result of a set comprehension must be finite". Range over `i < |h|` and project `h[i].t`. `set op | op in h …` also works.
  - A ghost call in code fails with "a call to a ghost predicate is allowed only in specification contexts".
  - An unguarded `.k` fails with "destructor 'k' can only be applied to datatype values constructed by 'Read' or 'Write'". `!a.Commit?` is not a guard, because Abort has no `k`.
  - Witnesses:
    - the `exists` in an assumed ghost predicate supplies its own witness;
    - for an `exists` goal, assert the WHOLE conjunction at the witness (`assert Inv(db);` alone is not enough);
    - membership in a literal needs the position named (`assert [3, 7][1] == 7;`);
    - map literals with `+`/`!!` compute by themselves.
  - Loops:
    - an inner loop that assigns `g` must restate the outer part, `g == PrecEdges(h[..j]) + Into(h, i, j)`;
    - a ghost helper indexing `h` needs `requires i <= j < |h|`, otherwise "index out of range";
    - a "first index" result needs a loop with an early `return`, because a compiled `forall` plus `:|` gives "cannot establish the existence of LHS values".
- **Timing.** The M161 header says 10–15 min (catalog: 12–18), and the learner confirmed it, mostly spent reading. Set header times from the learner run, not the catalog.

Sources:
- `/home/leobwang/code/learn/fv-mini-ex/dafny/easy/E116_losers_at_a_crash/`
- `/home/leobwang/code/learn/fv-mini-ex/dafny/easy/E117_conflicting_operations/`
- `/home/leobwang/code/learn/fv-mini-ex/dafny/easy/E118_lock_grant_check/`
- `/home/leobwang/code/learn/fv-mini-ex/dafny/easy/E119_write_skew_witness/`
- `/home/leobwang/code/learn/fv-mini-ex/dafny/medium/14_transactions_and_recovery/M161_precedence_graph_builder/`
- `/home/leobwang/code/learn/fv-mini-ex/plan/catalog/dafny/14_transactions_and_recovery.md`


**Scope:** Topic 14 covers the safety theory of database transactions and crash recovery, written as Dafny state machines and history predicates. On the concurrency side it covers conflict serializability (precedence graph, adjacent swaps), locking (strict 2PL lock table, wait-die), timestamp ordering, optimistic and multi-version concurrency control (SI visibility, first-committer-wins, write skew). On the recovery side it covers write-ahead logging (WAL rule, redo-only recovery, pageLSN idempotence under a crash during redo, ARIES-lite redo/undo, CLRs) and crash-safe rename by journaling. Two-phase commit and other distributed protocols belong to topic 11 (distributed protocols). Buffer-pool eviction, B+-trees and LSM compaction belong to topic 13 (storage engines). Here the buffer pool appears only as volatile state that a crash drops.

**Libraries and features:** Dafny 4.11.0 core only, with no library imports. The topic uses datatypes with destructors shared across constructors, seq/set/map/multiset, set and map comprehensions (including over index pairs), ghost functions and predicates, subset types, and function-typed datatype fields (DB -> DB). It also uses `:|` (in lemmas and compiled set iteration), `forall` statements, `{:induction false}` lemmas with explicit `decreases`, and compiled methods with loop invariants. Each problem file declares its own datatypes, and nothing is shared between files. Where a later problem reuses an earlier frozen definition (Conflict, LockTable/HeldMode, FinalAppend), it is re-declared in that file.

**Modeling rules** (every problem in this topic states these):

- Identifiers: TxId, Key and PageId are nat. Values are int. No real or float values appear anywhere. Timestamps (start, commit, wait-die ts) are nat counters. Where a problem says so, ts(t) = t, so timestamps are distinct.
- A history is a seq of a frozen Op datatype, executed one atomic operation at a time (interleaving semantics). An operation's index in the seq is its time. There is no real-time clock. The LSN of log record L[i] is i.
- pageLSN convention (frozen everywhere): a page carries n: nat, meaning the page reflects all of ITS OWN records in L[..n]. Record i for page p is redone iff i >= n, and applying it sets n := i + 1. n = 0 means no record has been applied. There is no -1 sentinel anywhere.
- Data model: Read(t,k), Write(t,k,v) where the written value is a constant in the op (deterministic semantics), Commit(t), and Abort(t) only where a problem says so. Well-formed: a txn has no op after its Commit/Abort and commits at most once. A Read observes Get(db,k), which defaults to 0 for an absent key.
- Conflict (frozen everywhere): two data operations of different txns on the same key where at least one is a Write. Precedence edge (Ti,Tj): an op of Ti precedes a conflicting op of Tj.
- Equivalence of schedules (frozen): the same final state and, for every txn t, the same sequence of values read by t, for EVERY initial db. Conflict equivalence (where used): the same multiset of ops and the same order on every conflicting pair. Ops carry a unique id where a problem needs multiset or order reasoning.
- Locks (frozen subset): modes are exactly S and X. There are no intention locks and no lock escalation. A single frozen representation is used across the three 2PL problems: LockTable(sh: map<Key, set<TxId>>, ex: map<Key, TxId>), observed only through HeldMode(lt, u, k): Option<Mode> (X if ex[k] == u, else S if u in sh[k], else None). Valid(lt): if some u holds X on k, no other txn holds anything on k. Upgrade S->X is granted only when the requester is the sole holder. Strict 2PL: locks are released only by Commit/Abort, which release all of a txn's locks atomically.
- Snapshot isolation (frozen definition): a txn reads the latest version with commit timestamp < its start timestamp. First-committer-wins: T may commit iff no key in T's write set has a version committed with timestamp > start(T). Commit appends one version per written key with cts = the current clock, and the clock strictly increases. Uncommitted versions have cts None and are invisible to other txns. Reading one's own uncommitted write is out of scope.
- Crash model (frozen, fail-stop): a crash may happen between any two atomic steps, including during recovery. These survive: the durable log prefix L[..flushed], the disk pages, and external acknowledgements already sent. These are lost: the buffer pool (cache), the unflushed log tail, the lock table and the active-txn table. A single log-record append and a single page write are atomic (no torn writes). A disk after a crash is any per-page mix allowed by the WAL rule: each page reflects some prefix of its own log records.
- WAL rule (frozen): a page may be written to disk only if every log record it reflects is durable (page n <= flushed). A commit may be acknowledged only once its Commit record is durable. Recovery's own records (CLRs) are forced before the page change they describe. Logged before-images are faithful: L[i].before == the page value just before record i in the replayed history.
- Recovery target (frozen): CommittedState(D0, L) is D0 with the after-images applied, in log order, for exactly the txns whose Commit record is in the durable log L. Losers are txns with an update in L and no Commit. Where undo is used, this strictness precondition holds: if T updates p at i and another txn updates p at j > i, then Commit(T) occurs in L between i and j.
- Safety only. No liveness is claimed. 'Deadlock freedom' means the waits-for graph has no cycle, and 'serializable' is a statement about a given finite history.
- Fixed small instances come first: 2 doctors and 2 keys for write skew, the 4-op schedule R1(x) W2(x) W1(x) W3(x), and a single page for CLRs. General versions are hard problems or milestones.
- Unbounded quantifiers over TxId (in guards, Valid, ensures-side definitions) force `ghost predicate`/`ghost function`. Compiled code quantifies or comprehends only over seq indices or set/map members. A compiled `set t | ...` over an unbounded nat is a resolution error.
- Multi-line `ensures forall ... :: A ==\n (if ...)` must be parenthesized. Otherwise Dafny warns about unusual indentation, and the checker treats warnings as errors.
- Problem folders: easy problems sit flat in dafny/easy/. Medium and hard problems go in dafny/medium/14_transactions_and_recovery/ and dafny/hard/14_transactions_and_recovery/, in the DESIGN.md section 13 format (problem/solution/guide/cheatsheet).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E116 | Losers at a crash | easy | 2-3 min |  |
| E117 | Conflicting operations | easy | 2-3 min |  |
| E118 | Lock grant check | easy | 2-3 min |  |
| E119 | Write skew under snapshot isolation | easy | 2-3 min |  |
| M161 | Build the precedence graph | medium | 12-18 min |  |
| M162 | Swapping non-conflicting neighbours | medium | 12-18 min |  |
| M163 | A two-cycle rules out conflict serializability | medium | 12-18 min |  |
| M164 | Strict 2PL lock table | medium | 15-20 min |  |
| M165 | Strict 2PL prevents dirty reads | medium | 15-20 min |  |
| M166 | Wait-die has no deadlock cycle | medium | 8-12 min |  |
| M167 | Snapshot read visibility | medium | 10-15 min |  |
| M168 | First-committer-wins commit | medium | 15-20 min |  |
| M169 | Log before page | medium | 15-20 min |  |
| M170 | Redo-only recovery (no-steal) | medium | 15-20 min |  |
| M171 | Crash during redo: pageLSN makes redo idempotent | medium | 15-20 min |  |
| H096 | Acyclic precedence graph implies serializable | hard | 1.5-2 h |  |
| H097 | Strict 2PL orders conflicts by commit | hard | 1-2 h |  |
| H098 | Basic timestamp ordering | hard | 30-60 min |  |
| H099 | Optimistic concurrency control | hard | 30-60 min |  |
| H100 | MVCC readers see a consistent snapshot | hard | 45-90 min |  |
| H101 | ARIES-lite: redo then undo | hard | 1.5-2 h |  |
| H102 | Crash during undo: compensation log records | hard | 1-2 h |  |

#### E116 · Losers at a crash

`losers_at_a_crash` · easy · 2-3 min

- **Spec:** Op = Read(t,k) | Write(t,k,v) | Commit(t) | Abort(t), and the frozen `ghost predicate Started(h, t) := exists i :: 0 <= i < |h| && h[i].t == t`. Write the body of the compiled `function Losers(h: seq<Op>): (L: set<nat>)`, whose frozen ensures is `forall t :: t in L <==> Started(h, t) && Commit(t) !in h && Abort(t) !in h`. These are the transactions that ARIES analysis must undo.
- **Constructs:** set comprehension over seq indices in a compiled function, named function result, ensures with <==>
- **Notes:** Probe r3b: the stub `{}` fails, and one comprehension over indices verifies. Card trap, from probe r3: `set t: nat | Started(h, t) && ...` is a resolution error ('result of a set comprehension must be finite'), so the learner must range over indices i and project h[i].t.

#### E117 · Conflicting operations

`conflicting_operations` · easy · 2-3 min

- **Spec:** Write the body of `predicate Conflict(a: Op, b: Op)`: true iff both are data ops (Read/Write) of different txns on the same key, and at least one is a Write. Frozen test lemmas pin it down. A truth-table lemma on 2 txns and 2 keys requires these results: R/W and W/W conflict; R/R, same-txn W/W, different keys, and Commit vs Write do not. `ConflictSym(a, b) ensures Conflict(a, b) == Conflict(b, a)` is also frozen.
- **Constructs:** predicate over a datatype, discriminators .Read?/.Write?, shared destructors, test lemma
- **Notes:** The stub `false` fails the positive rows. Later problems re-declare this predicate as frozen. Card trap: same-txn W/W is not a conflict, and Commit(t) has a .t but no .k (guard with .Read?/.Write? before .k).

#### E118 · Lock grant check

`lock_grant_check` · easy · 2-3 min

- **Spec:** Mode = S | X. The frozen Compatible(held, req) is true only for (S, S). `method CanGrant(holders: seq<(nat, Mode)>, t: nat, m: Mode) returns (ok: bool, blocker: nat)` ensures ok <==> (forall i :: 0 <= i < |holders| && holders[i].0 != t ==> Compatible(holders[i].1, m)), and !ok ==> some entry i has holders[i].0 == blocker != t && !Compatible(holders[i].1, m). The requester's own entries are ignored (re-entrant request). The blocker is the txn the requester would wait for.
- **Constructs:** while loop with an iff invariant over a prefix and an early-exit witness, tuple .0/.1
- **Notes:** The draft's 'Optionally BANNED: forall' is removed: BANNED matches anywhere outside spec regions, so it would also ban the loop invariant the learner needs. The `blocker` output gives the loop a purpose, because a compiled `forall` one-liner no longer covers the whole spec.

#### E119 · Write skew under snapshot isolation

`write_skew_witness` · easy · 2-3 min

- **Spec:** Fixed instance: key 0 (Alice on call) and key 1 (Bob on call), with values in 0..1. The constraint is Inv(db): 0 <= x, y <= 1 && x + y >= 1. Txn i reads both keys from its snapshot and, if x + y >= 2, sets key i to 0. Frozen context: SerialRun(first, db); SIRun(db) (both txns start on the same snapshot and their writes are merged); FCWAllows(db) (the write sets are disjoint); and the proved fact that every serial order preserves Inv. Prove `lemma SkewExists() ensures exists db: DB :: Inv(db) && FCWAllows(db) && !Inv(SIRun(db))`.
- **Constructs:** existential witness, assert to unfold concrete function values
- **Notes:** Probe p5 (re-ran): the empty body fails, and a witness plus 3 asserts verify. Trap found while probing: with unrestricted ints the serial-preservation fact is FALSE (db = (5, -3)), so Inv bounds the values. SerialPreserves verifies with an empty body, so it is frozen context, not a hole. This is the 4th easy, kept because it is the only problem that shows SI's anomaly concretely.

#### M161 · Build the precedence graph

`precedence_graph_builder` · medium · 12-18 min

- **Spec:** Ops are R(t,k) | W(t,k,v), and Conflict is frozen. The frozen `ghost function PrecEdges(h)` is the set of (h[i].t, h[j].t) over 0 <= i < j < |h| with Conflict(h[i], h[j]). Implement `method BuildPrecedence(h: seq<Op>) returns (g: set<(nat, nat)>) ensures g == PrecEdges(h)` with nested loops over j and i < j.
- **Constructs:** nested while loops, set-accumulation invariant over a pair comprehension, set extensionality assert between loop levels
- **Notes:** Probe p10 (re-ran, 3 verified): a sketch with a helper ghost function EdgesUpTo(h, n, m) and two extensionality asserts verifies. The creative part is the lexicographic 'edges found so far' invariant, and H3 gives the EdgesUpTo shape.

#### M162 · Swapping non-conflicting neighbours

`adjacent_swap_equivalence` · medium · 12-18 min

- **Spec:** Frozen semantics: Apply(db, op); Final(db, h) by state-passing recursion from the front; ReadsOf(db, h, t), the values txn t reads, in order. The file supplies FinalAppend(db, p, q): Final(db, p + q) == Final(Final(db, p), q), proved, as context. Swap(h, i) exchanges h[i] and h[i+1]. Prove `lemma {:induction false} SwapEquiv(db, h, i) requires i + 1 < |h| && h[i].t != h[i+1].t && !Conflict(h[i], h[i+1]) ensures Final(db, Swap(h, i)) == Final(db, h) && forall t :: ReadsOf(db, Swap(h, i), t) == ReadsOf(db, h, t)`.
- **Constructs:** ReadsOf composition lemma over p + q (state-passing), seq slicing/extensionality, case analysis on R/W pairs
- **Notes:** The empty body fails (probe p2 SwapFinal). FinalAppend is given proved because M14 already teaches the append-induction technique. The new work is the ReadsOf analogue (ReadsOf(db, p + q, t) == ReadsOf(db, p, t) + ReadsOf(Final(db, p), q, t)), splitting h as h[..i] + [a, b] + h[i+2..], and the two-op case analysis (the two-op case itself is nearly automatic). conflict_serializability_theorem reuses this lemma as its first milestone.

#### M163 · A two-cycle rules out conflict serializability

`two_cycle_not_conflict_serializable` · medium · 12-18 min

- **Spec:** Ops carry unique ids. Frozen definitions: PrecEdges(h); COrd(h), the set of (h[i], h[j]) with i < j and Conflict; Serial(s), meaning each txn's ops are contiguous (forall i < j < l, s[i].t == s[l].t ==> s[j].t == s[i].t); and ConflictEquiv(h, s) := multiset(h) == multiset(s) && COrd(h) == COrd(s). Prove (1) `lemma TwoCycle(h, s, a, b) requires (a,b) in PrecEdges(h) && (b,a) in PrecEdges(h) && Serial(s) ensures !ConflictEquiv(h, s)`, and (2) for the frozen schedule H = R1(x) W2(x) W1(x) W3(x), with ids 0..3: forall s :: Serial(s) ==> !ConflictEquiv(H, s).
- **Constructs:** existential elimination `var i, j :| ...` from comprehension membership, proof by contradiction with the contiguity quantifier, concrete witness asserts
- **Notes:** Probe p4 (re-ran): the TwoCycle sketch verifies and the empty body fails. Do NOT freeze 'H is view-equivalent to T1 T2 T3' as a spec lemma, because it verifies with an empty body (probe p3 ViewEqProbe). Put it on the card as the reason H is the classic view-serializable but not conflict-serializable example, and offer it as a guide probe. Part (2) needs explicit asserts of the two conflicting index pairs (CycleProbe fails without them).

#### M164 · Strict 2PL lock table

`strict_2pl_lock_table` · medium · 15-20 min

- **Spec:** The frozen types are LockTable(sh: map<Key, set<TxId>>, ex: map<Key, TxId>) and HeldMode(lt, u, k): Option<Mode> (X if ex[k] == u, else S if u in sh[k], else None). The ghost Valid(lt) says: if u holds X on k, every w != u has HeldMode None on k. The ghost CompatibleReq(lt, t, k, m) says: every u != t that holds anything on k holds S, and m == S. Implement `method Acquire(lt, t, k, m) returns (lt', granted)` requires Valid(lt) ensures Valid(lt'), granted <==> CompatibleReq(lt, t, k, m), and forall u, j :: (HeldMode(lt', u, j) == (if granted && u == t && j == k then Some(Upgrade(HeldMode(lt, t, k), m)) else HeldMode(lt, u, j))), where Upgrade keeps X when X is already held. Also implement `method ReleaseAll(lt, t) returns (lt')` (called only at commit/abort) ensures Valid(lt') and forall u, j :: HeldMode(lt', u, j) == (if u == t then None else HeldMode(lt, u, j)).
- **Constructs:** map update and filtered map comprehension, data-invariant predicate, ensures stated through an observer function, witness `:|` for a non-empty set difference
- **Notes:** Probe r8 (reviewer): a correct direct implementation fails 3 postconditions without hints. The full solution (witness `var w :| w in lt.sh[k] - {t}`, two forall statements, set-membership asserts, about 30 lines) verifies. So the tier is honest, and the draft's Holds(lt, u, k, m) observer is replaced by HeldMode, which settles whether X implies S. The ensures must be parenthesized (an unusual-indentation warning was seen). The representation freedom is real: the learner decides whether an upgrader stays in sh and whether empty sets are removed. strict_2pl_no_dirty_reads and strict_2pl_serializable re-declare the same LockTable/HeldMode.

#### M165 · Strict 2PL prevents dirty reads

`strict_2pl_no_dirty_reads` · medium · 15-20 min

- **Spec:** Frozen state machine: State(lt: LockTable, dirty: map<Key, TxId>, dirtyReads: set<(TxId, TxId)>), with Init (empty) and these Next steps. LockS(t,k) and LockX(t,k) are guarded by CompatibleReq and update lt as in strict_2pl_lock_table (given as frozen functions). Read(t,k) requires HeldMode(lt, t, k) != None and adds (t, dirty[k]) to dirtyReads if k in dirty && dirty[k] != t. Write(t,k) requires HeldMode(lt, t, k) == Some(X) and sets dirty[k] := t. Commit(t) releases all of t's locks and removes the keys dirty by t. Safe(s) := s.dirtyReads == {}. The learner writes `ghost predicate Inv(s)` and proves InitInv, `Inv(s) && Next(s, s') ==> Inv(s')`, and `Inv(s) ==> Safe(s)`.
- **Constructs:** learner-designed inductive invariant, state-machine step case split, reasoning through a map comprehension in Commit
- **Notes:** The stub Inv := true fails InvSafe (probe p8). Inv := Safe is not inductive. The conjuncts needed are Safe, Valid(lt), and k in dirty ==> HeldMode(lt, dirty[k], k) == Some(X). The lesson is strengthening a safety property into an inductive one. It differs from wal_rule_invariant in domain and because the crash step there truncates state.

#### M166 · Wait-die has no deadlock cycle

`wait_die_acyclic` · medium · 8-12 min

- **Spec:** The frozen ts is a map<TxId, nat>. State = a waits-for set W of pairs. Steps: Wait(a, b) adds (a, b) only if a, b in ts and ts[a] < ts[b] (an older txn waits; a younger requester dies, so no edge is added). Release(b) removes all edges into b. Inv(W): every edge (a, b) has a, b in ts and ts[a] < ts[b]. IsPath(W, p): |p| >= 2 and every consecutive pair is in W. Prove that both steps preserve Inv, and `lemma {:induction false} NoCycle(W, ts, p) requires Inv(W) && IsPath(W, p) ensures p[0] != p[|p|-1]`.
- **Constructs:** induction on path length via p[1..], strengthening the goal to ts[p[0]] < ts[p[|p|-1]], invariant preservation over set update
- **Notes:** Probe p2: PathIncreasing and NoCycle fail with empty bodies. Invariant preservation is near-automatic, and the honest work is finding the stronger helper (ts increases along the path). The time is lowered from 10-15. Safety only: 'no deadlock' means no waits-for cycle, with no liveness claim. strict_2pl_serializable and timestamp_ordering_serializable get this ranked-path argument as a provided proved helper, so it is taught only here.

#### M167 · Snapshot read visibility

`snapshot_read_visibility` · medium · 10-15 min

- **Spec:** Version(val: int, cts: Option<nat>), where None means written by a still-active txn. ChainOK(c): committed timestamps strictly increase along the chain, and uncommitted versions occur only after all committed ones. Visible(c, s, i) := c[i].cts.Some? && c[i].cts.v < s. `method ReadAt(c: seq<Version>, start: nat) returns (found: bool, v: int)` requires ChainOK(c) and ensures (found <==> exists i :: 0 <= i < |c| && Visible(c, start, i)) and (found ==> exists i :: Visible(c, start, i) && c[i].val == v && forall j :: 0 <= j < |c| && Visible(c, start, j) ==> j <= i).
- **Constructs:** backward while loop with a 'suffix is invisible' invariant, Option discrimination, max-witness spec
- **Notes:** Probe p8 verifies the all-committed variant with a 3-line loop. The uncommitted tail and Option are what keep it medium. Trap: skip None versions, and never read them. Reading one's own write is out of scope, and the frozen spec says so. mvcc_snapshot_consistency is the general (whole-store) version.

#### M168 · First-committer-wins commit

`first_committer_wins_commit` · medium · 15-20 min

- **Spec:** store: map<Key, seq<Version(val: int, cts: nat)>>. Preconditions: every chain is strictly increasing in cts, and clock > every cts in store. `method TryCommit(store, ws: map<Key, int>, start: nat, clock: nat) returns (ok: bool, store': map<Key, seq<Version>>)` ensures: ok <==> no key in ws has any version (anywhere in its chain) with cts > start; ok ==> store' == Installed(store, ws, clock), a frozen ghost function that appends Version(ws[k], clock) to the chain of every k in ws, creating the chain if absent, and every chain of store' is strictly increasing; !ok ==> store' == store.
- **Constructs:** `var k :| k in rem` set iteration with decreases |rem|, sorted-chain lemma (last version has the max cts), map comprehension for the append
- **Notes:** Probe p8 (re-ran): an FCW loop that checks only the last version of each chain verifies, with sortedness doing the work. The spec quantifies over all versions, so the learner must connect last-version to all-versions with a helper lemma. It complements write_skew_witness: FCW stops lost updates but not write skew.

#### M169 · Log before page

`wal_rule_invariant` · medium · 15-20 min

- **Spec:** Frozen machine: State(log: seq<Rec>, flushed: nat, cache: map<Page, (int, nat)>, disk: map<Page, (int, nat)>, acked: set<TxId>). A page entry is (val, n) with the pageLSN convention: n = 0 for the initial value, else log[n-1] is the Upd that produced val. Init: empty log, flushed = 0, cache == disk with n = 0 everywhere. Steps: Update(t, p, v) for p in cache appends Upd(t, p, v) and sets cache[p] := (v, |log| + 1); FlushLog(m) with flushed <= m <= |log| sets flushed := m; WritePage(p) is allowed only if cache[p].1 <= flushed, then disk[p] := cache[p]; Commit(t) appends Commit(t); Ack(t) is allowed only if Commit(t) in log[..flushed]; Crash sets log := log[..flushed] and cache := disk. Safe(s): every disk entry with n > 0 has n <= flushed and log[n-1] == Upd(_, p, val), and every t in acked has Commit(t) in log[..flushed]. The learner writes Inv and proves Init, Next-preservation and Inv ==> Safe.
- **Constructs:** learner inductive invariant, seq prefix reasoning across truncation, crash as an ordinary step
- **Notes:** Teaches that the crash step is just another transition and that the invariant must survive truncation. The key conjuncts are flushed <= |log|, cache.Keys == disk.Keys, and the fact that cache entries describe real log records (n <= |log| and log[n-1] matches). Commit-acknowledgement durability (the group-commit half) is folded in here. The draft's (val, lsn) with an implicit -1 is replaced by the frozen pageLSN prefix convention.

#### M170 · Redo-only recovery (no-steal)

`two_pass_redo_recovery` · medium · 15-20 min

- **Spec:** Rec = Upd(t, p, after) | Commit(t). Under no-steal, with no page written since the checkpoint, the disk at a crash equals the checkpoint D0. The frozen ghost CommittedSet(L) is the set of t with Commit(t) in L. Replay(D0, L, C) is defined by recursion on the LAST record and applies, in log order, the after-images of the txns in C. CommittedState(D0, L) == Replay(D0, L, CommittedSet(L)). Implement `method Recover(D0: map<nat, int>, L: seq<Rec>) returns (d: map<nat, int>) ensures d == CommittedState(D0, L)` in two passes: analysis (build the committed set) and then redo.
- **Constructs:** two sequential loops, set-building invariant `C == CommittedSet(L[..i])`, prefix-fold invariant with L[..i+1][..i] == L[..i] extensionality
- **Notes:** The trap is that pass 2 must use the committed set of the WHOLE log, not of the prefix. The invariant is d == Replay(D0, L[..i], C) with C fixed. Contrast with aries_lite_recovery, where steal forces undo. The precondition disk == D0 is deliberate: allowing flushed committed pages would need last-writer reasoning, which belongs to the hard problems.

#### M171 · Crash during redo: pageLSN makes redo idempotent

`idempotent_redo_pagelsn` · medium · 15-20 min

- **Spec:** Rec = Upd(p, after), with LSN = index, and Page(val: int, n: nat) uses the pageLSN prefix convention. The frozen Step(pg, p, L, i) applies L[i] (val := after, n := i + 1) iff L[i].p == p && pg.n <= i. RedoFrom(pg, p, L, i) runs Step for i..|L|-1. Partial(pg, p, L, m) runs Step for 0..m-1 (the disk page after a crash partway through redo). Redo(d, L) = map p | p in d :: RedoFrom(d[p], p, L, 0). Prove (1) Redo(Redo(d, L), L) == Redo(d, L), and (2) `lemma {:induction false} CrashDuringRedo(d, mix, L) requires mix.Keys == d.Keys && forall p :: p in d ==> exists m :: 0 <= m <= |L| && mix[p] == Partial(d[p], p, L, m) ensures Redo(mix, L) == Redo(d, L)`.
- **Constructs:** generalized per-page induction lemmas (decreases |L| - i and decreases m), forall statement + `var m :|` lifting a per-page lemma to a map comprehension
- **Notes:** Reshaped from the draft: there, a crashed page could only be d[p] or the fully redone page, which follows from (1) in one line. The model now allows any per-page partial redo, which is what the crash model says. Probe r6 (reviewer): the empty stub fails, and a solution with three short helper inductions (Split: running from 0 equals running from m on Partial; Covered: Partial's n covers every record of p below m; Skip: covered records are no-ops) verifies in about 30 lines. (1) is the m = |L| case via Split. aries_lite_recovery and recovery_idempotent_with_clrs build on Skip/Covered.

#### H096 · Acyclic precedence graph implies serializable

`conflict_serializability_theorem` · hard · 1.5-2 h

- **Spec:** Ops are R(t,k) | W(t,k,v), and all txns are committed. Final, ReadsOf, FinalAppend and Swap are frozen as in adjacent_swap_equivalence. Also frozen: Proj(h, t) (t's ops in order) and Rest(h, t) (the others in order), both recursive from the front, and SerialOf(h, ord) = Proj(h, ord[0]) + SerialOf(h, ord[1..]). Equiv(p, q) := forall db :: Final(db, p) == Final(db, q) && forall t :: ReadsOf(db, p, t) == ReadsOf(db, q, t). Prove: if ord has no duplicates, contains every txn of h, and every edge (a, b) in PrecEdges(h) has a before b in ord, then Equiv(SerialOf(h, ord), h).
- **Constructs:** equivalence relation on schedules closed under context, repeated adjacent swaps, recursive 'conflicts go forward' characterization, induction on ord
- **Milestones:**
  1. SwapEquiv: an adjacent swap of non-conflicting ops of different txns preserves Final and ReadsOf for all db (copy adjacent_swap_equivalence).
  2. Context: Equiv(p, q) implies Equiv(x + p + y, x + q + y).
  3. CommutePast: if x.t != y.t and !Conflict(x, y) for every y in s, then Equiv([x] + s, s + [x]).
  4. Forward: with rank = index in ord, define Fwd(h) recursively (h[0] conflicts with a later op only if its rank is smaller, and Fwd(h[1..])). Then the PrecEdges condition implies Fwd(h), and Fwd(h) implies Fwd(Rest(h, t)).
  5. MoveFront: if t = ord[0] and Fwd(h), then Equiv(h, Proj(h, t) + Rest(h, t)).
- **Notes:** Solution path: induction on ord. MoveFront goes by induction on h: a head op of another txn has no conflict with any later op of t (that would be an incoming edge to ord[0]), so it CommutePasts Proj. Then recurse on Rest with ord[1..] using Forward, and glue with Context and FinalAppend. The recursive Fwd milestone replaces the draft's 'PrecEdges(Rest) <= PrecEdges(h)', which needs a filter index correspondence that is painful in Dafny. Equivalence over all db is kept (open question settled): the Context milestone needs it.

#### H097 · Strict 2PL orders conflicts by commit

`strict_2pl_serializable` · hard · 1-2 h

- **Spec:** Events: LockS(t,k) | LockX(t,k) | R(t,k) | W(t,k,v) | Commit(t). Locks(h) replays the frozen LockTable/HeldMode machine of strict_2pl_lock_table. Commit releases all of t's locks, and no other unlock event exists (strict). Valid2PL(h) requires every event to be Allowed in the lock state of its prefix: LockS/LockX need CompatibleReq; R needs HeldMode != None; W needs HeldMode == Some(X). It also requires no event of t after Commit(t). Prove EdgeCommit: for i < j with h[i], h[j] conflicting data ops of different txns, Commit(h[i].t) occurs at some c with i < c < j. Corollary: PrecEdges(h) has no cycle. The file provides RankedAcyclic (from wait_die_acyclic) as a proved helper.
- **Constructs:** ghost replay function over prefixes, prefix invariants with h[..n+1][..n] extensionality, ghost predicates with unbounded TxId quantifiers, contradiction with the Valid lock invariant
- **Milestones:**
  1. LockValid: Valid(Locks(h[..n])) for every n <= |h|.
  2. StillHeld: if t read (resp. wrote) k at i < n and Commit(t) is not in h[..n], then HeldMode(Locks(h[..n]), t, k) != None (resp. == Some(X)).
  3. EdgeCommit: the statement above, by cases at j. h[j].t holds a mode incompatible with h[i].t's, so by StillHeld and LockValid, Commit(h[i].t) is in h[..j], and it comes after i because no event follows a commit.
  4. NoCycle: on a cycle every txn has an outgoing edge, hence a commit, and the commit positions strictly increase along it (use RankedAcyclic with rank = commit position).
- **Notes:** Explicit lock events are deliberate. With locks derived directly from the history (probe p9), EdgeCommit is nearly immediate and the problem collapses to medium. Solution path: LockValid and StillHeld by induction over the prefix length, EdgeCommit by contradiction at the guard of j, then NoCycle via the provided ranked-path helper, so the path induction of wait_die_acyclic is not repeated. Enabled/Valid2PL must be `ghost predicate` (probe r2/p9 error).

#### H098 · Basic timestamp ordering

`timestamp_ordering_serializable` · hard · 30-60 min

- **Spec:** Ops are R(t,k) | W(t,k,v) with ts(t) = t (distinct). The frozen TO scheduler keeps rts, wts: map<Key, nat>, where an absent key means no reader or writer yet. R(t,k) is accepted iff k has no writer or wts[k] <= t, and then rts[k] := max(rts[k], t). W(t,k) is accepted iff (no reader or rts[k] <= t) and (no writer or wts[k] <= t), and then wts[k] := t. The Thomas write rule is not used. Accepted(h) holds iff every op is accepted in the state replayed from its prefix. Prove: for i < j with Conflict(h[i], h[j]), h[i].t < h[j].t. Corollary: no precedence cycle. The file provides RankedAcyclic as a proved helper.
- **Constructs:** replayed scheduler state, monotone max-invariants over prefixes, three-case edge lemma
- **Milestones:**
  1. WtsBound: in the state after h[..n], every W(t,k) in h[..n] has k in wts and wts[k] >= t.
  2. RtsBound: in the state after h[..n], every R(t,k) in h[..n] has k in rts and rts[k] >= t.
  3. EdgeIncreasing: the i < j conflict lemma, by cases W-R, R-W and W-W at the guard of h[j], with distinct txns for strictness.
- **Notes:** Solution path: two monotone-state invariants by induction on n, then the case lemma at the guard of h[j], then the corollary from the provided ranked-path helper. The time is lowered to 30-60 min because the path induction is no longer repeated. It is still hard: two replay invariants plus a 3-way case split come to 40+ lines. It differs from strict_2pl_serializable in that there are no locks, and the order is fixed in advance by timestamps. Timestamps are nat with 'absent' in place of the draft's int default -1.

#### H099 · Optimistic concurrency control

`occ_backward_validation` · hard · 30-60 min

- **Spec:** Txn(start: nat, rs: set<Key>, prog: DB -> DB), where prog maps the txn's view restricted to rs to its write set. h is the commit order, and h[p].start <= p is the number of commits visible to txn p. Frozen: OccState(d0, h, n), in which txn n-1 reads Restrict(OccState(d0, h, start), rs) and its writes are merged with +; SerialState(d0, h, n), in which each txn reads the current state; and Validated(d0, h), meaning for every p and every u with start(h[p]) <= u < p, the keys u actually wrote in the OCC run are disjoint from h[p].rs (backward validation). Prove OccState(d0, h, |h|) == SerialState(d0, h, |h|). Also prove that the two write-skew doctors (write_skew_witness), both started on the same snapshot, fail Validated.
- **Constructs:** function-typed datatype fields, map restriction and merge, frame lemma by induction from start to p, induction on the history
- **Milestones:**
  1. Frame: for start(h[p]) <= n <= p, Restrict(OccState(d0, h, n), h[p].rs) == Restrict(OccState(d0, h, h[p].start), h[p].rs).
  2. Prefix: OccState(d0, h, n) == SerialState(d0, h, n) for every n <= |h|.
  3. SkewRejected: the concrete two-doctor history is not Validated (the second txn's read set meets the first's write set).
- **Notes:** Probe p12 (re-ran, 10 verified): the model resolves and the empty body fails. The Frame + Prefix solution is about 20 lines, plus about 10 for SkewRejected. The time is lowered from 45-75 to 30-60. It stays hard because the learner must find the Frame generalization over n and work with a function-typed model, which is unlike the other problems. SkewRejected contrasts OCC (validates read sets) with SI's first-committer-wins (validates write sets only).

#### H100 · MVCC readers see a consistent snapshot

`mvcc_snapshot_consistency` · hard · 45-90 min

- **Spec:** commits: seq<(cts: nat, ws: map<Key, int>)> with strictly increasing cts. Store(commits) builds per-key version chains by appending Version(ws[k], cts) for each k in ws. ReadAt(store, D0, k, s) returns the value of the latest version of k with cts < s, or Get(D0, k) if there is none. Before(commits, s) keeps the commits with cts < s, and SerialState(D0, cs) applies their write sets in order. Prove that for every s and k, ReadAt(Store(commits), D0, k, s) == Get(SerialState(D0, Before(commits, s)), k). Also prove snapshot stability: appending a commit with cts >= s never changes ReadAt at s.
- **Constructs:** per-key chains built from a global history, sorted-chain invariant, prefix-of-history lemma, latest-writer characterization of a fold
- **Milestones:**
  1. ChainsSorted: every chain of Store(commits) is strictly increasing in cts.
  2. Stable: ReadAt(Store(commits + [c]), D0, k, s) == ReadAt(Store(commits), D0, k, s) when c.cts >= s and c.cts > every cts in commits.
  3. LastWriter: Get(SerialState(D0, cs), k) is ws[k] of the last commit in cs that writes k, or Get(D0, k) if there is none.
  4. BeforePrefix: Before(commits, s) == commits[..m] for the first m with cts >= s (or |commits|).
- **Notes:** Solution path: induction on commits from the back. The new commit either has cts >= s (Stable) or extends both sides by one write set (LastWriter on the extended chain). This is the general version of snapshot_read_visibility. The brief's 'repeatable read' idea is absorbed as the Stable milestone.

#### H101 · ARIES-lite: redo then undo

`aries_lite_recovery` · hard · 1.5-2 h

- **Spec:** Rec = Upd(t, p, before, after) | Commit(t), under steal/no-force. Frozen preconditions: Faithful(D0, L), meaning each Upd at i has before == Get(Replay(D0, L[..i]), p), where Replay applies every Upd; Strict(L) (modeling rules); no Upd of t after Commit(t); and WALConsistent(disk, D0, L), meaning each disk page is Page(val, n) with n <= |L| and val == Get(Replay(D0, L[..n]), p), and disk covers every page in L. The frozen Recover(disk, L) is defined page-wise as map p | p in disk :: UndoPage(RedoFrom(disk[p], p, L, 0), p, L, Losers(L)). RedoFrom uses the pageLSN check. UndoPage applies the before-images of the losers' Upd records to p in decreasing LSN order. Prove: forall p :: p in disk ==> Recover(disk, L)[p].val == Get(CommittedState(D0, L), p).
- **Constructs:** page projection of a global replay, redo-from-prefix lemma, reverse-order undo induction, strictness reasoning about a suffix of a page's records
- **Milestones:**
  1. PageProjection: Get(Replay(D0, L[..n]), p) and Get(CommittedState(D0, L), p) equal per-page folds that look only at p's records.
  2. RedoReplay: if disk[p] is WAL-consistent, RedoFrom(disk[p], p, L, 0).val == Get(Replay(D0, L), p), whatever its n (generalizes idempotent_redo_pagelsn's Skip).
  3. LoserSuffix: under Strict, the loser updates to p are a suffix of p's update records, all by one loser txn.
  4. UndoSuffix: undoing that suffix in reverse with faithful before-images yields the before-image of its first record (or leaves the value unchanged if there are no loser updates).
  5. CommittedPage: that before-image equals Get(CommittedState(D0, L), p), because every earlier update to p is by a committed txn and no committed txn updates p later.
- **Notes:** Solution path: Recover is page-wise by definition, so no map-level undo lemma is needed. Use PageProjection, then RedoReplay, then LoserSuffix + UndoSuffix + CommittedPage. Abort records are out of scope here, because rolling them back needs CLRs (recovery_idempotent_with_clrs). This is the upper end of the band. If authoring runs past 2 h, freeze LoserSuffix as a precondition ('loser updates to each page form a one-txn suffix') instead of Strict. Make Replay/RedoFrom opaque if the per-page lemmas hit the resource limit.

#### H102 · Crash during undo: compensation log records

`recovery_idempotent_with_clrs` · hard · 1-2 h

- **Spec:** Single page; aries_lite_recovery does the lifting to maps. Rec = Upd(t, before, after) | Commit(t) | CLR(t, val, comp), where comp is the LSN of the Upd it undoes. Page(val, n) uses the pageLSN convention, and Replay(v0, L) applies Upd afters and CLR vals in order. L contains no CLR, and is Faithful and Strict. ToUndo(L') is the frozen list, in decreasing LSN order, of loser Upd records not compensated by a CLR in L'. The frozen Recover(pg, L') redoes L'[pg.n..], then for each record in ToUndo(L') appends CLR(t, before, lsn) and sets val := before. It returns (val, clrs). Crash model: CLRs are forced before the page changes, so after c undo steps the durable log is L + clrs[..c], and the disk page is any pg' WAL-consistent with it (pg'.n <= |L'| and pg'.val == Replay(v0, L'[..pg'.n])). Let (v, clrs) = Recover(pg, L) for a WAL-consistent pg. Prove: v == CommittedValue(v0, L), and for every c <= |clrs| and every pg' WAL-consistent with L + clrs[..c], Recover(pg', L + clrs[..c]) == (v, clrs[c..]).
- **Constructs:** log extended by recovery's own records, 'already compensated' reasoning, redo from any consistent prefix, composition of partial and full undo
- **Milestones:**
  1. RedoAny: redo from any page WAL-consistent with L' yields Replay(v0, L') (as idempotent_redo_pagelsn, with CLRs).
  2. ReplayCLRs: Replay(v0, L + clrs[..c]) == the before-image of ToUndo(L)[c-1] (or Replay(v0, L) when c == 0).
  3. ToUndoShrinks: ToUndo(L + clrs[..c]) == ToUndo(L)[c..].
  4. Committed: with a single page and strictness, the fully undone value equals CommittedValue(v0, L).
- **Notes:** Solution path: RedoAny, then ReplayCLRs and ToUndoShrinks by induction on c, then Committed (one loser's suffix, as in aries_lite_recovery). A single page plus strictness means exactly one loser touches the page, which keeps this within 2 h. The ensures now also returns clrs[c..], not only the value. That makes repeated crashes during recovery follow by induction on the number of crashes, and it rules out a Recover that reaches the right value but logs garbage. A guide probe can show that without CLRs, re-running undo after a partial undo applies before-images twice.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| datatype with destructor shared across constructors (h[i].t on Read/Write/Commit/Abort) | yes | re-ran p1_features.dfy (datatype Op = Read(t: nat, k: nat) \| Write(t: nat, k: nat, v: int) \| Commit(t: nat) \| Abort(t: nat); uses h[i].t): 17 verified, 0 errors at --resource-limit 10000000 --cores 2 |
| ghost set comprehension over index pairs producing tuples (precedence graph), no trigger warnings | yes | `set i, j \| 0 <= i < j < \|h\| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)` in p1/p4/p10. Re-ran p10_build.dfy: 3 verified, 0 errors, no warnings |
| compiled set comprehension over seq indices (easy Losers) proves its own <==> ensures; stub fails | yes | r3b.dfy (reviewer): function Losers(h): (L: set<nat>) ensures forall t :: t in L <==> Started(h, t) && Commit(t) !in h && Abort(t) !in h { set i \| 0 <= i < \|h\| && Commit(h[i].t) !in h && Abort(h[i].t) !in h :: h[i].t } verifies. Stub `{ {} }` -> 'a postcondition could not be proved on this return path' (2 verified, 1 error) |
| compiled set comprehension over an unbounded nat (the Losers trap) | **no** | r3_losers.dfy (reviewer): `set t: nat \| (exists i :: 0 <= i < \|h\| && h[i].t == t) && Commit(t) !in h` -> Error: the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 't'. Put this on the easy card as the trap. |
| method return syntax without parentheses | **no** | r1_ret.dfy (reviewer): `method M() returns ok: bool { ... }` -> Error: closeparen expected (2 parse errors). Must write `returns (ok: bool)`. The draft quoted 'openparen expected'; the exact message depends on where the parser stops. |
| unbounded quantifier over TxId in a compiled predicate | **no** | r2_unb.dfy (reviewer): predicate NoOther(h, t) { forall u :: u != t ==> Commit(u) !in h } -> Error: quantifiers in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for 'u'. Fix: `ghost predicate` (p9_defs.dfy re-ran: 7 verified) |
| Option destructor without a Some? guard | **no** | r4_opt.dfy (reviewer): function Bad(d: Disk): string { d.journal.v.src } -> Error: destructor 'v' can only be applied to datatype values constructed by 'Some'. Use `match d.journal` (as in r7_rename.dfy Recover) or guard with .Some? |
| function-typed datatype field DB -> DB, called in compiled code and run | yes | r5_fn.dfy (reviewer): datatype Txn = Txn(start: nat, rs: set<nat>, prog: DB -> DB); Txn(0, {0}, (d: DB) => d[1 := 5]); `dafny run` printed map[0 := 1, 1 := 5]. p12_occ_sol.dfy re-ran: 10 verified, 0 errors |
| map comprehension with filter (release locks) plus forall-statement proof of Valid after release | yes | r8_locktable.dfy (reviewer): lt' := LockTable(map k \| k in lt.sh :: lt.sh[k] - {t}, map k \| k in lt.ex && lt.ex[k] != t :: lt.ex[k]) plus one forall statement with 2 asserts: Acquire + ReleaseAll, 3 verified, 0 errors |
| lock table spec through HeldMode observer is NOT automatic (tier honesty of strict_2pl_lock_table) | yes | r8_locktable.dfy: a correct straightforward implementation without proof hints fails 3 postconditions (Valid(lt') in Acquire and ReleaseAll; granted <==> CompatibleReq). It needs a `var w :\| w in lt.sh[k] - {t}` witness, two forall statements and set-membership asserts, about 30 lines in all |
| multi-line ensures forall without parentheses | **no** | r8_locktable.dfy first version: `ensures forall u, j :: HeldMode(lt', u, j) ==\n (if granted ...)` -> Warning: unusual indentation in body of forall ... do you perhaps need parentheses? (an error under the checker's warnings-as-errors). Fixed with `forall u, j :: (HeldMode(...) == (...))` |
| lemma recursion on a datatype argument needs explicit decreases | **no** | r7_rename.dfy: recursive call CrashSafe(Rename(d0, ops[0]), ops[1..], k - 4) without a decreases clause -> Error: cannot prove termination; try supplying a decreases clause. `decreases \|ops\|` in the frozen signature fixes it |
| crash-safe rename over a sequence: exact commit-point statement provable, stub fails | yes | r7_rename.dfy: lemma {:induction false} CrashSafe ensures Recover(Run(d0, ops, k)) == Renames(d0, ops[..(k + 3) / 4]) with Run recursing on ops (k <= 4 -> Partial, else recurse with k - 4). The solution (about 10 lines, 4 seq-extensionality asserts) verifies, and the empty stub fails both ensures (8 verified, 2 errors) |
| crash during redo with per-page partial progress (reshaped idempotent_redo_pagelsn) | yes | r6_redo_partial.dfy: requires forall p :: p in d ==> exists m :: 0 <= m <= \|L\| && mix[p] == Partial(d[p], p, L, m) ensures Redo(mix, L) == Redo(d, L). It needs the solution's forall statement + `var m :\|` + 3 helper lemmas Split/Covered/Skip (about 30 lines): 13 verified. The empty {:induction false} stub fails. |
| {:induction false} lemma with decreases \|p\| (Final(db, p + q) == Final(Final(db, p), q)) | yes | draft probe p2/p1: lemma {:induction false} FinalAppend ... { if p == [] { assert p + q == q; } else { assert (p + q)[1..] == p[1..] + q; FinalAppend(Apply(db, p[0]), p[1..], q); } } verified |
| existential elimination from set-comprehension membership (TwoCycle) | yes | re-ran p4_twocycle.dfy: TwoCycle with `var i, j :\| 0 <= i < j < \|h\| && Conflict(h[i], h[j]) && (h[i].t, h[j].t) == (a, b)` verifies, and TwoCycleEmpty (empty body) fails: 4 verified, 1 error (the intended stub) |
| concrete view-equivalence and edge facts are automatic (not usable as holes) | yes | re-ran p3_concrete.dfy: ViewEqProbe (Final and ReadsOf of R1 W2 W1 W3 vs T1T2T3) verifies with an empty body. CycleProbe ((1,2) and (2,1) in PrecEdges(H)) fails empty (2 errors), so the edges need explicit index asserts |
| subset type over maps, map merge +, disjointness !! | yes | re-ran p5_skew_sol.dfy: type DB = m: map<nat, int> \| 0 in m && 1 in m witness map[0 := 1, 1 := 1]; db + w; Writes(0, db).Keys !! Writes(1, db).Keys: 12 verified, 0 errors |
| set iteration with `var k :\| k in rem` and decreases \|rem\| in a compiled method (FCW) | yes | re-ran p8_misc.dfy: while rem != {} invariant ok <==> ... decreases \|rem\| { var k :\| k in rem; ... rem := rem - {k}; } verifies. The only error is the intended Inv := true stub at InvSafe (5 verified, 1 error) |
| forall statement over map keys proving map-comprehension equality | yes | re-ran p7_redo_sol.dfy: 12 verified, 0 errors. r6_redo_partial.dfy uses the same pattern: forall p \| p in d ensures Redo(mix, L)[p] == Redo(d, L)[p] { ... } |
| nested-loop set accumulation with pair-comprehension invariant (precedence builder) | yes | re-ran p10_build.dfy: invariant g == EdgesUpTo(h, j, i); assert EdgesUpTo(h, j, j) == EdgesUpTo(h, j + 1, 0); 3 verified, 0 errors |
| datatype update and string-keyed map algebra | yes | r7_rename.dfy: d.(journal := Some(Intent(o.a, o.b, ino))), Disk(d.dir[o.b := ino] - {o.a}, None) with map<string, nat>; resolves and verifies |
| map update extensionality is automatic | yes | draft probe: lemma UndoRedo requires db[p] == before ensures db[p := after][p := before] == db {} verified with an empty body, so it cannot be used as a hole (single undo steps are free; the work is the reverse-order induction) |

**Open questions for the topic pilot:**

- Easy count is 4 against a target of 3. write_skew_witness is kept as an easy: its only hole is a witness, and it is the only problem that shows SI's anomaly concretely. Drop it to reach exactly 3?
- aries_lite_recovery is at the upper end of the band. If authoring shows it running past 2 h, freeze 'loser updates to each page form a one-txn suffix' as a precondition in place of Strict, and drop the LoserSuffix milestone.
- Topic boundaries: topic 11 owns two-phase commit, and topic 13 owns the buffer pool with LRU. wal_rule_invariant models the cache only as volatile state, which should keep the overlap small. The two topic authors should still cross-check.
- Resource limits: every reviewer and draft probe passed at --resource-limit 10000000. conflict_serializability_theorem, strict_2pl_serializable, aries_lite_recovery and recovery_idempotent_with_clrs were not prototyped end to end. Calibrate their limits while authoring, and make Replay/Recover opaque if the per-page lemmas hit the limit.
- Provided proved helpers (FinalAppend in adjacent_swap_equivalence; RankedAcyclic in strict_2pl_serializable and timestamp_ordering_serializable) sit outside spec regions as given code. Confirm that check.py and guide_sync accept a problem.dfy that ships a proved lemma, which the learner may delete harmlessly.

<details><summary>Reviewer's changes to the draft</summary>

- lock_grant_check: removed 'Optionally BANNED: forall'. BANNED matches outside spec regions, so it would ban the loop invariant the learner needs. Added a `blocker` output (the txn to wait for), so a compiled forall one-liner no longer covers the whole spec.
- strict_2pl_lock_table: replaced the ambiguous Holds(lt, u, k, m) observer with HeldMode(lt, u, k): Option<Mode>, which settles whether X implies S. Ensures are stated per (u, j) with Upgrade, and CompatibleReq is defined. Probe r8 confirms the tier: a correct implementation fails 3 postconditions without witness/forall hints, and the full solution of about 30 lines verifies. Noted that the ensures must be parenthesized (unusual-indentation warning seen).
- Froze one lock representation (LockTable + HeldMode + Valid + CompatibleReq) across strict_2pl_lock_table, strict_2pl_no_dirty_reads and strict_2pl_serializable, which settles the draft's open question.
- idempotent_redo_pagelsn: reshaped part (2). The draft's crashed page was d[p] or the fully redone page, a one-line corollary of (1). Now any per-page partial redo Partial(d[p], p, L, m) is allowed, which is what the crash model says. Probe r6: the stub fails and a 3-helper solution of about 30 lines verifies.
- Unified the pageLSN convention: pages carry n: nat = prefix length (record i is redone iff i >= n). This replaces the draft's mix of 'prefix length' (modeling rule, ARIES, CLR) and 'plsn = -1 / last index' (idempotent redo, WAL invariant). Updated wal_rule_invariant (WritePage guard n <= flushed) and idempotent_redo_pagelsn to match.
- crash_safe_rename_sequence: the statement is now exact, Recover(Run(d0, ops, k)) == Renames(d0, ops[..(k+3)/4]) (the intent write is the commit point), replacing the weaker disjunction. Run recurses on ops (no div/mod in definitions), and `decreases |ops|` is in the signature (termination error seen without it). Recover idempotence and crash during Recover are dropped as spec lemmas because they verify with empty bodies, and they become guide probes. Probe r7: the solution verifies and the stub fails. Recover stays frozen, which settles the draft's open question.
- adjacent_swap_equivalence: FinalAppend is now given proved as context, since M14 already teaches append induction. The learner writes the ReadsOf analogue and the split/case analysis. Time 12-18 min.
- conflict_serializability_theorem: replaced the SubEdges milestone (PrecEdges(Rest) <= PrecEdges(h), which needs a painful filter index correspondence) with a recursive Fwd characterization and a CommutePast milestone. Equivalence over all db is kept (needed for Context). Time 1.5-2 h.
- Path-induction duplication: the ranked-path acyclicity argument is taught only in wait_die_acyclic. strict_2pl_serializable and timestamp_ordering_serializable get it as a provided proved helper (RankedAcyclic), so their holes are the domain edge lemmas. TO time lowered to 30-60 min, and its PathForward/NoCycle milestones were removed or folded in.
- occ_backward_validation: time lowered from 45-75 to 30-60 min (the re-ran solution is about 20 lines plus about 10 for the skew part). It stays hard for the Frame generalization and the function-typed model.
- aries_lite_recovery: Recover is now frozen page-wise, and a PageProjection milestone was added (5 milestones), so no map-level undo lemma is needed. Faithful and WALConsistent are spelled out.
- recovery_idempotent_with_clrs: the ensures now also requires Recover(pg', L + clrs[..c]) == (v, clrs[c..]). Repeated crashes then follow by induction, and a Recover with the right value but garbage CLRs is ruled out. ReplayCLRs is stated precisely.
- strict_2pl_no_dirty_reads, wal_rule_invariant, snapshot_read_visibility, first_committer_wins_commit and timestamp_ordering_serializable: tightened statements (explicit guards, Visible definition, Installed spec function, chains created if absent, 'absent' in place of int -1 defaults, nat timestamps). wait_die ts is now map<TxId, nat> and its time is lowered to 8-12 min.
- features_checked: re-verified 5 claims with new probes r1-r5 (return syntax: the real message is 'closeparen expected', not 'openparen expected'; unbounded compiled quantifier; compiled Losers comprehension and stub failure; Option destructor guard; function-typed field compiled and run). Re-ran all 10 draft probes and confirmed their results (errors only in the intended stubs). Added new evidence: unbounded compiled set comprehension (the Losers trap), lemma termination with a datatype argument, multi-line ensures indentation warning, lock-table honesty, rename and partial-redo feasibility.
- Duplicates checked against dafny/INDEX.md: nothing overlaps (M44 reachability uses least predicates and M45 all-distinct uses pair loops, neither transactional). Within the topic, the remaining overlaps (snapshot_read_visibility vs mvcc_snapshot_consistency; idempotent_redo vs ARIES/CLR redo) are specific-then-general, with the general versions marked as such.
- Counts unchanged: 4 easy, 12 medium, 7 hard. No existing problems are absorbed.

</details>
