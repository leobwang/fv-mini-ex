# Dafny 21 · File systems

Catalog section for `dafny/medium|hard/21_file_systems/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E137, E138, E139, M248. Learner on M248: solved in 1 verifier run, 0 hints, about 8 min, every checkpoint it tried matched the documented message.)

- **Layout.** Each problem has no `module` and no imports. It is self-contained and redefines what it needs in its own `// BEGIN SPEC … // END SPEC` region (core Dafny 4.11 only). Line 1 is `// <ID> | <Title> | <time> | <constructs…>, file systems`. Then come GOAL, GUIDE, then one `/* SKELETON · <Name> */` per learner-written item, placed just above that item's frozen spec. The guide is `module <ID>Guide`, with a header block, then "the guide's own objects", then Part R, then Part W.
- **Frozen namespace vocabulary** (copy it word for word): `type Ino = nat`, `type Name = string`, `const ROOT: Ino := 0`, `datatype Inode = Dir(entries: map<Name, Ino>) | File(size: nat)` (add `parent: Ino` / `Symlink(...)` only where the catalog says so), `type FS = map<Ino, Inode>`.
- **Option.** Use `datatype Option<T> = None | Some(v: T)`, which is what M248 and the catalog use. E137 alone uses `Some(value: T)`. Use `v` from now on, and never mix the two within one problem.
- **Lookup.** `function Lookup(fs, d, n): Option<Ino>` is compiled, with the body `if d in fs && fs[d].Dir? && n in fs[d].entries then Some(fs[d].entries[n]) else None`. Keep that guard order.
- **Walk.** `ghost function Walk(fs, cur, p: seq<Name>): Option<Ino>` with `decreases |p|`. It is defined as `if |p| == 0 then Some(cur) else match Lookup(fs, cur, p[0]) case None => None case Some(c) => Walk(fs, c, p[1..])`. Resolvers stay front-recursive like this, and specs never put `ghost` on `Lookup`.
- **Crash model** (E139; reuse it verbatim and extend it, never redefine it):
  - `type Blk = int`, `type Disk = seq<Blk>`, `datatype Write = Write(addr: nat, val: Blk)`.
  - `ghost predicate InBounds(d, ws)` is `forall i: nat :: i < |ws| ==> ws[i].addr < |d|`.
  - `function Apply(d, ws)` has `requires InBounds`, `ensures |Apply(d, ws)| == |d|` and `decreases ws`. It peels from the front: `Apply(d[ws[0].addr := ws[0].val], ws[1..])`.
  - `function Crash(d, ws, k) = Apply(d, ws[..k])` for `k <= |ws|`. This is the topic's form of BUILD_SPEC §13's `Crash(s)`. Recovery is a function of the crashed `Disk`.
  - `Untouched(d, ws, a)` already exists as a lemma name. A later problem that needs it restates it in its own spec, with its proof after END SPEC.
- **Bitmap** (E138): `const NB: nat := 16`. The meaning is `ghost function Used(bm: seq<bool>): set<nat>` with `requires |bm| == NB` and body `set b: nat | b < NB && bm[b]`. Methods take an `array<bool>` and state `Used(bm[..])` against `Used(old(bm[..]))`. Count ensures need the `!bm[b]` / `bm[b]` requires.
- **Typed binders, always.** Write `forall i: nat ::` and `set b: nat |`. An untyped binder that a set comprehension needs is a resolution error ("must be finite … can't figure out how to produce a bounded set").
- **SKELETON style.**
  - Numbered steps, each ending in right-aligned entry tags (`R1`, `R4, R3, R2`). Each step states a role ("finishing the walk from here gives the answer"), not code. The exact form goes in H3.
  - The `Checkpoints.` paragraph gives the exact verifier messages for each omitted step, with the related location. Check them with `tools/check-file` on copies of the solution.
  - Hints: H1 names the idea and entries, H2 sketches the code, H3 gives near-literal code.
- **Learner-added clauses.** A clause the learner must add to a frozen header (for example `decreases ws` on a lemma) goes on its own line after `// END SPEC`, before `{`. The SKELETON says so.
- **Guide placeholders: never inodes, paths, disks or blocks.** Used so far:
  - a process table: `Maybe = Nothing | Just(x)`, `Proc = Running(fds) | Zombie(status)`, `PT`;
  - theatre seats: `SEATS = 8`, `Taken`;
  - `Total`, `TotalUpto`, `Add(x, ns)`, and lamps `Run(l, ps)` (for Apply);
  - `Res = Bad | Ok(val)`, `Total(acc, s)`, `Checked(acc, s)`, and a compiled `Price(m, k)` (for Lookup and Walk).

  Pick new placeholders per problem in the same spirit (OS or everyday objects), and keep Part W on objects outside the exercise.
- **Measured: what automation closes.**
  - `Walk(fs, cur, p[i..])` unfolds one name by itself, with no slice-identity assert. The catalog's M248 "trap" about a slice assert is false; correct it there and do not repeat it.
  - A one-write array update closes set equations and `+{b}` / `-{b}` cardinalities with no step.
  - Non-recursive `Crash` unfolds by itself.
  - Lemma requires on `ws[1..]` and `ws[..k]` follow by themselves from a `forall` over `ws`.
  - Last-element recursions DO need `assert s[..k+1][..k] == s[..k];`.
- **Measured: what does not close.**
  - Without `{:induction false}` (and with `decreases`), auto-induction proves Untouched. So every learner induction lemma carries `{:induction false}`.
  - A recursive call with a changed first argument fails the default measure ("cannot prove termination"). Add `decreases <plan>`.
  - The prefix invariant `Walk(fs, ROOT, p[..i]) == Some(cur)` is not maintained. Iterate front-recursive specs with "what is left": `Walk(fs, ROOT, p) == Walk(fs, cur, p[i..])` plus `i <= |p|`.
- **Recurring traps to document:**
  - guard order `d in fs && fs[d].Dir?` (otherwise "element might not be in domain" or "destructor 'entries' …");
  - calling a ghost function in code ("allowed only in specification contexts");
  - a failed lookup must `return` (otherwise the invariant is not maintained);
  - a crash lemma applied to the whole plan instead of `ws[..k]`;
  - a compiled recursive copy of `Walk` passes `./check`. State "one while loop, no recursion" in the GOAL and the Traps, since the checker cannot enforce it.
- **Learner feedback.**
  - M248 was easier than its label because W1 was the solution almost line for line. Later mediums' W entries should combine the constructs on a shape that differs from the exercise's (other recursion order, different early-exit condition, or an extra invariant). Nothing should be copyable.
  - The learner never needed `ANNOTATION_EFFECTS.md`. Keep the link, and keep each cheatsheet self-sufficient.
  - memguard can queue `./check` for about 70 s. That is not a problem defect.

Files read: /home/leobwang/code/learn/fv-mini-ex/dafny/easy/E137_directory_lookup, E138_bitmap_as_a_set, E139_untouched_block_survives_crash, /home/leobwang/code/learn/fv-mini-ex/dafny/medium/21_file_systems/M248_path_walk_iterative, /home/leobwang/code/learn/fv-mini-ex/plan/catalog/dafny/21_file_systems.md, /home/leobwang/code/learn/fv-mini-ex/plan/BUILD_SPEC.md (§8.1 and §13). No files were edited.


**Scope:** Teaches file-system correctness as spec-level state machines over an inode table, directory maps, block bitmaps and a block-addressed disk with an explicit crash model. It covers path resolution (., .., symlink budgets), tree, reachability and link-count invariants, allocation and fsck consistency, extents, copy-on-write refcounts, log-structured cleaning, physical journaling, ordered-mode data safety and soft-updates write ordering. Boundaries: string-level, path-keyed canonicalization, RESOLVE_BENEATH/IN_ROOT and their fuel-monotonicity lemma belong to 15_security_and_sandboxing. Logical/ARIES-style WAL with LSNs, pageLSN idempotence and the intent-journal rename sequence (M128 there) belong to 14_transactions_and_recovery. B-trees, buffer pools and LSMs belong to 13_storage_engines_and_indexes. Here everything goes through inodes, and the journal is a physical block journal (jbd2-like).

**Libraries and features:** Dafny 4.11.0 core only (no standard libraries). Features used: datatypes with map/seq/set fields and datatype update; map update, `- {k}` and comprehension; set comprehensions over pairs and names, and their cardinality; seq slicing and seq(n, f); Option/Result-style datatypes; recursive functions with lexicographic `decreases fuel, |p|`; `{:induction false}` lemmas; ghost witnesses (exists, then `:|` in lemmas and ghost code only); arrays with nested loops; one class with ghost state (inode table); ghost method parameters.

**Modeling rules** (every problem in this topic states these):

- Inodes: `type Ino = nat`, `const ROOT: Ino := 0`. Spec-level problems use an inode table `map<Ino, Inode>`. Executable problems use `seq`/`array` indexed by inode number, with a fixed NI = 8 inodes. Each problem's frozen spec gives its own `Inode` datatype, for example `Dir(entries: map<Name, Ino>, parent: Ino) | File(...) | Symlink(target: seq<Name>, absolute: bool)`.
- Names and paths: `type Name = string`. A directory entry map never contains "", ".", ".." or a name with '/'. Paths are already split into `seq<Name>`, so there is no string parsing. Only the resolver interprets "." and "..", through an explicit `parent` field. Root's parent is ROOT, so ".." at the root stays at the root. A lookup starts at ROOT unless the spec gives a start inode.
- Symlinks: an expansion replaces the component with the target followed by the rest of the path. An absolute target restarts at ROOT. A relative target continues from the directory that holds the link; relative targets appear only in the realpath hard problem. Each expansion costs one unit of fuel. The frozen bound is MAXSYMLINKS = 40, the Linux value, which topic 15 also uses. When the budget runs out the result is ELOOP. Results are the datatype `Found(ino) | ENOENT | ENOTDIR | ELOOP`.
- Links: hard links to directories are forbidden, so the directory graph is a tree. A file's nlink counts only the directory entries that name it, never ".", ".." or open descriptors. Acyclicity is stated by a ranking witness (`exists depth: map<Ino, nat>` that strictly increases along every directory entry), never by an unbounded parent walk. Reachability is stated by an existential name path (`exists p :: Walk(fs, ROOT, p) == Some(i)`).
- Blocks: NB = 16 blocks numbered 0..NB-1, with integer contents. A bitmap is a `seq<bool>` or `array<bool>` of length NB, and bitmap[b] means allocated. A general NB or pool size appears only in the hard problems. No floats appear anywhere.
- Crash model (frozen, the same in every crash problem): the disk is a `seq<Blk>` of fixed length. Blk is int unless the problem freezes a block datatype. An operation is a planned `seq<Write>` of single-block writes `Write(addr, val)`. Each write is atomic, so no block is ever torn. Writes reach the disk in program order, as if a barrier followed every write, so they never reorder. A crash after k writes, for any 0 <= k <= |plan|, leaves exactly `Apply(d, plan[..k])`. All volatile state is lost: caches, open counts and in-memory tables. Recovery is a pure function of the crashed disk. A crash during recovery is considered only where the problem says so (journal_replay_idempotent, journal_atomic_transactions).
- Journal: physical full-block records, each carrying a home address and the absolute new contents. A commit is a single block write. The journal region never wraps and is sized to fit, so no space is reclaimed or reused after a checkpoint. Recovery replays every committed transaction in log order and ignores an uncommitted tail. There are no LSNs, checksums or revoke records.
- Single-threaded: no concurrency. Each operation is one atomic state transition, except where the crash model splits it into writes.
- Safety only: invariant preservation, refinement of a recursive spec, and properties of the form "at every crash point, the (recovered) disk satisfies P". No liveness or progress claims.
- Every bound variable in a spec quantifier gets an explicit type (`forall i: Ino, b: nat :: ...`). Without one, Dafny can infer int and report a subset-constraint error on the nat-typed predicate call.
- Auto-induction: Dafny proves simple inductive lemmas, and function postconditions proved through a function's own recursive calls, without help. State a correctness property of a learner-written recursive function as a separate `{:induction false}` lemma, never as an `ensures` on the function.
- No `:|` in compiled functions (Dafny requires the value to be uniquely determined). Pass the chosen value (for example a free block) as a parameter with a `requires`, or make the function ghost.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E137 | Directory lookup | easy | 1-2 min |  |
| E138 | Block bitmap as a set | easy | 1-2 min |  |
| E139 | Untouched blocks survive a crash | easy | 2-3 min |  |
| M248 | Iterative path walk | medium | 8-12 min |  |
| M249 | Path concatenation and .. at the root | medium | 10-15 min |  |
| M250 | Symlinks: ELOOP is a budget, not a cycle detector | medium | 10-15 min |  |
| M251 | mkdir and rmdir keep a connected tree | medium | 15-20 min |  |
| M252 | Link counts equal directory entries | medium | 15-20 min |  |
| M253 | ext4 orphan chain | medium | 15-20 min |  |
| M254 | Inode generations and stale handles | medium | 12-18 min |  |
| M255 | Bitmap agrees with block lists | medium | 15-20 min |  |
| M256 | fsck pass 5: rebuild and compare the bitmap | medium | 15-20 min |  |
| M257 | Extent map insert with merge | medium | 10-15 min |  |
| M258 | Clone and delete keep refcounts exact | medium | 15-20 min |  |
| M259 | Physical journal replay is idempotent | medium | 15-20 min |  |
| M260 | Two-block journaled transaction | medium | 15-20 min |  |
| M261 | Ordered mode never exposes stale data | medium | 10-15 min |  |
| M262 | Crash-safe rename | medium | 12-18 min |  |
| H143 | realpath: resolve and canonicalize through inodes | hard | 1-1.5 h |  |
| H144 | Directory rename keeps the tree acyclic | hard | 1-2 h |  |
| H145 | fsck: clone multiply-claimed blocks | hard | 1-1.5 h |  |
| H146 | Copy-on-write write isolation | hard | 1-1.5 h |  |
| H147 | LFS segment cleaner | hard | 1-1.5 h |  |
| H148 | Journaled transactions are atomic and durable | hard | 1.5-2 h |  |
| H149 | Soft-updates rename: crashes only leak | hard | 1-1.5 h |  |

#### E137 · Directory lookup

`directory_lookup` · easy · 1-2 min

- **Spec:** Frozen: `type Ino = nat`, `type Name = string`, `datatype Inode = Dir(entries: map<Name, Ino>) | File(size: nat)`, `type FS = map<Ino, Inode>` and a generic `Option<T>`. The learner writes the body of `function Lookup(fs: FS, d: Ino, n: Name): Option<Ino>`. Frozen ensures: `Lookup(fs, d, n).Some? <==> (d in fs && fs[d].Dir? && n in fs[d].entries)` and `Lookup(fs, d, n).Some? ==> Lookup(fs, d, n).v == fs[d].entries[n]`.
- **Constructs:** map membership and lookup guarded by a datatype discriminator (`d in fs && fs[d].Dir?`), Option result; introduces the topic's inode-table model
- **Notes:** Warm-up for the inode-table vocabulary that every namespace problem uses. The body is a hole with placeholder `None`, so the stub fails on the iff. Trap: indexing `fs[d].entries` before checking `fs[d].Dir?` gives a destructor precondition error.

#### E138 · Block bitmap as a set

`bitmap_as_a_set` · easy · 1-2 min

- **Spec:** Frozen: `const NB: nat := 16` and `ghost function Used(bm: seq<bool>): set<nat> requires |bm| == NB { set b: nat | b < NB && bm[b] }`. Implement `method MarkUsed(bm: array<bool>, b: nat)` (requires bm.Length == NB, b < NB and !bm[b]; modifies bm; ensures `Used(bm[..]) == Used(old(bm[..])) + {b}`) and `method MarkFree(bm: array<bool>, b: nat)` (requires bm[b]; ensures `Used(bm[..]) == Used(old(bm[..])) - {b}`).
- **Constructs:** set comprehension as the abstraction of a bitmap, `modifies` + `old(bm[..])` in a set-valued postcondition
- **Notes:** Introduces the bitmap-to-set abstraction that the later bitmap and fsck problems use. Reviewer probe r1_easy.dfy: `bm[b] := true;` alone verifies and the empty body fails, so the problem is honestly easy. The lesson is reading the abstraction, not writing a proof.

#### E139 · Untouched blocks survive a crash

`untouched_block_survives_crash` · easy · 2-3 min

- **Spec:** Frozen crash model: `datatype Write = Write(addr: nat, val: int)`, `type Disk = seq<int>`, `InBounds(d, ws)`, a recursive `Apply(d, ws)` (applies writes left to right and preserves length) and `Crash(d, ws, k) = Apply(d, ws[..k])` for k <= |ws|. Prove `{:induction false} lemma Untouched(d, ws, a)`: if a < |d| and no write in ws has addr a, then `Apply(d, ws)[a] == d[a]`. Then prove the corollary `CrashUntouched`: the same holds for `Crash(d, ws, k)` at every k <= |ws|.
- **Constructs:** lemma by induction on a write sequence (recursive call on ws[1..]); introduces the topic's frozen crash model (atomic block writes, program order, crash after any prefix)
- **Notes:** Warm-up for the crash model of the journal, ordered-mode and soft-updates problems. Reviewer probe r1_easy.dfy: Untouched fails with an empty body even WITH auto-induction, because the quantified precondition blocks it. One recursive call proves it, and the corollary is one call `Untouched(d, ws[..k], a)` (its empty body also fails). Rejected candidate: the single-write fact `Apply(d, [w])[a]`, which auto-proves.

#### M248 · Iterative path walk

`path_walk_iterative` · medium · 8-12 min

- **Spec:** Frozen: the Dir/File inode table, `Lookup`, and the recursive spec `function Walk(fs: FS, cur: Ino, p: seq<Name>): Option<Ino>`. An empty path returns Some(cur). Otherwise Walk looks up p[0] in cur and recurses on p[1..], and a missing entry or a non-directory gives None. Implement `method Resolve(fs: FS, p: seq<Name>) returns (r: Option<Ino>)` with a single while loop and no recursion, ensuring `r == Walk(fs, ROOT, p)`.
- **Constructs:** loop invariant relating an iterative state to a recursive spec on the remaining suffix (`Walk(fs, ROOT, p) == Walk(fs, cur, p[i..])`), slice identity `p[i..][1..] == p[i+1..]`, early return on a failed lookup
- **Notes:** The SKELETON gives the invariant's role and H3 its exact form. Trap: without the slice-identity assert, the verifier cannot prove the invariant is maintained. A spec of `r.Some?` alone would accept a resolver that returns Some(ROOT); the equality to Walk rules out trivial answers. Draft probe p1_model.dfy verified the solution shape. The first namespace loop; realpath_canonical generalizes it.

#### M249 · Path concatenation and .. at the root

`path_concat_and_dotdot` · medium · 10-15 min

- **Spec:** Frozen: `Dir(entries, parent)`, a resolver `Walk(fs, cur, p)` that also interprets "." (stay) and ".." (go to fs[cur].parent), and the root convention `ROOT in fs && fs[ROOT].Dir? && fs[ROOT].parent == ROOT`. Prove `{:induction false} lemma WalkAppend`: `Walk(fs, cur, p + q) == Walk(fs, c, q)` when `Walk(fs, cur, p) == Some(c)`, and `Walk(fs, cur, p + q) == None` when `Walk(fs, cur, p) == None`. Prove `{:induction false} lemma DotDotAtRoot`: for every k: nat and rest, `Walk(fs, ROOT, seq(k, _ => "..") + rest) == Walk(fs, ROOT, rest)`.
- **Constructs:** induction on a seq with concatenation (`(p + q)[1..] == p[1..] + q`), Option chaining in a postcondition, induction on k with `seq(k, f)` comprehensions
- **Notes:** Teaches the compositional lemma that realpath_canonical and mkdir_rmdir_tree_invariant reuse. Draft probe: WalkAppend with an empty body fails, and one slice assert plus a recursive call verifies. DotDotAtRoot verified with one extensionality assert per step. Keep both lemmas {:induction false}. Distinct from topic 15's canonicalization: here ".." follows the inode's parent field, not a string pop.

#### M250 · Symlinks: ELOOP is a budget, not a cycle detector

`symlink_budget_and_loops` · medium · 10-15 min

- **Spec:** Frozen: inodes `Dir(entries, parent) | File(size) | Symlink(target: seq<Name>)` (absolute targets only), the result datatype `Found(ino) | ENOENT | ENOTDIR | ELOOP`, `const MAXSYMLINKS := 40`, and `function Resolve(fs, cur, p, fuel)` with `decreases fuel, |p|`. A symlink component expands to target + rest from ROOT and costs one fuel, and expanding with no fuel left gives ELOOP. Frozen instances: `Loop` (/a -> /b, /b -> /a) and `Chain` (/a -> /b -> /c -> /f, f a file). Prove (1) `LoopIsELOOP`: `Resolve(Loop, ROOT, ["a"], fuel) == ELOOP` for every fuel: nat; (2) `ChainNeedsBudget`: `Resolve(Chain, ROOT, ["a"], fuel) == (if fuel >= 3 then Found(f) else ELOOP)` for every fuel, so an acyclic chain longer than the budget also gives ELOOP, and with MAXSYMLINKS it resolves.
- **Constructs:** lemma induction on fuel with a step of 2 (mirroring two expansions), a one-expansion helper lemma with a seq-literal identity (`[t] + [n][1..] == [t]`), case split on the fuel threshold, error-result datatype
- **Notes:** Reshaped by the reviewer: the draft's fuel-monotonicity lemma (Mono) duplicates topic 15 H074(b), which proves fuel monotonicity for a lexicographic symlink resolver. Reviewer probes r2_sym.dfy and r3_chain.dfy: LoopIsELOOP verifies with two literal asserts and the call on fuel - 2, and ChainNeedsBudget verifies with a Step lemma called three times. Both empty bodies fail, and so does a version with only the literal asserts. Domain point: Linux returns ELOOP for both cycles and chains that are too long. The resolver also handles "." and "..", which these instances do not use.

#### M251 · mkdir and rmdir keep a connected tree

`mkdir_rmdir_tree_invariant` · medium · 15-20 min

- **Spec:** Frozen: `Dir(entries, parent) | File(size)`, the name-only `Walk(fs, cur, p)`, and `ghost predicate TreeWF(fs)`. TreeWF holds when ROOT is a directory whose parent is ROOT; every entry target is in fs and is not ROOT; a directory child's parent field names the directory that holds the entry; each directory is named by at most one (dir, name) pair; `exists depth: map<Ino, nat> :: Ranked(fs, depth)` (depth strictly increases along every entry); and Reachable, meaning every i in fs has some p with `Walk(fs, ROOT, p) == Some(i)`. Frozen ops: `Mkdir(fs, d, n, f)` (d a directory, n not in d, f fresh and not ROOT) and `Rmdir(fs, d, n)` (the target c is an empty directory, and both the entry and c are removed). Prove `TreeWF(fs) ==> TreeWF(Mkdir(...))` and `TreeWF(fs) ==> TreeWF(Rmdir(...))` under their preconditions.
- **Constructs:** existential witnesses of two kinds (a ranking map built as `depth[f := depth[d] + 1]`, and a name path `p + [n]`), induction lemma that old walks survive a map update (Mkdir adds an unused name; Rmdir removes a leaf, so a walk through c must end at c), `:|` elimination
- **Notes:** Reshaped by the reviewer. Probe r5_tree.dfy: with only the ranking witness, both lemmas need just two lines (`var depth :| ...; assert Ranked(..., depth')`), because every other clause auto-proves. That is too thin for medium. Probe r7_reach.dfy: Reachable does not auto-prove (empty body fails on the exists), and the helper 'old walks survive Mkdir' needs the frozen clause 'entry targets are in fs'. Solution path: two witness lines per op plus two {:induction false} walk lemmas, one per op, by induction on p. Teaches the ranking witness that rename_directory_acyclic needs.

#### M252 · Link counts equal directory entries

`link_count_equals_entries` · medium · 15-20 min

- **Spec:** Frozen: `Dir(entries) | File(nlink: nat, size: nat)`; `ghost function Links(fs, i): set<(Ino, Name)>` = the set of (d, n) with fs[d] a directory and fs[d].entries[n] == i; `ghost predicate NlinkOK(fs)` = every entry target is in fs, and every file i has `fs[i].nlink == |Links(fs, i)|`. Frozen ops: `Link(fs, d, n, i)` adds an entry for file i and increments nlink, with n not already in d. `Unlink(fs, d, n)` removes an entry that names a file and decrements nlink, and it removes the inode from fs when nlink reaches 0. Prove that both preserve NlinkOK.
- **Constructs:** set comprehension of pairs, cardinality of `S + {x}` / `S - {x}` with x not in / in S, set extensionality for the files whose link sets do not change
- **Notes:** Draft probe p1_model.dfy: LinkAdds with one set-equality assert verifies, and the empty body fails. The learner must also show `Links(fs', j) == Links(fs, j)` for j != i, which takes a forall statement with an extensionality assert. When Unlink removes the inode, the learner must show that no entry still names it, because nlink == 0 means the link set is empty. Directories have no nlink, per the topic rules.

#### M253 · ext4 orphan chain

`orphan_chain_recovery` · medium · 15-20 min

- **Spec:** Frozen model of ext4's on-disk orphan list, which holds inodes unlinked while still open: `const NONE := 0`, `datatype Disk = Disk(head: nat, next: map<nat, nat>)`, and `ghost predicate Chain(d, c: seq<nat>)`. Chain holds when head is c[0] (or NONE if c is empty), next links consecutive elements, the last element links to NONE, and the elements are distinct and never NONE. (1) Implement `method Recover(d: Disk, ghost c: seq<nat>) returns (found: set<nat>)`, which walks next from head. It requires Chain(d, c) and ensures `found == set k | 0 <= k < |c| :: c[k]`, so recovery frees exactly the orphans. (2) Prove `RemoveFromChain`: unlinking element c[k] (head := c[1] if k == 0, else next[c[k-1]] := next[c[k]]) gives `Chain(d', c[..k] + c[k+1..])`.
- **Constructs:** ghost method parameter and ghost loop index tying a pointer walk to a ghost sequence, termination by `decreases |c| - k`, seq slicing in a structural invariant
- **Notes:** Reshaped after the draft's tier probe. The abstract orphan-set state machine auto-proves with empty bodies, and so does push-at-head. The holes are therefore the recovery walk (verified in p10.dfy with three invariants) and removal from the middle. The crash is implicit: open counts are volatile, so recovery frees every chained inode.

#### M254 · Inode generations and stale handles

`inode_generation_handles` · medium · 12-18 min

- **Spec:** Frozen: class `InodeTable` with `used: array<bool>` and `gen: array<nat>` (NI = 8), `ghost var Issued: set<(nat, nat)>` (every handle (ino, gen) ever returned), `predicate Live(h) = used[h.0] && gen[h.0] == h.1`, and the signatures and contracts of three members. `constructor` ensures Issued == {}. `Free(i)` requires used[i] and ensures that no issued handle of slot i is still Live. `Alloc() returns (h)` requires a free slot and ensures Live(h), `h !in old(Issued)`, `Issued == old(Issued) + {h}`, and that no handle that was issued and dead before Alloc is Live after it. The learner writes the body of `Valid()` and the method bodies (Free bumps the generation).
- **Constructs:** class with arrays and ghost state, learner-designed `Valid()` (key clause: an issued handle of a free slot has gen < gen[slot], one of a used slot has gen <= gen[slot]), search loop with a decreases clause
- **Notes:** The brief's inode-allocation problem, phrased as the NFS stale-file-handle safety property: a reused inode number must never let an old handle reach the new file. Draft probe p6_gen.dfy confirmed the class shape. The real proof needs the stronger Valid, so the SKELETON gives only its role. The frozen postconditions on Live and Issued rule out a trivially true Valid.

#### M255 · Bitmap agrees with block lists

`block_bitmap_invariant` · medium · 15-20 min

- **Spec:** Frozen: `datatype S = S(blocks: map<Ino, seq<nat>>, bm: seq<bool>)`, `Owner(s, i, b) = i in s.blocks && b in s.blocks[i]`, and the fsck invariant `Consistent(s)`. Consistent holds when |bm| == NB, every owned block is < NB, `bm[b] <==> exists i: Ino :: Owner(s, i, b)` for b < NB, no block has two owners, and no inode lists a block twice. Frozen ops: `AppendBlock(s, i, b)` (b < NB is free in bm; append b to i's list and set bm[b]) and `Truncate(s, i)` (empty i's list and clear its blocks' bits). Prove that both preserve Consistent.
- **Constructs:** invariant with an `exists` on one side of an iff, forall statements with `:|` elimination, a disjointness argument (a block cleared by Truncate has no other owner)
- **Notes:** Draft probe p9_bm.dfy: both lemmas verify at 5M with about 6 lines each (two forall statements, a `var j :| Owner(...)`, and a case on disjointness), and the empty bodies fail. Trap re-verified by the reviewer (r4_untyped.dfy): untyped quantifier variables in the frozen predicate give a nat subset-constraint error, so the spec types every bound variable.

#### M256 · fsck pass 5: rebuild and compare the bitmap

`fsck_bitmap_pass` · medium · 15-20 min

- **Spec:** Frozen: `ghost predicate Owned(tbl: seq<seq<nat>>, b: nat) = exists i :: 0 <= i < |tbl| && b in tbl[i]`, where tbl[i] is inode i's block list and every entry is < NB. Implement `method Pass5(tbl: seq<seq<nat>>, bm: array<bool>) returns (ok: bool, fixed: array<bool>)`. It requires bm.Length == NB and leaves bm unmodified. It ensures `fresh(fixed) && fixed.Length == NB && forall b: nat :: b < NB ==> (fixed[b] <==> Owned(tbl, b))` and `ok <==> forall b: nat :: b < NB ==> (bm[b] <==> Owned(tbl, b))`.
- **Constructs:** nested loops over a seq of seqs building a fresh array, an `exists` over processed inodes in the outer invariant plus a slice `tbl[i][..j]` in the inner one, a comparison loop
- **Notes:** Executable counterpart of block_bitmap_invariant: fsck written as code, not as a proof about operations. Draft probe p5_fsck.dfy (the ok-only version) verified at 5M. Trap, re-verified by the reviewer: `calc` is a keyword and cannot name a variable. The iff rules out `ok := true`, and the fixed postcondition rules out a constant bitmap.

#### M257 · Extent map insert with merge

`extent_insert_merge` · medium · 10-15 min

- **Spec:** Frozen: `datatype Extent = Extent(lstart: nat, len: nat, pstart: nat)`, an ext4 extent leaf that maps logical blocks lstart..lstart+len-1 to physical blocks pstart..; `Sorted(es)` (every len > 0, and extents are ordered and non-overlapping: es[i].lstart + es[i].len <= es[j].lstart for i < j); and the recursive spec `MapOf(es, l): Option<nat>`. The learner writes the body of `function Insert(es, L, P): seq<Extent>` (requires Sorted(es) and MapOf(es, L) == None; no ensures on the function) and proves the frozen `{:induction false}` lemmas `InsertOK` (Sorted(Insert(es, L, P)) and `forall l: nat :: MapOf(Insert(es, L, P), l) == if l == L then Some(P) else MapOf(es, l)`) and `MergeKeepsSize`. MergeKeepsSize states that if some extent ends exactly at L both logically and physically (lstart + len == L and pstart + len == P), then `|Insert(es, L, P)| == |es|`.
- **Constructs:** recursive function over a sorted seq, {:induction false} induction lemmas that mirror the function's case split, a pointwise functional-equality postcondition, a structural size postcondition that forces merging, exists elimination
- **Notes:** Reshaped by the reviewer. Probe r6_extent.dfy: with the properties stated as lemmas WITHOUT {:induction false} (or as ensures on Insert), everything verifies with empty bodies once the body is written. Probe r6b.dfy: with {:induction false}, the empty bodies fail and InsertOK verifies with one recursive call under the 'no merge, not before' guard. Without the size lemma, always inserting a one-block extent would pass. A forward merge is allowed but not required. This replaces an extent binary-search lookup, which would duplicate M05.

#### M258 · Clone and delete keep refcounts exact

`cow_clone_refcounts` · medium · 15-20 min

- **Spec:** Frozen: `CountIn(l: seq<nat>, b)` and `Refs(files: seq<seq<nat>>, b)` (the number of pointers to block b over all files, defined from the end). The state is `S(files: seq<seq<nat>>, rc: seq<nat>, free: set<nat>)`, and `Inv(s)` holds when |rc| == NB, every pointer is < NB, `rc[b] == Refs(files, b)` for all b < NB, and `free == set b: nat | b < NB && rc[b] == 0`. Frozen ops, with the rc update stated as `seq(NB, b => ...)`: `Clone(s, i)` appends a copy of files[i] and increments rc for each of its blocks; `Delete(s, i)` removes files[i] from the middle, decrements rc, and adds the blocks whose rc reaches 0 to free. Prove that both preserve Inv.
- **Constructs:** counting functions over a seq of seqs, induction lemma for removing an element from the middle (`Refs(files[..i] + files[i+1..], b) + CountIn(files[i], b) == Refs(files, b)`), per-block delta update of a count vector
- **Notes:** Draft probes: the clone counting identity auto-proves (p9_bm.dfy CloneAuto), so Clone alone would be easy. The delete-from-the-middle identity fails with an empty body (p10.dfy RemoveAuto), which is what makes this a medium. The CoW write itself is the hard problem cow_write_isolation.

#### M259 · Physical journal replay is idempotent

`journal_replay_idempotent` · medium · 15-20 min

- **Spec:** Frozen: the crash model from untouched_block_survives_crash, plus `LastWrite(ws, a, dflt)`, the value of the last write to a in ws, or dflt if there is none. Prove (1) `ApplyAt`: `Apply(d, ws)[a] == LastWrite(ws, a, d[a])` for every a < |d|. Prove (2) `ReplayAfterCrash`: for every k <= |ws|, `Apply(Apply(d, ws[..k]), ws) == Apply(d, ws)`, so a crash partway through a checkpoint, followed by a full re-replay, gives the same disk as one clean replay. Prove (3) `LogicalNotIdempotent`: for the frozen logical record type `Incr(addr)` with its `ApplyL`, there exist d and log with `ApplyL(ApplyL(d, log), log) != ApplyL(d, log)`.
- **Constructs:** last-writer characterisation by induction (with a prefix-split lemma), sequence extensionality to turn pointwise equality into `==` on seqs, an existential proved by an explicit witness
- **Notes:** Explains why jbd2 logs whole physical blocks: absolute records make replay restartable without LSNs. Part (3) shows the contrast. Boundary with 14_transactions_and_recovery: there, M127 makes logical redo idempotent with pageLSN guards; here there are no LSNs and idempotence comes from absolute values alone. Draft probe p2_crash.dfy: ApplyAt plus a LastWriteFix lemma verify, and the idempotence lemma fails with an empty body. Part (2) also needs Untouched-style reasoning for blocks the log never writes. Supplies the ReplayAbsorbs milestone of journal_atomic_transactions.

#### M260 · Two-block journaled transaction

`journal_two_block_commit` · medium · 15-20 min

- **Spec:** Fixed instance on a 5-block disk: blocks 0 and 1 are the home locations of A and B, blocks 2 and 3 their journal copies, and block 4 the commit flag. Frozen plan `TX(a, b) = [Write(2, a), Write(3, b), Write(4, 1), Write(0, a), Write(1, b), Write(4, 0)]` and `Recover(d) = if d[4] == 1 then d[0 := d[2]][1 := d[3]][4 := 0] else d`. Prove, for every initial disk with d[4] == 0 and every crash point k <= 6, that `Recover(Crash(d, TX(a, b), k))` has home blocks (d[0], d[1]) or (a, b), and has (a, b) whenever k >= 3 (durable once the commit write lands). Also prove `NoJournalBreaks`: when a != d[0] and b != d[1], the plan [Write(0, a), Write(1, b)] with Recover = identity has a crash point that gives (a, d[1]).
- **Constructs:** prefix-step lemma `Apply(d, ws + [w]) == Apply(d, ws)[w.addr := w.val]`, a ghost loop that enumerates crash points with per-phase invariants, an existential counterexample
- **Notes:** Draft probe p2_crash.dfy: verified with ApplySnoc and a 7-invariant ghost loop, and the empty body fails. A direct case split on k with `assert TX[..k] == [...]` is flaky (two of the seven cases failed), so the SKELETON steers to the prefix-step lemma. The fixed instance comes first; the general version is journal_atomic_transactions.

#### M261 · Ordered mode never exposes stale data

`ordered_mode_no_stale_data` · medium · 10-15 min

- **Spec:** Fixed instance on a 4-block disk: block 0 is the inode's block pointer (-1 = none, 1 = points at block 1), block 1 the data block (it holds a previous owner's stale contents), block 2 the journaled copy of the inode block, and block 3 the commit flag. Frozen: `Recover(d) = if d[3] == 1 then d[0 := d[2]][3 := 0] else d` and `NoStale(r, v) = r[0] == 1 ==> r[1] == v`. Frozen plans: ordered `[Write(1, v), Write(2, 1), Write(3, 1), Write(0, 1), Write(3, 0)]` and writeback (the same writes with the data write moved last). Prove that for every initial disk with d[0] == -1 and d[3] == 0 and every k, the ordered plan satisfies `NoStale(Recover(Crash(d, Ordered(v), k)), v)`; and that if d[1] != v, some crash point of the writeback plan violates NoStale.
- **Constructs:** safety property quantified over all crash points and the recovery function, write-ordering argument (data before the metadata commit), existential counterexample crash point
- **Notes:** Models ext4 data=ordered against data=writeback, reduced to one inode and one data block (named in the GOAL). It teaches a confidentiality-flavoured invariant (no foreign data is readable after a crash), not atomicity. It reuses the prefix-step lemma of journal_two_block_commit, which the card says the learner copies from there, hence 10-15 min. Kept separate because the property and the counterexample differ.

#### M262 · Crash-safe rename

`crash_safe_rename_sequence` · medium · 12-18 min, moved here from topic 14

- **Spec:** Disk(dir: map<string, nat>, journal: Option<Intent(src, dst, ino)>), with RenameOp(a, b). Each rename takes 4 atomic durable steps: write the intent (ino = dir[a]), set dir[b] := ino, remove a, clear the journal. Partial(d, o, r) is the disk after the first r <= 4 steps. Run(d0, ops, k) recurses on ops: Partial(d0, ops[0], k) if k <= 4, else Run(Rename(d0, ops[0]), ops[1..], k - 4). The frozen Recover finishes the journaled rename if an intent is present (dir[dst] := ino, remove src, clear the journal). ValidOps requires each src present and each dst absent at its turn. Prove `lemma {:induction false} CrashSafe(d0, ops, k) requires d0.journal == None && ValidOps(d0, ops) && k <= 4 * |ops| ensures ValidOps(d0, ops[..(k+3)/4]) && Recover(Run(d0, ops, k)) == Renames(d0, ops[..(k+3)/4]) decreases |ops|`. In words: writing the intent is the commit point, and no partial rename is ever visible after recovery.
- **Constructs:** induction over an op sequence with a k - 4 crash-point decomposition, seq-prefix extensionality ops[..(k+3)/4] == [ops[0]] + ops[1..][..(k-1)/4], datatype update, string-keyed map algebra
- **Notes:** Probe r7 (reviewer): the solution verifies in about 10 lines and the stub fails both ensures. The signature needs `decreases |ops|` (without it: 'cannot prove termination'). The statement is now exact ((k+3)/4, the journal write as commit point) instead of the draft's weaker 'either ..k/4 or ..(k+3)/4'. Run recurses on ops, so no div/mod appears in definitions. Recover stays frozen, which settles the draft's open question. Recover idempotence and crash during Recover are dropped as spec lemmas, because they verify with empty bodies (draft probe p6). They become guide probes.

#### H143 · realpath: resolve and canonicalize through inodes

`realpath_canonical` · hard · 1-1.5 h

- **Spec:** Frozen: inodes `Dir(entries, parent) | File(size) | Symlink(target: seq<Name>, absolute: bool)` and `WF(fs)`: the root is a directory and its own parent, no entry names ROOT, and a directory child's parent is the directory that holds the entry. The spec `Resolve(fs, cur, p, fuel)` handles ".", "..", absolute targets (restart at ROOT) and relative targets (continue at cur), with `decreases fuel, |p|`. `PlainWalk(fs, ROOT, q)` takes names only and returns None on ".", ".." or any symlink along q. Implement `method Realpath(fs, p) returns (r: Res, q: seq<Name>)` as one loop with no recursion. It requires WF(fs) and ensures `r == Resolve(fs, ROOT, p, MAXSYMLINKS)` and `r.Found? ==> PlainWalk(fs, ROOT, q) == Some(r.ino)`: the returned path q is canonical (no dots, no symlinks) and leads to the same inode.
- **Constructs:** loop with lexicographic `decreases fuel, |rest|`, a name stack popped on "..", a refinement invariant against a non-tail-recursive spec, WF-dependent lemmas
- **Milestones:**
  1. PlainSnoc: PlainWalk(fs, ROOT, q + [n]) is PlainWalk(fs, ROOT, q) followed by one lookup of n (the push step).
  2. PopParent: WF(fs), PlainWalk(fs, ROOT, q) == Some(c) and c != ROOT, with c a directory, imply |q| > 0 and PlainWalk(fs, ROOT, q[..|q|-1]) == Some(fs[c].parent).
  3. AtRoot: WF(fs) and PlainWalk(fs, ROOT, q) == Some(ROOT) imply q == [] (so ".." at the root leaves the stack empty).
  4. Loop invariant: Resolve(fs, cur, rest, fuel) == Resolve(fs, ROOT, p, MAXSYMLINKS) and PlainWalk(fs, ROOT, stack) == Some(cur), with an absolute symlink resetting the stack to [] and a relative one keeping it.
- **Notes:** Solution path: one while loop over (cur, rest, fuel, stack) that mirrors each Resolve case, then the milestones by induction on q (about 60-90 lines). Boundary with topic 15 H074 (RESOLVE_IN_ROOT), which also mirrors a fuel-recursive resolver in a loop: H074's tree is keyed by paths, its output is a syntactic path, and its point is containment. Here the canonical path must be rebuilt from inode parent pointers and must walk to the same inode, which needs WF (PopParent, AtRoot). The final component is always followed (no O_NOFOLLOW).

#### H144 · Directory rename keeps the tree acyclic

`rename_directory_acyclic` · hard · 1-2 h

- **Spec:** Frozen: `Dir(entries, parent) | File(size)` and `TreeWF(fs)`, which holds when: ROOT is a directory and its own parent; entry targets are in fs and are not ROOT; a directory child's parent is the directory that holds the entry; every non-root directory x has fs[x].parent in fs, as a directory whose entries name x; each directory is named by at most one (dir, name) pair; and `exists depth :: Ranked(fs, depth)`. Also frozen: `ghost predicate AncestorOrSelf(fs, c, x) := exists p: seq<Name> :: Walk(fs, c, p) == Some(x)` (names only), and `function Move(fs, sd, sn, dd, dn)`, which removes sd's entry sn naming directory c, adds dd's entry dn naming c, and sets c's parent to dd (dn not in dd; sd == dd allowed). Implement `method Rename(fs, sd, sn, dd, dn) returns (res: Result<FS>)` that walks the parent chain from dd upward. It requires TreeWF(fs) and that sd's entry sn names a directory c. It ensures `res.Err? <==> AncestorOrSelf(fs, c, dd)` (EINVAL exactly when the move would put c inside itself) and `res.Ok? ==> res.value == Move(...) && TreeWF(res.value)`.
- **Constructs:** parent-chain loop whose termination comes from a ghost ranking witness (decreases depth[x]), subtree reasoning via existential paths, constructing a new witness by shifting a subtree's depths (map comprehension), exact characterisation of an error result
- **Milestones:**
  1. ParentStep: TreeWF(fs), x a directory and x != ROOT imply depth[fs[x].parent] < depth[x] for any witness (termination of the walk).
  2. AncestorViaParents: for a directory x, AncestorOrSelf(fs, c, x) iff c == x or (x != ROOT and AncestorOrSelf(fs, c, fs[x].parent)).
  3. SubtreeClosed: every entry from a directory in the subtree of c targets the subtree, and the only entry from outside the subtree into it is sd's entry sn.
  4. ShiftedWitness: depth'[x] = depth[x] + K for x in the subtree of c (K = max(0, depth[dd] + 1 - depth[c])) and depth[x] otherwise ranks Move(...) when dd is not in the subtree of c.
- **Notes:** Solution path: a loop from dd upward with `decreases depth[x]` and invariant `AncestorOrSelf(fs, c, dd) <==> AncestorOrSelf(fs, c, x) || (some visited node was c)`, then the shifted witness plus a re-proof of the naming and parent clauses for the three changed inodes. Reviewer fix: the draft's TreeWF lacked 'the parent's entries name x', without which AncestorViaParents (right to left) is false. The frozen precondition restricts the problem to directories; renaming a file is trivial.

#### H145 · fsck: clone multiply-claimed blocks

`fsck_clone_duplicate_blocks` · hard · 1-1.5 h

- **Spec:** Models e2fsck pass 1B-1D. Inputs: `tbl: seq<seq<nat>>` (the block lists of NI inodes, entries < |data|), `data: seq<int>` (block contents), and `pool: seq<nat>` (distinct blocks < |data| that no inode references, with |pool| >= the total number of pointers). Implement `method CloneDups(tbl, data, pool) returns (tbl', data')`. It ensures: the shape is kept (|tbl'| == |tbl|, |tbl'[i]| == |tbl[i]|); contents are kept (`data'[tbl'[i][k]] == data[tbl[i][k]]` for all i, k); no block is claimed by two pointers (tbl' pointers pairwise distinct); a pointer whose block is not claimed earlier in (i, k) order is unchanged (the first claimant keeps it); every changed pointer is a pool block; and `data'[b] == data[b]` for every b not in pool.
- **Constructs:** nested loops with a growing `seen` set and a pool cursor, a pointwise content-preservation invariant across in-place copies, pairwise-distinctness invariant over a rewritten prefix
- **Milestones:**
  1. PoolFresh: a pool block at or after the cursor is not in `seen` and is referenced by no pointer of tbl or of the rewritten prefix of tbl'.
  2. ContentsKept: copying data[b] into pool[p] changes data' only at pool[p], so every already-rewritten pointer still reads its original contents.
  3. Distinct: after processing (i, k), all rewritten pointers are pairwise distinct and their set is `seen`.
- **Notes:** Solution path: one nested loop over (i, k) that keeps tbl[i][k] if it is not in seen and otherwise takes pool[p], copies the data and advances p (about 70-110 lines with the milestones). Reviewer change: the draft's final bitmap rebuild was dropped. It duplicated fsck_bitmap_pass and pushed the problem past 2 h. The 'unchanged if first claimant' and 'no collateral writes' clauses rule out cloning everything or scribbling on data. The pool precondition is the frozen form of 'enough free blocks'.

#### H146 · Copy-on-write write isolation

`cow_write_isolation` · hard · 1-1.5 h

- **Spec:** Frozen: the state of cow_clone_refcounts extended with `data: seq<int>` (NB blocks), and `Content(s, f) = seq(|files[f]|, k => data[files[f][k]])`. Implement `function Write(s, f, k, v, nb): S`. It requires Inv(s), f < |files|, k < |files[f]|, and `rc[files[f][k]] > 1 ==> nb in free`. If the block is shared (rc > 1), Write puts v in block nb, decrements the old block's rc, sets rc[nb] := 1, removes nb from free and redirects files[f][k]; otherwise it writes in place. Prove `Inv(Write(...))`, `Content(Write(...), f) == Content(s, f)[k := v]`, and `Content(Write(...), g) == Content(s, g)` for every g != f.
- **Constructs:** counting lemmas under a pointwise seq update, an argument that rc == 1 means the only reference, a free block being unreferenced, isolation postcondition over all other files
- **Milestones:**
  1. CountUpdate: CountIn(l[k := x], b) == CountIn(l, b) - (if l[k] == b then 1 else 0) + (if x == b then 1 else 0).
  2. RefsUpdate: the same delta lifted to Refs(files[f := files[f][k := x]], b).
  3. SoleReference: Inv(s), rc[b] == 1 and files[f][k] == b imply files[g][j] != b for every (g, j) != (f, k).
  4. FreeUnreferenced: b in free implies no file points to b (so writing data[nb] changes no other file's contents).
- **Notes:** Solution path: two branches (in place / allocate) and the four milestones by induction on the counting functions (about 60-100 lines). Reviewer change: the new block is a parameter nb with a requires. Probe r2_sym.dfy shows that `var x :| x in free` inside a compiled function is rejected ('must be uniquely determined'). In-place writes when rc == 1 are a frozen choice, as btrfs/ZFS-style CoW does for unshared extents. It teaches isolation under aliasing, which cow_clone_refcounts does not.

#### H147 · LFS segment cleaner

`lfs_segment_cleaner` · hard · 1-1.5 h

- **Spec:** Frozen log-structured layout: NSEG segments of SEG = 4 blocks, where the segment of address a is a / SEG. The other frozen parts are `imap: seq<seq<nat>>` (inode -> block addresses, pairwise distinct globally), `disk: seq<int>` of length NSEG * SEG, and a per-segment summary `sum: seq<seq<(nat, nat)>>` giving the owner (ino, offset) of each slot. The invariant `SumOK` says every pointer into segment s is recorded at its slot in sum[s]; stale entries are allowed. Implement `method Clean(imap, disk, sum, s, t) returns (imap', disk', sum')`. It requires SumOK, s != t, and that segment t holds no live pointer. It iterates over sum[s] only, with no full inode scan: it copies each live block (one with imap[ino][off] == its address) to the next slot of t and repoints it. It ensures that file contents are unchanged (`disk'[imap'[i][k]] == disk[imap[i][k]]`), no pointer into s remains, pointers outside s are unchanged, disk' differs from disk only inside t, and SumOK(imap', sum').
- **Constructs:** loop over a summary block with a liveness test, a slot cursor bounded by SEG, relocation invariant, maintaining a reverse map (summary) alongside the forward map (imap)
- **Milestones:**
  1. LiveInSummary: under SumOK, every pointer into s is found by the summary loop exactly once.
  2. CursorBound: the number of live entries copied so far is at most SEG, so the next slot of t is in range.
  3. ContentsKept: writing slot j of t changes no block that a pointer outside t reads.
  4. SummaryForT: the summary written for t records every pointer moved into t.
- **Notes:** Solution path: one loop over the SEG summary entries with the cursor and three invariants, then the SumOK proof for t (about 70-100 lines). Distinct from fsck_clone_duplicate_blocks: liveness comes from a reverse map (the segment summary) instead of a scan, and the goal is to evacuate a segment rather than remove aliasing. The inode map is a plain seq with no imap blocks on disk, a frozen reduction named in the GOAL. Distinct from topic 13's LSM compaction, which merges key-value runs rather than relocating blocks under a pointer map.

#### H148 · Journaled transactions are atomic and durable

`journal_atomic_transactions` · hard · 1.5-2 h

- **Spec:** Frozen: the disk is `seq<Blk>` with `Blk = Data(v: int) | JRec(home: nat, v: int) | JCommit | JEmpty`. The home region is [0, H), and the journal region [H, H + J) starts all JEmpty and is large enough for the whole log; every transaction's write addresses are < H. `Plan(txs: seq<seq<Write>>)` lists, for each transaction in order: its JRec writes at the journal tail, then one JCommit write, then its checkpoint writes to home. `Recover(d)` parses the journal from H, replays in order every record group closed by a JCommit onto home, and ignores an unterminated tail. Prove `Atomic`: for every crash point k <= |Plan(txs)|, `Home(Recover(Crash(d0, Plan(txs), k))) == Apply(Home(d0), Flatten(txs[..m]))`, where m = `Commits(Plan(txs)[..k])` is the number of JCommit writes in the crashed prefix.
- **Constructs:** crash model over a structured plan, parsing a journal prefix, replay as Apply of a flattened prefix, last-writer idempotence for a crash during checkpoint
- **Milestones:**
  1. PlanPrefix: Plan(txs)[..k] is Plan(txs[..j]) followed by a prefix of transaction j's plan (records only, records + commit, or records + commit + some checkpoint writes).
  2. JournalAtCrash: the journal region of Crash(d0, Plan(txs), k) holds the log of txs[..j] plus at most an unterminated tail, so Parse returns exactly txs[..m].
  3. HomeAtCrash: the home region after the crash is Apply(Home(d0), Flatten(txs[..j]) + w) for a prefix w of the transaction being checkpointed.
  4. ReplayAbsorbs: replaying the committed prefix over a home region that already holds part of it gives Apply(Home(d0), Flatten(committed)) (ReplayAfterCrash from journal_replay_idempotent).
- **Notes:** Solution path: induction on txs for PlanPrefix and the parse lemma, then ReplayAbsorbs from the last-writer characterisation (about 120-180 lines). The general version of journal_two_block_commit. Frozen simplifications named in the GOAL: no checksums, no journal wrap, no revoke records, one commit block per transaction. Reviewer change: m is defined directly as a function of the crashed prefix instead of 'there is m'. Risk: the top of the 2 h band. If the pilot's learner simulation needs more than about 40 verifier runs, limit transactions to exactly one block, which removes the HomeAtCrash checkpoint-prefix case.

#### H149 · Soft-updates rename: crashes only leak

`soft_updates_rename` · hard · 1-1.5 h

- **Spec:** Frozen 4-block disk `seq<Blk>` with `Blk = DirB(entries: map<Name, Ino>) | ITab(nlink: map<Ino, nat>, owns: map<Ino, set<nat>>) | BMap(used: set<nat>)`. Block 0 is the source directory, block 1 the destination directory (distinct directories), block 2 the inode table (allocated inodes = nlink.Keys; all inodes are files), and block 3 the block bitmap. Writes are `Write(addr, val: Blk)`, and Apply/Crash come from the topic crash model. Also frozen: `Shape(d)`; `Count(d, i)` (the number of entries naming i, as two set cardinalities); `LeakOnly(d)`, the soft-updates guarantee (every entry names an allocated inode, and every allocated inode has nlink >= Count and its owned blocks marked used, so overcounts and leaked blocks are allowed but nothing dangles); `Consistent(d)` = LeakOnly with nlink == Count and used == the union of owns; and `PosixRename(d, a, b)`. PosixRename sets dst[b] := f = src[a] and removes a from src. The replaced file g = old dst[b], if present, loses one link and, when that reaches 0, is removed from nlink/owns with its blocks cleared from used. The learner writes the body of `function RenamePlan(d, a, b): seq<Write>`, which fixes the write order, and proves, under Consistent(d), a in src and f != g: `Apply(d, RenamePlan(d, a, b)) == PosixRename(d, a, b)`, and for every k <= |plan|: Shape and LeakOnly of `Crash(d, plan, k)`, f is named by at least one entry, and if b was in dst then b stays in dst.
- **Constructs:** learner-designed write order checked against a frozen per-crash-point safety property (soft-updates rules: raise a link count before adding the entry; never free before removing the last pointer), set-cardinality lemmas for map updates, crash-point enumeration with a prefix-step lemma, map extensionality for the final-state equality
- **Milestones:**
  1. CountUpdate: adding, removing or redirecting one entry changes Count(d, i) by exactly the expected +1/-1/0 for each i (set cardinality over a map update).
  2. StepStates: the disk after each prefix of the chosen plan, stated explicitly per k (ApplySnoc).
  3. PrefixSafe: LeakOnly and 'f is named' hold for each StepStates disk.
  4. WrongOrder (optional): with 'clear src, then set dst' some crash point names f by no entry; with 'free g, then set dst' some crash point has a dangling entry.
- **Notes:** Replaces the draft's crash_safe_rename. Topic 14 already has M128 'Crash-safe rename' (an intent journal over a rename sequence), and the draft's fsck-recount version made link consistency true by definition. This version teaches the soft-updates invariant (McKusick-Ganger): every crash state may leak but never dangles, so the FS mounts without fsck. Reviewer probe r8_soft.dfy: the model resolves, and even a fixed 5-write instance fails with an empty body. Solution path: plan = [ITab with nlink(f)+1, dst with b := f, src without a, ITab with nlink(f) restored and g decremented/freed, BMap with g's freed blocks cleared] (about 80-120 lines). Frozen POSIX subset: regular files only, distinct directories, f != g.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| reviewer re-probe: `calc` is a reserved word and cannot name a local variable | **no** | r1_easy.dfy: `method Bad() { var calc := 3; }` -> 'Error: invalid Ident' (1 parse error). Authors: never use calc as an identifier |
| reviewer re-probe: crash warm-up Untouched is not auto-proved; its corollary needs one call | yes | r1_easy.dfy: UntouchedEmpty `{ }` fails even without {:induction false} ('a postcondition could not be proved'); the {:induction false} version with `if ws != [] { Untouched(d[ws[0].addr := ws[0].val], ws[1..], a); }` verifies; CrashUntouched `{ Untouched(d, ws[..k], a); }` verifies, empty version fails (16 verified, 3 errors, all 3 the intended empty stubs) |
| reviewer re-probe: bitmap-as-set warm-up is one line, empty body fails | yes | r1_easy.dfy: MarkUsed `{ bm[b] := true; }` and MarkFree `{ bm[b] := false; }` verify against `Used(bm[..]) == Used(old(bm[..])) + {b}` / `- {b}`; MarkUsedEmpty `{ }` fails |
| reviewer re-probe: untyped bound variables in quantifiers over nat-typed predicates | **no** | r4_untyped.dfy: `ghost predicate C1(s: S) { forall i, b :: Owner(s, i, b) ==> b < NB }` -> 'Error: value does not satisfy the subset constraints of 'nat'' (also in an ensures). The same quantifier with the literal 16 in a requires (r3_chain.dfy) resolved, so the trap depends on context; the rule 'always type bound variables' stands |
| reviewer probe: `:\|` inside a compiled function | **no** | r2_sym.dfy: `function PickF(s: set<nat>): nat requires s != {} { var x :\| x in s; x }` -> 'Error: to be compilable, the value of a let-such-that expression must be uniquely determined'. cow_write_isolation now takes the new block nb as a parameter |
| reviewer probe: symlink-loop lemma by induction with a fuel step of 2 | yes | r2_sym.dfy: Resolve with `decreases fuel, \|p\|` accepted; LoopIsELOOP over frozen Loop FS (/a -> /b, /b -> /a) verifies with `assert ["b"] + [] == ["b"]; assert ["a"] + [] == ["a"]; if fuel >= 2 { LoopIsELOOP(fuel - 2); }`; LoopEmpty `{ }` fails |
| reviewer probe: symlink chain resolves iff fuel >= chain length (replaces fuel monotonicity) | yes | r3_chain.dfy: Chain3 `Resolve(Chain, ROOT, ["a"], fuel) == (if fuel >= 3 then Found(4) else ELOOP)` verifies with a one-step lemma Step (`assert [t] + [n][1..] == [t];`) called three times; the empty body and a version with only the literal asserts fail (r2_sym.dfy ChainEmpty, Chain3) |
| reviewer probe: tier honesty of mkdir/rmdir with ranking witness only | **no** | r5_tree.dfy: with TreeWF = root, closed entries, parent consistency, unique naming, ranking witness, empty bodies fail ONLY on the exists clause; MkdirSol (`var depth :\| Ranked(fs, depth); assert Ranked(Mkdir(fs, d, n, f), depth[f := depth[d] + 1]);`) and RmdirWitness (reuse depth) verify, about 2 lines each. Too thin for medium, so reachability was added to the problem |
| reviewer probe: reachability by existential name path is not automatic | yes | r7_reach.dfy: MkdirEmpty `ensures Reachable(Mkdir(fs, d, n, f)) { }` fails on the exists; helper Keep (old walks survive Mkdir) by {:induction false} induction is well-formed but needs an extra closedness precondition ('a precondition for this call could not be proved' on x in fs) -> spec must include 'entry targets are in fs' |
| reviewer probe: extent insert proofs auto-prove unless {:induction false} | **no** | r6_extent.dfy: recursive Insert plus lemmas (Sorted(Insert), pointwise MapOf, merge keeps \|es\|) all verify with EMPTY bodies via auto-induction (7 verified, 0 errors). r6b.dfy with {:induction false}: empty bodies fail (4 errors), and InsertOK with one recursive call `InsertOK(es[1..], L, P)` under the no-merge, not-before guard verifies. Problem reshaped accordingly |
| reviewer probe: soft-updates rename model (block datatype with map/set fields, Count by two set cardinalities, LeakOnly over crash prefixes) | yes | r8_soft.dfy: `datatype Blk = DirB(entries: map<Name, Ino>) \| ITab(nlink: map<Ino, nat>, owns: map<Ino, set<nat>>) \| BMap(used: set<nat>)`, Apply over seq<Blk>, `ghost function Count` with `\|set n \| n in d[0].entries && d[0].entries[n] == i\|` resolve and verify; CrashSafeEmpty over a fixed 5-write plan fails with an empty body (Shape and LeakOnly clauses unproved), so even the fixed instance is not automatic |
| datatype with map field, map update `m[k := v]`, `k in m`, Option result, recursive path walk over seq<Name> with `match` expression | yes | (draft probe) p1_model.dfy: `function Walk(fs: FS, cur: Ino, p: seq<Name>): Option<Ino> decreases \|p\|` + `Lookup` verified (9 verified, 0 errors); reviewer r7_reach.dfy Walk also resolves |
| while loop relating iterative walk to recursive spec (invariant `Walk(fs, ROOT, p) == Walk(fs, cur, p[i..])`) | yes | (draft probe) p1_model.dfy WalkIter verified after adding `i := i + 1`; stub without decreasing update gives 'cannot prove termination; try supplying a decreases clause for the loop' |
| {:induction false} seq-append lemma for path concatenation (tier honesty: empty body fails) | yes | (draft probe) WalkAppend with `assert (p + q)[1..] == p[1..] + q;` verified; WalkAppendAuto `{ }` -> 'a postcondition could not be proved on this return path' |
| set comprehension of pairs `set d, n \| d in fs && fs[d].Dir? && n in fs[d].entries && fs[d].entries[n] == i :: (d, n)` and cardinality \|S + {x}\| = \|S\| + 1, no trigger warnings | yes | (draft probe) p1_model.dfy LinkAdds with `assert Links(fs', i) == Links(fs, i) + {(d, n)};` verified; empty body fails |
| seq comprehension `seq(k, _ => "..")` with string elements | yes | (draft probe) p3_sym.dfy DotDotAtRoot: `assert (seq(k, _ => "..") + rest)[1..] == seq(k-1, _ => "..") + rest;` verified |
| existential ranking witness over a map, eliminated with `var depth :\| Ranked(fs, depth);` | yes | (draft probe) p4_tree.dfy MkdirAcyclic; confirmed by reviewer r5_tree.dfy MkdirSol / RmdirWitness |
| `new bool[NB](_ => false)`, nested loops with `exists` invariants (fsck pass-5 bitmap check) | yes | (draft probe) p5_fsck.dfy Pass5 verified at 5M (7 verified, 0 errors) |
| crash model: `Apply(d, ws)` recursive, `Crash(d, ws, k) = Apply(d, ws[..k])`, ApplySplit / ApplySnoc / last-writer lemmas with {:induction false} | yes | (draft probe) p2_crash.dfy ApplySplit, ApplyAt, LastWriteFix, ApplyIdem, ApplySnoc verified at 5M (17 verified, 0 errors); reviewer r1_easy.dfy Apply/Crash definitions with `ensures \|Apply(d, ws)\| == \|d\|` verify |
| enumerating every crash point of a fixed 6-write journal plan with a ghost while loop inside a lemma | yes | (draft probe) p2_crash.dfy Atomic: loop `while j < k invariant s == Crash(d, TX, j) ...` with ApplySnoc verified; empty body fails; a naive per-k `assert p == [TX[0], ...]` case split is flaky (failed at k == 1 and k == 3) |
| class with arrays and ghost `set<(nat, nat)>`, `reads this, used, gen`, `modifies this, used`, constructor with `fresh` | yes | (draft probe) p6_gen.dfy InodeTable shape verified; 'assume statement has no {:axiom} annotation' warning confirms the checker rejects assume |
| tier honesty: abstract orphan-set state machine (Unlink/Close/CrashRecover preserve Inv) | **no** | (draft probe) p8_orphan.dfy: all three lemmas with `{ }` bodies verified; reshaped into the on-disk orphan chain (p10.dfy Recover verified; AddOrphan also auto-proves, so only Recover and RemoveFromChain are holes) |
| `seq(NB, b requires 0 <= b < NB => ...)` partial lambda; bitmap/block-list consistency invariant preserved by append and truncate | yes | (draft probe) p9_bm.dfy AppendOK and TruncOK verified at 5M with forall statements and `var j :\| Owner(s, j, c)`; empty bodies fail |
| refcount counting over seq<seq<nat>> (Refs/CountIn); tier honesty | yes | (draft probe) p9_bm.dfy CloneAuto auto-proved with `{ }` (clone alone too easy); p10.dfy RemoveAuto (delete from the middle) fails with `{ }`, so the medium keeps Delete |
| ghost method parameter and ghost loop counter for walking an on-disk linked chain | yes | (draft probe) p10.dfy Recover(d: Disk, ghost c: seq<nat>) returns found == set k \| 0 <= k < \|c\| :: c[k] verified with `decreases \|c\| - k` |

**Open questions for the topic pilot:**

- The crash lemmas (prefix split, prefix-step ApplySnoc, last-writer) are needed in about seven problems. Recommendation: each problem's stub gives the definitions frozen, and the guide's W-part shows ApplySnoc, so the learner re-proves it in about 2 min. The alternative is to freeze them inside the spec with proofs, if the checker accepts a proved lemma inside BEGIN/END SPEC. The topic pilot should decide and record the choice in the topic conventions.
- Mediums total 14 against a target of about 12. If the pilot needs to trim, merge ordered_mode_no_stale_data into journal_two_block_commit as part (2) (same disk machinery), and fold journal_replay_idempotent into journal_atomic_transactions as a given milestone.
- fsck_clone_duplicate_blocks and journal_atomic_transactions are the riskiest hard problems on time. The pilot's learner simulation should confirm them, with the stated cuts (one-block transactions; dropping the first-claimant clause into a milestone) ready.
- soft_updates_rename: the plan length may depend on d (whether b existed and whether g is freed). The spec author must decide whether a no-op rewrite of the bitmap is allowed when nothing is freed, or whether the plan must be minimal. Either is fine for the safety property, but the frozen statement must say which.
- rename_directory_acyclic: the reviewer added 'every non-root directory is named by its parent' to TreeWF. If the author prefers the reachability-based TreeWF from mkdir_rmdir_tree_invariant instead, Rename must also preserve Reachable, which adds a path-rewriting lemma and probably pushes the problem past 2 h.

<details><summary>Reviewer's changes to the draft</summary>

- symlink_loop_budget -> symlink_budget_and_loops: dropped the fuel-monotonicity lemma Mono, which duplicates topic 15 H074(b), and replaced it with ChainNeedsBudget (a 3-link acyclic chain resolves iff fuel >= 3, so ELOOP is a budget, not a cycle detector). Kept LoopIsELOOP. Both were probed (r2_sym.dfy, r3_chain.dfy), and the empty bodies fail. Retimed to 10-15 min.
- MAXSYMLINKS changed from 8 to 40 (the Linux value) to match topic 15. No proof depends on the value.
- mkdir_rmdir_tree_invariant: probe r5_tree.dfy showed that only the ranking witness is not automatic, about 2 lines per op, which is too thin for medium. Added reachability (every inode reached by a name path) and the 'entry targets are in fs' clause it needs (probe r7_reach.dfy).
- extent_insert_merge: probe r6_extent.dfy showed that Sorted, the pointwise MapOf equality and the merge size clause ALL auto-prove with empty bodies via auto-induction (and would as function ensures). Moved them into frozen {:induction false} lemmas; with that, the empty bodies fail and one recursive call proves InsertOK (r6b.dfy). Retimed to 10-15 min.
- crash_safe_rename replaced by soft_updates_rename. The draft duplicated the title and theme of topic 14's M128 'Crash-safe rename', and its fsck-recount Recover made link consistency true by definition. The new hard problem freezes the soft-updates 'crashes only leak, nothing dangles' invariant over a 4-block disk (directories, inode table, bitmap), with a learner-designed write order (probe r8_soft.dfy).
- cow_write_isolation: the new block is now a parameter nb with `requires rc > 1 ==> nb in free`. Probe r2_sym.dfy confirms that `:|` inside a compiled function is rejected ('must be uniquely determined').
- fsck_clone_duplicate_blocks: dropped the final bitmap rebuild, which duplicated fsck_bitmap_pass and pushed the problem to the 2 h cap. Added the 'no collateral writes outside pool' clause and made 'first claimant keeps its pointer' explicit. Retimed to 1-1.5 h.
- rename_directory_acyclic: added the TreeWF clause 'every non-root directory is named by an entry of its parent'. Without it, the AncestorViaParents milestone (and the parent-chain walk's correctness) is false. Made SubtreeClosed also state downward closure.
- journal_atomic_transactions: defined m directly as Commits(Plan(txs)[..k]) instead of 'there is m ... where m is'. Added the precondition that write addresses are < H. Changed the fallback cut to one-block transactions.
- journal_replay_idempotent: reframed part (2) as a crash during checkpoint followed by re-replay, and stated the boundary with topic 14 M127 (pageLSN idempotence) in the notes.
- ordered_mode_no_stale_data: retimed to 10-15 min, because it reuses journal_two_block_commit's prefix-step lemma.
- realpath_canonical: stated the boundary with topic 15 H074 (which also mirrors a fuel-recursive resolver in a loop). Made the relative-symlink stack rule explicit, and added the 'c is a directory' hypothesis to PopParent.
- modeling_rules: added the auto-induction rule (correctness properties go in {:induction false} lemmas, never in function ensures) and the no-`:|`-in-compiled-functions rule. Changed MAXSYMLINKS to 40. Said that Blk may be a frozen datatype.
- features_checked: re-verified the calc keyword, the untyped-quantifier trap (refined: it fires in predicate bodies and ensures that compare with a nat const; it did not fire in a requires with a literal), the Untouched and bitmap warm-up tier claims, the symlink lemmas, and the tree, reachability, extent and soft-rename models. Added the failing `:|` compiled-function probe. All reviewer probes are in /private/tmp/claude-501/-Users-psixyzt-code-learn-fv-mini-ex/ddbeac06-29d7-4ce7-87d4-522fbd965e93/scratchpad/catalog/dafny_21/ (r1_easy.dfy ... r8_soft.dfy).
- Resolved the draft's open questions on MAXSYMLINKS (40) and on the topic 14/15 boundaries (checked against plan/catalog/dafny/14_transactions_and_recovery.md and 15_security_and_sandboxing.md). Kept both journal_two_block_commit and ordered_mode, with a merge fallback noted.

</details>
