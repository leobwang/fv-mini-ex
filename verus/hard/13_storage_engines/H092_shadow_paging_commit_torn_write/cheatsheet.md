# H092 · Shadow-paging commit survives torn writes: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 is
`r1_inv` with `r1_save_keeps`; R5 is `r5_inv` with `r5_start` and `r5_keeps`), and entries
**W1**–**W2** are `doc_inv` with `w1_step_keeps`, and `sealed` with `w2_run_ok`. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match` on an enum, structs, `Seq` (indexing, `seq![…]`, `Seq::new`), `Map` (`insert`,
`contains_key`, `m[k]`, `Map::empty()`), `Option` (`is Some`, `->0`). From H078: a state machine
as spec fns with an invariant you write, induction over a run, and
`assert forall|x| P(x) implies Q(x) by { … }`. From E118: the torn-write model `torn(old, new,
mask)`. **Seen before, repeated here** so the sheet stands alone: counterexamples to induction,
induction over a run, an opaque invariant. **New here:** a write cache as a `Map` of pending
block writes, a crash step that tears every cached write, an atomic one-sector commit record,
invariant clauses about the keys of a `Map`, facts about an `Option` field's payload with
`matches`, and the frame fact of a `Seq::new` step (untouched entries, and anything built from
them, are unchanged).

**The model.** *Shadow paging* (System R, LMDB, the copy-on-write B-trees of btrfs and ZFS)
never overwrites a live block. To change a page it writes the new version to a free block, writes
a new *table* (the page-to-block map) to another free block, and then writes one *commit record*,
the `root`, which names the table. A restart reads `root`, then the table, then the pages
(`recover`). The model has 6 blocks of 4 *sectors* (a sector is the unit a disk writes, here one
`u64`), 2 logical pages, and a table block whose sectors 0 and 1 name the blocks of pages 0 and
1. `view_at(blocks, r)` is the pair of page blocks that table `r` names; `live(blocks, r, b)`
says block `b` is table `r` or one of its pages; `good(blocks, r)` says all three numbers are
blocks. The disk has a volatile *write cache*: `pending` holds block writes not yet on disk, and
`pending_root` a root write not yet on disk. A *barrier* (a cache flush) makes them all land.
`committed` and `intended` are *ghost* fields: bookkeeping for the proof, read by no step's guard.
A crash tears every cached block write (any subset of its 4 sectors lands: E118's `torn`), while
the root write, one sector, is atomic: it lands whole (`keep`) or not at all. Safety: a restart
reads exactly `committed`. The two rules that make that true are both in the frozen `next`:
Write never targets a block live under `root` or under `pending_root`, and Commit waits until the
cache holds no block writes (the new table and pages are on disk before the root write) and no
earlier root write (so the cache holds at most one). A real cache may land a write early; the
model lands cached writes only at a barrier or a crash, which only a block no root reads can tell
apart (a rewrite of a cached block tears against the durable block).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H092` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `inv(…)` and `function is opaque` under it | `inv`'s body is not known here: it is opaque | `reveal(inv);` in the four obligations; anywhere else, call the milestone that gives the fact (R5) |
| postcondition not satisfied, on `ensures inv(…)` in `crash_inv` or `step_inv` | some conjunct of `inv` at the new state is not proved; the ✔/✘ tree marks which | if the old state could really break it, strengthen `inv` (R1). `crash_inv` is the Crash step alone; `step_inv` merges all four steps |
| `recover(…) == ….committed` with `datatype is opaque here` under it | a failed `==` between two sequences: the tree cannot split it further. The note is not a separate error | as above: the new state's view may differ from `committed`. Ask which cached write or which root switch could change it (R4) |
| `✘` on `….index(0) < 6` under `good(…)` | the new root's table is not known to name blocks: the entry of `blocks` it reads is not known to be unchanged, or not known to exist | ask which step could change or lose that entry, and which unreachable old state allows it (R1, R4) |
| `✘` on a conjunct you did not drop | removing a conjunct removes it from the goal too, so its `✘` lands on the conjuncts it supported | read the step that breaks it, not only the marked line |
| precondition not satisfied, at a milestone call, `inv(tmp%)` | the caller does not know `inv` at that state | the induction hypothesis, the call at `k - 1` (R6), or `inv_at` before `inv_safe` (W2) |
| assertion failed, on an `assert forall … implies …` | the by block does not prove the body for an arbitrary `k` | call the lemmas that do (W2) |
| struct literals are not allowed here | a struct literal written straight after `==` in a `requires` or `ensures` clause | parentheses: `d2 == (Doc { queue: …, ..d })` (inside a spec fn body it needs none) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(t)` is the parameter `t`; `tmp%` is an argument at a call |

`./check verus H092` prints the last 25 lines of Verus's output and only the message and location
of each earlier error; `./check -v verus H092` prints all of it.

---

## Part 1 · `inv`

Statement: write the invariant `inv(s)`: facts about a state that hold at `init`, are kept by
every step (`crash_inv` for Crash alone, `step_inv` for all four), and give `safety`. `safety`
alone is not kept (R1).

### Counterexamples to induction

**R1 · an invariant conjunct** changes the **goal list**. "Every state of every run is safe"
becomes three obligations about one state or one step: `inv` at the start, `inv` kept by every
step, `inv ==> safety`. If `inv` is too weak, the step lemma fails on a **counterexample to
induction**: a state that `inv` allows, that no run reaches, and that one step takes to a bad
state. The fix is a conjunct that rules it out. In the guide, `ok` (a locked page still shows the
approved text) is not kept by Save: with page 2 locked and an edit of page 2 in the queue, Save
lands the edit. No run queues that edit (Edit refuses the locked page), but the step lemma does
not know it. The conjunct "the queue holds no edit of the locked page" rules it out. In the
exercise `inv = safety(s)` fails the same way: each failing tree describes an unreachable state
for you to rule out. Placeholders: `d: Doc`, `ok(d)`, `save(d)`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& forall\|i: nat\| #[trigger] d.queue.contains_key(i) ==> d.locked != Some(i)` | ✗ postcondition `r1_inv(save(d)),` · ✘ `ok(save(old(d)))` · ✘ `save(old(d)).pages.index(i) == save(old(d)).approved` |

### Facts about the keys of a Map

**R2 · `forall|i: nat| #[trigger] q.contains_key(i) ==> P(i)`**, a fact about every key of a
`Map`, in the **context** survives what a step does to the map, with no help: `q.insert(j, v)`
when `P(j)` holds, and `Map::empty()`. The verifier knows that `q.insert(j, v)` contains `j` and
the keys of `q`, and nothing else. What it cannot do is invent the fact: it must already be known
(in a state machine, as a conjunct of the invariant). `P(i)` may also be about the stored
value `q[i]` (the second step: `q[i] >= 0`); then `insert` needs it of the new value `v`, and the
verifier reads `q.insert(j, v)[i]` as `v` at `j` and `q[i]` elsewhere by itself. In the exercise,
a fact about what the cache holds (the cached write's sectors, if you state one) goes in the same
forall as the fact about its keys. Put `#[trigger]` on `contains_key(i)`: that is the term a step
that reads the map produces (an `if q.contains_key(…)` inside a `Seq::new`, as in the exercise's
Barrier and `crash`).
Placeholders: `q: Map<nat, int>`, `P(i)` is `i != lock`, or `q[i] >= 0`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|i: nat\| #[trigger] q.contains_key(i) ==> i != lock,` | ✗ postcondition `forall\|i: nat\| #[trigger] q.insert(j, v).contains_key(i) ==> i != lock,` · ✘ `!(i == old(lock))` |
| off R2 `forall\|i: nat\| #[trigger] q.contains_key(i) ==> q[i] >= 0,` | ✗ postcondition `forall\|i: nat\| #[trigger] q.insert(j, v).contains_key(i) ==> q.insert(j, v)[i] >= 0,` · ✘ `old(q).insert(old(j), old(v)).index(i) >= 0` |
| probe `assert(q.insert(j, v).contains_key(j) && q.insert(j, v)[j] == v);` | ✓ known |

### Facts about an Option field

**R3 · `o matches Some(i) ==> P(i)`** in the **context** (the same as `o is Some ==> P(o->0)`).
`o->0` of a `None` is an unknown value, so a fact about the payload is stated under the test; it
is then usable wherever `o is Some` is known. A struct update `S { f: e, ..s }` copies every other
field of `s`, so such a fact about an untouched field carries over to the new state by itself
(the first probe). In the exercise the `Option` field is `pending_root`. Placeholders: `d: Doc`,
`d.locked: Option<nat>`.

| Experiment | Verifier |
|---|---|
| off R3 `d.locked matches Some(i) ==> i < d.pages.len(),` | ✗ postcondition `d2.locked is Some ==> d2.locked->0 < d2.pages.len(),` |
| probe `assert(d2.locked == d.locked && d2.pages == d.pages);` | ✓ known |
| probe `assert(d.locked->0 < d.pages.len());` | ✗ unknown |

### What a Seq::new step leaves alone

**R4 · `Seq::new(n, |k: int| if c(k) { new(k) } else { s[k] })`** changes the **context** only
entry by entry: at an index `j` with `0 <= j < n` and `!c(j)`, the entry is `s[j]`. Both facts
are needed. Then anything built from untouched entries is unchanged too, with no `=~=`: the
verifier replaces equals by equals, so a pair of entries, or an entry looked up by a number stored
in another untouched entry (`view_at` reads `blocks[blocks[r][0]]`), is the same before and after.
What the changed entries become does not matter, so a torn block and a fully written one are
alike here. The whole sequence is not equal to `s` (the last probe). In the exercise Barrier and `crash` are
such steps. Placeholders:
`s: Seq<int>`, `q: Map<nat, int>`, `saved(s, q)`.

| Experiment | Verifier |
|---|---|
| off R4 `0 <= j < s.len(),` | ✗ postcondition `saved(s, q)[j] == s[j],` · ✗ postcondition `seq![saved(s, q)[j], 7] == seq![s[j], 7],` · ✘ `saved(old(s), old(q)).index(old(j)) == old(s).index(old(j))` |
| off R4 `!q.contains_key(j as nat),` | ✗ postcondition `saved(s, q)[j] == s[j],` · ✗ postcondition `seq![saved(s, q)[j], 7] == seq![s[j], 7],` · ✘ `saved(old(s), old(q)).index(old(j)) == old(s).index(old(j))` |
| probe `assert(saved(s, q).len() == s.len());` | ✓ known |
| probe `assert(saved(s, q) =~= s);` | ✗ unknown |

**W1 · R1 + R2 + R3 + R4:** one invariant for every step of the editor (Edit, Save, Lock,
Unlock). With the right conjuncts, `w1_step_keeps` has an empty body: the verifier unfolds
`doc_inv`, splits `doc_next`'s match, and the `Map` and `Seq::new` facts need no help. Each
marked conjunct is a step: drop one and Save breaks `ok`. The length (R4's `j < n`), the lock's
bound (R3, R4) and the queue clause (R1, R2) are all needed for that one index. The
exercise's `step_inv` has the same shape, with `inv` opaque (R5).

| Experiment | Verifier |
|---|---|
| off W1 `&&& d.pages.len() == 4` | ✗ postcondition `doc_inv(d2),` · ✘ `ok(old(d2))` · ✘ `old(d2).pages.index(i) == old(d2).approved` |
| off W1 `&&& d.locked matches Some(i) ==> i < 4` | ✗ postcondition `doc_inv(d2),` · ✘ `ok(old(d2))` · ✘ `old(d2).pages.index(i) == old(d2).approved` |
| off W1 `&&& forall\|i: nat\| #[trigger] d.queue.contains_key(i) ==> d.locked != Some(i)` | ✗ postcondition `doc_inv(d2),` · ✘ `ok(old(d2))` · ✘ `old(d2).pages.index(i) == old(d2).approved` |

## Part 2 · `recovers_committed` and the milestones

Statement: every state of every run is safe. The milestones are `inv`'s obligations
(`init_inv`, `crash_inv`, `step_inv`, `inv_safe`) and the induction `inv_at`.

### An opaque invariant

**R5 · `#[verifier::opaque]` on the invariant, and `reveal(inv);`** `inv` is opaque: its body is
unknown everywhere, also in its own file, so `inv(s)` is only a name. A known `inv(s)` proves the
goal `inv(s)` and nothing else. `reveal(inv);` changes the **context**: from that line to the end
of its block the body is known, in the `requires` and in the `ensures` (whose tree then splits
`inv(t)` into its conjuncts, which is what you read in R1). So exactly the lemmas that need the
body reveal it: `init_inv`, `crash_inv`, `step_inv`, `inv_safe`. Every other proof treats `inv` as
a name and gets facts about it only by calling them. Without the reveal, the error is the bare
`inv(…)` with `function is opaque` under it, and no conjuncts. Placeholders: `d: Doc`, `r5_inv`
(the editor has 4 pages).

| Experiment | Verifier |
|---|---|
| probe `assert(d.pages.len() == 4);` | ✗ unknown |
| off R5 `reveal(r5_inv);` | ✗ postcondition `r5_inv(d2),` |

The probe sits above the reveal: there `r5_inv(d)` is still only a name.

### Induction over a run

**R6 · a recursive `proof fn` with `decreases k`** is an induction on `k`. The call at `k - 1`
is the induction hypothesis: it changes the **context**, and afterwards the invariant at
`ds[k - 1]` is known. The step lemma for the step from `ds[k - 1]` to `ds[k]` (the one the run's
`forall` gives for `acts[k - 1]`) then gives it at `ds[k]`. `k == 0` is the start. The invariant
is opaque (R5), so the run's first state does not give it by unfolding: call the start lemma
(`r5_start`, in the exercise `init_inv`). Placeholders: `ds: Seq<Doc>`, `acts: Seq<Act>`.

| Experiment | Verifier |
|---|---|
| off R6 `r5_start(ds, acts);` | ✗ postcondition `r5_inv(ds[k]),` |
| off R6 `r6_inv_at(ds, acts, k - 1);` | ✗ precondition `r5_keeps(ds[k - 1], ds[k], acts[k - 1]);` · ✘ `r5_inv(tmp%)` |

**W2 · R5 + R6 + H078's `assert forall`:** every state of an editor run is `ok`. `sealed` is
`doc_inv` made opaque, with three obligations that reveal it and an induction `w2_at` that only
calls them. The by block calls the induction at each `k`, then `w2_ok` at `ds[k]`: `sealed` is
opaque, so `ok` does not follow from it by unfolding (the probe has only the induction). That is
`recovers_committed`: `inv_at` at `k`, then `inv_safe` on `bh[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|k: int\| 0 <= k < ds.len() implies #[trigger] ok(ds[k]) by { w2_at(ds, acts, k); }` | ✗ assertion `assert forall\|k: int\| 0 <= k < ds.len() implies #[trigger] ok(ds[k]) by { w2_at(ds, acts, k); }` |
| off W2 `assert forall\|k: int\| 0 <= k < ds.len() implies #[trigger] ok(ds[k]) by { w2_at(ds, acts, k); w2_ok(ds[k]); }` | ✗ postcondition `forall\|k: int\| 0 <= k < ds.len() ==> #[trigger] ok(ds[k]),` |

## Traps

- **Safety is not an invariant.** With `inv = safety(s)`, `crash_inv` and `step_inv` fail. Each
  failure points at a state no run reaches; add the fact that rules it out (R1) instead of writing
  proof lines.
- **`inv` is opaque.** Every obligation starts with `reveal(inv);`. Without it the tree shows only
  `inv(…)`, `function is opaque`, and no conjuncts to read. Outside the obligations, do not
  reveal: call `init_inv`, `step_inv` or `inv_safe` (R5). `inv_at` needs `init_inv` at `k == 0`.
- **A guard is about one step.** Write's and Commit's guards constrain the step being taken, not
  the writes already in the cache. What must stay true of earlier steps' effects has to be in
  `inv` (R1).
- **Torn or whole is a question about contents.** A crash's torn block and Barrier's whole block
  differ only in what lands. Ask first whether a step may change a block that a restart reads at
  all (R4).
- **Sector counts are not needed.** `good` and `view_at` read sectors 0 and 1 of a block
  whatever its length, so the shape is the number of blocks only. If you state "every block has 4
  sectors" anyway, Barrier copies `pending[b]` into `blocks`, so `inv` must also say every cached
  write has 4 sectors (R2's value fact); without it `step_inv` fails with ✘ on
  `old(t).blocks.index(b).len() == 4`.
- **Mixed integer types are fine in specs.** `b == blocks[r as int][0]` compares a `nat` with a
  `u64`; both are integers in spec code. A `Seq` index needs `int`: `blocks[r as int]`.
- **`o->0` of a `None` is an unknown value.** State a payload fact under `o matches Some(i) ==>`
  (R3).
- **Removing a conjunct removes it from the goal too.** When you drop a conjunct to test it, the
  `✘` lands on the conjuncts it supported (`good`, `safety`), not on itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing `inv` conjunct | read the tree of a failing `ensures inv(…)`; add the fact that rules out the bad old state | R1 |
| see what a crash breaks | `crash_inv`'s tree (the Crash step alone), with the body `reveal(inv);` | R1, R5 |
| a fact about every key of a `Map` | `forall\|i: nat\| #[trigger] q.contains_key(i) ==> P(i)`; `insert` of a key with `P` and `Map::empty()` keep it alone | R2 |
| a fact about every value a `Map` stores | the same forall with `P(i)` about `q[i]` (`q[i] >= 0`); `insert(j, v)` keeps it when `v` has it | R2 |
| a fact about an Option field's payload | `o matches Some(i) ==> P(i)` (or `o is Some ==> P(o->0)`) | R3 |
| a field a struct update did not name | nothing: `S { f: e, ..s }` copies it | R3 |
| an entry a `Seq::new` step did not touch | the index in range and the `if` condition false; then `t[j] == s[j]`, and everything built from such entries is equal, with no `=~=` | R4 |
| a length across a step | a conjunct about the length in the invariant (`d.pages.len() == 4` in W1) | R4, W1 |
| one invariant for every step | one conjunct per unreachable state the step lemma's tree shows; then the step lemma needs no proof lines | W1 |
| an invariant only its obligations see into | `#[verifier::opaque]` on it; `reveal(name);` as the first line of each obligation | R5 |
| the invariant at every state of a run | `decreases k`; `k == 0`: the start lemma; else the call at `k - 1`, then the step lemma for the step into `ds[k]` (`r6_inv_at`) | R6 |
| a property at every state | `assert forall\|k: int\| 0 <= k < ds.len() implies #[trigger] ok(ds[k]) by { w2_at(ds, acts, k); w2_ok(ds[k]); }` | W2 |
| a struct literal in a `requires` | `d2 == (Doc { f: e, ..d })` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
