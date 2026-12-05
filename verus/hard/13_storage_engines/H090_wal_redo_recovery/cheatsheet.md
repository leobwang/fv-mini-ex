# H090 · The WAL rule makes redo recovery correct: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**–**W2** are `w1_all_absorbed` and `w2_inv_at` with `w2_run_saved`. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match` on an enum, structs, `Seq` (`len`, indexing, `update`, `push`, `drop_last`, `last`,
`take`), recursive spec fns with `decreases`, and `=~=` for one-step unfolding (M037). From
M166: `redo_spec` and the pageLSN test, over exec types. From H003:
`assert forall|x| P(x) implies Q(x) by { … }`. **Seen before, repeated here** so the sheet
stands alone: the pageLSN test (M166), `assert forall … by` (H003). **New here:** a state
machine written as spec fns (`init`, `next`, a `match` on `Step`) with an invariant you write
and its three obligations, induction over a behavior (W2), an
inductive invariant whose key conjunct relates a durable copy to a *prefix* of the log, proof
by induction over a recursive spec fn (on `drop_last`) and over a prefix length (on
`take(k)`), and the three `=~=` facts about prefixes (`push` then `take`, `take` then `take`,
`take` of everything).

**The model.** A *write-ahead log* (WAL) is how a database survives a crash. Every update is
first appended to the log as a record `(lsn, pid, value)`: "update number `lsn` sets page `pid`
to `value`". The *LSN* (log sequence number) numbers the updates; here Update gives record `j`
lsn `j + 1`, a fact `inv` must carry. The log lives in memory until it is *flushed*: `flushed` counts the records on disk,
the *durable prefix*. The pages themselves live in a *buffer pool* in memory (`buf`, what reads
see) and are written back to disk (`disk`) at any later time, one page at a time. Each page
carries its *pageLSN*: the lsn of the last update written into it. **The WAL rule:** a page may
go to disk only once the log records of its updates are durable, `buf[p].0 <= flushed`. A
*crash* loses everything in memory: the log after `flushed` and the whole buffer pool. *Redo
recovery* rebuilds the buffer pool from the disk pages by replaying the durable log in order;
a record whose lsn is not above the page's pageLSN is skipped, since the page already holds
that update (the pageLSN test of ARIES, "Algorithms for Recovery and Isolation Exploiting
Semantics", the classic WAL recovery algorithm). The question is why that gives the right pages. Here
`page_at(log, p)` is "what the log says page `p` holds": the `(lsn, value)` of the last record
for `p`, or `(0, 0)`. Safety says `buf[p] == page_at(log, p)` in every state; right after a
crash, `log` is the durable prefix and `buf` is what redo rebuilt. Model choices, all in the
frozen spec: 4 pages, redo only (no undo, no transactions, no checkpoints), a page write is
atomic, `FlushLog` flushes the whole log, and `crash(s)` reloads `buf` from `disk` before
`recover` replays (so without redo, reads would see the stale disk pages).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H090` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `ensures inv(s2)` in `step_preserves` | some conjunct of `inv` at the new state is not proved, for some step; the ✔/✘ tree marks which | a missing `inv` conjunct (the old state could break it), or a missing step in that step's arm (R3, R4, R7) |
| postcondition not satisfied, on a lemma's `ensures` that mentions a recursive spec fn of a shorter or prefix argument | the verifier unfolded the spec fn one level but knows nothing about the smaller call | the recursive call (R1), and for a prefix the `=~=` that names it (R2) |
| assertion failed, on an `assert forall … implies … by` | the by block does not prove the body for an arbitrary element | the lemma call or `=~=` inside the block (R4, R6) |
| precondition not satisfied, at a lemma call, with the lemma's `requires` marked `failed precondition` | the caller does not know that clause at that point | usually an `inv` conjunct that is missing (the lsn forall, a length, `flushed <= log.len()`) |
| precondition not satisfied, at the `step_preserves` call in `inv_at`, `inv(tmp%)` | the induction hypothesis is missing | the call at `k - 1` (W2) |
| `log.subrange(0, n)` in a tree | `log.take(n)`: Verus prints `take` as a `subrange` from 0 | nothing |
| `old(s2)` in a tree | the parameter `s2` (Verus writes `old` for every parameter) | nothing |
| note: recommendation not met, at `s2.buf[q as int]` or another spec index | a `Seq` index whose bound is not known at that point; it is printed only beside a real error | the length fact (`lemma_redo_len`, `inv`'s shape conjuncts) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | harmless: fix the listed ones and save again |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only; `tmp%` is an argument at a call |

---

## Part 1 · `inv`

Statement: write the invariant `inv(s)`: facts about a state that hold at `init`, are kept by
every step, and give `safety`. `safety` alone is not kept: a Crash replaces `buf` by what redo
rebuilds from `disk`, and nothing in `safety` says anything about `disk`.

How to find the conjuncts: start with `inv(s) = safety(s)` and a `step_preserves` body that
is the `match` of R7 with empty arms, and read the `✘` lines under `ensures inv(s2)`. A `✘`
on a conjunct means the new state may break it; the fix is usually a fact about the old state
that rules the bad old state out, added as a new conjunct, which must then be kept in turn.
The conjunct that makes the Crash case work is about `disk`, and it is stated through the
log, since the log is all a Crash keeps besides `disk`: each disk page is what the log said
that page was **after as many records as the page's own pageLSN**, and that pageLSN lies
inside the durable prefix. The second fact is exactly what the WAL rule's guard keeps
(FlushPage copies `buf[p]`, whose pageLSN is `<= flushed`); the first is what FlushPage gives
because `buf[p]` was `page_at(log, p)` (safety) and no record for `p` comes after its own lsn.
They are also the hypotheses of the milestone `lemma_redo`, so with them the Crash case is
`lemma_redo` at each page.

The entries this part uses are R7 (one `match` arm per step) and the induction facts of Part 2.

## Part 2 · `behavior_safe` and the milestones

Statement: every state of every behavior is safe. The milestones are `inv`'s three
obligations (`init_inv`, `step_preserves`, `inv_safe`), the redo lemma `lemma_redo` and the
induction `inv_at`. The SKELETON adds three helper lemmas of your own: `lemma_redo_len`,
`lemma_skip` and `lemma_apply` (which prove `lemma_redo`), and `lemma_page_at_take`.

### Induction over a recursive spec fn

**R1 · a proof fn that calls itself on `s.drop_last()`** (with `decreases s.len()`) is an
induction on the sequence. The verifier unfolds `bump(c, s)` one level by itself, into
`bump(c, s.drop_last())` and an `update`, but it knows nothing about the shorter call. The
recursive call changes the **context**: afterwards the lemma's `ensures` is known for
`s.drop_last()`, the induction hypothesis. `lemma_redo_len` (redo keeps the number of pages)
and `lemma_page_at_take` are this shape. Placeholders: `c: Seq<int>`, `s: Seq<nat>`, the
counters spec fn `bump`.

| Experiment | Verifier |
|---|---|
| probe `assert(bump(c, s.drop_last()).len() == c.len());` | ✗ unknown |
| off R1 `r1_bump_len(c, s.drop_last());` | ✗ postcondition `bump(c, s).len() == c.len(),` |

**R2 · induction over a prefix length `k`** (`decreases k`, on `s.take(k)`) changes the
**context** twice. A spec fn of `s.take(k)` unfolds into the same spec fn of
`s.take(k).drop_last()`, which the verifier does not see is `s.take(k - 1)`:
`assert(s.take(k).drop_last() =~= s.take(k - 1));` makes it compare the two element by element.
Then the call at `k - 1` gives the induction hypothesis about `s.take(k - 1)`. In the exercise
`lemma_skip` and `lemma_apply` are this shape, with `log.take(k)`: `k` is an `int`, so it needs
no cast. Induct on a prefix rather than on `log.drop_last()` when the statement depends on
positions in the whole log (here: record `j` has lsn `j + 1`, and `d[p].0` counts records from
the start). Placeholders: `m: nat`, `s: Seq<nat>`, `k: int`, the high-water mark `raise`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.take(k).drop_last() =~= s.take(k - 1));` | ✗ postcondition `raise(m, s.take(k)) == m,` |
| off R2 `r2_absorb(m, s, k - 1);` | ✗ postcondition `raise(m, s.take(k)) == m,` |

### Sequences that are equal but not syntactically

A spec fn of `x` and the same spec fn of `y` are known equal only once `x == y` is known, and
when `x` and `y` are built differently (`s.push(a).take(n)` and `s.take(n)`), the verifier does
not compare them by itself: `=~=` asks for the element-by-element comparison. (An `==` between
sequences written directly in an `assert` is also compared element by element, the R4 probe;
one needed inside a spec fn's argument is not.)

**R3 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**: `tally(s.push(x), k)`
unfolds into `tally(s.push(x).drop_last(), k)`, and only after this step does the verifier know
that this is `tally(s, k)`. In the exercise: after Update, `page_at(s2.log, q)` for a page
`q != p` unfolds into `page_at(s2.log.drop_last(), q)`. Placeholders: `s: Seq<nat>`, `x k: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `tally(s.push(x), k) == tally(s, k) + if x == k { 1nat } else { 0nat },` |

**R4 · `assert(s.push(x).take(n) =~= s.take(n));`** (with `n <= s.len()`) changes the
**context**: a prefix of the longer sequence is the same prefix of the shorter one. The same
holds for a prefix of a prefix, `s.take(a).take(b) =~= s.take(b)` when `b <= a`. In the exercise
the first is the Update arm (5b over the pushed log), and the second is the Crash arm (5b over
the durable prefix `l2`); the bound `n <= s.len()` there comes from 5a and `flushed <=
log.len()`. Placeholders: `s: Seq<nat>`, `x m: nat`, `n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).take(n) == s.take(n));` | ✓ known |
| off R4 `assert(s.push(x).take(n) =~= s.take(n));` | ✗ postcondition `raise(m, s.push(x).take(n)) == raise(m, s.take(n)),` |

**R5 · `assert(s.take(s.len() as int) =~= s);`** changes the **context**: a prefix that is all
of `s` is `s`. A lemma proved about every prefix `s.take(k)` reaches `s` itself only through
this step. `s.len()` is a `nat`, so `take` needs `s.len() as int`. Placeholders:
`s: Seq<nat>`, `k: nat`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.take(s.len() as int) =~= s);` | ✗ postcondition `tally(s.take(s.len() as int), k) == tally(s, k),` |

**W1 · R2 + R5:** a lemma about every prefix, used at the full length. If no entry is above
`m`, `raise(m, s)` is `m`: `r2_absorb` at `k = s.len()`, then the whole prefix is `s`. That is
`lemma_redo`: `lemma_apply` at `k = log.len()`, then `log.take(log.len() as int) =~= log`.

| Experiment | Verifier |
|---|---|
| off W1 `r2_absorb(m, s, s.len() as int);` | ✗ postcondition `raise(m, s) == m,` |
| off W1 `assert(s.take(s.len() as int) =~= s);` | ✗ postcondition `raise(m, s) == m,` |

### One fact per page

**R6 · `assert forall|i| R(i) implies Q(i) by { lemma(i); }`** changes the **context**: the by
block proves `Q(i)` for an arbitrary `i`, with `R(i)` known, and may call a lemma at that `i`,
which no line outside could do. Afterwards the forall is known; what the block itself learned
is not. In the exercise the Crash arm calls `lemma_redo(s.disk, l2, q)` this way for every page
`q`. `lemma_redo` says nothing about the length of `redo_spec(s.disk, l2)`, so `inv(s2)` also
needs `lemma_redo_len(s.disk, l2)`, and that call goes after the block, outside: a fact proved
inside the block does not escape it. Placeholders: `ms s: Seq<nat>`, the helper lemma
`raise_ge` (raise never lowers its start value).

| Experiment | Verifier |
|---|---|
| off R6 `raise_ge(ms[i], s);` | ✗ assertion `assert forall\|i: int\| 0 <= i < ms.len() implies raise(#[trigger] ms[i], s) >= ms[i] by {` |

### One arm per step

**R7 · `match op { … }` in a proof fn** changes the **context**: each arm knows which step was
taken, with its payload (`x` in `Read(x)`), so the step's struct update (`Gauge { f: e, ..g }`
is `g` with field `f` replaced by `e`) gives every field of `g2`. A step that is true for one
variant only goes in its arm: the probe before the `match` fails, because for `Persist` the
readings are unchanged and their `drop_last` is shorter. The arms whose step needs nothing
stay empty (`{}`), as FlushLog does in the exercise. Placeholders: `g g2: Gauge`, `op: Op`, the
invariant `ginv` (saved is within the readings, peak is their high-water mark).

| Experiment | Verifier |
|---|---|
| probe `assert(g2.readings.drop_last() =~= g.readings);` | ✗ unknown |
| off R7 `assert(g2.readings.drop_last() =~= g.readings);` | ✗ postcondition `ginv(g2),` · ✘ `old(g2).peak == raise(0, old(g2).readings)` |
| probe `assert(g2.readings == g.readings);` | ✓ known |

### Induction over a behavior

**W2 · R7 + R6, with an induction over the steps of a run:** `ginv` holds at every state of a
run. `w2_inv_at` inducts on `k` (`decreases k`): the call at `k - 1` is the induction
hypothesis, and the step lemma `r7_step` on `gs[k - 1]`, `gs[k]` and `ops[k - 1]` carries it
one step. At `k == 0` the verifier sees `gstart(gs[0]) ==> ginv(gs[0])` alone, since `ginv` is a
plain spec fn; in the exercise, `init_inv(bh[0])` names that obligation. `w2_run_saved` is an
assert forall whose by block calls `w2_inv_at` at `k` (R6). That is `inv_at` and
`behavior_safe` (`inv_at` at `k`, then `inv_safe` on `bh[k]`). Placeholders:
`gs: Seq<Gauge>`, `ops: Seq<Op>`, `is_run`.

| Experiment | Verifier |
|---|---|
| off W2 `w2_inv_at(gs, ops, k - 1);` | ✗ precondition `r7_step(gs[k - 1], gs[k], ops[k - 1]); // ◀ W2` · ✘ `ginv(tmp%)` |
| off W2 `r7_step(gs[k - 1], gs[k], ops[k - 1]);` | ✗ postcondition `ginv(gs[k]),` |
| off W2 `w2_inv_at(gs, ops, k);` | ✗ assertion `assert forall\|k: int\| 0 <= k < gs.len() implies #[trigger] gs[k].saved <= gs[k].readings.len() by {` |

## Traps

- **Safety is not an invariant.** With `inv = safety(s)`, the Crash case fails: `safety` says
  nothing about `disk`, which is all `buf` is rebuilt from. The missing facts are about `disk`
  (Part 1).
- **The disk is never ahead of the durable log.** That is what the WAL rule buys. Delete the
  guard `s.buf[p as int].0 <= s.flushed` from `next` on a copy, and `step_preserves` fails: the
  counterexample is Update(0, 5), then FlushPage(0) with nothing flushed, then Crash. The log
  is now empty, `page_at(log, 0) == (0, 0)`, but `disk[0] == (1, 5)` and redo has no record to
  replay over it, so reads see an update the log has lost.
- **The pageLSN test needs the lsns.** "Record `j` has lsn `j + 1`" is a conjunct of `inv`,
  and both `lemma_redo` and `lemma_page_at_take` require it. Without it redo could skip a
  record for a page whose pageLSN happens to be larger.
- **`lemma_redo` has two phases.** Records before position `d[p].0` all have lsn `<= d[p].0`,
  so they are skipped (`lemma_skip`); every later record for `p` has lsn above the page's
  current pageLSN, so it is applied (`lemma_apply`). Prove each over `log.take(k)`, by induction
  on `k` (R2), and carry `redo_spec(d, log.take(k)).len() == d.len()` and, in `lemma_apply`,
  the pageLSN bound `<= k` in the ensures, or the next step has nothing to stand on.
- **Prefixes need `=~=`.** `s2.log.take(n)` and `s.log.take(n)` are equal after an Update, and
  `l2.take(n)` and `s.log.take(n)` after a Crash, but inside `page_at(…)` the verifier does not
  compare them by itself (R4). Each sits in an assert forall over the pages, because `n` is
  that page's pageLSN.
- **Casts.** In `s.disk[p as int]` the page `p: nat` needs `as int`; in
  `log.take(d[p as int].0 as int)` the pageLSN (a `nat`) needs `as int` too; `s.flushed as int`
  and `log.len() as int` likewise. `log.take(k)` with `k: int` and `log.take(k - 1)` need
  none.
- **Facts from inside a by block stay there.** `lemma_redo`'s ensures does not state the
  length of the rebuilt `buf`, so the Crash arm needs `lemma_redo_len(s.disk, l2)` as well.
  Put it after the assert forall, not inside its by block (R6): a call inside the block proves
  the length only there, and `ensures inv(s2)` fails with ✘ `old(s2).buf.len() == 4`.
- **The `init_inv` and `inv_safe` calls are optional here.** `inv` is a plain spec fn, so the
  verifier unfolds it in `inv_at` and `behavior_safe` by itself. They name the obligations.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a recursive spec fn of every sequence | `proof fn l(s: Seq<T>) ensures … decreases s.len() { if s.len() > 0 { l(s.drop_last()); } }` | R1 |
| a fact about every prefix `s.take(k)` | `proof fn l(s, k: int) requires 0 <= k <= s.len() … decreases k { if k > 0 { assert(s.take(k).drop_last() =~= s.take(k - 1)); l(s, k - 1); } }` (`k: int`: no cast) | R2 |
| unfold a spec fn of a pushed sequence | `assert(s.push(x).drop_last() =~= s);` | R3 |
| a prefix of a pushed sequence | `assert(s.push(x).take(n) =~= s.take(n));` with `n <= s.len()` | R4 |
| a prefix of a prefix | `assert(s.take(a).take(b) =~= s.take(b));` with `b <= a` | R4 |
| a prefix that is everything | `assert(s.take(s.len() as int) =~= s);` (`s.len()` is a `nat`: `as int`) | R5, W1 |
| a lemma at every page | `assert forall\|q: nat\| q < 4 implies P(q) by { lemma(…, q); }`; trigger on a term of `P` such as `#[trigger] s2.buf[q as int]` | R6 |
| a fact the by block proved, after it | call the lemma again outside the block | R6 |
| one proof per step | `match step { Step::Update(p, v) => { … }, Step::FlushLog => {}, … }` | R7 |
| the invariant at every state of a behavior | `proof fn inv_at(…, k) decreases k { if k == 0 { init_inv(bh[0]); } else { inv_at(…, k - 1); step_preserves(…); } }` | W2 |
| a property at every state | `assert forall\|k\| 0 <= k < bh.len() implies P(#[trigger] bh[k]) by { inv_at(…, k); inv_safe(bh[k]); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
