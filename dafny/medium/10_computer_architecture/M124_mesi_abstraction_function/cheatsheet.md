# M124 · MESI without a ghost history: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate, function or lemma
whose name starts with **Rn** there (R1 is `R1_Inv` with `R1_read`; R4 is `Refresh` with
`R4_broadcast`; R5 is `Total` with `R5_inc`; W1 is `WAbs`, `WInv` and the `W1_…` lemmas). Toggle
its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, sequences, ghost
predicates and functions. **New here:** an inductive invariant written as a ghost predicate with
`forall` clauses (one binder and two), the order of conjuncts and a function's `requires`, the
`seq(n, d requires … => e)` comprehension, an abstraction function (refinement mapping) computed
from the state, and frozen test lemmas with empty bodies.

**Symbols.** Three caches (`Cache` is the subset type of ints `0..2`) keep copies of one memory
word. A **snooping bus** is a shared bus every cache watches: when one cache asks for the line,
the others see the request and react in the same step (here every step is one whole bus
transaction, an **atomic** bus, so there are no in-between states). A cache's state is one of
**MESI**:

| State | Name | Meaning |
|---|---|---|
| M | modified | this cache has stored to the word since memory last saw it |
| E | exclusive | this cache has the only cached copy |
| S | shared | one of possibly several copies |
| I | invalid | no copy (`data[c]` means nothing) |

The frozen steps: `Load(s, c)` (a hit returns `data[c]`; a miss is a bus read, allowed once no
cache is in M, and fills `c` from memory, in E when no other cache holds the line, else in S, and
an E copy elsewhere drops to S), `Store(s, c, v)` (in M or E **silent**: no bus traffic, just
`st[c] := M`; in S or I a bus read-exclusive that invalidates every other cache), `Downgrade(s, c)`
(a cache in M answers a snoop: it writes back and drops to S) and `Evict(s, c)` (M writes back; E
and S drop silently). There is no ghost history variable: no field records the value last stored.
An **abstraction function** (or **refinement mapping**) `Abs(s)` computes the value the memory
system holds from the state alone. An **inductive invariant** `Inv` holds initially and is kept by
every step; the frozen tests check both.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

A step can be one line of a predicate: commenting it out removes that clause, from every
`requires` and `ensures` that mentions the predicate. Error kinds are the messages under *Reading
the verifier output*. The clause can be the line of a related location, such as the part of a
predicate that failed. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny M124` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: a test's `ensures`) | your `Inv` or `Abs` does not make that test true; the `ensures` says which step and which half (Inv kept, or the value) | change the clause or the case that this step breaks |
| … plus a second related location, "this proposition could not be proved", on a line of your `Inv` | the step does not keep that clause of `Inv` | the clause is too strong, or another clause must rule out the bad state |
| index out of range, in a test's `requires` or `ensures`, or in a clause of your `Inv` | `s.st[c]` is used where the length 3 is not known | `WF(s)` as the first conjunct of `Inv` (R2) |
| function precondition could not be proved (+ related location `requires WF(s)` of a step) | `Load(s, c)`, `Store(…)` or `Abs(s)` is applied where `WF(s)` is not known | the same |

---

## Part 1 · `Inv`

Statement: write the inductive invariant. The tests require `Inv(s)` and ensure `Inv` of the next
state, so `Inv` must hold initially (InitOk), be kept by each step (the first `ensures` of LoadOk,
StoreOk, DowngradeOk, EvictOk), and be strong enough for the other `ensures`: the value a load
returns, Abs after each step, and Safe. The test bodies are empty and frozen: everything the
verifier needs must be in `Inv` (and `Abs`).

### Clauses of an invariant

**R1 · a clause `forall k: Idx :: P(k)` in an invariant** changes the **context** of every lemma
that requires the invariant: `P(k)` is known for each index `k`. A subset type such as `Idx` (or
the exercise's `Cache`) keeps `k` in range. Placeholders: the guide's write-through system `WT`
(`valid[k]`: cache `k` holds a copy; `line[k]`: the copy; `mem`), `Read(t, k)` (a hit returns
the copy, a miss fills from memory).

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall k: Idx :: t.valid[k] ==> t.line[k] == t.mem)` | ✗ postcondition `ensures Read(t, k).1 == t.mem` |
| probe `assert t.valid[k] ==> t.line[k] == t.mem;` | ✓ known |
| probe `assert t.line[k] == t.mem;` | ✗ unknown |

The clause speaks only of valid copies: an invalid line may hold anything, which the second probe
shows. In the exercise, ask which states play the role of "valid copy that equals memory".

**R2 · the size conjunct first** changes the **goal list**. Each conjunct of a predicate is
checked for well-formedness assuming the conjuncts before it, so a clause that indexes `t.valid[k]`
needs the sizes above it. And a lemma that requires the predicate may apply a function that
requires `Sized` (here `Read`) only if the predicate gives `Sized`. Placeholders: `Sized(t)`:
`|t.valid| == 3 && |t.line| == 3`.

| Experiment | Verifier |
|---|---|
| off R2 `&& Sized(t)` | ✗ index `&& (forall k: Idx :: t.valid[k] ==> t.line[k] == t.mem)` · ✗ precondition `ensures Read(t, k).1 == t.mem` |

The precondition error's related locations are `requires Sized(t)` of `Read` and the body of
`Sized`. In the exercise the tests' own `requires` index `s.st[c]`, so `Inv` without `WF(s)` gives
index errors inside the frozen tests too.

**R3 · a two-binder clause `forall i: Idx, j: Idx :: i != j && P(i) ==> Q(j)`** changes the
**context**: the fact holds for every pair of different indices. Here: whoever holds the token is
the only holder. That is what makes a **silent** step safe: passing the token from `i` to `j`
touches only `i` and `j`, and no third index can still hold it. Placeholders: `tok: seq<bool>`,
`OneToken(tok)`, the pass `tok[i := false][j := true]`.

| Experiment | Verifier |
|---|---|
| off R3 `&& (forall i: Idx, j: Idx :: i != j && tok[i] ==> !tok[j])` | ✗ postcondition `ensures tok[i := false][j := true][k] <==> k == j` |
| probe `assert k != i ==> !tok[k];` | ✓ known |

### Reading a broadcast step

**R4 · `seq(n, d requires 0 <= d < n => e)`** changes the **context**: the result has length `n`
and its element `d` is `e` at `d`, for every `d`, with no step. The lambda body is checked on its
own: it knows nothing about `d` unless its `requires` says so, so indexing a sequence with `d`
needs it. The exercise's `Load` and `Store` build the new state vector this way: one rule for the
cache that acts, another for every other cache. Placeholders: `Write(t, k, v)` (memory and cache
`k` get `v`; `valid` becomes `seq(3, d requires 0 <= d < 3 => d == k)`), `Refresh(t)` (every
invalid line is refilled from memory).

| Experiment | Verifier |
|---|---|
| off R4 `requires 0 <= d < 3` | ✗ index `=> if t.valid[d] then t.line[d] else t.mem))` |
| probe `assert \|u.valid\| == 3;` | ✓ known |
| probe `assert d != k ==> !u.valid[d];` | ✓ known |
| probe `assert u.valid[k];` | ✓ known |
| probe `assert Refresh(t).line[d] == (if t.valid[d] then t.line[d] else t.mem);` | ✓ known |

So the frozen tests need no help with the broadcast: what each cache's new state is follows from
the comprehension. Whether your `Inv` survives it is the question.

## Part 2 · `Abs`

Statement: write `Abs(s)`, the value a load would return now, from the state alone. `Abs` requires
`WF(s)` only, so it may read `s.st`, `s.data` and `s.mem` at indices 0..2. The tests pin it down:
InitOk (`Abs(Init(v)) == v`) rules out constants, StoreOk (`Abs(Store(s, c, v)) == v`) rules out
"just `mem`", and LoadOk, DowngradeOk and EvictOk say a load returns `Abs` and the other steps keep
it.

**R5 · an abstraction function computed from the state** changes the **goal** of every test
that mentions it: the verifier unfolds the body and compares values. Here a counter kept in three
shards: the counter's value is stored nowhere, and `Total` adds the shards. Its `requires` must
hold wherever it is applied, in a lemma's `ensures` too. Placeholders: `c: seq<int>` (the shards),
`Total(c) = c[0] + c[1] + c[2]`, an increment of shard `k`.

| Experiment | Verifier |
|---|---|
| off R5 `requires \|c\| == 3` | ✗ precondition `ensures Total(c[k := c[k] + 1]) == Total(c) + 1` · ✗ index `ensures Total(c[k := c[k] + 1]) == Total(c) + 1` · ✗ postcondition `ensures Total(c[k := c[k] + 1]) == Total(c) + 1` |
| probe `assert Total(c) == c[0] + c[1] + c[2];` | ✓ known |

`Total` reads every shard because the value is spread over all of them. In the exercise the value
is not spread: ask in which one place it lives, in each state.

### Worked combination

**W1 · R1 + R2 + R4 + R5:** the write-through system's test suite, in the exercise's style: frozen
tests with empty bodies (`W1_init`, `W1_read`, `W1_write`, `W1_drop`), an abstraction function
`WAbs` and an invariant `WInv` that make them verify. Write-through means every write goes to
memory at once, so `WAbs(t)` is just `t.mem`. `WInv`: sizes first (R2), then every valid copy
equals memory (R1). `Write`'s broadcast (R4) invalidates the other caches, and that keeps the
clause.

| Experiment | Verifier |
|---|---|
| off W1 `&& (forall k: Idx :: t.valid[k] ==> t.line[k] == t.mem)` | ✗ postcondition `ensures Read(t, k).1 == WAbs(t)` |
| probe `assert WInv(t.(line := t.line[k := v], mem := v));` | ✗ unknown |

The probe is a write that forgets the broadcast: another valid copy would now be stale. The
exercise's protocol is write-**back**: a store in M or E does not reach memory, and does not touch
the other caches. Then `mem` is not always the value (StoreOk fails for `Abs = mem`), and the
silent store is safe only under an exclusivity clause (R3).

## Traps

- **`WF(s)` first.** Without it, or after a clause that indexes, the errors are "index out of
  range" and "function precondition could not be proved", many of them inside the frozen tests.
  They are about your `Inv`, not the tests: one conjunct fixes all of them.
- **A failing clause is reported at the test, not in `Inv`.** The error is "a postcondition could
  not be proved" at the test's `ensures Inv(…)`, with your clause as a related location ("this
  proposition could not be proved"). The step named in the test is the one that breaks it.
- **Silent steps are where invariants break.** A store in M or E changes one cache's copy and
  tells no other cache: `Inv` must say why no other cache can be holding the line. A hit returns
  `data[c]` without the bus: `Inv` must say why that copy is the value. An eviction from E or S
  only removes a holder and leaves `Abs` alone; it needs no clause of its own.
- **`:|` in `Abs` fails here.** `if exists c: Cache :: s.st[c] == M then (var c: Cache :| s.st[c] == M; s.data[c]) else s.mem`
  fails StoreOk's `Abs(Store(s, c, v)) == v`: the verifier does not connect the cache `:|` chose to
  the `c` that stored, and the frozen tests have empty bodies, so no pinning lemma can be called.
  Use an if-then-else chain over the three caches.
- **Other `Abs` bodies pass.** Taking the copy of the first cache that is not in I (else `mem`)
  also verifies with the solution's `Inv`: under that `Inv`, every copy that is not I equals the
  value.
- **The guide's write-through `WAbs` is too simple here.** `Abs = s.mem` gives four errors, at
  `Load(s, c).1 == Abs(s)`, `Abs(Store(s, c, v)) == v`, `Abs(Downgrade(s, c)) == Abs(s)` and
  `Abs(Evict(s, c)) == Abs(s)`.
- **Do not change the frozen tests.** The tests and their empty bodies are part of the spec; the
  work is the bodies of `Inv` and `Abs`. Helper predicates and functions may go anywhere outside
  the spec regions.
- **Try a checkpoint on a copy.** Copy `problem.dfy`, change it, and run
  `tools/check-file <copy>`: the verifier with your settings, and no spec check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the missing fact is a clause of `Inv`, or a case of `Abs`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant clause for each index | `&& (forall k: Idx :: P(k))` on its own line | R1 |
| make later clauses and the tests well-formed | `&& WF(s)` as the first conjunct | R2 |
| "the only holder" | `&& (forall i: Idx, j: Idx :: i != j && P(i) ==> Q(j))` | R3 |
| read a broadcast step | `seq(n, d requires 0 <= d < n => e)`: length `n`, element `d` is `e` | R4 |
| index inside a comprehension | `d requires 0 <= d < n =>` | R4 |
| an abstraction function | `ghost function Abs(s): T requires WF(s) { … }`, read off the current state | R5 |
| a test suite with empty bodies | Init, one lemma per step (Inv kept, value right), one safety lemma | W1 |
| find the clause a step breaks | the related location "this proposition could not be proved" | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
