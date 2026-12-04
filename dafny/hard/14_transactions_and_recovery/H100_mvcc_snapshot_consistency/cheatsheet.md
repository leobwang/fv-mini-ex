# H100 · MVCC readers see a consistent snapshot: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas and methods, `requires`/`ensures`, `while` loops with
invariants, sequences and slices, datatypes with destructors and discriminators, maps (`m[k]`,
`k in m`, `m.Keys`, `a + b`), lemma calls. **New here:** a version store built from a commit
history by a map comprehension; induction from the back with `{:induction false}` (the recursive
call on the prefix is the hypothesis); sequence steps for `w + []` and for a concatenation; a
membership lemma (`y in u`) used through a `forall` over indices; sortedness turning "largest
timestamp" into "newest"; a `ghost` parameter; a backward scan with the invariant
`F(u) == F(u[..i])`, a stop position returned with it, and an early `return`. In the guide and in
the entries below, `u` and `w` are sequences; in the exercise `s` is always the start time.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H100` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at an `if` that opens a case (`if \|cs\| > 0`, `if \|more\| == 0`, `if k in c.ws`) | the path that starts at that line lacks a fact. The verifier reports one failing path of an `ensures`, not every one | the missing step on that path: the recursive call on the prefix (R1), a sequence step (R2, R3) or a lemma call (`LatestIn`, `ChainBound`). Each SKELETON's Checkpoints map the place to the step |
| the same, at `} else {` | the `else` path lacks a fact | `SnapshotConsistent` with one `AddStep` after the case split: that call; with `AddStep` inside each case: the R2 step or the else case's `AddStep`. `AddStep`: the R2 step. `SnapshotStable`: the split step (R3), the recursive call or `AddStep` |
| the same, at `if c.cts < s {` | the visible case lacks a fact | `SnapshotConsistent` with `AddStep` inside each case: the visible case's `AddStep` |
| the same, at a lemma's `{` | a lemma with no `if` lacks its one call | `NewestVisible`: `LatestIn` on the chain without its last version (W2) |
| the same, at a `return` in `SnapshotRead` | that exit's values are not known to meet the `ensures` named as related location | at `return Get(D0, k), 0`: the `SnapshotConsistent` call or a loop invariant (R6); at `return ch[i].val, i + 1`: the `NewestVisible` call |
| a precondition for this call could not be proved (related location: `AddStep`'s requires) | the visible commit is not known to be newer than the whole chain | `ChainBound` at the shorter history first |
| a precondition for this call could not be proved (related location: `Sorted`'s forall) | the chain is not known to be sorted | `ChainsSorted(cs, k)` before the loop |
| this loop invariant could not be proved on entry | `F(u) == F(u[..i])` at `i == \|u\|` needs `u[..i]` seen as `u` | `assert ch[..i] == ch;` before the loop (R6) |
| this invariant could not be proved to be maintained by the loop | `F(u[..i + 1])` did not unfold to `F(u[..i])` | `assert ch[..i + 1][..i] == ch[..i];` at the end of the body (R6) |
| a call to a ghost function is allowed only in specification contexts | code called `Latest`, `ReadAt`, `Store`, `Before` or `SerialState` | compute with compiled code (`Chain`, a loop); keep ghost calls in lemmas and asserts |
| ghost variables such as cs are allowed only in specification contexts | code read the ghost parameter | read `store`; `cs` is for the requires and lemma calls (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SnapshotConsistent`

The domain. A multi-version database logically keeps every committed version of a value
(PostgreSQL and CockroachDB append new versions; Oracle and MySQL InnoDB update rows in place and
rebuild older versions from undo records). This problem models the logical view. Each committed
transaction gets a commit timestamp `cts` from a clock that only goes up, and every key it writes
gains a new **version** `Version(val, cts)` at the end of
the key's **version chain**. The history `cs` lists the commits in commit order, each `Txn(cts, ws)`
with its write set `ws` (key to value); `Increasing(cs)` says the timestamps strictly increase.
`Store(cs)` is the store those commits build, one `AddCommit` per commit. A transaction that started
at time `s` runs under **snapshot isolation**: for every key it reads the version with the largest
`cts` below `s` (`Latest`, a fold that keeps the best visible version so far), and the value in
`D0`, the database before any commit, when no version is visible. It sees a **consistent snapshot**
when those reads together are one database state, the one a serial execution of exactly the commits
before `s` produces: `Before(cs, s)` keeps those commits in order and `SerialState` applies their
write sets one after another (map `+`: a later write wins). That is `SnapshotConsistent`. Readers
are never blocked and never block writers, because later commits only add versions with `cts >= s`,
which the read ignores: `SnapshotStable` (repeatable reads). `SnapshotRead` is the read an engine
runs: scan the chain from its newest end and take the first visible version, returning its value
and its position. That is right only because chains are sorted by `cts`, which `Increasing` gives.

Statement: under `Increasing(cs)`, for every key `k` and start time `s`, the snapshot read
`ReadAt(Store(cs), D0, k, s)` equals `k`'s value in `SerialState(D0, Before(cs, s))`. Every
function in the statement peels off the **last** commit (or version), so the proof is an induction
from the back: for `cs = p + [c]`, `Store(cs)` is `AddCommit(Store(p), c)` and `Before(cs, s)` is
`Before(p, s)` plus `[c]` or `[]`, both by themselves. The one-commit step is the milestone
`AddStep`. Two facts about maps need no step: `Chain(AddCommit(st, c), k)` is `Chain(st, k)`
plus `[Version(c.ws[k], c.cts)]` when `c` writes `k` (plus `[]` otherwise), and
`Get(db + ws, k)` is `ws[k]` when `k in ws`, else `Get(db, k)`.

### Induction from the back

**R1 · a recursive call on the prefix, `L(u[..|u| - 1]);`** changes the **context**: it adds
`L`'s `ensures` at the shorter sequence, the induction hypothesis. In a `{:induction false}` lemma
Dafny assumes no hypothesis by itself, so without the call nothing is known about the prefix. The
call must prove `L`'s `requires` at the prefix and shrink `decreases |u|`. Placeholders:
`u: seq<int>` with no negative element, `Sum` peels off the last element.

| Experiment | Verifier |
|---|---|
| probe `assert Sum(u[..\|u\| - 1]) >= 0;` | ✗ unknown |
| off R1 `R1_SumNonneg(u[..\|u\| - 1]);` | ✗ postcondition `ensures Sum(u) >= 0` |

In the exercise every lemma but `AddStep` is this shape: `SnapshotConsistent` on `p`,
`ChainBound` and `ChainsSorted` on `cs[..|cs| - 1]`, `LatestIn` on `ch[..|ch| - 1]`.
`Increasing(p)` (the requires at the prefix) follows by itself.

**R2 · `assert w + [] == w;`** changes the **context**. A function that appends a conditional
piece, `F(u) == F(prefix) + (if c then [x] else [])`, unfolds on the "else" side to
`F(prefix) + []`, and the verifier knows that has the same length, but it does not rewrite it to
`F(prefix)` inside another function's argument (`Sum(…)`, `SerialState(D0, …)`, `Latest(…)`).
The assert makes it compare the two element by element. Placeholders: `Evens(u)`, the even
elements of `u`; the last element is odd.

| Experiment | Verifier |
|---|---|
| probe `assert Evens(u) == Evens(u[..\|u\| - 1]) + [];` | ✓ known |
| probe `assert \|Evens(u)\| == \|Evens(u[..\|u\| - 1])\|;` | ✓ known |
| off R2 `assert Evens(u[..\|u\| - 1]) + [] == Evens(u[..\|u\| - 1]);` | ✗ postcondition `ensures Sum(Evens(u)) == Sum(Evens(u[..\|u\| - 1]))` |

In the exercise it is needed twice: `Before(p, s) + []` when the last commit is not visible, and
`Chain(st, k) + []` in `AddStep` when `c` does not write `k`.

### The one-commit step

**R4 · a lemma whose `ensures` is a membership `y in u`** changes the **context**. From `y in u`
the verifier finds an index of `y` by itself, so a fact `forall j :: 0 <= j < |u| ==> P(u[j])`
already in the context applies to `y` with no further step. Placeholders: `Biggest(u)`, the
largest element as `At(x)` (or `NotFound`), a fold that keeps the best element so far;
`R4_BiggestIn` (proved as in R1) says the result is in `u`; every element is below `t`.

| Experiment | Verifier |
|---|---|
| probe `assert Biggest(u).At? ==> Biggest(u).x < t;` | ✗ unknown |
| off R4 `R4_BiggestIn(u);` | ✗ postcondition `ensures Biggest(u).At? ==> Biggest(u).x < t` |

In `AddStep` it is `LatestIn(Chain(st, k), s)`: the old best is a version of the old chain, the
requires says every such version is older than `c`, so the new version wins (`best.v.cts <=
x.cts`). The visible case then needs nothing else.

### Worked combination

**W1 · R1 + R2:** an induction over a filter. Both cases need the hypothesis; the case that drops
the last element also needs the empty-append step. This is `SnapshotConsistent`'s shape: the
recursive call before the case split on `c.cts < s`, `ChainBound` in the visible case, the R2 step
in the other, and one `AddStep` call after the split that serves both.

| Experiment | Verifier |
|---|---|
| off W1 `W1_EvensBelow(p);` | ✗ postcondition `ensures Sum(Evens(u)) <= Sum(u)` |
| off W1 `assert Evens(p) + [] == Evens(p);` | ✗ postcondition `ensures Sum(Evens(u)) <= Sum(u)` |

## Part 2 · `SnapshotStable`

Statement: appending commits `more` that all have `cts >= s` to any history `cs` leaves every read
at `s` unchanged. No `Increasing` is needed: an invisible version at the end of a chain is skipped
by `Latest` whatever its timestamp. The induction is on `more` from the back, and the functions
are applied to `cs + more`, so the verifier has to see how a concatenation splits.

**R3 · two sequence steps for a concatenation `a + b`** change the **context**, in an induction on
`b` from the back. `F(a + b)` unfolds to `F((a + b)[..|a + b| - 1])`, and the hypothesis is about
`a + b[..|b| - 1]`: the step `assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];` says they are
the same sequence. In the base case `b` is empty, and `assert a + b == a;` lets the verifier
rewrite `F(a + b)` to `F(a)`. Placeholders: `a b: seq<int>`, `Sum`.

| Experiment | Verifier |
|---|---|
| off R3 `assert a + b == a;` | ✗ postcondition `ensures Sum(a + b) == Sum(a) + Sum(b)` |
| off R3 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Sum(a + b) == Sum(a) + Sum(b)` |

In the exercise the steps are `assert cs + more == cs;` and
`assert (cs + more)[..|cs + more| - 1] == cs + m;` with `m := more[..|more| - 1]`; after them,
`Store(cs + more)` is `AddCommit(Store(cs + m), last)`, and `AddStep` with a commit that is not
visible gives "same read as before".

## Part 3 · `SnapshotRead`

Statement: given the store built by an increasing history `cs` (a ghost parameter), return `k`'s
value `v` in the serial state of the commits before `s`, and the position `n` where the scan of
`ch = Chain(store, k)` stopped: `ch[n - 1]` is the version read when `n > 0`, and every version
at `n` or later is invisible. `SnapshotConsistent` turns the value goal into
`ReadAt(store, D0, k, s)`, the value of `Latest(ch, s)`, but `Latest` is ghost, so the code must
find that version itself: from the newest end, the first version with `cts < s`. That is the
version with the largest visible `cts` only because the chain is sorted (`ChainsSorted`, from
`Increasing` and `ChainBound`), and `NewestVisible` says it for a chain whose last version is
visible. The ensures on `n` pin the version read to that position, so the proof has to make that
argument.

### The ghost history

**R5 · a `ghost` parameter** changes the **context** only: the caller passes it, specs and lemma
calls may use it, and code may not read it (the probe is rejected before verification). Code
learns about it through a `requires` that ties it to a compiled parameter, here
`store == Store(cs)`. Placeholders: `ghost g: seq<int>`, the compiled `u == g + g`.

| Experiment | Verifier |
|---|---|
| off R5 `requires u == g + g` | ✗ postcondition `ensures n == 2 * \|g\|` |
| probe `n := 2 * \|g\|;` | ✗ "ghost variables such as g are allowed only in specification contexts" |

### Newest first

**W2 · R1 + R4 on a sorted sequence:** in an increasing sequence the last element is the biggest.
`Biggest(u)` compares the last element with the best of the prefix; `R4_BiggestIn` at the prefix
says that best is in the prefix, and `Up` makes every element of the prefix smaller than the last.
This is `NewestVisible`, where `LatestIn` plays `R4_BiggestIn` and `Sorted` plays `Up`.

| Experiment | Verifier |
|---|---|
| probe `assert Biggest(u[..\|u\| - 1]).At? ==> Biggest(u[..\|u\| - 1]).x < u[\|u\| - 1];` | ✗ unknown |
| off W2 `R4_BiggestIn(u[..\|u\| - 1]);` | ✗ postcondition `ensures Biggest(u) == At(u[\|u\| - 1])` |

### The backward scan

**R6 · a backward scan with the invariant `F(u) == F(u[..i])`** changes the **goal list**. `F`
peels off the last element; the elements at `i` and above are the ones already skipped, and the
invariant says skipping them changed nothing. On entry `i == |u|`, and the invariant needs
`u[..i]` seen as `u`: the step before the loop. A pass that skips element `i` needs
`F(u[..i + 1])` to unfold to `F(u[..i])`: the step at the end of the body. After the loop
`i == 0` and `u[..0]` is `[]` by itself. At an element that ends the scan, `F(u[..i + 1])`
unfolds by itself, and `return` leaves the loop without checking the invariant. The scan also
returns its stop position `n`, and the `ensures` says every element from `n` on was skipped; the
invariant `forall j :: i <= j < |u| ==> …` carries that through the loop (at the early return,
`n` is `i + 1`, the old `i`). `var i := |u|` makes `i` an `int`, so write the bound
`0 <= i <= |u|` too: it keeps `u[..i]` in range. Placeholders: `LastNeg(u)`, the last negative
element as `At(x)`, or `NotFound`.

| Experiment | Verifier |
|---|---|
| off R6 `assert u[..i] == u;` | ✗ invariant on entry `invariant LastNeg(u) == LastNeg(u[..i])` |
| off R6 `invariant forall j :: i <= j < \|u\| ==> u[j] >= 0` | ✗ postcondition `ensures forall j :: n <= j < \|u\| ==> u[j] >= 0` |
| off R6 `invariant LastNeg(u) == LastNeg(u[..i])` | ✗ postcondition `ensures r == LastNeg(u)` |
| probe `assert LastNeg(u[..i + 1]) == At(u[i]);` | ✓ known |
| off R6 `assert u[..i + 1][..i] == u[..i];` | ✗ invariant maintained `invariant LastNeg(u) == LastNeg(u[..i])` |
| probe `assert u[..i] == [];` | ✓ known |

In the exercise `F` is `Latest(·, s)`, which does not stop at a visible version by itself: at the
visible `ch[i]`, `NewestVisible(ch[..i + 1], s)` (W2) says `Latest(ch[..i + 1], s)` is
`Some(ch[i])`, and then `return ch[i].val, i + 1;`. The skipped-elements invariant is
`forall j :: i <= j < |ch| ==> ch[j].cts >= s`.

## Traps

- **`Increasing` is needed for `SnapshotConsistent`.** With
  `cs = [Txn(5, map[0 := 1]), Txn(3, map[0 := 2])]` and `s = 10`, the read of key 0 picks the
  version with the larger timestamp, 5, and returns 1, while the serial state applies the commits
  in list order and has 2 (a lemma stating both verifies with eight asserts that unfold the
  slices, the store, `Before` and `SerialState`). `SnapshotStable` needs no `Increasing`.
- **Copying `Latest` does not skip the sortedness argument.** A compiled function with
  `Latest`'s body and a lemma with an empty body saying it equals `Latest` (automatic induction
  proves it) give the right `v`, and a loop with only the skipped-versions invariant gives `n`.
  That still fails: "a postcondition could not be proved on this return path", related location
  `v == Chain(store, k)[n - 1].val`. Tying the version `Latest` picks to the newest visible
  position needs `ChainsSorted` and `NewestVisible`.
- **The spec functions are ghost.** `v := ReadAt(store, D0, k, s);` is rejected before
  verification: "a call to a ghost function is allowed only in specification contexts". So is any
  use of `Latest`, `Store`, `Before` or `SerialState` in code. `Chain` and `Get` are compiled.
- **`{:induction false}` makes the recursive call necessary.** Without the attribute Dafny would
  supply the hypothesis itself, and the calls in `SnapshotConsistent` and `SnapshotStable` would
  be silent (both lemmas then verify without them). With it, a missing call is "a postcondition
  could not be proved on this return path" at the lemma's `if`. The milestones `ChainBound`,
  `LatestIn` and `NewestVisible` carry it too: without it they verify with an empty body, which
  the MILESTONE label allows (they are yours to change), but then you have not practised R1 on
  them. `ChainsSorted` carries it as well and does not verify empty even without it.
- **`w + []` is not `w` to the verifier** inside another function (R2). Both
  `Before(p, s) + []` and `Chain(st, k) + []` need the assert.
- **One error for several failing paths.** Without `AddStep` in `SnapshotConsistent`, both cases
  fail, but only the `} else {` path is reported. Fix it and verify again.
- **The error's line depends on where your calls sit.** The SKELETON's checkpoints place one
  `AddStep` after the case split. Put `AddStep` inside each case and a missing R2 step is reported
  at `} else {`, not at `if |cs| > 0`: the path that lacks the fact now starts there.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a history from the back | `if \|cs\| > 0 { var p, c := cs[..\|cs\| - 1], cs[\|cs\| - 1]; L(p, …); … }` with `decreases \|cs\|` | R1 |
| a filter or chain that gained `[]` | `assert w + [] == w;` | R2 |
| unfold a function on `cs + more` | `assert (cs + more)[..\|cs + more\| - 1] == cs + more[..\|more\| - 1];` | R3 |
| the base case of an induction on `more` | `assert cs + more == cs;` | R3 |
| "the result is an element", then a bound on it | a membership lemma `ensures F(u).Some? ==> F(u).v in u`, then the `forall` fact applies | R4 |
| one commit added to a store | `if c.cts < s { ChainBound(p, k, c.cts); } else { assert Before(p, s) + [] == Before(p, s); }` then `AddStep(Store(p), c, D0, k, s);` once | R4, W1 |
| a ghost history the code may not read | `ghost cs: seq<Txn>` and `requires store == Store(cs)` | R5 |
| on a sorted chain the newest visible version is the latest | `NewestVisible(ch[..i + 1], s);` | W2 |
| scan a sequence from its newest end | `var i := \|u\|; assert u[..i] == u; while i > 0 invariant 0 <= i <= \|u\| invariant F(u) == F(u[..i]) { i := i - 1; … }` | R6 |
| return where the scan stopped | `invariant forall j :: i <= j < \|u\| ==> …` and `return …, i + 1;` | R6 |
| skip one element in that scan | `assert u[..i + 1][..i] == u[..i];` at the end of the body | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
