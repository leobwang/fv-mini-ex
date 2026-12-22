# M259 · Physical journal replay is idempotent: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, datatypes,
sequences, slices `s[1..]`, `s[..k]` and update `s[i := v]`, and an induction on a sequence by a
recursive lemma call on `s[1..]` under `{:induction false}`. **New here:** induction from the back
(a recursive call on `s[..|s| - 1]`), a bridge lemma between a function that peels the front and
one that peels the back, `decreases` for a lemma whose first parameter changes, equality asserts
between a prefix of a prefix and the prefix, a `forall` statement that proves two sequences equal
index by index, and a witness for an `exists`.

**The model.** This topic's crash model: a disk `d: Disk` is a `seq<Blk>` with `Blk = int`, and
block `a` (for `0 <= a < |d|`) holds `d[a]`. A write `Write(addr, val)` overwrites block `addr`
with `val`. An operation is a planned sequence `ws` of writes; `InBounds(d, ws)` says every write
addresses a block of `d`. `Apply(d, ws)` performs the writes front to back: no writes leave `d`,
otherwise apply `ws[0]` (`d[ws[0].addr := ws[0].val]`) and continue with `ws[1..]`; it keeps the
length. Each write is atomic and writes reach the disk in program order, so a crash after `k`
writes leaves exactly `Crash(d, ws, k) = Apply(d, ws[..k])`. A **physical journal** (ext4's jbd2)
logs every changed block whole, with its absolute new contents. Recovery replays those logged
writes onto their home blocks: that replay is `Apply(d, ws)`, and a crash during it leaves
`Crash(d, ws, k)`. `LastWrite(ws, a, dflt)` is the value of the **last** write to block `a` in
`ws`, or `dflt` when `ws` never writes `a`; it peels `ws` from the back. `LastWriteFront`, given
with its proof, peels the **first** write off `LastWrite` instead: taking `ws[0]` into account
first and then looking for the last write in `ws[1..]` gives the same value. A **logical** record
`Incr(addr)` says "add 1 to block `addr`"; `ApplyL(d, log)` replays such records front to back.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M259` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (an `if` branch, or the end of the lemma) the known facts do not give the `ensures` | the missing lemma call (the induction hypothesis, the bridge lemma) or slice assert |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure, the parameters in order; here the first parameter (the disk) is a new value, not a smaller one | `decreases` on the parameter that does shrink, after `// END SPEC` (R2) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary index | a missing lemma call in the body (R4) |
| index out of range / value does not satisfy the subset constraints of 'nat' | a `forall a \| a < \|d\|` with no type on `a`: Dafny makes `a` an `int`, so `d[a]` may be negative-indexed and `a` cannot be passed as a `nat` | write `forall a: nat \| a < \|d\|` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ApplyAt`

Statement: block `a` after `Apply(d, ws)` holds `LastWrite(ws, a, d[a])`: the value of the last
write to `a`, or the old contents `d[a]` if no write touches `a`. This is the pointwise meaning of
`Apply`, and Part 3 uses it at every block.

### Induction from the back

**R1 · a recursive call on the prefix `L(s[..|s| - 1]);`** changes the **context**: the lemma's
own `ensures` at `s[..|s| - 1]` becomes known (the induction hypothesis). A function that peels the
last element (`Cups` in the guide, `LastWrite` in the exercise) unfolds one step by itself (first
probe) to the same function at `s[..|s| - 1]`, and the call supplies the fact there (second probe).
The call sits under `if |s| > 0`. `s[..|s| - 1]` is a slice of `s`, so Dafny's default measure
accepts the call with no `decreases`. `{:induction false}` keeps Dafny from making the call by
itself. `ApplyAt` itself is an induction from the front (as in E140); W1 below and Part 2's
`LastWriteAbsorb` go from the back. Placeholders: `Cups(ns, x)`, the number of orders of cup size
`x` in a cafe's order list `ns`, peeled from the back; `ensures Cups(ns, x) <= |ns|`.

| Experiment | Verifier |
|---|---|
| probe `assert Cups(ns, x) == Cups(ns[..\|ns\| - 1], x) + (if ns[\|ns\| - 1] == x then 1 else 0);` | ✓ known |
| probe `assert Cups(ns[..\|ns\| - 1], x) <= \|ns\| - 1;` | ✗ unknown |
| off R1 `R1_bound(ns[..\|ns\| - 1], x);` | ✗ postcondition `ensures Cups(ns, x) <= \|ns\|` |

### A termination measure for the plan

**R2 · `decreases s`** (on a lemma) changes the **goal list**: every recursive call must make `s`
smaller, in place of Dafny's default measure, the parameters in order compared lexicographically.
A lemma that follows a front-peeling function with a running value as its FIRST parameter
(`Tally` in the guide, `Apply` and its disk in the exercise) passes a new value in the recursive
call, which is not smaller, so the default measure fails at the call. `s[1..]` is shorter than `s`,
so `decreases s` holds. In the exercise the line goes after `// END SPEC`, before the body.
Placeholders: `Tally(acc, ns, x)`, a hand clicker showing `acc` that is clicked once per order of
size `x`, front to back; `ensures Tally(acc, ns, x) == acc + CupsF(ns, x)`, where `CupsF` counts
the same orders as `Cups`, peeling the front.

| Experiment | Verifier |
|---|---|
| off R2 `decreases ns` | ✗ termination `R2_clicker(acc + (if ns[0] == x then 1 else 0), ns[1..], x);` |

### Worked combination

**W1 · R1 + a bridge lemma.** `Cups` peels the back and `CupsF` the front; prove they agree.
Induction from the back (R1), because `Cups` peels the last order. The hypothesis is about
`CupsF(ns[..|ns| - 1], x)`, but `CupsF(ns, x)` unfolds at the front, so it does not meet it. The
guide's already-proved `CupsFBack`, which peels `CupsF` at the back, brings the goal into the
hypothesis's shape. Both calls are needed. The exercise is the other way round: `ApplyAt` is an
induction from the **front** (as `Apply` peels, with R2's `decreases`), and the given
`LastWriteFront` is the bridge that peels `LastWrite` at the front.

| Experiment | Verifier |
|---|---|
| off W1 `CupsFBack(ns, x);` | ✗ postcondition `ensures Cups(ns, x) == CupsF(ns, x)` |
| off W1 `W1_same(ns[..\|ns\| - 1], x);` | ✗ postcondition `ensures Cups(ns, x) == CupsF(ns, x)` |

## Part 2 · `LastWriteAbsorb`

Statement: take the value of block `a` after the first `k` writes, `LastWrite(ws[..k], a, x)`, and
look for the last write to `a` in all of `ws` with that as the default. The result is the same as
starting from `x`. If `ws` writes `a` at all, its last write wins either way; if not, `ws[..k]`
does not write `a` either, so the inner value is `x`.

### A prefix of a prefix

**R3 · `assert s[..n][..k] == s[..k];` and `assert s[..|s|] == s;`** change the **context**. The
verifier knows the lengths agree (probe), but to rewrite `F` of one slice into `F` of the other it
needs the two sequences **equal**, and it does not compare them by itself. The assert makes it
compare them element by element (extensionality); afterwards a function of one is the same
function of the other. The second form, the prefix of full length, needs the same step.
Placeholders: `requires k <= n <= |ns|`; `Cups` of the two sides.

| Experiment | Verifier |
|---|---|
| probe `assert \|ns[..n][..k]\| == \|ns[..k]\|;` | ✓ known |
| off R3 `assert ns[..n][..k] == ns[..k];` | ✗ postcondition `ensures Cups(ns[..n][..k], x) == Cups(ns[..k], x)` |
| off R3 `assert ns[..\|ns\|] == ns;` | ✗ postcondition `ensures Cups(ns[..\|ns\|], x) == Cups(ns, x)` |

### Worked combination

**W2 · R1 + R3:** the first `k` orders contain at most as many orders of size `x` as the whole
list. Induction from the back with `k` fixed, split on `k`. While `k < |ns|`, the prefix `ns[..k]`
is also a prefix of `ns[..|ns| - 1]`: call the lemma there with the same `k`, and identify the
slices (R3). At `k == |ns|` there is no call: the prefix is the whole list (R3's second form). The
exercise splits the same way (`k <= |ws| - 1` or `k == |ws|`), but at `k == |ws|` it still needs a
call: on `ws[..|ws| - 1]` with `k = |ws| - 1`, with the assert `ws[..n][..n] == ws[..n]`.

| Experiment | Verifier |
|---|---|
| off W2 `assert ns[..\|ns\| - 1][..k] == ns[..k];` | ✗ postcondition `ensures Cups(ns[..k], x) <= Cups(ns, x)` |
| off W2 `W2_prefix(ns[..\|ns\| - 1], k, x);` | ✗ postcondition `ensures Cups(ns[..k], x) <= Cups(ns, x)` |
| off W2 `assert ns[..k] == ns;` | ✗ postcondition `ensures Cups(ns[..k], x) <= Cups(ns, x)` |

## Part 3 · `ReplayAfterCrash`

Statement: recovery replays the journal's writes `ws`, crashes after `k` of them (so the disk is
`Crash(d, ws, k)`), and on the next boot replays all of `ws` again from the start. The result is
the disk one clean replay gives: `Apply(Crash(d, ws, k), ws) == Apply(d, ws)`. Physical records
carry absolute contents, so replaying one twice is harmless, and recovery needs no record of how
far it got. A crash during the second replay is the same situation again, one level down (the
crashed disk replaced by `Apply(d, ws)`), so applying the lemma twice covers it; any number of
crashes during recovery is covered the same way.

### Equal sequences, one index at a time

**R4 · a `forall` statement `forall j: nat | j < |s| ensures A[j] == B[j] { … }`** changes the
**context**: the body proves the `ensures` for one arbitrary `j` (with lemma calls at `j`), and
afterwards `forall j :: j < |s| ==> A[j] == B[j]` is known. Two sequences of the same length that
agree at every index are equal, and the verifier concludes `A == B` from that by itself: the
lengths must be known (probe; in the exercise `Apply`'s `ensures` gives them). With more than one
statement in the body, the `ensures` line is required. Give the bound variable its type (`j: nat`).
Placeholders: `Board(ns, xs)`, a tally board with one clicker per cup size in `xs`;
`BoardF(ns, xs)`, the counts written up directly.

| Experiment | Verifier |
|---|---|
| probe `assert \|Board(ns, xs)\| == \|BoardF(ns, xs)\|;` | ✓ known |
| off R4 `R2_clicker(0, ns, xs[j]);` | ✗ forall postcondition `ensures Board(ns, xs)[j] == BoardF(ns, xs)[j]` |

In the exercise, `ApplyAt` turns both sides at block `a` into `LastWrite` values (three calls: the
second replay, the crashed disk, the clean replay), and `LastWriteAbsorb` links them.

## Part 4 · `LogicalNotIdempotent`

Statement: a logical record `Incr(addr)` says what to *do*, not what the block *is*. Replaying a
log of such records a second time changes the disk again. This is why jbd2 logs whole physical
blocks: a logical journal needs a record of what was already applied (a log sequence number per
block, as in ARIES), or a crash during recovery corrupts the data.

### A witness for `exists`

**R5 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it tries only terms already in the proof. Asserting the property at a
concrete value puts that value in, and the `exists` follows. The verifier computes a front-peeling
function on a literal sequence (`CupsF([3, 5, 3], 3)`), but not a back-peeling one (probe): it
cannot see what `[3, 5, 3][..2]` is. `ApplyL` peels the front. Placeholders: `CupsF(ns, 3) == 2`.

| Experiment | Verifier |
|---|---|
| probe `assert Cups([3, 5, 3], 3) == 2;` | ✗ unknown |
| off R5 `assert CupsF([3, 5, 3], 3) == 2;` | ✗ postcondition `ensures exists ns: seq<nat> :: CupsF(ns, 3) == 2` |

## Traps

- **`{:induction false}` is why the recursive calls are needed.** The empty bodies fail with or
  without it. Without the attribute, Dafny's automatic induction supplies some hypotheses itself:
  `ApplyAt` then verifies with the `LastWriteFront` call alone, and the `k <= n` case of
  `LastWriteAbsorb` with its assert alone. With it, the hypothesis exists only where you call the
  lemma (R1, and E140's front induction).
- **The two recursion orders.** `Apply` peels the front and `LastWrite` the back, so neither one's
  unfolding meets the other's. Do not try to make `ApplyAt` an induction from the back: `Apply`
  does not unfold there. Use the given bridge `LastWriteFront` (W1).
- **Slices of slices are not equal to the verifier until you say so.** `ws[..n][..k]` and
  `ws[..k]`, `ws[..n][..n]` and `ws[..n]`, `ws[..|ws|]` and `ws`: each pair needs its own
  `assert … == …;` (R3). A missing one shows only as "a postcondition could not be proved",
  at the branch that needed it.
- **The default measure starts with the disk.** `ApplyAt`'s recursive call passes a different
  disk, so without `decreases ws` it fails with "cannot prove termination; try supplying a
  decreases clause". Write it after `// END SPEC` (R2). The back induction needs none.
- **The crash point matters.** In `ReplayAfterCrash`, `ApplyAt(d, ws, a)` describes the clean
  replay; the crashed disk needs `ApplyAt(d, ws[..k], a)`. Calling it on the whole plan in place
  of the prefix leaves "possible violation of postcondition of forall statement".
- **Type the bound variable.** `forall a | a < |d|` makes `a` an `int`: "index out of range" on
  the `ensures` and "value does not satisfy the subset constraints of 'nat'" at the `ApplyAt`
  call. Write `forall a: nat | a < |d|`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows: here, usually a missing call or a missing slice assert.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a function that peels the last element | `if \|s\| > 0 { L(s[..\|s\| - 1], …); }`, no `decreases` needed | R1 |
| turn off Dafny's own induction | `lemma {:induction false} L(…)` | R1 |
| a recursive call whose first argument changes | `decreases s` after the contract (after `// END SPEC`) | R2 |
| relate a front-peeling and a back-peeling function | induction in one order, plus a call of the bridge lemma (`LastWriteFront`) | W1 |
| drop-first vs drop-last slices (inside `LastWriteFront`'s proof) | `assert s[..\|s\| - 1][1..] == s[1..][..\|s\| - 2];` | |
| a prefix of a prefix; the full-length prefix | `assert s[..n][..k] == s[..k];`, `assert s[..\|s\|] == s;` | R3 |
| a lemma about every prefix `s[..k]` | induction from the back with `k` fixed; split `k < \|s\|` / `k == \|s\|` | W2 |
| two sequences equal | `forall j: nat \| j < \|s\| ensures A[j] == B[j] { calls at j }`, lengths known | R4 |
| prove `exists x :: P(x)` | `assert P(t);` at a concrete `t` | R5 |
| unfold `Crash` | nothing: `Crash(d, ws, k)` is `Apply(d, ws[..k])` by itself | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
