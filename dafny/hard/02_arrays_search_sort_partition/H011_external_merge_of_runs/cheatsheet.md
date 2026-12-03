# H011 · External merge sort over runs: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences, slices `s[i..j]`, `multiset(s)`; sequence extensionality steps such as
`assert a[..i + 1] == a[..i] + [a[i]];` (M020, H010); M028's `Merge` (a two-pointer merge of two
sorted sequences); explicit triggers `forall k {:trigger T} :: …` (E051, M010). **New here:** sequences of sequences (`seq<seq<int>>`) read through a
recursive ghost function, an append lemma proved by induction with `{:induction false}`, cutting
a sequence into pieces with slices, a loop that steps by 2 with an odd leftover, and an outer loop
that shrinks a sequence by calling a method.

**Modeling (topic 02):** integers are unbounded `int` (no overflow). `Sorted(s)` is the all-pairs
form, `s[p] <= s[q]` for every `p < q`, and every sort states sorted AND the same multiset of
elements. External sort is modeled on sequences: the disk holds runs `rs: seq<seq<int>>`, and
`Flatten(rs)` (`rs[0]`, then `rs[1]`, …) is the data they hold. Memory holds `M` elements. Run
formation cuts `s` into runs of exactly `M` elements, the last one of 1 to `M`; sorting each run in
memory is out of scope, so the merge phase starts from `AllSorted(rs)`. One merge pass merges
adjacent pairs: `out[k]` is sorted and holds exactly the elements of `rs[2k]` and `rs[2k + 1]`,
and an odd last run is copied as it is, so `(|rs| + 1) / 2` runs are left. A sorted sequence is
fixed by its multiset, so this pins every out-run down: a pass cannot sort all the runs in memory
at once. There is no I/O cost model beyond the run count.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H011` checks that.

The guide's object is `Glue(rows)`: the rows glued together **last row first**
(`Glue([[1, 2], [3], [4, 5]]) == [4, 5, 3, 1, 2]`). Like `Flatten` it peels off the first row, so
every proof step carries over; only the order of the pieces in the result is mirrored, and so is
its append lemma: `Glue(xs + ys) == Glue(ys) + Glue(xs)`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the invariant that carries the fact out of the loop, or the step after the loop (R3, R4, W2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again; with `Flatten`, usually a missing append-lemma call or extensionality step; on the pair invariant, a missing `i % 2 == 0` | `FlattenAppend(rs, [run]);` before the append (R2), the R5 assert, or `invariant i % 2 == 0` (R4) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass (`\|cur\| >= 1` for an empty input) | handle that case before the loop (R6) |
| upper bound below lower bound or above length of sequence | a slice `s[..i]` or `s[i..i + M]` whose bounds are not known to be in range: a range invariant that comes after the invariant using it, or a guard that lets `i + M` pass `\|s\|` | the range invariant FIRST; the guard `i + M < \|s\|` (R3) |
| index out of range | `cur[0]` with `cur` not known to be nonempty; or the pair invariant's `out[k]`, `rs[2 * k + 1]` placed before the range and the count | `invariant \|cur\| >= 1` (R6); the pair invariant after the range and the count (W2) |
| a precondition for this call could not be proved | the callee's `requires` (`AllSorted(cur)` for `MergePass`) is not known at the call | carry it as an invariant (W3) |
| Verification out of resource (MergePass) | the verifier gave up on the whole method, not on a line; in this exercise, a missing lemma call in the loop body (`FlattenAppend(rs[..i], …)`, `FlattenPair`, `FlattenAppend(out, [m])`), or the pair invariant without `{:trigger out[k]}` | the lemma calls (R5, R2); copy the trigger from the `ensures` (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `CutRuns`

Statement: cut `s` into runs `rs` with `Flatten(rs) == s` (sequence equality: the same elements in
the same order), every run of length 1 to `M`, and every run but the last of length exactly `M`.
`Flatten` is ghost, so the code builds `rs` with slices and only the invariants mention `Flatten`.
The exercise is W1 mirrored: cut from the left with `Flatten` instead of from the right with `Glue`.

### An append lemma

**R1 · an induction lemma over an append** changes the **context** of every caller. A function
that peels off the first element (`Glue`, `Flatten`) unfolds on `xs + ys` only after
`assert (xs + ys)[1..] == xs[1..] + ys;`: then the rest after the first row is a term the verifier
recognises. The recursive call on the shorter `xs[1..]` is the induction hypothesis. The case
`|xs| == 0` needs its own extensionality step, `xs + ys == ys`. `{:induction false}` turns off
Dafny's own induction, so the recursive call is a step you write (and can toggle). In the
exercise this is the milestone `FlattenAppend`. Placeholders: `xs ys: seq<seq<int>>`.

| Experiment | Verifier |
|---|---|
| off R1 `assert xs + ys == ys;` | ✗ postcondition `ensures Glue(xs + ys) == Glue(ys) + Glue(xs)` |
| probe `assert Glue(xs + ys) == Glue(xs[1..] + ys) + xs[0];` | ✗ unknown |
| off R1 `assert (xs + ys)[1..] == xs[1..] + ys;` | ✗ postcondition `ensures Glue(xs + ys) == Glue(ys) + Glue(xs)` |
| off R1 `R1_GlueAppend(xs[1..], ys);` | ✗ postcondition `ensures Glue(xs + ys) == Glue(ys) + Glue(xs)` |

The probe is the unfolding itself: true, but unknown until the step below it.

**R2 · calling the append lemma before appending one row** (`R1_GlueAppend(rows, [r]);`, in the
exercise `FlattenAppend(rs, [run]);`) changes the **context**: `Glue(rows + [r])` becomes
`Glue([r]) + Glue(rows)`. The new row sits at the end of `rows + [r]`, where a function that
peels off the first row does not unfold by itself. The one-row literal does unfold by itself, to
`r`. Placeholders: `rows: seq<seq<int>>`, the new row `r`.

| Experiment | Verifier |
|---|---|
| probe `assert Glue([r]) == r;` | ✓ known |
| off R2 `R1_GlueAppend(rows, [r]);` | ✗ postcondition `ensures Glue(rows + [r]) == r + Glue(rows)` |

### Cutting into pieces

**R3 · a cutting loop that runs while more than one piece's length remains** changes the **goal
list**.
Under `while k < i` (the guide counts `i`, the uncut part, down from the right) every pass may cut
a full piece `s[i - k..i]`, and after the loop `0 <= i <= k`: the short last piece, possibly empty,
is handled after the loop. The invariant "every row so far is full" gives both length `ensures`.
In the exercise the guard is `i + M < |s|` (more than `M` elements remain), cutting `s[i..i + M]`
from the left. Placeholders:
`s: seq<int>`, the piece length `k >= 1`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall j :: 0 <= j < \|rows\| ==> \|rows[j]\| == k` | ✗ postcondition `ensures forall j :: 0 <= j < \|rows\| ==> 1 <= \|rows[j]\| <= k` · ✗ postcondition `ensures forall j :: 0 <= j < \|rows\| - 1 ==> \|rows[j]\| == k` |
| probe `assert 0 <= i <= k;` | ✓ known |

### Worked combination

**W1 · R2 + R3:** cut `s` into rows of `k` from the right, so the short row is the last one cut,
with `Glue(rows) == s`. Invariants: the range (first, since the next one slices `s[i..]`),
`Glue(rows) == s[i..]`, every row full (R3). In the body, before appending: `R2_snoc` with the same
row. After the loop: the short piece `s[..i]`, again with `R2_snoc` first.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Glue(rows) == s[i..]` | ✗ postcondition `ensures Glue(rows) == s` |
| off W1 `R2_snoc(rows, s[i - k..i]);` | ✗ invariant maintained `invariant Glue(rows) == s[i..]` |
| off W1 `R2_snoc(rows, s[..i]);` | ✗ postcondition `ensures Glue(rows) == s` |

`CutRuns` is W1 mirrored: `i` counts up from 0, the invariant is `Flatten(rs) == s[..i]`, and the
lemma call is `FlattenAppend(rs, [run]);`.

## Part 2 · `MergePass`

Statement: from sorted runs `rs`, produce sorted runs `out`: `out[k]` holds the elements of
`rs[2k]` and `rs[2k + 1]` (the pair clause, with `{:trigger out[k]}`), an odd last run is copied
as it is, `|out| == (|rs| + 1) / 2`, and `Flatten(out)` has the same multiset of elements as
`Flatten(rs)`. It is W2 with `Merge` in place of gluing a pair, and multisets in place of `==`.

### Stepping by two

**R4 · a loop that steps by 2** (`i := i + 2` under `while i + 1 < |t|`) changes the **goal
list**. To count the output after the loop the verifier needs `i % 2 == 0` and `|u| == i / 2` as
invariants. Then after the loop `i == |t|` or `i + 1 == |t|` (one element left over when `|t|` is
odd), and the leftover handled after the loop gives `|u| == (|t| + 1) / 2`. The division by 2 needs
no step. Placeholders: `t: seq<int>`, the output `u`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant i % 2 == 0` | ✗ postcondition `ensures \|u\| == (\|t\| + 1) / 2` |
| off R4 `invariant \|u\| == i / 2` | ✗ postcondition `ensures \|u\| == (\|t\| + 1) / 2` |
| probe `assert i == \|t\| \|\| i + 1 == \|t\|;` | ✓ known |
| off R4 `if i < \|t\| { u := u + [t[i]]; }` | ✗ postcondition `ensures \|u\| == (\|t\| + 1) / 2` |

### The used part grows by two runs

**R5 · a prefix growing by two rows** changes the **context** in three steps: name
`rows[..i + 2]` as `rows[..i]` plus the two-row literal (extensionality), split it with the append
lemma (R1), and unfold the two-row literal. The last needs a stepping stone: the verifier does not
get `Glue([x, y]) == y + x` by itself (the probe), but it does once `assert Glue([y]) == y;` has put the
term `Glue([y])` into the proof. In the exercise the stepping stone is the milestone
`FlattenPair`. Placeholders: `rows`, an index `i` with `i + 2 <= |rows|`.

| Experiment | Verifier |
|---|---|
| off R5 `assert rows[..i + 2] == rows[..i] + [rows[i], rows[i + 1]];` | ✗ postcondition `ensures Glue(rows[..i + 2]) == rows[i + 1] + rows[i] + Glue(rows[..i])` |
| off R5 `R1_GlueAppend(rows[..i], [rows[i], rows[i + 1]]);` | ✗ postcondition `ensures Glue(rows[..i + 2]) == rows[i + 1] + rows[i] + Glue(rows[..i])` |
| probe `assert Glue([rows[i], rows[i + 1]]) == rows[i + 1] + rows[i];` | ✗ unknown |
| off R5 `assert Glue([rows[i + 1]]) == rows[i + 1];` | ✗ postcondition `ensures Glue(rows[..i + 2]) == rows[i + 1] + rows[i] + Glue(rows[..i])` |

In a lemma each missing step is a postcondition error. Inside the exercise's loop, among the other
invariants, a missing assert gives "this invariant could not be proved to be maintained by the
loop" on the multiset invariant, and a missing lemma call makes `MergePass` run out of resource.

### Worked combination

**W2 · R2 + R4 + R5:** pair up rows, gluing each pair into one row (`rows[i + 1] + rows[i]`, so
`Glue` is unchanged), and copy an odd last row; the `ensures` also say which rows each `paired[k]`
came from (`rows[2k]` and `rows[2k + 1]`, with `{:trigger paired[k]}`) and that the odd row is
last. Invariants: range, `i` even, `|paired| == i / 2` (R4), the pair `ensures` with `|paired|` for
`|rows| / 2` (after the range and the count: it reads `rows[2 * k + 1]`),
`Glue(paired) == Glue(rows[..i])`. The odd-row `ensures` needs no step. In the body: the prefix grows by two rows (R5, packaged as
`R5_two`), `paired` by one (R2). After the loop: the odd row (a one-row prefix step and two R2 calls),
then `rows[..i] == rows`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k {:trigger paired[k]} :: 0 <= k < \|paired\| ==> paired[k] == rows[2 * k + 1] + rows[2 * k]` | ✗ postcondition `ensures forall k {:trigger paired[k]} :: 0 <= k < \|rows\| / 2 ==> paired[k] == rows[2 * k + 1] + rows[2 * k]` |
| off W2 `invariant Glue(paired) == Glue(rows[..i])` | ✗ postcondition `ensures Glue(paired) == Glue(rows)` |
| off W2 `R5_two(rows, i);` | ✗ invariant maintained `invariant Glue(paired) == Glue(rows[..i])` |
| off W2 `R2_snoc(paired, rows[i + 1] + rows[i]);` | ✗ invariant maintained `invariant Glue(paired) == Glue(rows[..i])` |
| off W2 `assert rows[..i + 1] == rows[..i] + [rows[i]];` | ✗ postcondition `ensures Glue(paired) == Glue(rows)` |
| off W2 `R2_snoc(rows[..i], rows[i]);` | ✗ postcondition `ensures Glue(paired) == Glue(rows)` |
| off W2 `R2_snoc(paired, rows[i]);` | ✗ postcondition `ensures Glue(paired) == Glue(rows)` |
| off W2 `assert rows[..i] == rows;` | ✗ postcondition `ensures Glue(paired) == Glue(rows)` |

`MergePass` is W2 with `var m := Merge(rs[i], rs[i + 1]);` for the glued pair, the pair invariant
`forall k {:trigger out[k]} :: 0 <= k < |out| ==> multiset(out[k]) == multiset(rs[2 * k]) +
multiset(rs[2 * k + 1])`, the invariant `multiset(Flatten(out)) == multiset(Flatten(rs[..i]))`,
and one more invariant, `AllSorted(out)`, which needs no step: `Merge`'s `ensures` gives
`Sorted(m)`.

## Part 3 · `ExternalMerge`

Statement: from sorted runs `rs`, return one sorted sequence `r` with the same multiset of elements
as `Flatten(rs)`, by merge passes until one run is left. It is W3 with `AllSorted` and multisets
carried along.

### The outer loop

**R6 · an outer loop that shrinks a sequence by a method call** (`while |cur| > 1 { cur :=
R4_pairs(cur); }`) changes the **goal list**. Termination needs no annotation: Dafny guesses the
measure `|cur| - 1` from the guard, and the callee's `ensures |u| == (|t| + 1) / 2` is smaller than
`|cur|` when `|cur| > 1` (the probe). Reading `cur[0]` after the loop needs
`invariant |cur| >= 1`, and that invariant needs the empty input handled before the loop.
Placeholders: `t: seq<int>`, the shrinking `cur`.

| Experiment | Verifier |
|---|---|
| off R6 `if \|t\| == 0 { return 0; }` | ✗ invariant on entry `invariant \|cur\| >= 1` |
| off R6 `invariant \|cur\| >= 1` | ✗ index `x := cur[0];` |
| probe `assert (\|cur\| + 1) / 2 < \|cur\|;` | ✓ known |

### Worked combination

**W3 · R6 + W2:** glue all rows into one by calling `W2_pair_up` until one row is left. The empty
case first (R6), invariants `|cur| >= 1` (R6) and `Glue(cur) == Glue(rows)`. After the loop
`Glue(cur)` unfolds to `cur[0]` by itself (the probe).

| Experiment | Verifier |
|---|---|
| off W3 `if \|rows\| == 0 { return []; }` | ✗ invariant on entry `invariant \|cur\| >= 1` |
| off W3 `invariant Glue(cur) == Glue(rows)` | ✗ postcondition `ensures whole == Glue(rows)` |
| probe `assert Glue(cur) == cur[0];` | ✓ known |

`ExternalMerge` is W3 with `MergePass` for `W2_pair_up`, `AllSorted(cur)` as one more invariant
(it is `MergePass`'s `requires`), and the multiset of `Flatten` in place of `Glue`.

## Traps

- **`FlattenAppend` carries `{:induction false}`.** The recursive call `FlattenAppend(xs[1..], ys);`
  is yours to write; without it, "a postcondition could not be proved on this return path" at the
  `else` branch. The milestone may be changed: with the attribute deleted, Dafny does the induction
  by itself and the two extensionality steps are enough.
- **`CutRuns` needs sequence equality.** `ensures Flatten(rs) == s` says same elements in the same
  order. A multiset invariant, `multiset(Flatten(rs)) == multiset(s[..i])`, is too weak: it gives
  "this invariant could not be proved to be maintained by the loop" on itself and the postcondition
  error on that `ensures`.
- **Guard and slices.** `while i < |s|` with the run `s[i..i + M]` gives "upper bound below lower
  bound or above length of sequence" on the slice: near the end fewer than `M` elements are left.
  Cut full runs while `i + M < |s|`, and the short run after the loop.
- **Order the invariants.** A range invariant (`0 <= i <= |s|`, `0 <= i <= |rs|`) must come before
  the invariant that slices `s[..i]` or `rs[..i]`; the other order gives the same slice-bounds
  error on the slice.
- **Out of resource in `MergePass`** means a missing lemma call in the loop body
  (`FlattenAppend(rs[..i], [rs[i], rs[i + 1]])`, `FlattenPair(rs[i], rs[i + 1])` or
  `FlattenAppend(out, [m])`), or a pair invariant without its trigger: the message names the
  method, not a line.
- **Keep `{:trigger out[k]}` on the pair invariant.** Without it Dafny also picks `rs[2 * k]` as a
  trigger, and the correct `MergePass` runs out of resource. `AllSorted` carries
  `{:trigger Sorted(rs[i])}` for the same reason: it is used where a `Sorted(…)` term occurs, not
  at every run `rs[…]` the proof mentions.
- **Order the pair invariant after the range and the count.** It reads `out[k]` and
  `rs[2 * k + 1]`; placed earlier, "index out of range" twice on its body.
- **`Flatten` is ghost.** Code cannot compute it: `var f := Flatten(rs); r := f;` is rejected
  before verification ("ghost variables such as f are allowed only in specification contexts"),
  and so is a `:|` choice that mentions it ("non-ghost variable cannot be assigned a value that
  depends on a ghost"). It belongs in the invariants.
- **Folding `Merge` over the runs one by one** also meets `ExternalMerge`'s spec: no spec can say
  which methods a body calls. `MergePass` itself is pinned to adjacent pairs (the pair clause), so
  it cannot do the whole sort in one call, and it must be proved anyway, so calling it in the
  outer loop costs nothing extra.
- **`Merge` is M028's.** Paste your M028 (or H010) solution into the milestone; keep its
  `decreases`, which a guard with two counters needs.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `F(xs + ys) == …` for a function that peels off the first element | `lemma {:induction false} L(xs, ys)`: case `\|xs\| == 0`: `assert xs + ys == ys;`; else `assert (xs + ys)[1..] == xs[1..] + ys; L(xs[1..], ys);` | R1 |
| keep `Flatten(rs) == …` across `rs := rs + [run];` | `FlattenAppend(rs, [run]);` just before | R2 |
| cut full pieces, the short one last | `while i + M < \|s\| { … s[i..i + M] …; i := i + M; }` then `if i < \|s\| { … s[i..] … }` | R3 |
| "every piece so far is full" | `invariant forall k :: 0 <= k < \|rs\| ==> \|rs[k]\| == M` | R3 |
| count a loop that steps by 2 | `invariant i % 2 == 0`, `invariant \|out\| == i / 2`, the odd leftover after the loop | R4 |
| say which runs each out-run came from | `invariant forall k {:trigger out[k]} :: 0 <= k < \|out\| ==> multiset(out[k]) == multiset(rs[2 * k]) + multiset(rs[2 * k + 1])`, after the range and the count | W2 |
| the used prefix grows by two runs | `assert rs[..i + 2] == rs[..i] + [rs[i], rs[i + 1]];` + the append lemma + a stepping stone for the pair | R5 |
| unfold `Flatten` of a two-run literal | `assert Flatten([y]) == y;` (the milestone `FlattenPair`) | R5 |
| a loop that shrinks a sequence by a method call | `while \|cur\| > 1 invariant \|cur\| >= 1 { cur := Pass(cur); }`, the empty case before it | R6 |
| turn the invariant at `i == \|rs\|` into the `ensures` | `assert rs[..i] == rs;` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
