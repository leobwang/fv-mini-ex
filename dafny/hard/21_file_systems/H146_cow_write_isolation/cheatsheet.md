# H146 · Copy-on-write write isolation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, sequences, slices `s[..k]` and
updates `s[i := v]`, set comprehensions `set x: nat | P(x)`, datatypes, recursive functions, and
induction on a prefix in a `{:induction false}` lemma (M258). **New here:** both operations of
the copy-on-write model (clone and write) proved against eager copying, induction under a
pointwise update, choosing the argument of a lemma call, a second call on an updated sequence,
forall statements that close sequence equations, and splitting a proof as the function under it
splits.

**The model.** `NB = 16` blocks, numbered `0 .. NB - 1`. A file is a `seq<nat>` of block
numbers, so a block can appear in several files and several times in one file. That sharing
comes from reflink copies (`cp --reflink`, also called clones): the new file points at the old
file's blocks instead of copying them. `CountIn(l, b)` is the number of entries of `l`
equal to `b`; `Refs(files, b)` is `CountIn` summed over all files, the number of pointers to
`b`. Both peel off the **last** element. The state `S(files, rc, free, data)` adds a stored
count `rc[b]` per block (a `seq<int>`), the allocator's `free` set, and `data[b]`, the one `int`
that block `b` holds. `Inv(s)` says `rc` and `data` have `NB` entries, every pointer is `< NB`,
the stored counts are exact, and `free` is exactly the blocks with count 0.
`Content(s, f)` is what a reader of file `f` sees, `data[files[f][k]]` at each position `k`, built
by `seq(n, k requires … => e)` (the sequence whose entry `k` is `e`; the verifier knows
`seq(n, F)[k] == F(k)` by itself). `View(s)` lists every file's `Content`: the abstract state.
`Redirect(files, f, k, x)` is `files` with entry `k` of file `f` changed to `x`.

`Clone(s, i)` is the reflink copy of file `i`: it appends `files[i]` as a new file, adds
`CountIn(files[i], b)` to every `rc[b]`, and leaves `free` and `data` alone (nothing is
allocated, no block is copied).

`Write(s, f, k, v, nb)` writes `v` at position `k` of file `f`, whose block is `b = files[f][k]`:

| `rc[b]` | what Write does | what could go wrong |
|---|---|---|
| `> 1` (shared) | `v` into the free block `nb`; entry `(f, k)` redirected to `nb`; `rc[b] - 1`, `rc[nb] := 1`, `nb` leaves `free` | another entry already pointing at `nb` would start reading `v` |
| `1` (sole owner) | `v` into `b` in place | another entry pointing at `b` would start reading `v` |

Overwriting an unshared block in place is what XFS with reflinks does (and Btrfs, for files
marked nodatacow); by default Btrfs and ZFS copy every write, shared or not.

The four Write lemmas say neither row goes wrong. `WriteRefines` states it in the form of a
refinement: `View(Write(…)) == View(s)[f := View(s)[f][k := v]]`, the meaning the write would
have if every file had its own copy of every block (eager copying). `CloneRefines` says the same
for a clone: `View(Clone(s, i)) == View(s) + [View(s)[i]]`, and `Inv` still holds.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H146` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (one branch of an `if`, or the whole body) the known facts do not give the `ensures` | the missing induction hypothesis (R1), lemma call (R2), forall statement (R3) on that path |
| related location: this proposition could not be proved (inside `Inv`) | the failing `ensures` is a predicate; this is the conjunct of its body that is missing | work on that conjunct alone: which fact about it is not known? |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma call whose `requires` does not hold at its arguments | call it on the branch where the `requires` holds (R4), or on other arguments (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| sequence update requires the value to have the element type of the sequence (got `seq<int>`) | a nested update `files[f := files[f][k := x]]` that Dafny typed as `seq<int>` | use `Redirect`, or a typed `var l: seq<nat> := …;` (see Traps) |

---

## Part 1 · `CountUpdate` and `RefsUpdate` (milestones)

Statement: replacing one pointer `l[k]` by `x` changes the count of `b` by "minus one if the old
entry was `b`, plus one if the new one is". Written with both sides as sums, so no `nat` is
subtracted: `CountIn(l[k := x], b) + [l[k] == b] == CountIn(l, b) + [x == b]`, where `[c]` is
`(if c then 1 else 0)`. `RefsUpdate` is the same fact for `Refs` and a redirected file. These
are the only inductions in the problem; everything else calls them.

### Induction under an update

**R1 · a recursive call on the prefix `cs[..n]` when the statement updates one entry** changes
the **context**: the induction hypothesis about `cs[..n][i := x]` becomes known. The verifier
knows by itself that this is the prefix of `cs[i := x]` (the probe): an update keeps the length,
so unlike removing an element (M258's `RemoveRefs`) no sequence-equation assert is needed. Split
on where the updated position is: the last position is the function's own unfolding; an earlier
one is the same claim about the prefix. `{:induction false}` means the call is the only way the
hypothesis gets in. Placeholders: the drawer `cs: seq<nat>`, `Till(cs)` (total cash, peels the
last coin), the exchanged coin `i` and its new value `x`.

| Experiment | Verifier |
|---|---|
| probe `assert cs[i := x][..n] == cs[..n][i := x];` | ✓ known |
| off R1 `R1_exchange(cs[..n], i, x);` | ✗ postcondition `ensures Till(cs[i := x]) + cs[i] == Till(cs) + x` · ✗ postcondition `if i < n {` |

### Worked combination

**W1 · R1 lifted one level:** over a row of drawers `ds: seq<seq<nat>>` with `Cash(ds)` (the
sum of `Till` over the drawers, peeling the last), exchanging coin `i` of drawer `r` for a
cheaper one never raises `Cash`. Induction on `ds` from the end, split on where drawer `r` is.
`r < n`: the exchange happens inside `ds[..n]` (the probe), and the recursive call is the
hypothesis. `r == n`: `Cash` unfolds to the untouched `ds[..n]` plus the changed drawer, and R1
on that drawer gives its change. `Exchange(ds, r, i, x)` plays the part of `Redirect`.

| Experiment | Verifier |
|---|---|
| probe `assert Exchange(ds, r, i, x)[..n] == Exchange(ds[..n], r, i, x);` | ✓ known |
| off W1 `W1_lift(ds[..n], r, i, x);` | ✗ postcondition `ensures Cash(Exchange(ds, r, i, x)) <= Cash(ds)` · ✗ postcondition `if r < n {` |
| off W1 `R1_exchange(ds[r], i, x);` | ✗ postcondition `ensures Cash(Exchange(ds, r, i, x)) <= Cash(ds)` · ✗ postcondition `} else {` |

The exercise's `RefsUpdate` has the same two branches, with an equation where W1 has `<=`.

## Part 2 · `Unreferenced` and `SoleReference` (milestones)

Statement: `Unreferenced`: a block with `Refs(files, b) == 0` is pointed at by no entry, so a
free block can be written without changing any file. `SoleReference`: a block with at most one
pointer, held at `(f, k)`, is pointed at by no other position, so writing in place is safe when
`rc` is 1. Neither needs an induction of its own: both are `RefsUpdate` at well-chosen
arguments.

### Choosing the argument of a call

**R2 · a lemma call at an argument you choose** changes the **context**: the lemma's `ensures`
at that argument becomes known, and nothing else. R1 holds for every replacement value `x`;
calling it at one well-chosen `x` (here `0`, an empty slot) turns its equation about an updated
sequence into a fact about `cs` alone. The verifier never picks the value for you: before the
call even the instance at `x = 0` is unknown (the probe). In the exercise the useful choice is a
replacement block that differs from `b`: then a count of 0 would have to drop to -1.
Placeholders: `cs`, `Till`, the coin `i`.

| Experiment | Verifier |
|---|---|
| probe `assert Till(cs[i := 0]) + cs[i] == Till(cs);` | ✗ unknown |
| off R2 `R1_exchange(cs, i, 0);` | ✗ postcondition `ensures cs[i] <= Till(cs)` |

### Worked combination

**W2 · R1 + R2, the second call on the updated sequence:** two different coins together are at
most the till. Exchange coin `i` for an empty slot (R1 at `x = 0`): the till drops by exactly
`cs[i]`. In the new drawer `cs[i := 0]` coin `j` is unchanged (the probe: `j != i`), so R2 at
that drawer bounds it by the smaller till. Both calls are needed.

| Experiment | Verifier |
|---|---|
| off W2 `R1_exchange(cs, i, 0);` | ✗ postcondition `ensures cs[i] + cs[j] <= Till(cs)` |
| probe `assert cs[i := 0][j] == cs[j];` | ✓ known |
| off W2 `R2_choose(cs[i := 0], j);` | ✗ postcondition `ensures cs[i] + cs[j] <= Till(cs)` |

`SoleReference` makes the same two moves: redirect `(f, k)` away from `b` (then `b` has no
pointers left), and apply `Unreferenced` to the **redirected** files, where `(g, j)` still holds
its old entry.

## Part 3 · `WriteInv`

Statement: `Write` keeps `Inv`. A write in place changes only `data`, so nothing is to prove
there. A copy changes the counts: the new `rc[x]` must be `Refs(Redirect(files, f, k, nb), x)`
for every block `x < NB`, and that is `RefsUpdate` at `x`. Once that is known for every `x`, the
rest closes by itself: `b != nb` (`b` has count > 1, `nb` count 0), `rc[nb]` was 0 so it becomes
1, and the new `free` set is the old one without `nb`.

### A fact at every block

**R3 · `forall i | R(i) { L(i); }`** (a forall statement whose body is one lemma call) changes
the **context**: `L`'s `ensures` becomes known at **every** `i` with `R(i)`, as one quantified
fact. That is what a quantified goal needs (the counts conjunct of `Inv`), and also what an
equation between two sequences needs: the verifier compares lengths, then element by element,
and the forall statement supplies every element. No extensionality assert is needed when one
side is a `seq(…)` comprehension or an update. Before the forall statement even the instance at
index 0 is unknown (the first probe). Placeholders: `cs`, `Doubled(cs)` (every coin doubled, a
comprehension), R2's lemma as `L`.

| Experiment | Verifier |
|---|---|
| probe `assert \|cs\| > 0 ==> cs[0] == 0;` | ✗ unknown |
| off R3 `forall i: nat \| i < \|cs\| { R2_choose(cs, i); }` | ✗ postcondition `ensures Doubled(cs) == cs` |
| probe `assert forall i: nat :: i < \|cs\| ==> cs[i] == 0;` | ✓ known |

## Part 4 · `WriteContent` and `WriteIsolation`

Statement: after the write, file `f` reads `v` at `k` and its old contents elsewhere
(`WriteContent`), and every other file reads exactly as before (`WriteIsolation`). Both are
sequence equations, so each needs, at every position, "this entry does not point at the block
that changed". Which block changed, and which milestone says nobody else points at it, depends
on the branch Write took.

### Splitting as the function splits

**R4 · `if c { … }` in a lemma** changes the **context**: `c` is known inside the branch, so a
lemma whose `requires` holds only there must be called there. Split the proof on the same test
the function makes: each branch is its own path to the `ensures`, a branch where the function
changes nothing needs no step, and a call placed before the `if` fails its precondition (the
probe). Placeholders: `Close(cs)` (doubles an empty drawer, leaves a full one alone), R3's lemma
(which requires `Till(cs) == 0`).

| Experiment | Verifier |
|---|---|
| probe `R3_forall(cs);` | ✗ precondition `requires Till(cs) == 0` |
| off R4 `R3_forall(cs);` | ✗ postcondition `ensures Close(cs) == cs` · ✗ postcondition `if Till(cs) == 0 {` |

In the exercise the test is `rc[b] > 1`. The copy branch calls `Unreferenced` at `nb` (free, so
count 0); the in-place branch calls `SoleReference` at `b` (count at most 1 there). Each forall
statement's range must make the call's `requires` true: `SoleReference` needs `(g, j) != (f, k)`,
so `WriteContent`'s forall excludes `j == k`, and `WriteIsolation`'s excludes `g == f`.

## Part 5 · `WriteRefines`

Statement: the new `View` is the old one with only entry `k` of file `f` set to `v`. This is
the write half of shared problem R57's refinement statement (Part 6 is the clone half): the
copy-on-write state, seen through its abstraction `View`, behaves like eager copying.
`WriteContent` describes file `f` and `WriteIsolation` every other file; call both, and the
equation between the two `View`s closes by itself, file by file, as in R3. One call alone is
not enough (the other files, or file `f`, are unknown).

## Part 6 · `FileRefs` (milestone) and `CloneRefines`

Statement: `CloneRefines`: after `Clone(s, i)`, `Inv` holds and the new `View` is the old one
with a copy of file `i`'s contents appended. This is the clone half of R57: a clone copies no
block, yet every file reads as if it had. The `View` half, the pointer bound and the counts
close by themselves (`Refs` peels the last file, which is exactly the appended one). What is
left is `free`: it is unchanged, so no block of file `i` may have count 0. `FileRefs` says one
file's pointers to `b` are among all of them, `CountIn(files[i], b) <= Refs(files, b)`. It is
W1's induction again: split on whether file `i` is the last one; if not, the recursive call on
`files[..n]` is the hypothesis, and if so, `Refs`'s own unfolding gives it. Then `FileRefs` at
every block, by one forall statement (R3), closes the set equation for `free`.

## Traps

- **The nested update does not resolve.** In your own code, `files[f := files[f][k := x]]` with
  `files: seq<seq<nat>>` and `x: nat` is rejected before verification: "sequence update requires
  the value to have the element type of the sequence (got `seq<int>`)". Dafny types the inner update
  as `seq<int>`. Use the spec's `Redirect(files, f, k, x)`, or a typed `var l: seq<nat> := …;`
  first, as `Redirect`'s body does.
- **`{:induction false}` on the counting milestones.** It turns off Dafny's automatic induction, so
  only your recursive call supplies the hypothesis (R1). For `CountUpdate` and `RefsUpdate`
  removing it does not help: automatic induction does not find these two proofs (the empty body,
  or the split without the recursive call, still fails). For `FileRefs` it would: without the
  attribute the empty body verifies. The attribute is there so that you write that induction
  yourself. The other lemmas are not inductions and carry no attribute.
- **The replacement must differ from `b`.** `RefsUpdate(files, g, j, b, b)` removes one `b` and
  adds one `b`: nothing is learned, and `Unreferenced` still fails. Any other block works (`b + 1`
  is one).
- **The second call goes on the redirected files.** In `SoleReference`, `Unreferenced(files, …)`
  fails its precondition: in `files` itself `b` still has its one pointer.
- **A call on the wrong branch.** `SoleReference` needs `Refs(files, b) <= 1`, true only when
  Write wrote in place. In the copy branch it fails its precondition; use `Unreferenced` at `nb`
  there.
- **The forall range must exclude the written position.** `forall j | j < |files[f]| { SoleReference(…, f, j); }`
  fails the precondition `(g, j) != (f, k)` at `j == k`. Add `j != k` (and `g != f` over other files).
- **No sequence-equation asserts are needed here.** An update keeps the length, so the prefix of an
  updated sequence is known (R1, W1), and the Content and View equations close element by element
  once the forall statements are in (R3). If an equation does not close, a per-element fact is
  missing, not an extensionality step.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction under a pointwise update | `n := \|l\| - 1; if k < n { L(l[..n], k, …); }` (no prefix assert) | R1 |
| the same, one level up (list of lists) | recursive call on `files[..n]`; in the last-file case, the inner lemma on `files[n]` | W1 |
| a fact about `s` from a lemma about `s[i := x]` | call the lemma at an `x` you choose | R2 |
| a free block has no pointer | the update lemma with a replacement `!= b`: the count would go below 0 | R2 |
| "at most one pointer" means "no second pointer" | redirect the first away, then the no-pointer lemma on the redirected files | W2 |
| a fact at every block or position | `forall x: nat \| x < NB { L(x); }` | R3 |
| two sequences equal (comprehension vs update) | the per-element facts, by a forall statement; no assert | R3 |
| one file's count is at most the total | `FileRefs`: W1's split on the file's position, recursive call on `files[..n]` | W1 |
| a clone keeps `free` exact | `forall x: nat \| x < NB { FileRefs(s.files, i, x); }` | R3 |
| a call that is valid on one branch only | split the proof on the function's own test: `if s.rc[b] > 1 { … } else { … }` | R4 |
| nested update of a `seq<seq<nat>>` | `Redirect(files, f, k, x)`, or `var l: seq<nat> := files[f][k := x]; files[f := l]` | |
| try a step of the exercise | copy the file, `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
