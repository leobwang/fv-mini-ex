# M258 · Clone and delete keep refcounts exact: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, sequences and slices `s[..k]`,
`s[k..]`, `s + t`, set comprehensions `set x: nat | P(x)`, datatypes, recursive functions.
**New here:** the copy-on-write refcount model of this problem (with the sequence constructor
`seq(n, b requires P(b) => e)`, explained in the model below), induction on a prefix in a
`{:induction false}` lemma, asserted sequence equations (extensionality), a helper lemma that
automatic induction proves, and the forall statement that calls a lemma at every index.

**The model.** `NB = 16` blocks, numbered `0 .. NB - 1`. A file is a `seq<nat>` of block
numbers, so a block can appear in several files and several times in one file; that sharing is
what copy-on-write (Btrfs, XFS reflinks) gives. `CountIn(l, b)` is the number of entries of `l`
equal to `b`; `Refs(files, b)` is `CountIn` summed over all files, the number of pointers to `b`.
Both peel off the **last** element: `Refs(files, b) == Refs(files[..n], b) + CountIn(files[n], b)`
with `n = |files| - 1`. The state `S(files, rc, free)` adds a stored count `rc[b]` per block (a
`seq<int>`) and the allocator's `free` set. `Inv(s)` says the stored counts are exact and `free`
is exactly the blocks with count 0. `seq(NB, b requires 0 <= b < NB => e)` is the sequence whose
entry `b` is `e`; the verifier knows `seq(NB, f)[b] == f(b)` by itself. The part
`requires 0 <= b < NB` is a precondition of the function `b => e`: it lets `e` mention `s.rc[b]`,
which is only in bounds for `b < NB`, and it holds at every index the sequence asks for.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M258` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the branch of an `if`, or the whole body) the known facts do not give the `ensures` | the missing induction hypothesis (R1), sequence equation (R2) or lemma call (R3, R4) on that path |
| related location: this proposition could not be proved (inside a predicate such as `Inv`) | the failing `ensures` is a predicate; this is the conjunct of its body that is missing | work on that conjunct alone: which fact about it is not known? |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved | a lemma call whose `requires` does not hold at its arguments | call it in the branch where the `requires` holds, or on other arguments |

---

## Part 1 · `RemoveRefs`

Statement: for every position `i` and block `b`, the pointers to `b` in file `i`, plus those in
the list with file `i` removed (`files[..i] + files[i + 1..]`), are all the pointers to `b`. This
is the bookkeeping fact behind both operations: Delete drops exactly `CountIn(files[i], b)`
pointers, and Clone adds pointers only to blocks file `i` already holds. The lemma has
`{:induction false}`, so the induction is yours to write, and it must follow `Refs`, which peels
the last file.

### Induction on the prefix

**R1 · a recursive call on the prefix `q[..|q| - 1]` in a `{:induction false}` lemma** changes the
**context**: the lemma's own `ensures` at the prefix becomes known, the induction hypothesis.
`{:induction false}` turns off Dafny's automatic induction, so that call is the only way the
hypothesis gets in. A slice of a sequence parameter counts as smaller, so no `decreases` is
needed. When the claim is about a position `k`, split on where `k` is: the last position is the
function's own unfolding, and an earlier one is the same claim about the prefix. The exercise has
the same split, with the removed file `i` for `k`. Placeholders: the queue `q: seq<nat>`, the
position `k`, `Pages(q)` (total pages, peels the last job).

| Experiment | Verifier |
|---|---|
| probe `assert q[..n][k] <= Pages(q[..n]);` | ✗ unknown |
| off R1 `R1_prefix(q[..n], k);` | ✗ postcondition `ensures q[k] <= Pages(q)` · ✗ postcondition `if k < n {` |

The probe sits where the call goes: before the call the hypothesis is not known.

### Sequence equations

**R2 · `assert u == v;` on sequences** changes the **context**: the verifier compares `u` and `v`
element by element (extensionality), and afterwards `u == v` is known, so `Pages(u)` can be
rewritten as `Pages(v)`. It does not make that comparison by itself, not even for `s + t == s`
with `t` empty, nor for the prefix of a concatenation, `(s + t)[..|s + t| - 1] == s + t[..|t| - 1]`.
`Pages(s + t)` does unfold by itself (the probe), but to `Pages` of the prefix, which is different
text from the `s + t[..|t| - 1]` of the induction hypothesis until the assert joins them. In the
exercise, removing file `i` changes the length, so both branches meet such a concatenation: the
prefix of the shortened list is the shortened `files[..n]` (for `i < n`), and the shortened list
is `files[..n]` itself (for `i == n`). Placeholders: `s t: seq<nat>`, `Pages`.

| Experiment | Verifier |
|---|---|
| off R2 `assert s + t == s;` | ✗ postcondition `ensures Pages(s + t) == Pages(s) + Pages(t)` · ✗ postcondition `if \|t\| == 0 {` |
| probe `assert Pages(s + t) == Pages((s + t)[..\|s + t\| - 1]) + t[\|t\| - 1];` | ✓ known |
| off R2 `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | ✗ postcondition `ensures Pages(s + t) == Pages(s) + Pages(t)` · ✗ postcondition `} else {` |

## Part 2 · `CloneInv`

Statement: `Clone(s, i)` preserves `Inv`. The clone appends a copy of file `i`, adds
`CountIn(files[i], b)` to every count, and leaves `free` alone. Two conjuncts of `Inv` need no
step: the pointer bound, and the counts (`Refs(files + [f], b)` unfolds once to
`Refs(files, b) + CountIn(f, b)`). The `free` conjunct is where the work is: it holds only if no
block of file `i` was free, which is `CountIn(files[i], b) <= rc[b]`, and that is `RemoveRefs`.

### A fact at every block

**R3 · `forall x | R(x) { L(x); }`** changes the **context**: when the body is one lemma call,
`L`'s `ensures` becomes known at **every** `x` with `R(x)`, as one quantified fact. That is what a
quantified goal needs (the counts conjunct of `Inv`), and also what an equation between two set
comprehensions needs (the `free` conjunct): two sets are equal when the same elements pass both
filters, which the verifier checks element by element once the per-element facts are known.
Before the forall statement, even the instance at one index is unknown (the first probe).
Placeholders: `q: seq<nat>`, a list of job lists `qs: seq<seq<nat>>`, R2's lemma as `L`.

| Experiment | Verifier |
|---|---|
| probe `assert \|qs\| > 0 ==> Pages(q + qs[0]) == Pages(q) + Pages(qs[0]);` | ✗ unknown |
| off R3 `forall j: nat \| j < \|qs\| { R2_ext(q, qs[j]); }` | ✗ postcondition `== (set j: nat \| j < \|qs\| && Pages(qs[j]) == 0)` |
| probe `assert forall j: nat :: j < \|qs\| ==> Pages(q + qs[j]) == Pages(q) + Pages(qs[j]);` | ✓ known |

## Part 3 · `DeleteInv`

Statement: `Delete(s, i)` preserves `Inv`. The new count is `rc[b] - CountIn(files[i], b)`, and
`Inv` is now about the shortened list `files[..i] + files[i + 1..]`. `RemoveRefs` at `b` says that
the shortened list's `Refs` is exactly that difference, so one forall statement over `b < NB`
(R3) gives the counts conjunct. The pointer bound and the new `free` set (the old one plus the
blocks whose count reached 0) then follow with no step. Same construct as Part 2, a different
conjunct.

## Part 4 · `FreeBlockUnused`

Statement: under `Inv`, no file points at a free block. This is the safety property that exact
counts buy: the allocator may hand out a free block without corrupting any file. `b` free means
`rc[b] == 0`, so `Refs(files, b) == 0`; `RemoveRefs` at file `j` makes that 0 the sum of two nats,
so `CountIn(files[j], b) == 0`. What is left is a fact about one list: an entry that occurs is
counted.

### A helper that automatic induction proves

**R4 · a helper lemma with no attribute and an empty body** changes the **context** where it is
called: Dafny's automatic induction proves the helper by itself, and each call adds its `ensures`
at the arguments. Not every lemma needs a written proof: a statement about one recursive function
of one list, with the list as a parameter, often goes through like this (R1 proves the same
statement by hand, under `{:induction false}`). Until the call, the helper's fact is unknown in
the caller (the probe). The caller in the guide is `{:induction false}` only so that its own
automatic induction does not prove its goal without the call. Placeholders: `q: seq<nat>`,
`k < |q|`, `Pages`.

| Experiment | Verifier |
|---|---|
| probe `assert q[k] <= Pages(q);` | ✗ unknown |
| off R4 `R4_atMost(q, k);` | ✗ postcondition `ensures q[k] == 0` |

### Worked combinations

**W1 · R1 + a case split:** replacing job `i` by `x` changes the total by `x - q[i]`. The
induction peels the last job and splits on where job `i` is, as in R1. Unlike the exercise, no R2
assert is needed: an update keeps the length, and the verifier knows by itself that the prefix of
`q[i := x]` is `q[..n][i := x]` (the probe). A change of length, as in removing a file, is where
R2's asserts come back.

| Experiment | Verifier |
|---|---|
| probe `assert q[i := x][..n] == q[..n][i := x];` | ✓ known |
| off W1 `W1_replace(q[..n], i, x);` | ✗ postcondition `ensures Pages(q[i := x]) + q[i] == Pages(q) + x` · ✗ postcondition `if i < n {` |

**W2 · R3 + R4:** a drained queue (`Pages(q) == 0`) holds only empty jobs. R4's helper gives the
fact for one job; the forall statement (R3) calls it at every job, which is the quantified goal.

| Experiment | Verifier |
|---|---|
| off W2 `forall k: nat \| k < \|q\| { R4_atMost(q, k); }` | ✗ postcondition `ensures forall k: nat :: k < \|q\| ==> q[k] == 0` |

The exercise splits these differently: the forall statement calls `RemoveRefs` (Parts 2 and 3),
while `FreeBlockUnused` needs no forall but two calls in a row (Part 4).

## Traps

- **`{:induction false}` on `RemoveRefs`.** Without it, Dafny would supply the induction
  hypothesis by itself and the recursive call would be redundant; with it, the call is yours
  (R1). Its empty body fails either way: the sequence equations (R2) are needed regardless.
- **Induct from the end.** `Refs` peels the last file, so the recursive call is on `files[..n]`.
  A call on `files[1..]` gives a hypothesis about a list `Refs` never unfolds to, and the
  postcondition error stays.
- **The recursive call belongs inside `if i < n`.** Before the `if` it gives "a precondition for
  this call could not be proved" on `requires i < |files|`: when `i == n`, position `i` is not in
  `files[..n]`.
- **Both branches need an assert.** For `i == n` it is tempting to think the shortened list "is"
  `files[..n]`; the verifier does not see `files[..i] + files[i + 1..] == files[..n]` until you
  assert it (R2), even though `files[i + 1..]` is empty there.
- **Clone touches `free` too, in the proof.** The `free` set does not change, but `Inv` relates it
  to the new counts, so the proof must show no block of file `i` was free. The empty body fails on
  the `free` conjunct, not on the counts.
- **Read the related location.** For `Inv`, Dafny names the conjunct it could not prove ("this
  proposition could not be proved"). Clone fails on `free`, Delete on the counts: that tells you
  which fact to supply.
- **The helper needs no proof.** `Counted` (an entry of a list is counted) verifies with `{ }`
  by automatic induction (R4). If you add `{:induction false}` to it out of habit, you must prove
  it yourself, by the R1 pattern.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a last-element recursive function | `var n := \|q\| - 1; if k < n { L(q[..n], k); }` in a `{:induction false}` lemma | R1 |
| the induction hypothesis on the prefix | `L(q[..n], …);` (a slice: no `decreases`) | R1 |
| rewrite `F(u)` as `F(v)` for sequences `u`, `v` | `assert u == v;` | R2 |
| `s + t == s` when `t` is empty | `assert s + t == s;` | R2 |
| the prefix of a concatenation | `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | R2 |
| the prefix of an update `q[i := x][..n]` | nothing: known by itself | W1 |
| a simple inductive helper about one list | `lemma H(l: seq<nat>, k: nat) requires … ensures … { }` (no attribute) | R4 |
| a lemma's fact at every index | `forall x: nat \| x < N { L(x); }` | R3 |
| a set-comprehension equation from per-element facts | the forall statement; the equation then closes by itself | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
