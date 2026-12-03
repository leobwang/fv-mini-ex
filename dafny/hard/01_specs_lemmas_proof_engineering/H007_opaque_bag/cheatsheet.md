# H007 · A bag behind an opaque abstraction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function, lemma or method
**Rn** there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices `s[..k]`, sequence update `s[i := v]`; `opaque`, `reveal` and interface lemmas
(M009); forall statements with `ensures` (M003); `{:induction false}` with the induction
hypothesis as a call (M006, H004); slice extensionality (M020). **New here:** one
characterization lemma as the whole interface of an opaque function (proved by `reveal` plus
induction), multiset counts `m[y]`, the multiplicity update `m[x := k]` and its size, proving two
multisets equal count by count, the sequence constructor `seq(n, i => e)`, and splitting a prefix
`s[..i + 1]` for `multiset(…)`.

**Symbols.** A bag of numbers below `N` is a count sequence `c: seq<nat>` with `|c| == N`: `c[x]`
copies of `x`. `Abs(c): multiset<nat>` is that bag. For a multiset `m`: `m[y]` is the count of `y`
(0 when `y` is absent), `|m|` the total number of copies, `m + p` adds counts, `m - p` subtracts
them (never below 0), `multiset{x}` holds one `x`, `multiset(xs)` is the bag of the elements of the
sequence `xs`, and `m[x := k]` is `m` with the count of `x` set to `k`. `Abs` is opaque and defined
by such updates: `Abs([]) = multiset{}`, and `Abs(c)` is `Abs` of `c` without its last entry, with
the count of the last index set to the last entry.

**Why one characterization lemma.** An opaque function's body is hidden in every proof that does
not `reveal` it (M009). `Abs`'s body is a recursion over prefixes; revealing it in a proof about
`c[x := c[x] + 1]` would still need an induction there. Instead, one lemma, `AbsCount`, says what
every count of `Abs(c)` is, and it is proved once with `reveal`. Every other proof compares bags
count by count, and each count comes from `AbsCount`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H007` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | in the characterization lemma: `reveal` and the hypothesis call (R1); elsewhere: a forall over the counts (R3), or an extensionality step (R5) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary `y` | one characterization-lemma call per opaque multiset in the body (R3) |
| this loop invariant could not be proved on entry | the invariant is false (or unknown) before the first pass | a lemma call before the loop: the empty prefix has the empty bag (W1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the prefix split (R5), an interface lemma for the longer prefix, the old count for a size (R2) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (here `x < \|c\|` for Insert) | an invariant that keeps the length |
| index out of range | an index in a lambda (or elsewhere) is not known to be in bounds | `seq(n, i requires 0 <= i < n => …)` (R4) |
| assertion might not hold | the asserted fact is not known at that point (a probe) | the step that would supply it |
| Could not find a trigger for this quantifier (a warning, an error here) | the `ensures` of a forall statement has no term Dafny can use to instantiate it, often because of arithmetic such as `F(n + 1)[y]` | state it about `F(n)[y]` (R3) |

---

## Part 1 · `Insert`

Statement: `r` is `c` with one more copy of `x`: `|r| == |c|` and `Abs(r) == Abs(c) + multiset{x}`.
Every method needs the milestone `AbsCount` (the count of `x` in `Abs(c)` is `c[x]`, or 0 past the
end), so prove it first: R1 is its shape.

### The characterization lemma

**R1 · `reveal R1_Ones();` inside one characterization lemma** changes the **context** of that
lemma only: the body of the opaque `R1_Ones` becomes known there (the probes before and after the
reveal). The lemma states the one fact every other proof needs, the count of each `x`, and proves
it by induction, the hypothesis at `n - 1` a call (`{:induction false}`). Outside the lemma the
body stays hidden (the probe `R1_Peek`). Without the attribute, Dafny's automatic induction proves
the lemma from the reveal alone (the probe `R1_Auto`); `AbsCount` carries the attribute for the
same reason. Placeholders: `R1_Ones(n)` is the multiset `{0, 1, …, n - 1}` (each number below `n`
once), built by updates: `R1_Ones(n - 1)[n - 1 := 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert n > 0 ==> R1_Ones(n) == R1_Ones(n - 1)[n - 1 := 1];` | ✗ unknown |
| off R1 `reveal R1_Ones();` | ✗ postcondition `ensures R1_Ones(n)[x] == if x < n then 1 else 0` |
| probe `assert 0 < n ==> R1_Ones(n) == R1_Ones(n - 1)[n - 1 := 1];` | ✓ known |
| off R1 `R1_OnesCount(n - 1, x);` | ✗ postcondition `ensures R1_Ones(n)[x] == if x < n then 1 else 0` |
| probe `lemma R1_Peek() ensures R1_Ones(1)[0] == 1 { }` | ✗ postcondition `ensures R1_Ones(1)[0] == 1` |
| probe `lemma R1_Auto(n: nat, x: nat) ensures R1_Ones(n)[x] == if x < n then 1 else 0 { reveal R1_Ones(); }` | ✓ known |

`AbsCount` has the same shape: reveal `Abs`, and for `|c| > 0` the hypothesis at the prefix
`c[..|c| - 1]`, the argument `Abs` recurses on.

### Multiset counts

**R2 · multiset counts** change the **context** with no help: the verifier knows the count of `y`
in `m + p`, `m - p`, `multiset{x}` and `m[x := k]` from the counts in `m` and `p`. A difference
`(m - multiset{y})[y]` is `m[y] - 1` only where `m[y] > 0` is known (a count never goes below 0).
The size of an update is `|m[x := k]| == |m| - m[x] + k`: it depends on the **old** count `m[x]`,
so the size grows by `k` only where `m[x] == 0` is known (the step). Placeholders: a multiset
`m: multiset<nat>`, numbers `x`, `k`, and `y != x`.

| Experiment | Verifier |
|---|---|
| off R2 `requires m[x] == 0` | ✗ postcondition `ensures \|m[x := k]\| == \|m\| + k` |
| probe `assert m[x := k][x] == k;` | ✓ known |
| probe `assert m[x := k][y] == m[y];` | ✓ known |
| probe `assert (m + multiset{x})[x] == 1;` | ✓ known |
| probe `assert (m - multiset{y})[y] + 1 == m[y];` | ✗ unknown |
| probe `assert m[y] > 0 ==> (m - multiset{y})[y] == m[y] - 1;` | ✓ known |

### Two multisets are equal when every count is

**R3 · `forall y: nat ensures A[y] == B[y] { … }`** changes the **context**: afterwards
`A[y] == B[y]` is known for every `y`, and two multisets with the same counts are equal, so
`A == B` follows with no further step. When `A` and `B` mention an opaque multiset, each count
comes from a call of the characterization lemma in the body, one call per opaque multiset. Before
the forall no count of `R1_Ones(n)` is known (the first probe); after it, every count is (the
second). The `ensures` needs a trigger: `R1_Ones(n)[y]` is one, `R1_Ones(n + 1)[y]` is not
(arithmetic inside), and the warning is an error. Placeholders: `R1_Ones` and `R1_OnesCount` from
R1, `n > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert R1_Ones(n)[n - 1] == 1;` | ✗ unknown |
| off R3 `R1_OnesCount(n, y);` | ✗ forall postcondition `ensures R1_Ones(n)[y] == R1_Ones(n - 1)[n - 1 := 1][y]` |
| off R3 `R1_OnesCount(n - 1, y);` | ✗ forall postcondition `ensures R1_Ones(n)[y] == R1_Ones(n - 1)[n - 1 := 1][y]` |
| probe `assert 1 == R1_Ones(n)[n - 1];` | ✓ known |

`Insert` is R3 with `Abs(r)` and `Abs(c)` as the opaque multisets and `Abs(c) + multiset{x}` on the
right: two `AbsCount` calls in the body. The milestones `AbsSnoc` and `AbsAllZero` are proved the
same way.

## Part 2 · `Remove`

Statement: `r` is `c` with one copy of `x` fewer, for `c[x] > 0`. The same forall as `Insert`,
with `-` (R3). The count `(Abs(c) - multiset{x})[x]` is `c[x] - 1` because `AbsCount` gives
`Abs(c)[x] == c[x]` and `c[x] > 0` (R2's last two probes). No new entry.

## Part 3 · `Union`

Statement: `r` holds the copies of both bags: `Abs(r) == Abs(c) + Abs(d)`, for `|c| == |d|`.

### Building a sequence entry by entry

**R4 · `seq(n, i requires 0 <= i < n => e)`** changes the **context**: a sequence of length `n`
whose entry `i` is `e`. The verifier checks `e` for every `i` the lambda may get, so an `e` that
indexes another sequence needs the `requires` that bounds `i` (the first probe). Afterwards the
length and every entry are known (the other probes). A lambda that indexes nothing needs no
`requires`: `seq(n, _ => 0)` is `n` zeros. Placeholders: `a: seq<nat>`, entry `i` is `a[i] + 1`.

| Experiment | Verifier |
|---|---|
| probe `var bad := seq(\|a\|, i => a[i] + 1);` | ✗ index `var bad := seq(\|a\|, i => a[i] + 1);` |
| probe `assert \|s\| == \|a\|;` | ✓ known |
| probe `assert forall i :: 0 <= i < \|a\| ==> s[i] == a[i] + 1;` | ✓ known |

Then R3 with three opaque multisets, `Abs(r)`, `Abs(c)` and `Abs(d)`: three `AbsCount` calls.

## Part 4 · `Size`

Statement: `n` is the number of copies in the bag, `|Abs(c)|`. `Abs` is ghost, so `n` cannot be
read off it: a loop adds up the entries.

### Splitting a prefix

**R5 · `assert s[..i + 1] == s[..i] + [s[i]];`** changes the **context**. A fact about `s[..i]`
plus one element is a fact about the sequence `s[..i] + [s[i]]`; the verifier knows how
`multiset(…)` splits such a concatenation (the probe), but must also see that it **is**
`s[..i + 1]`. The assert makes it compare the two element by element (extensionality). The same
step lets a lemma about `Abs(t + [v])` (the milestone `AbsSnoc`) apply to `Abs(c[..i + 1])`.
Placeholders: `s: seq<nat>`, `i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s[..i] + [s[i]]) == multiset(s[..i]) + multiset{s[i]};` | ✓ known |
| off R5 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ postcondition `ensures multiset(s[..i + 1]) == multiset(s[..i]) + multiset{s[i]}` |

### Worked combination

**W1 · R1 + R2 + R3:** `|R1_Ones(n)|` computed by a loop, through the lemmas only. Before the loop,
`R1_Ones(0)` is empty, by a forall over the counts (R3, R1). Invariant: `k` is the size of
`R1_Ones(i)`. In the body, `R3_OnesNext(i + 1)` gives `R1_Ones(i + 1)` as an update of
`R1_Ones(i)` at `i`, and that update grows the size by 1 only because the old count of `i` is 0:
`R1_OnesCount(i, i)` says so (R2).

| Experiment | Verifier |
|---|---|
| off W1 `R1_OnesCount(0, y);` | ✗ forall postcondition `ensures R1_Ones(0)[y] == 0` |
| off W1 `invariant k == \|R1_Ones(i)\|` | ✗ postcondition `ensures k == \|R1_Ones(n)\|` |
| off W1 `R3_OnesNext(i + 1);` | ✗ invariant maintained `invariant k == \|R1_Ones(i)\|` |
| off W1 `R1_OnesCount(i, i);` | ✗ invariant maintained `invariant k == \|R1_Ones(i)\|` |

`Size` is W1 on prefixes of `c`: the invariant is about `|Abs(c[..i])|`, the empty-bag fact comes
from the milestone `AbsAllZero` at `c[..0]`, the update fact from the milestone `AbsSnoc` at
`(c[..i], c[i])` after the R5 split, and the old count from `AbsCount(c[..i], i)`. After the loop,
`assert c[..|c|] == c;` (as at the end of W2).

## Part 5 · `Build`

Statement: `c` has `N` entries and holds exactly the elements of `xs` (each below `N`):
`Abs(c) == multiset(xs)`.

### Worked combination

**W2 · R5 in a loop:** collect the elements of `s` into a multiset `m`, one per pass. Invariant:
`m` is the multiset of the scanned part `s[..i]`. In the body, split `s[..i + 1]` before adding
`s[i]` (R5). After the loop the invariant is about `s[..|s|]` (the first probe), which the verifier
does not see as `s` (the second) until one more extensionality step.

| Experiment | Verifier |
|---|---|
| off W2 `invariant m == multiset(s[..i])` | ✗ postcondition `ensures m == multiset(s)` |
| off W2 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant m == multiset(s[..i])` |
| probe `assert m == multiset(s[..\|s\|]);` | ✓ known |
| probe `assert m == multiset(s);` | ✗ unknown |
| off W2 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures m == multiset(s)` |

`Build` is W2 with a bag in place of `m`: start from `seq(N, _ => 0)` (R4), whose `Abs` is empty by
`AbsAllZero`; each pass calls your `Insert`, whose `ensures` is all the verifier learns about the
new `c`. Keep `|c| == N` in the invariant too: `Insert` requires `xs[i] < |c|`.

## Part 6 · The milestones `AbsCount`, `AbsSnoc`, `AbsAllZero`

Statements: the count of `x` in `Abs(c)` is `c[x]` below `|c|` and 0 past the end (`AbsCount`);
appending `v` sets the count of the new index `|c|` to `v` (`AbsSnoc`); all-zero counts are the
empty bag (`AbsAllZero`). No new entry: `AbsCount` is R1 with `Abs` for `R1_Ones` and the prefix
`c[..|c| - 1]` for `n - 1`, the only proof that reveals `Abs`. `AbsSnoc` is R3 with two `AbsCount`
calls (for `c + [v]` and `c`), like `R3_OnesNext`; `AbsAllZero` is R3 with one call, like the
forall before the loop of W1. Prove `AbsCount` first: every method uses it.

## Traps

- **`{:induction false}` on `AbsCount`.** With automatic induction on, `reveal Abs();` alone proves
  it (R1's probe `R1_Auto` shows the same on `R1_Ones`), so the milestone carries the attribute and
  the hypothesis is a call you write. The milestone is yours to change.
- **Revealing `Abs` elsewhere is allowed, and costly.** `reveal Abs();` in `Insert` makes the body
  known, but the body is a recursion over prefixes and `c[x := c[x] + 1]` changes an entry in the
  middle: the proof then needs an induction of its own. One characterization lemma, proved once,
  replaces all of that.
- **A forall statement whose body has more than one call needs its `ensures`.** Without one,
  `forall y: nat { AbsCount(r, y); AbsCount(c, y); }` gives two warnings, that the body's
  conclusion "will not be known outside the forall statement" and "Could not find a trigger", and
  warnings are errors here. A body that is a single lemma call needs no `ensures`: Dafny turns the
  call's `ensures` into a quantified fact (`forall y: nat { AbsCount(c, y); }` proves
  `AbsAllZero`). Writing the `ensures` always works, and it says what the forall is for.
- **No trigger for `F(n + 1)[y]`.** A forall over the counts whose `ensures` only has terms with
  arithmetic inside gives "Could not find a trigger". State the lemma about `F(n)` instead (R3).
- **The size of an update needs the old count.** `|m[x := k]|` is `|m| - m[x] + k`; in `Size`,
  `AbsSnoc` alone leaves the invariant "not maintained" until `AbsCount(c[..i], i)` gives
  `Abs(c[..i])[i] == 0` (R2).
- **`Abs` is ghost.** `n := |Abs(c)|;` is rejected ("a call to a ghost function is allowed only in
  specification contexts"), and so is `n :| n == |Abs(c)|;` ("non-ghost variable cannot be assigned
  a value that depends on a ghost"). `Size` must compute.
- **Lambdas that index need a `requires`.** `seq(|c|, i => c[i] + d[i])` gives "index out of
  range" (R4).
- **The length invariant in `Build`.** Without `|c| == N` the loop forgets the length, and the call
  `Insert(c, xs[i])` fails its precondition.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the only lemma that reveals an opaque function | `lemma {:induction false} L(c, x) ensures F(c)[x] == … { reveal F(); if \|c\| > 0 { L(c[..\|c\| - 1], x); } }` | R1 |
| counts of `+`, `-`, `multiset{x}`, `m[x := k]` | known by themselves; `(m - p)[y]` is `m[y] - p[y]` only when that is `>= 0` | R2 |
| size of an update `\|m[x := k]\|` | `\|m\| - m[x] + k`: make `m[x]` known first | R2 |
| two multisets are equal | `forall y: nat ensures A[y] == B[y] { L(…, y); … }` (then `A == B` is known) | R3 |
| the count of each opaque multiset in that forall | one characterization-lemma call per opaque multiset | R3 |
| a sequence from a formula | `seq(n, i requires 0 <= i < n => e)`; `seq(n, _ => 0)` | R4 |
| `F(s[..i + 1])` from `F(s[..i])` and `s[i]` | `assert s[..i + 1] == s[..i] + [s[i]];` | R5 |
| a loop over an opaque abstraction | invariant on `F(c[..i])` or `F(c)`; interface lemmas before the loop and in the body | W1, W2 |
| after a loop over prefixes | `assert s[..\|s\|] == s;` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
