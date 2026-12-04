# H095 · Sort-merge join with duplicate keys: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with invariants,
sequences and slices, datatypes, tuples, lemmas; and M158 (the relational join, append lemmas for
front-recursive functions, the prefix step `s[..j + 1] == s[..j] + [s[j]]`, the whole prefix
`s[..|s|] == s`, nested loops). **New here:** concatenation lemmas with a base-case step,
`{:induction false}` with your own recursive call, a three-way split, a lexicographic `decreases`
for two cursors, a scan loop whose negated guard is the result, `assert … by { … }` to keep lemma
facts local (and the one-element value it can hide), frontier invariants over sorted inputs, and a ghost out-parameter that witnesses the
output's structure.

**The sort-merge join.** A relation is a table of rows; here a row is `Row(key, val)`, a join key
and one payload column, and the equi-join on `key` outputs `(r.key, r.val, s.val)` for every pair
of rows with equal keys, with bag semantics (M158). When both inputs arrive sorted on the key (from
a B+-tree index scan, or an explicit sort), a database uses the merge join (PostgreSQL's
`Merge Join` node): one cursor per input, and at each step the row with the smaller key is skipped,
because nothing still ahead in the other input can match it. On equal keys the operator emits the
cross product of the two **key groups**, all rows with that key on each side. Duplicates are the
hard part: PostgreSQL marks the start of the inner group and restores to the mark for each outer
row of the same key. Here the groups are found first (`GroupEnd`) and joined by a nested loop
(`NestedLoop`), which is the same output. The spec says `out == Join(R, S)` exactly, so the merge
join must reproduce nested-loop order: it does, because `R` is sorted. It also asks for the ghost
list of blocks (pairs of key groups) and `out == Glue(R, S, blocks)`. The blocks witness that
`Join(R, S)` splits into whole matching key-group pairs, the fact that justifies the merge. They
are ghost, so they say nothing about how the compiled `out` is computed: no functional spec can
enforce the algorithm, and the running time is not checked.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H095` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an `assert` or lemma call that supplies the missing fact (R1, R2, R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant after the pass | a missing invariant it depends on (a frontier, W1), or a missing step in the body; after an `assert … by`, a one-element value such as `Odd([s[i]])` (R7) |
| assertion might not hold (at an `assert … by {`) | the block's steps do not prove the asserted fact | the step missing inside the block (R6) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the verifier cannot show the lemma's or method's `requires` | the invariant that gives it (for `NoMatch` and `GroupMatches`: the S frontier) |
| cannot prove termination; try supplying a decreases clause for the loop | the guessed measure does not go down on some pass | `decreases` with one component per cursor (R4) |
| index out of range / upper bound below lower bound or above length of sequence | a read `s[e]` or a slice `s[lo..hi]` whose bounds are not known | a bound invariant such as `lo <= e <= \|s\|` (R5) |
| Verification out of resource / Verification of '…' timed out after 30 seconds | the solver gave up: too many facts at once, not a false statement | keep lemma facts inside `assert … by` (R6); state the intermediate fact you want |
| a call to a ghost function is allowed only in specification contexts | code calls `Join`, `Glue` or another spec function | compute in code; keep the spec functions in invariants and asserts |

---

## Part 1 · `SortMergeJoin`

Statement: given `R` and `S` sorted by key (`SortedByKey`, all pairs, non-strict), return
`out == Join(R, S)` exactly, plus a ghost list `blocks` in which every block is `BlockOk` (a key
group of `R` and a key group of `S` with one key) and `out == Glue(R, S, blocks)`. A key group is
`IsGroup(s, lo, hi)`: `lo < hi`, all keys of `s[lo..hi]` equal, and neither `s[lo - 1]` nor `s[hi]`
has that key. `Cross(R, S, b)` is the join of the block's two groups (its guard returns `[]` when
`b`'s bounds fall outside `R` or `S`, which `BlockOk` rules out) and `Glue` concatenates them,
defined from the back. Every spec function is ghost. Five milestones split the work: `GroupEnd`,
`NestedLoop`, `MatchesConcat`, `JoinConcat` and `GroupMatches`; you add `NoMatch` yourself.

### Concatenation lemmas

**R1 · `assert s + t == t;` and `assert (s + t)[1..] == s[1..] + t;`** change the **context**. A
front-recursive function over a concatenation (`Odd` in the guide, `Matches` and `Join` in the
exercise) is a lemma by induction on the first part. Dafny supplies the induction hypothesis by
itself, but in each case the term it unfolds is not the term the goal speaks of. When `s` is empty,
`Odd(s + t)` is not `Odd(t)` to the verifier until it compares `s + t` with `t` element by element.
Otherwise unfolding `Odd(s + t)` gives `(s + t)[1..]`, while the hypothesis speaks of `s[1..] + t`.
M158's append lemma needed only the second step; with a general second part the base case needs
one too. `MatchesConcat` and `JoinConcat` are this lemma, once per level. Placeholders:
`s t: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R1 `assert s + t == t;` | ✗ postcondition `ensures Odd(s + t) == Odd(s) + Odd(t)` |
| probe `assert (s + t)[0] == s[0];` | ✓ known |
| off R1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Odd(s + t) == Odd(s) + Odd(t)` |

**R2 · `{:induction false}` with the recursive call `R2_NoOdd(s[1..]);`** changes the
**context**. Without the attribute Dafny proves "no element is odd, so `Odd(s)` is empty" with an
empty body. With it, the induction hypothesis is known only where the body calls the lemma on a
smaller argument; the call adds `Odd(s[1..]) == []`, and one unfolding of `Odd(s)` does the rest.
The exercise's own `NoMatch` is this lemma without the attribute: Dafny proves it with an empty
body. `GroupMatches` carries the attribute (Dafny would prove it alone), so its recursive call on
`A[1..]` is yours. Placeholders: `s: seq<int>`, all elements even.

| Experiment | Verifier |
|---|---|
| probe `assert Odd(s[1..]) == [];` | ✗ unknown |
| off R2 `R2_NoOdd(s[1..]);` | ✗ postcondition `ensures Odd(s) == []` |

The probe sits before the call: the hypothesis is not known until you call it.

**R3 · `assert s == s[..lo] + s[lo..hi] + s[hi..];`** changes the **context**. To use R1 on three
slices, `Odd(s)` must first be `Odd` of a concatenation. The assert makes the verifier compare the
two sequences; afterwards they are the same term, and R1 applies twice: at the outer `+` (the first
two parts against the third) and inside. `GroupMatches` splits `S` around its group this way, at
the `Matches` level. Placeholders: `s: seq<int>`, `0 <= lo <= hi <= |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s == s[..lo] + s[lo..hi] + s[hi..];` | ✗ postcondition `ensures Odd(s) == Odd(s[..lo]) + Odd(s[lo..hi]) + Odd(s[hi..])` |
| off R3 `R1_OddConcat(s[..lo] + s[lo..hi], s[hi..]);` | ✗ postcondition `ensures Odd(s) == Odd(s[..lo]) + Odd(s[lo..hi]) + Odd(s[hi..])` |
| off R3 `R1_OddConcat(s[..lo], s[lo..hi]);` | ✗ postcondition `ensures Odd(s) == Odd(s[..lo]) + Odd(s[lo..hi]) + Odd(s[hi..])` |

`R3_Split` does not recurse but carries `{:induction false}`: with Dafny's induction on, each of
these three experiments runs out of resource instead of naming the `ensures`.

### Two cursors

**R4 · `decreases |a| - i, |b| - j`** changes the **goal list**. Dafny guesses a loop's measure
from its guard: `while i < |a|` gives `|a| - i`. In a two-cursor walk some passes move only `j`,
and there `|a| - i` stays the same. With the pair, each pass must lower it lexicographically: `i`
goes up (whatever `j` does), or `i` stays and `j` goes up. The exercise's group branch moves both,
which is fine. Placeholders: `a b: seq<int>`, cursors `i j`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases \|a\| - i, \|b\| - j` | ✗ termination `while i < \|a\|` |

**R5 · `while e < |s| && s[e] == k` with two invariants** changes the **goal list**. The guard is
read left to right, so `s[e]` is read only when `e < |s|`. After the loop the verifier knows the
invariants and the negated guard `e == |s| || s[e] != k`: the "cannot be extended" half of a key
group, with no step. The bound must be an invariant (it is never inferred from the guard), and the
`forall` invariant carries "every element skipped is `k`". `GroupEnd` is this loop on rows, started
at `lo + 1` with `k` the key of `s[lo]`. Placeholders: `s: seq<int>`, `lo k: int`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant lo <= e <= \|s\|` | ✗ postcondition `ensures lo <= e <= \|s\|` · ✗ index `invariant forall p :: lo <= p < e ==> s[p] == k` |
| off R5 `invariant forall p :: lo <= p < e ==> s[p] == k` | ✗ postcondition `ensures forall p :: lo <= p < e ==> s[p] == k` |
| probe `assert e == \|s\| \|\| s[e] != k;` | ✓ known |

### Keeping lemma facts local

**R6 · `assert F by { … }`** changes the **context** only by `F`. The lemma calls and asserts
inside the block prove `F` and are then forgotten. In a small lemma that is tidiness. In the
exercise's loop body, whose context already holds six invariants (three of them quantified) and
`SortedByKey`, it is what keeps the proof small: with both branches' steps written as plain
statements, `SortMergeJoin` times out after 30 seconds (measured; a wall-clock limit, so elsewhere
it may read "out of resource" or just take long), while each branch's Join fact inside its own
`by` block verifies in about a second. Placeholders: `s: seq<int>`, `lo hi`, every
element outside `s[lo..hi]` even.

| Experiment | Verifier |
|---|---|
| off R6 `R3_Split(s, lo, hi);` | ✗ assertion `assert Odd(s) == Odd(s[lo..hi]) by {` |
| off R6 `R2_NoOdd(s[..lo]);` | ✗ assertion `assert Odd(s) == Odd(s[lo..hi]) by {` |
| off R6 `R2_NoOdd(s[hi..]);` | ✗ assertion `assert Odd(s) == Odd(s[lo..hi]) by {` |
| probe `assert Odd(s[..lo]) == [];` | ✗ unknown |

The probe sits after the block: `R2_NoOdd(s[..lo])` was called inside it, and its fact did not
leave. `R6_scoped` is `GroupMatches` one level down: one `Odd` instead of a `Join` of rows.

**R7 · `assert Odd([s[i]]) == (if s[i] % 2 == 1 then [s[i]] else []);`** changes the
**context**. An R6 block in a loop body often exports a fact that ends in a one-element
application: `Odd(s[..i + 1]) == Odd(s[..i]) + Odd([s[i]])`. Its value takes two unfoldings of
`Odd`, with `[s[i]][1..]` seen to be `[]` in between, and after the block the verifier does not
work it out by itself. The same steps written as plain statements happen to supply it, and inside
the block it is used and then forgotten (so asserting `[s[i]][1..] == []` inside the block does
not help). State the value once, after the block. In the exercise this is `NestedLoop` with its
steps in `by` blocks: `Matches(A[i], [B[j]])` is the if-expression of one `Matches` step, and
`Join([A[i]], B) == Matches(A[i], B)`. Written M158's way, as plain statements, it needs neither.
Placeholders: `s: seq<int>`, the loop copies its odd lockers.

| Experiment | Verifier |
|---|---|
| probe `assert Odd(s[..i + 1]) == out + (if s[i] % 2 == 1 then [s[i]] else []);` | ✗ unknown |
| off R7 `assert Odd([s[i]]) == (if s[i] % 2 == 1 then [s[i]] else []);` | ✗ invariant maintained `invariant out == Odd(s[..i])` |

The probe sits after the block and before the step: the invariant's next value is not known yet.

### Worked combinations

**W1 · R4 + R5's bound + a frontier invariant:** a sorted semi-join. For each element of `a`, say
whether it occurs in `b`, walking both sorted lists once. The **frontier** says: while `a[i]`
exists, every element of `b` before `j` is below it. It survives a `j` step (the branch test) and
an `i` step (`a` is `Upward`, all pairs), and it is what proves a "no": below `j` by the frontier,
from `j` on by sortedness. The exercise has two frontiers, one per side: the S frontier justifies
skipping `R[i]` and the part of `S` before the group; the R frontier makes `R[i]` the start of its
key group (the `lo - 1` clause of `IsGroup`).

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall p :: 0 <= p < i ==> (hits[p] <==> a[p] in b)` | ✗ postcondition `ensures forall p :: 0 <= p < \|a\| ==> (hits[p] <==> a[p] in b)` |
| off W1 `invariant i < \|a\| ==> forall q :: 0 <= q < j ==> b[q] < a[i]` | ✗ invariant maintained `invariant forall p :: 0 <= p < i ==> (hits[p] <==> a[p] in b)` |
| off W1 `decreases \|a\| - i, \|b\| - j` | ✗ termination `while i < \|a\|` |
| probe `assert a[i] !in b[..j];` | ✓ known |

Without the frontier the error lands on the answers' invariant: a "no" can no longer be proved.

**W2 · R1 + R6 + a ghost out-parameter:** copy the odd elements of `s` and return, as a ghost
witness `ws`, the positions they came from. The `ensures` describe `out` twice: through the
witness (`out == Pick(s, ws)`, every position valid and odd) and directly (`out == Odd(s)`). Each
description is its own invariant, as in the exercise (`BlockOk` for every block, `out == Glue(…)`,
`out == Join(R[..i], S)`). `Pick`, like `Glue`, is defined from the back, so appending to the
witness needs no step (the probe). `Odd`, like `Join`, is defined from the front, so the prefix
needs R1 and M158's prefix step, inside one `assert … by` (R6). `Odd([s[i]])` needs no R7 step
here only because the validity invariant also speaks of `s[…] % 2`: delete that invariant and its
`ensures`, and R7's error appears (measured).

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall t :: 0 <= t < \|ws\| ==> 0 <= ws[t] < \|s\| && s[ws[t]] % 2 == 1` | ✗ postcondition `ensures forall t :: 0 <= t < \|ws\| ==> 0 <= ws[t] < \|s\| && s[ws[t]] % 2 == 1` |
| off W2 `invariant out == Pick(s, ws)` | ✗ postcondition `ensures out == Pick(s, ws)` |
| off W2 `invariant out == Odd(s[..i])` | ✗ postcondition `ensures out == Odd(s)` |
| off W2 `R1_OddConcat(s[..i], [s[i]]);` | ✗ invariant maintained `invariant out == Odd(s[..i])` · ✗ assertion `assert Odd(s[..i + 1]) == Odd(s[..i]) + Odd([s[i]]) by {` |
| off W2 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant out == Odd(s[..i])` · ✗ assertion `assert Odd(s[..i + 1]) == Odd(s[..i]) + Odd([s[i]]) by {` |
| probe `assert Pick(s, ws + [i]) == Pick(s, ws) + [s[i]];` | ✓ known |
| off W2 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures out == Odd(s)` |

The exercise is W1's walk with W2's double description: three branches per pass (skip `R[i]`,
skip `S[j]`, or one pair of groups), each Join fact in its own `by` block.

## Traps

- **`blocks` is a witness, not a cost bound.** A nested loop gives `out == Join(R, S)`, but
  `blocks` must still list every pair of key groups with a common key: `[]` fails
  `out == Glue(R, S, blocks)`, and one block for the whole tables fails `BlockOk`. Producing that
  list is the merge walk. Because `blocks` is ghost, a ghost copy of the walk beside a compiled
  nested loop also passes: the spec proves the decomposition, not how `out` is computed.
- **Whole groups, on both sides.** `IsGroup` cannot be extended either way, so a block per row of
  `R` fails when `R` has duplicate keys. Emit the cross product of the two groups, then jump both
  cursors past them.
- **Two frontiers.** Without the R frontier ("every row of `R` before `i` has a key below
  `S[j]`'s") the new block's `IsGroup(R, i, ie)` cannot be proved: "this invariant could not be
  proved to be maintained by the loop" on the `BlockOk` invariant. Without the S frontier the
  calls to `NoMatch` and `GroupMatches` fail their `requires`.
- **Guard the frontiers.** `R[i]` exists only when `i < |R|`, `S[j]` only when `j < |S|`: write
  `i < |R| ==> forall q :: …`, or the invariant fails with "index out of range".
- **`j == |S|` belongs with "skip `R[i]`".** Treat the end of `S` as a key above every key: then
  the loop runs while `i < |R|` and ends with `i == |R|`, where `R[..|R|] == R` gives the join.
- **Lemma facts inside `assert … by`.** With every branch's lemma calls as plain statements the
  method times out after 30 seconds (R6). A timeout is not a wrong proof: localize first.
- **A one-element value after a `by` block.** `NestedLoop` with its steps inside `assert … by`
  fails "this invariant could not be proved to be maintained by the loop" on both loops'
  invariants until you state `Matches(A[i], [B[j]])`'s value and `Join([A[i]], B) ==
  Matches(A[i], B)` after the blocks (R7). Asserting `[B[j]][1..] == []` inside the block does
  nothing: the block forgets it.
- **`GroupMatches` carries `{:induction false}`.** Dafny's automatic induction would prove it with
  an empty body. The attribute makes the milestone a real exercise, so its recursive call on
  `A[1..]` is yours (R2). `NoMatch` has no attribute and needs no step.
- **The base case of a concatenation lemma needs a step too.** `assert S1 + S2 == S2;` when `S1`
  is empty (R1); M158's append lemma did not need it.
- **Spec functions are ghost.** `out := Join(R, S);` is rejected before verification ("a call to
  a ghost function is allowed only in specification contexts"). `blocks` is a ghost
  out-parameter: code may append to it, but no compiled value may depend on it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `F(s + t)` for a front-recursive `F` | `if \|s\| == 0 { assert s + t == t; } else { assert (s + t)[1..] == s[1..] + t; }` | R1 |
| your own induction hypothesis | `lemma {:induction false} L(s) … { if \|s\| > 0 { L(s[1..]); } }` | R2 |
| `F(s)` as three slices | `assert s == s[..lo] + s[lo..hi] + s[hi..];` then the concat lemma twice | R3 |
| a measure for two cursors | `decreases \|R\| - i, \|S\| - j` | R4 |
| the end of a key group | `while hi < \|s\| && s[hi].key == s[lo].key` with the bound and `forall` invariants | R5 |
| a lemma's fact used once, kept local | `assert F by { L(x); … }` | R6 |
| `F([x])` after that block | `assert F([x]) == <one unfolding with an empty tail>;` (`Join([a], B) == Matches(a, B)`) | R7 |
| "nothing below the cursor matches" | `invariant i < \|R\| ==> forall q :: 0 <= q < j ==> S[q].key < R[i].key` | W1 |
| two descriptions of one output | one invariant each, plus the witness's validity invariant | W2 |
| append a block | `out, blocks := out + cross, blocks + [Block(i, ie, j, je)];` (no step for `Glue`) | W2 |
| the join of one group pair | `cross := NestedLoop(R[i..ie], S[j..je]);` then `GroupMatches` | R3, R6 |
| `NestedLoop` itself | M158's nested loop; with `by` blocks, plus both one-element values | R6, R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
