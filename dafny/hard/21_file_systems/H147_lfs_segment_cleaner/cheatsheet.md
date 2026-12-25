# H147 · LFS segment cleaner: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas with `requires`/`ensures`, `for` loops with
invariants, sequences and `s[i := v]`, tuples `(a, b)` with `.0` / `.1`, sets and set
comprehensions `set x | R(x)`, the size `|S|` of a finite set, calling a lemma from a method.
**New here:** a second (write) cursor in a loop, a witness that turns "this set is empty" into a
fact about every element, sizes of comprehensions that grow by one or describe the same set, a
case-split invariant for a loop that relocates some entries and leaves the rest, and updating
one place of a `seq<seq<nat>>`.

**The model.** A log-structured file system (LFS; Rosenblum and Ousterhout, 1992) appends every
write to a log, so rewriting a block leaves the old copy behind as garbage. The disk is split into
segments; the cleaner picks a segment `s`, copies its still-live blocks into a free segment `t`,
and then `s` can be reused. Here a segment has `SEG = 4` slots and there are `NSEG = 8`
segments; address `a` is slot `Slot(a) = a % SEG` of segment `Seg(a) = a / SEG`, and
`Addr(s, j) = s * SEG + j`. `files[i][k]` is where block `k` of inode `i` lives (the inode map,
kept as a plain `seq` in memory). The segment summary `sum[s][j] = (ino, off)` is the owner
written with slot `j`. It is how LFS finds live blocks without scanning every inode: slot `j` is
live exactly when its owner still points at it, `files[ino][off] == Addr(s, j)`. Otherwise
the owner has moved on (the block was rewritten, or the file shrank) and the entry is stale.
`SumOK(files, sum)` fixes the summary's shape (`|sum| == NSEG`, every `|sum[s]| == SEG`, which
is what keeps `sum[s][j]` and the update of `sum2[t]` in range) and says every pointer is on
the disk and recorded at its slot. Two pointers at one address
would need two owners in one slot, so under `SumOK` each slot has at most one pointer.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H147` checks that. Try the exercise's own
checkpoints on a copy of `problem.dfy` with `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the `ensures`) | at the end, what the verifier knows does not give that `ensures`. In a loop method: no invariant carries the fact to the end. In a milestone: a set equality (R2, R3) is missing; at an `if` or `} else {` it is that branch's | the invariant for that postcondition, or the set equality |
| possible violation of postcondition of forall statement | the body of the `forall` statement does not prove its `ensures` for an arbitrary element | the witness assert in the impossible case (R1) |
| this invariant could not be proved to be maintained by the loop | one pass does not keep it: a lemma call or a fact from another invariant is missing. On `SumOK(files2, sum2)`: the slot written in `t` might already hold a pointer (no `NoneIn`, or no "below live" in the relocation invariant) | the missing call or invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass, e.g. a count stated against the final set instead of the part scanned so far | state it for the slots scanned so far (`Done(files, s, j)`) |
| index out of range | an index not known to be in range: the write cursor (R4), a row of `files2` (shape invariant), the disk length, or an owner read from the summary without bound checks | the bound invariant, or a bound check in the code |
| assertion might not hold | the asserted fact is not known there, or is false on some path (a witness assert outside its `if`) | put the assert where it holds |
| sequence update requires the value to have the element type of the sequence (got `seq<int>`) | a one-line nested update `g[r := g[r][c := v]]` with `v` a parameter or a call; rejected before verification | update the row first in a typed local (R6) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` on a ghost predicate (`LiveAt`) guards compiled assignments | test liveness with compiled code |
| out-parameter … might be uninitialized at this return point | the method returns without assigning every result (the empty body) | assign `files2`, `disk2`, `sum2`, `live` first |

---

## Part 1 · `NoneIn` (milestone)

Statement: if `LiveIn(files, t)` is empty, no pointer lands in segment `t`:
`forall i, k :: IsPtr(files, i, k) ==> Seg(files[i][k]) != t`. The precondition of `Clean`
says `t` is free in terms of the set; the loop needs it pointer by pointer, to know that the slot it
writes in `t` holds no pointer yet.

### From an empty set to every element

**R1 · `assert x in S;` (a witness)** changes the **context**. From `S == {}` the verifier
knows only that `S` has no members. To use that at one element it must see the term `x in S`,
and it never makes up that term itself. So prove the fact for every element with a `forall`
statement, suppose the opposite inside it, and assert the membership: that case becomes
impossible. For a comprehension with a term, such as `set i, k | … :: (i, k)`, the witness is
the term: `assert (i, k) in S;`. Placeholders: `belt: seq<nat>`, a destination `d` with
`To(belt, d) == {}`.

| Experiment | Verifier |
|---|---|
| off R1 `assert x in To(belt, d);` | ✗ forall postcondition `ensures belt[x] != d` |

## Part 2 · `CountStep` (milestone)

Statement: scanning slot `j` of segment `s` adds one pointer to `Done` when the slot is live, and
none when it is stale: `|Done(files, s, j + 1)| == |Done(files, s, j)| + (if LiveAt(…) then 1
else 0)`. `Done(files, s, j)` is the set of pointers into `s` at a slot below `j`. The pointers
added are those at slot exactly `j`, and `SumOK` says any such pointer is the owner `sum[s][j]`.
So when the slot is live there is exactly one, and when it is stale there are none. The verifier
sees all of this member by member, but compares the sizes only after you state the set
equation.

### A set one element bigger

**R2 · `assert A == B + {v};`** on set comprehensions changes the **context**. The verifier knows
the members of each comprehension, but it never relates two different comprehensions by itself,
so it cannot compare their sizes (the second probe). After the assert, checked member by member,
`|A| == |B| + 1` follows with no further step, because it also sees that `v` is not in `B` (the
first probe). Placeholders: `belt`, `d`, a position `j < |belt|` with `belt[j] == d`.

| Experiment | Verifier |
|---|---|
| probe `assert j !in Bound(belt, d, j);` | ✓ known |
| probe `assert \|Bound(belt, d, j)\| < \|Bound(belt, d, j + 1)\|;` | ✗ unknown |
| off R2 `assert Bound(belt, d, j + 1) == Bound(belt, d, j) + {j};` | ✗ postcondition `ensures \|Bound(belt, d, j + 1)\| == \|Bound(belt, d, j)\| + 1` |

### Two descriptions of one set

**R3 · `assert A == B;`** for two comprehensions with the same members changes the **context**.
The verifier knows they have the same members (the probe), but they are two sets to it until
told they are equal. After the assert a fact about one's size is a fact about the other's. In
`CountStep` the stale case is this (`Done` at `j + 1` is `Done` at `j`); `CountAll` (Part 3) is
this too. Placeholders: `belt`, `d`, a bound `n >= |belt|`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x: nat :: x in Bound(belt, d, n) <==> x in To(belt, d);` | ✓ known |
| off R3 `assert Bound(belt, d, n) == To(belt, d);` | ✗ postcondition `ensures \|Bound(belt, d, n)\| == \|To(belt, d)\|` |

## Part 3 · `CountAll` (milestone)

Statement: `|Done(files, s, SEG)| == |LiveIn(files, s)|`. Every slot is below `SEG`, so the
condition `Slot(files[i][k]) < SEG` cuts nothing and the two comprehensions have the same
members: one R3 assert. With it, the count invariant at the end of the loop is the
postcondition `live == |LiveIn(files, s)|`.

## Part 4 · `Clean`

Statement: given `SumOK(files, sum)`, a disk of `NSEG * SEG` blocks, two different segments `s`
and `t`, and `t` free (`LiveIn(files, t) == {}`), return `files2`, `disk2`, `sum2` and `live`
such that:

- the inode map keeps its shape, the disk its length, and `SumOK(files2, sum2)` holds;
- every pointer reads the same contents as before: `disk2[files2[i][k]] == disk[files[i][k]]`;
- every pointer into `s` now points into `t`, below `live` (so `t` is packed from slot 0); every
  other pointer is unchanged;
- `disk2` differs from `disk` only inside `t`;
- `live` is the number of live blocks of `s`, and no pointer into `s` remains.

The loop reads `s`'s summary one slot at a time and writes into `t` at a second cursor. Most of
the work is choosing invariants: one per postcondition, stated for the slots scanned so far.

Two things need no step. `SumOK`'s pointer clause is a `forall` the verifier applies by itself:
from "pointer `(i, k)` lands at slot `j` of `s`" to `sum[s][j] == (i, k)`, both in `CountStep`
and in the loop, with no assert. And `LiveIn(files2, s) == {}` after the loop needs no witness
(R1 goes the other way, from an empty set to every element): it follows from the relocation
invariant at `j = SEG`.

### Two cursors

**R4 · a second cursor `w` with `invariant w <= j`** changes the **context**. The `for` loop bounds
its own counter by itself, but nothing bounds a variable the body increments only sometimes.
With `w <= j` and `j < |belt|` in the body, writing at `w` is in range. In the exercise the read
cursor is `j` (the slot of `s`) and the write cursor is `live` (the next free slot of `t`).
Placeholders: `belt`, `d`, a tray `tray` of length `|belt|`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant w <= j` | ✗ postcondition `ensures \|tray\| == \|belt\| && w <= \|belt\|` · ✗ index `tray := tray[w := j];` |

### Relocated or untouched

**R5 · a case-split invariant `forall x :: if <handled> then <new> else <old>`** changes the
**goal list**. A loop that changes some entries and leaves the others must say, for every entry,
which of the two it is so far. At the start nothing is handled, so every entry is old; one pass
moves the entries of the current position from "old" to "new"; at the end "handled" covers every
position the postcondition talks about. In the exercise an entry is a pointer `(i, k)` of the
original `files`, and "handled" is "it pointed into `s` at a slot already scanned"; the new
fact says where it points now. Placeholders: `belt`, codes `d` and `e`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall x: nat :: x < \|belt\| ==> if x < j && belt[x] == d then belt2[x] == e else belt2[x] == belt[x]` | ✗ postcondition `ensures forall x: nat :: x < \|belt\| ==> if belt[x] == d then belt2[x] == e else belt2[x] == belt[x]` |

### One place of a seq of seqs

**R6 · a nested update, the row first: `var row: seq<nat> := g[r][c := v]; g2 := g[r := row];`**
changes the **context**: `g2[r][c] == v`, every other place of every row keeps its value, and
every length stays. The row `g2[r]` as a whole is not `g[r]` (one place differs). There is no
step, only probes. The typed `row` matters when the new value is a parameter or a call (here
`v` is a parameter): written in one line, `g[r := g[r][c := v]]` is rejected before
verification (Traps). Placeholders: a rack `g: seq<seq<nat>>`, a place `(r, c)`
in range, a code `v`.

| Experiment | Verifier |
|---|---|
| probe `assert \|g2\| == \|g\| && \|g2[r]\| == \|g[r]\|;` | ✓ known |
| probe `assert g2[r][c] == v;` | ✓ known |
| probe `assert forall i: nat, k: nat :: i < \|g\| && k < \|g[i]\| && (i, k) != (r, c) ==> g2[i][k] == g[i][k];` | ✓ known |
| probe `assert g2[r] == g[r];` | ✗ unknown |

### Worked combinations

**W1 · R4 + R2 + R3:** load the tray. Copy the position of every parcel for `d` into a tray,
packed from the front, and count them, so that `w == |To(belt, d)|`. The count is a set size kept
by an invariant over the part scanned so far, `Bound(belt, d, j)`, with one set equation per pass
(R2 when the parcel is for `d`, R3 when not) and one after the loop (R3).

| Experiment | Verifier |
|---|---|
| off W1 `invariant w == \|Bound(belt, d, j)\|` | ✗ postcondition `ensures \|tray\| == \|belt\| && w <= \|belt\| && w == \|To(belt, d)\|` |
| off W1 `invariant forall y: nat :: y < w ==> tray[y] < \|belt\| && belt[tray[y]] == d` | ✗ postcondition `ensures forall y: nat :: y < w ==> tray[y] < \|belt\| && belt[tray[y]] == d` |
| off W1 `assert Bound(belt, d, j + 1) == Bound(belt, d, j) + {j};` | ✗ invariant maintained `invariant w == \|Bound(belt, d, j)\|` |
| off W1 `assert Bound(belt, d, j + 1) == Bound(belt, d, j);` | ✗ invariant maintained `invariant w == \|Bound(belt, d, j)\|` |
| off W1 `assert Bound(belt, d, \|belt\|) == To(belt, d);` | ✗ postcondition `ensures \|tray\| == \|belt\| && w <= \|belt\| && w == \|To(belt, d)\|` |

W1 decides membership by looking at each position. The exercise decides it through the summary:
the new pointer at slot `j` is whoever `sum[s][j]` names, if that owner still points there. And
the exercise puts the set equations in milestone lemmas (`CountStep`, `CountAll`), so the loop
only calls them.

**W2 · R5 + R6:** re-route one shelf of a rack. Every parcel for `d` on shelf `r` gets code `e`;
every other place keeps its code. The loop walks the shelf, each change is a nested update (R6),
and two invariants keep the shape of the rack and say, place by place, changed or untouched
(R5).

| Experiment | Verifier |
|---|---|
| off W2 `invariant \|rack2\| == \|rack\| && forall i: nat :: i < \|rack\| ==> \|rack2[i]\| == \|rack[i]\|` | ✗ index `if i == r && k < c && rack[i][k] == d then rack2[i][k] == e` · ✗ index `var shelf: seq<nat> := rack2[r][c := e];` |
| off W2 `invariant forall i: nat, k: nat :: i < \|rack\| && k < \|rack[i]\| ==> if i == r && k < c && rack[i][k] == d then rack2[i][k] == e else rack2[i][k] == rack[i][k]` | ✗ postcondition `ensures forall i: nat, k: nat :: i < \|rack\| && k < \|rack[i]\| ==>` |

Without the shape invariant the verifier forgets the row lengths of `rack2`, so even indexing
`rack2[i][k]` inside the other invariant fails. The exercise needs the same shape invariant for
`files2`. Its relocation invariant differs from W2's in two ways: the changed entries are found
through the summary, not by position, and their new value (an address in `t` below `live`) is
described, not fixed.

## Traps

- **One loop over the summary, no inode scan, no recursion.** A cleaner that walks every
  `files[i][k]` looking for pointers into `s` also meets the spec, but it is not how LFS works:
  the point of the segment summary is to find the live blocks of one segment from that segment
  alone. The checker cannot tell the two apart; write the summary loop.
- **Test liveness, do not trust the summary.** A stale entry `sum[s][j] = (ino, off)` may name an
  owner that has moved on, or one that no longer exists (`ino` or `off` out of range). Copying
  without the address check corrupts the owner's current block, and leaving out the bound checks
  gives "index out of range" at the test. The test may read the input `files` or the working
  `files2`; both verify with the same invariants (the two differ only at pointers already moved
  into `t`, and for those neither reads `Addr(s, j)`).
- **The count is of the part scanned so far.** `live == |LiveIn(files, s)|` as an invariant fails
  on entry; the count invariant is about `Done(files, s, j)`, and `CountAll` connects it to
  `LiveIn` after the loop.
- **"Below live" is load-bearing.** The relocation invariant must say where in `t` a moved
  pointer sits, `Slot(files2[i][k]) < live`, not just that it is in `t`. Without it the verifier
  cannot rule out that slot `live` of `t` already holds a pointer, and `SumOK(files2, sum2)` is
  "not maintained" (the new owner would collide with the old one). For the pointers that never
  moved, `NoneIn` gives the same guarantee.
- **A one-line nested update is a type error.** `files2 := files2[ino := files2[ino][off :=
  Addr(t, live)]];` is rejected before verification with "sequence update requires the value to
  have the element type of the sequence (got `seq<int>`) (covariant type parameter would require
  int <: nat)". With a call (or a parameter) as the new value, Dafny types the inner update as
  `seq<int>`. Update the row in a typed local first
  (`var row: seq<nat> := files2[ino][off := Addr(t, live)];`). The one-liner is accepted only
  when the new value is put in a local first (`var w := Addr(t, live);` then `off := w`).
  The summary update `sum2 := sum2[t := sum2[t][live := (ino, off)]];` fits on one line: its new
  value is a pair of typed locals, already of the element type `(nat, nat)`.
- **`LiveAt` and `IsPtr` are ghost.** An `if LiveAt(files, sum, s, j)` in the method makes its
  branch ghost, and the assignments inside are rejected ("assignment to non-ghost variable is not
  allowed in this context"). Write the test in code: `ino < |files| && off < |files[ino]| &&
  files[ino][off] == Addr(s, j)`.
- **The witness assert belongs inside the impossible case.** `assert (i, k) in LiveIn(files, t);`
  outside `if Seg(files[i][k]) == t` is false for the other pointers: "assertion might not hold".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: usually an invariant
  for that postcondition, or a set equation the verifier will not guess.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `S == {}` as a fact about every element | `forall x \| R(x) ensures !P(x) { if P(x) { assert x in S; } }` | R1 |
| the witness for a comprehension with a term `:: (i, k)` | `assert (i, k) in S;` | R1 |
| the scanned set grew by one element | `assert Done(j + 1) == Done(j) + {v};` (then `\|…\|` grows by 1) | R2 |
| two descriptions of one set, equal sizes | `assert A == B;` | R3 |
| a write cursor that stays in range | `invariant w <= j` | R4 |
| a count kept by a loop | `invariant w == \|Scanned(j)\|`, one set equation per pass, one after the loop | W1 |
| some entries relocated, the rest untouched | `invariant forall x :: if <handled> then <new fact> else <old value>` | R5 |
| a `seq<seq<…>>` keeps its shape | `invariant \|g2\| == \|g\| && forall i: nat :: i < \|g\| ==> \|g2[i]\| == \|g[i]\|` | W2 |
| update one place of a `seq<seq<nat>>` | `var row: seq<nat> := g[r][c := v]; g := g[r := row];` | R6 |
| read a tuple out of a sequence | `var (ino, off) := sum[s][j];` | |
| an address in segment t, slot live | `Addr(t, live)`; its segment and slot `Seg`, `Slot` are known by themselves | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
