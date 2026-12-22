# M256 · fsck pass 5: rebuild and compare the bitmap: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with
invariants, arrays, sequences and slices `s[..j]`, `x in s` on sequences. **New here:** an array
allocated with an initializer, an `exists` over the part already scanned in an invariant, a slice
in an invariant, writing an array at an index read from data, nested loops (the inner invariant
carries the outer one), and a flag that sums up a `forall`.

**The model.** The disk has `NB = 16` blocks, numbered `0 .. NB - 1`. The inode table is
`tbl: seq<seq<nat>>`: `tbl[i]` is inode `i`'s block list, the block numbers it points to, each
below `NB`. `Owned(tbl, b)` holds when some inode lists block `b`:
`exists i: nat :: i < |tbl| && b in tbl[i]`. The block bitmap is an `array<bool>` of length `NB`,
and `bm[b]` means "block `b` is allocated". It is consistent when `bm[b] <==> Owned(tbl, b)` for
every block. In e2fsck the work is split: pass 1 builds the in-use block map while it scans the
inodes, and pass 5 compares that map with the bitmap on disk and fixes the differences. `Pass5`
does both: the rebuilt bitmap is `fixed`, and `ok` reports whether `bm` already agreed. Real ext2
also marks its metadata blocks in use (superblock, group descriptors, the bitmaps, the inode
table); this model has none, so a block is in use exactly when an inode lists it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M256` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the method the known facts do not give that `ensures` | an invariant that carries the missing fact out of the loop (R2, R6) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values (R1), or the invariant at the start (R5: at `j = 0` the inner invariant must be the outer one) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next pass | a stronger invariant; in a nested loop, the inner invariant must carry the outer one (R5) |
| index out of range | `a[e]` or `s[e]` with `e` not known to be in range: an index read from data, or an untyped binder (`exists k :: … tbl[k]`, where `k` is an `int` and may be `-1`) | a `requires` (or invariant) that bounds the values used as indices (R4); type the binder, `k: nat` (R2) |
| upper bound below lower bound or above length of sequence | a slice `s[..j]` where `j <= \|s\|` is not known (a `while` loop with no bound invariant) | use a `for` loop, or add `invariant j <= \|s\|` (R3) |
| a call to a ghost predicate is allowed only in specification contexts | compiled code calls a `ghost predicate` (rejected before verification) | compute the value in code; keep the predicate in invariants |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` whose condition uses a ghost predicate assigns a real variable (rejected before verification) | test a compiled value (here `fixed[b]`) instead |

---

## Part 1 · `Pass5`

Statement: return a fresh array `fixed` of length `NB` with `fixed[b] <==> Owned(tbl, b)` for every
block `b < NB`, and `ok` true exactly when `bm[b] <==> Owned(tbl, b)` for every block. `bm` has no
`modifies` clause, so it is only read. `Owned` is a `ghost predicate`, so the code cannot ask it
which blocks are owned: it must find out by reading every inode's list (two nested loops, marking
each block it meets), and only the invariants mention `Owned`'s body. Because `fixed` is fresh,
the comparison can use `fixed` in place of `Owned`.

### Allocating the rebuilt bitmap

**R1 · `b := new bool[n](_ => false)`** changes the **context**: afterwards `b` is fresh (it
differs from every array the method was given), `b.Length == n`, and every cell is `false`. The
part in parentheses is an initializer, a function from the index to the cell's value. Without it
(`new bool[n]`) the cells hold values the verifier knows nothing about, so an invariant that
needs "nothing marked yet" fails on entry. R1 has no step to toggle; its probes show what each
allocation gives. Placeholders: `n: nat` with `n > 0`, the arrays `raw` (no initializer) and `b`.

| Experiment | Verifier |
|---|---|
| probe `assert !raw[0];` | ✗ unknown |
| probe `assert forall x: nat :: x < n ==> !b[x];` | ✓ known |
| probe `assert b != raw;` | ✓ known |

### Marking what has been read

**R2 · an `exists` over the part already scanned,
`invariant hit <==> exists k: nat :: k < i && 7 in shelves[k]`,** changes the **goal list**. The
flag `hit` sums up the shelves read so far: some shelf before `i` holds item 7. At `i = 0` the
`exists` is false (there is no `k < 0`), like `hit`. One pass reads shelf `i`; if it holds 7, the
verifier finds the new witness `k = i` by itself (the probe), so no assert is needed. After the
loop the invariant holds at `i = |shelves|`, which is the `ensures`. Type the binder (`k: nat`):
an untyped `k` is an `int`, and then `k = -1` makes `shelves[k]` undefined. In the exercise the
same `exists` sits inside a `forall` over blocks: one such fact per block, with `fixed[b]` for
`hit`. Placeholders: `shelves: seq<seq<int>>`, item code 7, the flag `hit`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant hit <==> exists k: nat :: k < i && 7 in shelves[k]` | ✗ postcondition `ensures hit <==> exists k: nat :: k < \|shelves\| && 7 in shelves[k]` |
| probe `assert 7 in shelves[i] ==> exists k: nat :: k < i + 1 && 7 in shelves[k];` | ✓ known |

**R3 · a slice in an invariant, `invariant has <==> v in s[..j]`,** changes the **goal list**. The
part of `s` already read is the prefix `s[..j]`, so "`v` is among the elements read" is
`v in s[..j]`. The slice is defined only for `j <= |s|`. A `for j := 0 to |s|` loop knows
`0 <= j <= |s|` at its head by itself; a `while` loop needs `invariant j <= |s|`, or the slice is an
error ("upper bound below lower bound or above length of sequence"). The verifier also knows by
itself that `v in s[..j + 1]` means `v in s[..j]` or `s[j] == v`, and that `s[..|s|]` is `s` (the
probes). Placeholders: `s: seq<int>`, the value `v`, the flag `has`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant has <==> v in s[..j]` | ✗ postcondition `ensures has <==> v in s` |
| probe `assert v in s[..j + 1] <==> (v in s[..j] \|\| s[j] == v);` | ✓ known |
| probe `assert s[..\|s\|] == s;` | ✓ known |

**R4 · writing at an index read from data, `lamps[s[j]] := true`,** changes the **context**: cell
`s[j]` is now `true` and every other cell keeps its value, so the set of lit lamps is the old one
plus `s[j]` (the probe; `old(e)` is the value `e` had when the method was entered). That is what
lets an invariant over **every** cell, not just a prefix, survive the write. The index `s[j]` must
be below `lamps.Length`, and nothing in the code says so: a `requires` must give it for every
element of `s` (the exercise's second `requires` does this for every entry of every block list).
Without it, the write and the `ensures` that reads `lamps[s[j]]` are both "index out of range".
Placeholders: `lamps: array<bool>`, the switch list `s: seq<nat>`, the position `j`.

| Experiment | Verifier |
|---|---|
| off R4 `requires forall k: nat :: k < \|s\| ==> s[k] < lamps.Length` | ✗ index `lamps[s[j]] := true;` · ✗ index `ensures lamps[s[j]]` |
| probe `assert forall x: nat :: x < lamps.Length ==> (lamps[x] <==> old(lamps[x]) \|\| x == s[j]);` | ✓ known |

### Two loops, one inside the other

**R5 · a nested loop** changes the **context**. The inner loop forgets every fact about what it
changes (here `hit`; in the exercise the cells of `fixed`), so the outer invariant does not hold
inside it unless the inner invariant says so. The inner invariant is the outer one with the
progress in the current row added:

```
outer:  hit <==> (exists k: nat :: k < i && 7 in shelves[k])
inner:  hit <==> (exists k: nat :: k < i && 7 in shelves[k]) || 7 in shelves[i][..j]
```

At `j = 0` the slice is empty and the inner invariant is the outer one. At the end of the row the
slice is the whole row, which gives the outer invariant at `i + 1`. The probe adds the row part
alone as an extra invariant: it fails on entry, because `hit` may already be true from an earlier
shelf. Keeping the outer invariant unchanged inside the inner loop does not work either, since
the inner loop changes `hit` (or `fixed`) before the row is finished. Placeholders: `shelves`, the
flag `hit`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant hit <==> (exists k: nat :: k < i && 7 in shelves[k]) \|\| 7 in shelves[i][..j]` | ✗ invariant maintained `invariant hit <==> exists k: nat :: k < i && 7 in shelves[k]` |
| probe `invariant hit <==> 7 in shelves[i][..j]` | ✗ invariant on entry `invariant hit <==> 7 in shelves[i][..j]` |

### Comparing

**R6 · a flag for a `forall`, `invariant ok <==> forall c: nat :: c < x ==> s[c] > 0`,** changes
the **goal list**. `ok` starts `true` (a `forall` over nothing is true) and a pass sets it
`false` when the element just read breaks the property. The loop runs to the end, with no early
exit. In the exercise the property of block `c` is "`bm` and `fixed` agree on `c`"; after the build
loops `fixed[c]` is `Owned(tbl, c)`, so that is the `ensures` about `ok`. Placeholders:
`s: seq<int>`, the flag `ok`.

| Experiment | Verifier |
|---|---|
| off R6 `invariant ok <==> forall c: nat :: c < x ==> s[c] > 0` | ✗ postcondition `ensures ok <==> forall c: nat :: c < \|s\| ==> s[c] > 0` |

### Worked combination

**W1 · R1 + R4 + R3 + R2, in one loop with the flag read before the write:** was any locker key
handed out twice? `keys` is the log of keys handed out, each below the number of lockers `n`. A
fresh scratch array `seen` records the lockers met so far: the invariant is over every locker `x`
(R4), with R3's slice for the keys read so far, and `seen` starts all false (R1). The flag
`twice` is R2's `exists`, here over **pairs** of positions already read, and it is set from
`seen[keys[j]]` **before** that cell is written. The probe shows the link: from "the cell was
already true" the verifier finds an earlier position holding the same key by itself. There is no
nested loop and no comparison pass, and the two invariants depend on each other: without the one
for `seen`, the flag's invariant is not maintained. Placeholders: `keys: seq<nat>`, `n`, `seen`,
the flag `twice`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall x: nat :: x < n ==> (seen[x] <==> x in keys[..j])` | ✗ invariant maintained `invariant twice <==> exists p: nat, q: nat :: p < q < j && keys[p] == keys[q]` |
| off W1 `invariant twice <==> exists p: nat, q: nat :: p < q < j && keys[p] == keys[q]` | ✗ postcondition `ensures twice <==> exists p: nat, q: nat :: p < q < \|keys\| && keys[p] == keys[q]` |
| probe `assert seen[keys[j]] ==> exists p: nat :: p < j && keys[p] == keys[j];` | ✓ known |

The exercise uses the same per-cell `forall` with a slice, but puts R2's `exists` over the inodes
inside it (one fact per block, not one flag), nests the block-list loop inside an inode loop with
R5's carried invariant, and compares in a separate pass with R6's flag.

## Traps

- **`Owned` is ghost.** Filling `fixed[b] := Owned(tbl, b);` is rejected before verification ("a
  call to a ghost predicate is allowed only in specification contexts"), and so is comparing
  `if bm[b] != Owned(tbl, b) { ok := false; }` ("assignment to non-ghost variable is not allowed
  in this context, because the statement is in a ghost context"). Mark blocks while reading `tbl`,
  and compare with `fixed`.
- **`new bool[NB]` without the initializer.** Its cells are unknown, so the outer invariant (no
  block marked before any inode is read) fails on entry. Write `new bool[NB](_ => false)` (R1).
- **The inner invariant must carry the outer one** (R5). The slice of `tbl[i]` alone fails on
  entry (blocks of earlier inodes are already marked). Keeping the outer invariant unchanged next
  to a separate one for the slice (`forall b: nat :: b in tbl[i][..j] ==> fixed[b]`) fails as "not
  maintained" on the copy: the inner loop marks new blocks before inode `i` is finished. Written
  as an iff, `fixed[b] <==> b in tbl[i][..j]`, the slice invariant also fails on entry.
- **Type every binder** (`exists k: nat`, `forall b: nat`). With an untyped
  `exists k :: k < i && b in tbl[k]` in the outer invariant, `k` is an `int`: "index out of range"
  at `tbl[k]` names the cause, and the same invariant also fails on entry and as "not
  maintained", with the `ensures` about `fixed` failing too. Untyped in both invariants, both
  `tbl[k]` are "index out of range".
- **`while` instead of `for`.** It works, but needs `invariant i <= |tbl|` and
  `invariant j <= |tbl[i]|`. Without the inner bound the slice `tbl[i][..j]` is an error ("upper
  bound below lower bound or above length of sequence"); without the outer one, `tbl[k]` in the
  outer invariant is "index out of range". Forgetting `j := j + 1` gives "cannot prove
  termination; try supplying a decreases clause for the loop".
- **No assert is needed.** The witness `k = i` for the `exists`, the one-element growth of the
  slice and `tbl[i][..|tbl[i]|] == tbl[i]` are all found by the verifier (R2, R3 probes). The work
  is in the three invariants.
- **`calc` is a keyword.** It cannot name a variable (a parse error, "invalid Ident").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new array, all cells false | `fixed := new bool[NB](_ => false);` | R1 |
| "some row before `i` holds `x`" | `exists k: nat :: k < i && x in rows[k]` (typed binder) | R2 |
| "`x` is among the elements read so far" | `x in s[..j]` in a `for j := 0 to \|s\|` loop | R3 |
| mark a cell whose index comes from data | `a[s[j]] := true;` with a `requires` bounding every `s[k]` | R4 |
| an invariant about every cell of a marked array | `forall x: nat :: x < a.Length ==> (a[x] <==> …)` | R4 |
| the inner invariant of a nested loop | the outer invariant `\|\|` the slice of the current row read so far | R5 |
| a flag for "every element so far has P" | `ok := true;` then `invariant ok <==> forall c: nat :: c < x ==> P(c)` | R6 |
| a flag for "some pair so far repeats" | read the cell before writing it: `if seen[s[j]] { twice := true; }` | W1 |
| a spec function the code must not call | `ghost predicate` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
