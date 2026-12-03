# M022 · Matrix transpose: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `modifies`, `old`, loops with invariants,
1-D arrays. **New here:** 2-D arrays (`array2`, `Length0`/`Length1`, `m[i, j]`), allocating one,
nested loops, swapping two cells, and the whole-array "done / untouched" invariant of an in-place
loop.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M022` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | for nested loops: an inner invariant that restates the outer one, or covers the partial row (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | for an inner loop: the outer invariant must imply it at the inner loop's start value |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (here: the bounds of a cell) | a bound in the loop range, the invariant or the `requires` |
| index 0 out of range / index 1 out of range | for `m[i, j]`: `i` (index 0) is not known to be below `m.Length0`, or `j` (index 1) below `m.Length1` | the right bound for each index (R1) |

---

## Part 1 · `Transpose`

Statement: allocate a fresh matrix `t` with `m.Length1` rows and `m.Length0` columns, with
`t[j, i] == m[i, j]` for every cell of `m`.

### 2-D arrays

**R1 · `m: array2<int>`, `m.Length0`, `m.Length1`, `m[i, j]`** changes the **goal list**: every
`m[i, j]` asks for `0 <= i < m.Length0` (rows, the first index) and `0 <= j < m.Length1` (columns,
the second index). Mixing the two up is an error unless the matrix is square. In the guide the
cell is read through `At(m, i, j)`, whose `requires` are the bounds, so a miss shows as a
precondition error at the call (a direct `m[i, j]` shows "index 0/1 out of range" instead).
Placeholders: `m: array2<int>`, its last cell `(m.Length0 - 1, m.Length1 - 1)`.

| Experiment | Verifier |
|---|---|
| off R1 `requires m.Length0 > 0 && m.Length1 > 0` | ✗ precondition `x := At(m, m.Length0 - 1, m.Length1 - 1);` · ✗ precondition `requires 0 <= i < m.Length0 && 0 <= j < m.Length1` |
| probe `x := At(m, m.Length1 - 1, m.Length0 - 1);` | ✗ precondition `x := At(m, m.Length1 - 1, m.Length0 - 1);` · ✗ precondition `requires 0 <= i < m.Length0 && 0 <= j < m.Length1` |

The probe swaps rows and columns: with `m.Length0 != m.Length1` possible, both bounds fail.

**R2 · `t := new int[r, c];`** changes the **context**: afterwards `t.Length0 == r`,
`t.Length1 == c`, and `fresh(t)`, so `t` differs from every array that existed before, and writing
`t` changes no other array. A method that returns it says `ensures fresh(t)`; a caller then knows
the result is not one of its own arrays. Placeholders: `r c: nat`, the caller's `a`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures fresh(t)` | ✗ postcondition `ensures b != a` |
| probe `assert t.Length0 == r && t.Length1 == c;` | ✓ known |
| probe `assert b.Length0 == 2;` | ✓ known |

### Nested loops

**R3 · nested `for` loops** change the **goal list** twice: the outer loop's three goals (the
invariant on entry, kept by one pass, and the code after the loop), and the inner loop's three
goals inside the outer body. The inner loop writes the matrix, so inside it the verifier forgets
**everything** about the matrix's elements except the inner invariants. The inner loop therefore
needs two invariants: the outer one restated (rows already finished), and the partial row (columns
already written in row `i`). At the inner loop's end (`j = b.Length1`) the
partial row is all of row `i`, which is what the outer invariant needs for `i + 1`. Write the inner
invariants first. Placeholders: `b: array2<int>`, `modifies b`, the rule `b[p, q] == p * q`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length1 ==> b[p, q] == p * q` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length1 ==> b[p, q] == p * q` |
| off R3 `invariant forall q :: 0 <= q < j ==> b[i, q] == i * q` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length1 ==> b[p, q] == p * q` |
| probe `assert forall q :: 0 <= q < b.Length1 ==> b[i, q] == i * q;` | ✓ known |

Both steps fail on the **outer** invariant: the inner loop itself is fine either way, but after it
the outer invariant at `i + 1` cannot be shown. The probe after the inner loop is the partial row at
`j = b.Length1`: the whole row `i`.

---

## Part 2 · `TransposeInPlace`

Statement: for a square matrix `m`, afterwards `m[i, j] == old(m[j, i])` for every cell.

### Swapping two cells

**R4 · `m[i, j], m[k, l] := m[k, l], m[i, j];`** changes the **context**: both right-hand sides are
read **before** either cell is written, so the two cells trade values, and every other cell keeps
its value. If the two cells are the same, both sides are equal and nothing changes. Two separate
assignments are not a swap: the second one reads the cell the first one overwrote. Placeholders:
`m: array2<int>`, `modifies m`, two in-bounds cells `(i, j)` and `(k, l)`.

| Experiment | Verifier |
|---|---|
| off R4 `m[i, j], m[k, l] := m[k, l], m[i, j];` | ✗ postcondition `ensures m[i, j] == old(m[k, l]) && m[k, l] == old(m[i, j])` |
| probe `assert forall p, q :: 0 <= p < m.Length0 && 0 <= q < m.Length1 && !(p == i && q == j) && !(p == k && q == l) ==> m[p, q] == old(m[p, q]);` | ✓ known |
| probe `assert m[k, l] == old(m[i, j]);` | ✗ unknown |

The last probe is in `R4_sequential`, after `m[i, j] := m[k, l]; m[k, l] := m[i, j];`.

### The in-place invariant

**R5 · a whole-array invariant with `old` and `if … then … else`** changes the **goal list**. An
in-place loop writes the array it describes, so the verifier keeps only what the invariant says
about it. The invariant therefore describes **every** element at once: done elements hold their new
value, the others still hold their old value,
`forall k :: 0 <= k < a.Length ==> a[k] == (if <k is done> then <new value> else old(a[k]))`. The
`else old(a[k])` part is how the verifier still knows the elements the loop has not reached. With
only the done part, it forgets them. Placeholders: `a: array<int>`, `modifies a`, the new value
`2 * old(a[k])`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall k :: 0 <= k < a.Length ==> a[k] == (if k < i then 2 * old(a[k]) else old(a[k]))` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * old(a[k])` |
| probe `assert a[i] == old(a[i]);` | ✓ known |
| probe `assert forall k :: i <= k < a.Length ==> a[k] == old(a[k]);` | ✗ unknown |

The last probe is in `R5_done_only`, whose invariant has only the done part.

### Worked combinations

**W1 · R4 + R5:** reverse a 1-D array in place by swapping `a[i]` with `a[n - 1 - i]` for
`i < n / 2`. An element is done when it lies in the first `i` or the last `i` positions; one swap
finishes two elements at once.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < n ==> a[k] == (if k < i \|\| n - 1 - i < k then old(a[n - 1 - k]) else old(a[k]))` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[a.Length - 1 - k])` |
| off W1 `a[i], a[n - 1 - i] := a[n - 1 - i], a[i];` | ✗ invariant maintained `invariant forall k :: 0 <= k < n ==> a[k] == (if k < i \|\| n - 1 - i < k then old(a[n - 1 - k]) else old(a[k]))` |

**W2 · R3 + R4 + R5:** reverse every row of a matrix in place. Both loops carry a whole-matrix
invariant in the R5 shape. Outer: rows before `i` are done. Inner: the same, plus the cells of row
`i` the swaps so far have finished (both ends of the row). Because the inner invariant covers the
whole matrix, it restates the outer one by itself (R3).

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall p, q :: 0 <= p < r && 0 <= q < c ==> m[p, q] == (if p < i then old(m[p, c - 1 - q]) else old(m[p, q]))` | ✗ postcondition `ensures forall p, q :: 0 <= p < m.Length0 && 0 <= q < m.Length1 ==> m[p, q] == old(m[p, m.Length1 - 1 - q])` · ✗ invariant on entry `invariant forall p, q :: 0 <= p < r && 0 <= q < c ==> m[p, q] == (if p < i \|\| (p == i && (q < j \|\| c - 1 - j < q)) then old(m[p, c - 1 - q]) else old(m[p, q]))` |
| off W2 `invariant forall p, q :: 0 <= p < r && 0 <= q < c ==> m[p, q] == (if p < i \|\| (p == i && (q < j \|\| c - 1 - j < q)) then old(m[p, c - 1 - q]) else old(m[p, q]))` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < r && 0 <= q < c ==> m[p, q] == (if p < i then old(m[p, c - 1 - q]) else old(m[p, q]))` |

Without the outer invariant, the inner one fails on entry: at `j = 0` it speaks about rows before
`i`, and nothing tells the verifier about them. The exercise's in-place half is W2's shape with a
different "done": a transpose finishes a row **and** a column at a time.

## Traps

- **Rows first.** `m[i, j]` is row `i` (bounded by `m.Length0`), column `j` (bounded by
  `m.Length1`). `t[j, i]` in a transpose is in bounds because `t` has `m.Length1` rows.
- **The inner loop forgets the matrix.** A loop that writes an array keeps only its invariants about
  it, so the inner loop must restate what the outer one knows, plus the partial row (R3). Both
  misses show up on the **outer** invariant, as "not maintained".
- **Swap only above the diagonal.** In place, `for j := i + 1 to n`: swapping every pair `(i, j)`
  for all `j` would swap each pair twice and undo the transpose.
- **One simultaneous assignment.** `m[i, j], m[j, i] := m[j, i], m[i, j];` reads both cells first;
  two separate assignments lose one value (R4).
- **`old(m[p, q])` is the value when the method started,** not at the start of the loop pass. The
  in-place invariant compares every cell with the original matrix.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a 2-D array, its rows and columns | `m: array2<int>`, `m.Length0`, `m.Length1` | R1 |
| read or write one cell | `m[i, j]` with `0 <= i < m.Length0`, `0 <= j < m.Length1` | R1 |
| a new r × c matrix | `t := new int[r, c];` (then `fresh(t)`, `t.Length0 == r`, `t.Length1 == c`) | R2 |
| visit every cell | `for i := 0 to m.Length0 { for j := 0 to m.Length1 { … } }` | R3 |
| inner invariants of a nested loop | the outer invariant restated + `forall q :: 0 <= q < j ==> …` (partial row) | R3 |
| swap two cells | `m[i, j], m[k, l] := m[k, l], m[i, j];` | R4 |
| in-place invariant | `forall k :: … ==> a[k] == (if <done> then <new> else old(a[k]))` | R5 |
| in-place on a matrix | the R5 shape over all cells, in both loops; the inner "done" adds the partial row | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
