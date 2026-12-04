# E095 · DP table borders: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, arrays, `modifies a` (the method may
write `a`), `old(e)` (the value of `e` when the method started), and the aggregate forall statement
on a one-dimensional array (E034). **New here:** two-dimensional arrays (`array2`), their two
lengths, and forall statements that write one row, one column or a block of cells.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E095` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the forall statement for that border is missing, or its range or right-hand side is wrong |
| index 0 out of range | the FIRST index of `T[i, j]` (the row) is not known to be in `0 .. T.Length0 - 1` for every value in the range | bound the row by `T.Length0`, with `<`, not `<=` |
| index 1 out of range | the SECOND index (the column) is not known to be in `0 .. T.Length1 - 1` | bound the column by `T.Length1` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| forall statements in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for 'i' | the range has no lower bound, so Dafny cannot enumerate it (rejected before verification) | write `0 <= i < …`, not `i < …` |

---

## Part 1 · `InitBorders`

Statement: `T` is the table of an edit-distance DP (dynamic programming: a table filled from
smaller cases). `T[i, j]` will hold the edit distance between the first `i` letters of one word and
the first `j` letters of another: the fewest one-letter inserts, deletes and substitutions that
turn one into the other. Fill the base cases, the borders: `T[i, 0] = i` (delete all `i` letters)
and `T[0, j] = j` (insert all `j`). Every interior cell, `i >= 1` and `j >= 1`, keeps its value; a
later pass fills it from its three neighbours above and to the left.

### One cell of a two-dimensional array

**R1 · `M[r, c]`** changes the **goal list**: every read or write of `M[r, c]` adds two bounds
goals, `0 <= r < M.Length0` for the **first** index (the row) and `0 <= c < M.Length1` for the
second (the column). `M.Length0` is the number of rows, `M.Length1` the number of columns. The write
`M[r, c] := v` changes the **context**: afterwards `M[r, c] == v`, and every other cell keeps its
value. Placeholders: `M: array2<int>`, `r c: nat` inside the bounds, the value `5`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 < M.Length0;` | ✓ known |
| probe `assert c < M.Length0;` | ✗ unknown |
| off R1 `M[r, c] := 5;` | ✗ postcondition `ensures M[r, c] == 5` |
| probe `assert r + 1 < M.Length0 ==> M[r + 1, c] == old(M[r + 1, c]);` | ✓ known |

The second probe is the point of R1: `c` is a column, bounded by `M.Length1`. Nothing says the
table is square, so `c < M.Length0` is unknown. Swapping the lengths is the usual array2 mistake.

### Writing a whole column or row

**R2 · `forall i | 0 <= i < M.Length0 { M[i, c] := e; }`** changes the **context**: it writes
every cell of column `c` at once (`e` may mention `i`), and afterwards `M[i, c] == e` is known for
every row `i`. There is no loop and no invariant, as in E034. The range bounds the first index, so
it uses `M.Length0`. A row is the other way round: fix the first index and let the second run below
`M.Length1`. Placeholders: `M: array2<int>`, a column `c < M.Length1`, the value `2 * i`.

| Experiment | Verifier |
|---|---|
| off R2 `forall i \| 0 <= i < M.Length0 { M[i, c] := 2 * i; }` | ✗ postcondition `ensures forall i :: 0 <= i < M.Length0 ==> M[i, c] == 2 * i` |
| probe `assert M.Length0 > 3 ==> M[3, c] == 6;` | ✓ known |

### What a forall statement leaves alone

**R3 · `forall i, j | R(i, j) { M[i, j] := e; }`** (two bound variables) changes the **context**:
it writes exactly the cells `(i, j)` with `R(i, j)`, and every cell outside `R` keeps its value, so
`M[i, j] == old(M[i, j])` is known for those cells with no extra step. The same holds for R2's
one-index form: only the cells it writes change. Placeholders: `M: array2<int>`, `k <= M.Length0`
and `k <= M.Length1`; zero the top-left `k`-by-`k` block.

| Experiment | Verifier |
|---|---|
| off R3 `forall i, j \| 0 <= i < k && 0 <= j < k { M[i, j] := 0; }` | ✗ postcondition `ensures forall i, j :: 0 <= i < k && 0 <= j < k ==> M[i, j] == 0` |
| probe `assert k < M.Length0 && 0 < M.Length1 ==> M[k, 0] == 0;` | ✗ unknown |
| probe `assert k < M.Length0 && 0 < M.Length1 ==> M[k, 0] == old(M[k, 0]);` | ✓ known |

The cell `(k, 0)` is just below the block: not written, so it still holds its old value, and
nothing says that value is `0`. The exercise's interior is the same: no statement writes it, so its
`ensures` needs no code.

### Worked combinations

**W1 · R2 twice:** write row `r` with `0`, then column `c` with `1`. The two forall statements run
one after the other. The second changes only column `c`, so the zeros the first wrote survive
everywhere else in row `r` (R3). The cell `(r, c)` where they cross is written twice, and it keeps
the later value.

| Experiment | Verifier |
|---|---|
| off W1 `forall j \| 0 <= j < M.Length1 { M[r, j] := 0; }` | ✗ postcondition `ensures forall j :: 0 <= j < M.Length1 && j != c ==> M[r, j] == 0` |
| probe `assert M[r, c] == 0;` | ✗ unknown |
| probe `assert M[r, c] == 1;` | ✓ known |

The exercise crosses its two borders at `T[0, 0]`. Both statements write `0` there (`i = 0` in
column 0, `j = 0` in row 0), so the order of the two statements does not matter.

## Traps

- **Length0 is the rows, Length1 the columns.** `M[i, j]` needs `i < M.Length0` and
  `j < M.Length1`. Bounding the row of column 0 by `T.Length1` gives "index 0 out of range" on
  `T[i, 0]` (index 0 means the first index), and the column-0 `ensures` fails too, because the
  rows past `T.Length1` are not written.
- **One past the end.** The range `0 <= i <= T.Length0` includes `i = T.Length0`, so `T[i, 0]` is
  "index 0 out of range".
- **The range needs a lower bound.** `forall i | i < T.Length0 { … }` is rejected before
  verification: Dafny cannot enumerate an unbounded range to run it.
- **A loop is not a forall statement.** `for i := 0 to T.Length0 { T[i, 0] := i; }` and the same
  for row 0 do the same writes, but with no invariants all three `ensures` fail, the interior one
  included: at a loop head the verifier forgets every cell of every array the loop may write. A
  loop works only with invariants for the written cells **and** for the untouched ones.
- **Filling the whole table is wrong.** `forall i, j | 0 <= i < T.Length0 && 0 <= j < T.Length1
  { T[i, j] := i + j; }` gets both borders right, since `i + j` is `i` on column 0 and `j` on row 0,
  but it overwrites the interior, so the third `ensures` fails. Narrowing that range with
  `&& (i == 0 || j == 0)` makes it a correct one-statement solution.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one cell of a 2-D array | `M[r, c]`, with `r < M.Length0` (rows) and `c < M.Length1` (columns) | R1 |
| write every cell of column `c` | `forall i \| 0 <= i < M.Length0 { M[i, c] := e; }` | R2 |
| write every cell of row `r` | `forall j \| 0 <= j < M.Length1 { M[r, j] := e; }` | R2 |
| write a set of cells | `forall i, j \| R(i, j) { M[i, j] := e; }` | R3 |
| a cell no statement writes keeps its value | nothing to write: `M[i, j] == old(M[i, j])` is known | R3 |
| two statements write the same cell | the later one's value is kept | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
