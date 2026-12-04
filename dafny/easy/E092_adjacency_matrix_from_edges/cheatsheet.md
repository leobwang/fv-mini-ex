# E092 · Adjacency matrix from an edge set: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `ensures` (a body that is one expression), sequences
`seq<T>` with `|s|`, `s[i]` and slices, a seq comprehension `seq(n, i => e)` and a lambda with a
precondition `i requires P => e` (E035). **New here:** a comprehension nested in a comprehension
(a table as a sequence of rows), what an inner lambda knows from the outer one, membership
`x in s` on a sequence, and this topic's two graph representations: adjacency lists
(`ValidGraph`) and the square boolean matrix (`SquareB`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E092` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows about the result does not imply that `ensures` | the right number of rows and columns, and the right entry |
| a postcondition could not be proved (+ related location: "this proposition could not be proved", inside `SquareB`) | the failing part is inside a predicate the `ensures` uses; the extra location is the conjunct of its body that fails | read that conjunct: here, some row's length is not `\|M\|` |
| index out of range (inside a lambda) | the lambda's body indexes a sequence, and inside the lambda only its own `requires`, and those of the lambdas around it, are known | add the bounds as the `requires` of the lambda that binds the index (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter 'T', which is subject to definite-assignment rules, might be uninitialized at this return point | a method never assigns its sequence result | assign it (the guide's R1 starts with `T := [];` so that its step can be switched off) |

---

## Part 1 · `AdjMatrix`

Statement. This topic's standard graph is a sequence of **adjacency lists** `g: seq<seq<nat>>`. The
vertices are `0 .. n - 1` with `n = |g|`, and `g[u]` lists the successors of `u`: `(u, v)` is an
edge exactly when `v in g[u]`. So the edge set of `g` is `{(u, v) | v in g[u]}`. `ValidGraph(g)`
says that every listed successor is a vertex (`g[u][i] < |g|`). Duplicates and self-loops are
allowed. The **adjacency matrix** of `g` is the same edge set as a table: `M[u][v]` is `true`
exactly when `(u, v)` is an edge. `SquareB(M)` says that `M` is square, every row as long as
the number of rows. The function returns `M`, built in one expression. Under `ValidGraph` the
matrix loses no edge: every listed successor has a column.

### A table as a sequence of rows

**R1 · `T := seq(r, i => seq(c, j => e))`** changes the **context**. It is a seq comprehension
whose element is another seq comprehension: `r` rows of `c` entries each. Afterwards the verifier
knows `|T| == r`, `|T[i]| == c` for every row `0 <= i < r`, and `T[i][j] == e` for every
`0 <= j < c`. The inner lambda may use the outer one's parameter `i`, so row `i` is built knowing
which row it is. Placeholders: `r c: nat`, the entry `e = 10 * i + j`.

| Experiment | Verifier |
|---|---|
| off R1 `T := seq(r, i => seq(c, j => 10 * i + j));` | ✗ postcondition `ensures \|T\| == r && forall i :: 0 <= i < r ==> \|T[i]\| == c` |
| probe `assert \|T\| == r;` | ✓ known |
| probe `assert r > 0 ==> \|T[0]\| == c;` | ✓ known |
| probe `assert r > 1 && c > 2 ==> T[1][2] == 12;` | ✓ known |
| probe `T := seq(r, i => seq(r, j => 10 * i + j));` | ✗ postcondition `ensures \|T\| == r && forall i :: 0 <= i < r ==> \|T[i]\| == c` |

Off R1, `T` stays `[]`, which has no rows. The last probe builds rows of the wrong length (`r`
instead of `c`): the row-length half of the first `ensures` fails. The exercise has the same trap
in a quieter form: a row of length `|g[u]|`, the number of successors of `u`, is not a matrix row.

### What the inner lambda knows

**R2 · a `requires` on the outer lambda** changes the **context** of the inner one too. A lambda's
body is checked on its own, knowing only its `requires` (E035). An inner lambda sits inside the
outer one's body, so it also knows the outer `requires`: `L[i]` is in range in the inner lambda
once the outer lambda bounds `i`. An inner lambda that indexes nothing with its own parameter `j`
needs no `requires` of its own. Placeholders: `L: seq<int>`, `c: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires 0 <= i < \|L\|` | ✗ index `=> seq(c, j => L[i] + j))` |

### Testing membership in a sequence

**R3 · `x in s` on a sequence** is a `bool`: `true` when `x` is one of the elements of `s`. Code may
compute it; it scans `s`. It changes the **context** both ways: from `s[k] == x` the verifier
knows `x in s`, and from `x in s` it knows some index `k` has `s[k] == x`. On a literal sequence it
decides membership element by element. Placeholders: `s: seq<nat>`, `x == s[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert x in s;` | ✓ known |
| probe `assert 7 in [3, 7, 9] && 8 !in [3, 7, 9];` | ✓ known |
| probe `assert x in s[k..];` | ✓ known |
| probe `assert x in s[..k];` | ✗ unknown |

The last probe fails because `s[..k]` stops just before position `k`, and nothing says `x` occurs
earlier too.

### Worked combinations

**W1 · R1 + R2 + R3:** a membership table. Row `i` is about the list `L[i]`, column `j` about the
value `xs[j]`, and `T[i][j]` says whether `xs[j]` occurs in `L[i]`. Here both lambdas index a
sequence with their own parameter (`L[i]` and `xs[j]`), so both need a `requires`.

| Experiment | Verifier |
|---|---|
| off W1 `requires 0 <= i < \|L\|` | ✗ index `=> xs[j] in L[i]))` |
| off W1 `requires 0 <= j < \|xs\|` | ✗ index `=> xs[j] in L[i]))` |

The exercise is a membership table too, but its column index is the value itself, so only the
outer lambda indexes anything.

## Traps

- **Row length is `n`, not the degree.** `g[u]` has one entry per successor of `u`; the matrix row
  `M[u]` has one entry per vertex. `seq(|g[u]|, …)` as a row fails the postcondition on
  `SquareB(M)`.
- **Rows are the first index.** `M[u][v]` is row `u`, column `v`: the edge from `u` to `v`. Building
  the rows by `v` and the columns by `u` gives the transposed graph, and the postcondition about
  `M[u][v]` fails.
- **Only the outer lambda needs a `requires`.** Without it, `g[u]` is "index out of range". Adding
  `v requires 0 <= v < |g|` to the inner lambda as well is harmless.
- **`ValidGraph` is not used by the proof.** It is the topic's standing assumption on every graph:
  here it means no edge is lost, since every listed successor has a column. The later problems of
  the topic do use it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a table of `r` rows and `c` columns | `seq(r, i => seq(c, j => e))` | R1 |
| the entry in row `i`, column `j` | `T[i][j]` | R1 |
| number of rows / length of row `i` | `\|T\|` / `\|T[i]\|` | R1 |
| an outer lambda whose body indexes a sequence | `seq(\|L\|, i requires 0 <= i < \|L\| => seq(c, j => … L[i] …))` | R2 |
| both lambdas index a sequence | a `requires` on each, bounding its own parameter | W1 |
| is `x` one of the elements of `s` | `x in s` (a `bool`; code may use it) | R3 |
| `x` is not in `s` | `x !in s` | R3 |
| "`(u, v)` is an edge" for adjacency lists `g` | `v in g[u]` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
