# M278 · Double-buffered Life on a torus with ping-pong buffers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma whose name
starts with **Rn** there (R1 is `Peek` and `R1_right`, W1 `W1_mix`, W2 `W2_passes`). Toggle its step
and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices, `ghost function`, `old`; two-dimensional arrays (`array2`: E057) and nested
loops over one (M022; R3 reviews their invariants). **New here:** a compiled function tied to a
ghost one by an `ensures`, a ghost snapshot of an array, array variables as references that can be
swapped, and an invariant that counts rounds.

**Symbols.** The **Game of Life** is a grid of cells, each alive or dead; one **generation** changes
all cells at once. A **torus** is a grid without a border: the last row is next to the first, the
last column next to the first. **Double buffering** keeps two arrays: one holds the current grid,
the next grid is written into the other. **Ping-pong**: the two arrays trade roles every generation.

| Name | Meaning |
|---|---|
| `Rect(g, h, w)` | `g` is a grid value: `h` rows of `w` cells |
| `Wrap(i, n)` | the index `i`, brought back into `0 .. n - 1` when it is at most `n` outside |
| `At(g, h, w, i, j)` | 1 if the cell at `(i, j)` of `g` is alive, else 0; indexes one step outside wrap |
| `N8(g, h, w, i, j)` | the number of live cells among the 8 neighbours of `(i, j)` |
| `Rule(alive, n)` | the new cell: alive with 3 live neighbours, or with 2 if it was alive |
| `NextCell(g, h, w, i, j)` | the cell `(i, j)` one generation after `g` |
| `Life(g, h, w)`, `Gen(g, h, w, t)` | the whole grid after one generation, after `t` generations |
| `Grid(a)` | the ghost snapshot of `a`: the grid value it holds now |
| `a.Length0`, `a.Length1`, `a[i, j]` | the number of rows of `a: array2<bool>`, the number of columns, the cell in row `i`, column `j` |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M278` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that says it at the last round (R3, R6) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next round | a missing inner invariant (R3), a lemma call (R4), or the swap (R5) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires`, for example `src != dst` | an invariant about the references (R5) |
| call might violate context's modifies clause | the callee writes an array that the verifier cannot show to be one you may write | the same invariant (R5) |
| a call to a ghost function is allowed only in specification contexts; ghost variables such as n are allowed only in specification contexts | code computes with a ghost function | a compiled twin (R1) |
| insufficient reads clause to read array element | a function reads an array that its `reads` does not list | `reads t` (R1) |
| function precondition could not be proved; index 0 (or 1) out of range | an index is not known to be in bounds: 0 is the row, 1 the column | a `requires` with the bounds, and the wrap |
| Verification out of resource | the verifier gave up, here because it unfolds too many definitions | the `ensures` of R1 |

---

## Part 1 · `StepInto`

Statement: afterwards every cell of `dst` is the `NextCell` of the grid that `src` held at the
start. The spec counts neighbours in a ghost snapshot of `src`; your code has to count them in `src`
itself, and the invariants say how far the filling of `dst` has got.

### Computing what a ghost function says

**R1 · an `ensures` that ties a compiled function to its ghost twin** changes the **context**. Code
may not call a ghost function (the probe), so you write a compiled function that computes the same
value from the array. It needs `reads t`, because its value depends on the contents of `t`. The
`ensures` is proved once, at the function; afterwards every use of `Peek(t, i, j)` also means
`Num(Rows(t), i, j)`, the term the spec speaks about. In the guide, `opaque` hides the body of `Peek`
from its callers, so the `ensures` is all they know. The exercise needs no `opaque`: there the
verifier can unfold the body too, but doing that at 8 neighbours can cost more than it is allowed.
Placeholders: `t: array2<int>`; `Rows(t)` is the snapshot of `t`; `Num(g, i, j)` is the number at
row `i`, column `j` of `g`, or 0 outside `g`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures Peek(t, i, j) == Num(Rows(t), i, j)` | ✗ postcondition `ensures n == Num(Rows(t), i, j + 1)` · ✗ invariant maintained `invariant forall q :: 0 <= q < j ==> u[i, q] == Mix(Rows(t), i, q)` |
| probe `n := Num(Rows(t), i, j + 1);` | ✗ unknown |

The second error is in W1, which uses `Peek` as well. The probe is rejected before verification: "a
call to a ghost function is allowed only in specification contexts".

### Writing one array, reading another

**R2 · `requires t != u`** changes the **context**. A write to `u` leaves `t` alone, so everything
that `reads t` only, the whole snapshot `Rows(t)` included, keeps its value. Without the `requires`
the two names may mean the same table. This is also why the exercise's `StepInto` says nothing about
`src` in its `ensures`: `src` is not in `modifies`, so callers know that it is unchanged.
Placeholders: `t u: array2<int>`, `u` not empty, `modifies u`.

| Experiment | Verifier |
|---|---|
| off R2 `requires t != u` | ✗ postcondition `ensures Rows(t) == old(Rows(t))` |
| probe `assert u[0, 0] == 7;` | ✓ known |
| probe `assert Rows(u) == old(Rows(u));` | ✗ unknown |

### Nested loops

**R3 · nested loops that fill a table** change the **goal list** twice. The inner loop writes `u`, so
at its head the verifier forgets every number in `u` except what the inner invariants say. So the
inner loop carries two: the outer invariant again (the finished rows), and the finished part of row
`i`. When the inner loop ends, that part is the whole row (the probe), and the outer invariant holds
for `i + 1`. Both misses are reported on the **outer** invariant. Placeholders: `u: array2<int>`,
the rule `p + q`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == p + q` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == p + q` |
| off R3 `invariant forall q :: 0 <= q < j ==> u[i, q] == i + q` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == p + q` |
| probe `assert forall q :: 0 <= q < u.Length1 ==> u[i, q] == i + q;` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** fill `u` with `Mix`, a ghost rule on the snapshot of `t`: the number itself
plus the one above and the one to the left. The code reads the three numbers with `Peek`, whose
`ensures` turns the sum into `Mix(Rows(t), i, j)` (R1). Only `u` is written, so `Rows(t)` means the
same table in every pass and equals `old(Rows(t))` with no invariant about it (R2, the probe). The
invariants are R3's pair with `Mix` as the rule.

| Experiment | Verifier |
|---|---|
| off W1 `requires t != u` | ✗ postcondition `ensures forall p, q :: 0 <= p < u.Length0 && 0 <= q < u.Length1 ==> u[p, q] == Mix(old(Rows(t)), p, q)` · ✗ invariant maintained `invariant forall q :: 0 <= q < j ==> u[i, q] == Mix(Rows(t), i, q)` |
| off W1 `invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == Mix(Rows(t), p, q)` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == Mix(Rows(t), p, q)` |
| off W1 `invariant forall q :: 0 <= q < j ==> u[i, q] == Mix(Rows(t), i, q)` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < u.Length1 ==> u[p, q] == Mix(Rows(t), p, q)` |
| probe `assert Rows(t) == old(Rows(t));` | ✓ known |

The first row is the single-buffer mistake: if `t` and `u` may be the same table, a later number is
computed from numbers that have already changed.

## Part 2 · `Run`

Statement: after `T` generations the returned buffer holds `Gen` of the grid that `a` held at the
start, and it is one of the two arrays you were given.

### From single cells to the whole grid

**R4 · a call of an extensionality lemma** changes the **context**. "Every number of `u` is right" is
a fact about `u[i, j]` (the first probe). `Rows(u) == …` is an equation between sequences whose
elements are sequences, and the verifier does not get it from the first by itself (the second
probe): it would have to compare the rows, and inside each row the numbers. A lemma proved once does
that (**extensionality**: two sequences with equal elements are equal). Call it with the array and
the grid value you want its snapshot to be. Placeholders: `t u: array2<int>` with
`u[i, j] == 2 * t[i, j]` everywhere; `Doubled(g)` is `g` with every number doubled.

| Experiment | Verifier |
|---|---|
| probe `assert forall i, j :: 0 <= i < u.Length0 && 0 <= j < u.Length1 ==> u[i, j] == Doubled(Rows(t))[i][j];` | ✓ known |
| probe `assert Rows(u) == Doubled(Rows(t));` | ✗ unknown |
| off R4 `RowsAre(u, Doubled(Rows(t)));` | ✗ postcondition `ensures Rows(u) == Doubled(Rows(t))` |

### Two names that trade places

**R5 · `x, y := y, x;` on array variables** changes the **context**. An array variable holds a
**reference**: it says which array, not what is in it. Both right-hand sides are read first, so the
names trade places and no number moves. Two assignments one after the other do not trade: both names
end on the same array (the last probe). In a loop that trades, `x` is not always `a` (the first
probe). The set equation `{x, y} == {a, b}` says "`x` and `y` are `a` and `b`, in one order or the
other", and with `a != b` it gives `x != y`. Placeholders: `a b: array<int>` with `a != b`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant {x, y} == {a, b}` | ✗ postcondition `ensures x == a \|\| x == b` |
| probe `assert x == a;` | ✗ unknown |
| probe `assert x != y;` | ✓ known |
| probe `assert {x, y} == {a, b};` | ✗ unknown |

### Counting rounds

**R6 · an invariant "after `t` rounds the state is `F(start, t)`"** changes the **goal list**. The
code does one round at a time; the ghost function that counts rounds appears only in the invariant
and the `ensures`. The new goal is one round: from `t` to `t + 1`, where `Twice(x, t + 1)` unfolds to
`2 * Twice(x, t)` by itself (the first probe). The loop overwrites the start value, so the invariant
must name it with `old` (the second probe). Placeholders: `c: array<int>`, `n: nat`; `Twice(x, n)` is
`x` doubled `n` times.

| Experiment | Verifier |
|---|---|
| off R6 `invariant c[0] == Twice(old(c[0]), t)` | ✗ postcondition `ensures c[0] == Twice(old(c[0]), n)` |
| probe `assert Twice(old(c[0]), t + 1) == 2 * c[0];` | ✓ known |
| probe `assert c[0] == old(c[0]);` | ✗ unknown |

### Worked combination

**W2 · R4 + R5 + R6:** `n` passes over a list with two arrays. `Pass(s)` adds to every number its left
neighbour, all at once; `Passes(s, n)` is `n` passes. The invariants are R5's set equation and R6's
"`x` holds the list after `t` passes". `OnePass` promises single numbers. For a plain list the
verifier lifts that to the whole list by itself (the second probe); for rows inside a list it does
not, and R4's lemma call stands at that place. Right after `OnePass`, `x` still holds the old list
(the first probe), so the trade is what makes the invariant true for `t + 1`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant x[..] == Passes(old(a[..]), t)` | ✗ postcondition `ensures x[..] == Passes(old(a[..]), n)` |
| probe `assert x[..] == Passes(old(a[..]), t);` | ✓ known |
| probe `assert y[..] == Pass(x[..]);` | ✓ known |
| off W2 `x, y := y, x;` | ✗ invariant maintained `invariant x[..] == Passes(old(a[..]), t)` |

## Traps

- **`NextCell` and `At` are ghost.** `dst[i, j] := NextCell(…);` is rejected before verification: "a
  call to a ghost function is allowed only in specification contexts". A sum of `At`s stored in a
  variable makes that variable ghost, and the error then says "ghost variables such as n are allowed
  only in specification contexts". Write the compiled twin (R1).
- **"Verification out of resource (StepInto)".** Give your one-cell function its `ensures` (R1). In
  the reference solution, deleting that line is enough to get this message.
- **The one-cell function needs three clauses before its `ensures`.** The bounds of `At` (without
  them: "function precondition could not be proved", at `Wrap` and at `At`), a grid that is not empty,
  and `reads` (without it: "insufficient reads clause to read array element").
- **Wrap both indexes.** Reading `a[i, j]` directly gives "index 0 out of range" and "index 1 out of
  range": the neighbour of row 0 is row `-1`.
- **Two buffers, always.** `StepInto(cur, cur)` fails with "a precondition for this call could not be
  proved", at `src != dst`. Reading a neighbour from `dst` fails on the finished part of row `i`.
- **"cur is a or b, and nxt is a or b" is too weak.** Both could then be the same buffer, and the
  call fails at `src != dst`. The set equation rules that out (R5).
- **`old` in the content invariant.** `a` itself is overwritten by the loop. With `Grid(a)` instead of
  `old(Grid(a))` the invariant is not maintained, and the second `ensures` fails as well (R6).
- **An aggregate assignment skips the loops.** `forall i, j | 0 <= i < h && 0 <= j < w { dst[i, j] := …; }`
  writes all cells at once and needs no invariant. It verifies, and the spec cannot forbid it, but it
  skips half of the exercise. Write the two loops.
- **Copying the new grid back instead of swapping** also verifies. It writes every cell twice per
  generation, which is what the ping-pong avoids; the spec cannot see the difference.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| rows, columns, one cell of a 2-D array | `t.Length0`, `t.Length1`, `t[i, j]` | R3 |
| compute the value of a ghost function | a compiled function with `reads t` and `ensures F(t, …) == GhostF(Snapshot(t), …)` | R1 |
| keep facts about the array you read | `requires t != u`, write only `u` | R2 |
| fill a 2-D array | `for i := 0 to u.Length0 { for j := 0 to u.Length1 { u[i, j] := …; } }` | R3 |
| inner invariants of a nested loop | the outer invariant restated, plus the finished part of row `i` | R3, W1 |
| from "every cell is right" to "the snapshot is g" | call the extensionality lemma with the array and `g` | R4 |
| trade two buffers | `x, y := y, x;` in one assignment | R5 |
| "x and y are a and b in some order" | `invariant {x, y} == {a, b}` | R5 |
| the state after `t` rounds | an invariant with `F(old(start), t)` | R6, W2 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
