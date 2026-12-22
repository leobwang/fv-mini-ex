# H158 · In-place Life with two line buffers equals the double-buffered step: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method whose name starts with
**Rn** there (R7 is `Zeroed` with two methods, W1 `W1_add_above`, W2 `W2_grows`). Toggle its step and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays, `old`,
ghost functions; two-dimensional arrays (`a.Length0` rows, `a.Length1` columns, cell `a[i, j]`) and
nested loops over them, as in M278. **New here:** an array that holds two versions of its contents in
the middle of a pass, scratch storage for what the pass overwrites, `modifies` on a loop, `ghost`
parameters, and invariants that you design yourself, as named predicates shared by several methods.

**The domain in one paragraph.** The **Game of Life** is a **cellular automaton**: a grid of cells,
each alive or dead, where one step changes all cells at once by a rule on the 8 neighbours. "At once"
is the difficulty: every new cell is computed from OLD neighbours. **Double buffering** keeps the old
grid whole and writes the new one elsewhere (M278). That doubles the memory. A **line buffer** is an
array as long as one row; with two of them, one step can be made **in place**, in the array that holds
the grid. Image filters over a 3 x 3 window on small devices use the same trick. The border here is
**dead**: every cell outside the grid counts as dead. (M278's grid is a torus, where row 0 is also a
neighbour of the last row; in place, that would need more saved rows.)

| Name | Meaning |
|---|---|
| `Cells` | a grid value: a sequence of rows of `bool`, `true` = alive |
| `Rect(g, h, w)` | `g` has `h` rows of `w` cells |
| `Grid(a)` | the ghost snapshot of `a`: the grid value it holds now |
| `Bit(b)` | 1 if `b`, else 0 (code may use it) |
| `At(g, i, j)` | 1 if the cell in row `i`, column `j` of `g` is alive; 0 if it is dead or outside `g` |
| `N8(g, i, j)` | the number of live cells among the 8 neighbours of `(i, j)`; `opaque` |
| `Rule(alive, n)` | the new cell: alive with 3 live neighbours, or with 2 if it was alive (code may use it) |
| `NextCell(g, i, j)` | the cell `(i, j)` one step after `g` |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H158` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that says it at the last round (R2, R7), the `reveal` (R5), or a wrong value in the code (R3, R4) |
| this loop invariant could not be proved on entry | the invariant is false, or not known, before the first pass | prepare the state (clear the buffer), or keep the loop before it from forgetting (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next round | an invariant for the other version (R2), the saved value (R3), or the trade (R8) |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing goal | look at which of your predicates it is, and whether it says enough (R7) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` | the invariant that says it (R7, R8) |
| call might violate context's modifies clause | the callee writes an array that the verifier cannot show to be one you may write | the set equation (R8) |
| index out of range; index 0 (or 1) out of range | an index is not known to be in bounds; in `a[i, j]`, 0 is the row and 1 the column | a guard (R4) |
| insufficient reads clause to read array element | a predicate reads an array that its `reads` does not list | `reads a` (R7) |
| a call to a ghost function is allowed only in specification contexts | code computes with a ghost function | compute the value from the arrays |
| Verification out of resource | the verifier gave up within its limit: too many facts and paths in one method | smaller methods with contracts, above all one for the counting (R6, R7); a formula kept closed (R5) helps less |

---

## Part 1 · `StepInPlace`

Statement: `a` is overwritten, and at the end every cell of it is the `NextCell` of the grid it held at
the start. The two buffers are scratch: you may write them, and nothing is promised about them.

In the middle of the pass, at row `i` and column `j`, the array looks like this (`n` = already new, `o` =
still old, `X` = the cell at `(i, j)`):

```
  row i - 1    n n n n n n
  row i        n n X o o o
  row i + 1    o o o o o o
```

`X` needs its 8 OLD neighbours. Four of them have been overwritten: the three above it and the one to
its left. So one buffer holds the old row `i - 1` and the other the old row `i`. Which cells are new,
which are old, and what each buffer holds: that is the whole invariant.

### A loop writes less than the method

**R1 · `modifies b` on a loop** changes the **context**. The method may write two arrays. A loop that
writes an array may, as far as the verifier knows, write each of them, so at the loop head it forgets
the contents of both. The clause says which one the loop writes, and the other keeps its contents. What
the loop does with `b` itself is still known only through an invariant (the probe). Placeholders:
`a b: array<int>` with `a != b`, `modifies a, b`.

| Experiment | Verifier |
|---|---|
| off R1 `modifies b` | ✗ postcondition `ensures a[0] == old(a[0])` |
| probe `assert forall k :: 0 <= k < b.Length ==> b[k] == 0;` | ✗ unknown |

### Updating in place

**R2 · an in-place pass** changes the **goal list**: in the middle of the pass the array holds two
versions, new numbers before `j` and old ones from `j` on, and the loop needs an invariant for each
part. The part about the old numbers is easy to forget, because the `ensures` does not mention it; the
error then shows up on the other part. `old(a[k])` is the number `a` held at `k` when the method
started. Placeholders: `a: array<int>`, the rule "twice the old number".

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < j ==> a[k] == 2 * old(a[k])` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * old(a[k])` |
| off R2 `invariant forall k :: j <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < j ==> a[k] == 2 * old(a[k])` |
| probe `assert a[j] == old(a[j]);` | ✗ unknown |

The probe stands after the write: position `j` is new by then.

**R3 · a scratch variable for what the pass overwrites** changes the **context**. The new number at
`j` needs the OLD number at `j - 1`, which the pass has just overwritten (the probe: `a` no longer has
it). So save each number before the write, and say in an invariant WHICH old number the variable
holds. Without the invariant the variable is just some number. Placeholders: `left` is the scratch
variable; `Val(a, k)` is the number at `k`, or 0 outside `a`, so `old(Val(a, j - 1))` makes sense at
`j = 0` too.

| Experiment | Verifier |
|---|---|
| off R3 `invariant left == old(Val(a, j - 1))` | ✗ invariant maintained `invariant forall k :: 0 <= k < j ==> a[k] == old(a[k]) + old(Val(a, k - 1))` |
| probe `assert Val(a, j - 1) == old(Val(a, j - 1));` | ✗ unknown |
| off R3 `left := x;` | ✗ invariant maintained `invariant left == old(Val(a, j - 1))` |

### Reading next to a border

**R4 · a guarded read** changes the **context** of the read: inside `if 0 < j { … }` the index `j - 1`
is known to be in range. Where the guard is false nothing is added, and that is right, because the
total ghost function is 0 there: the verifier sees it by unfolding `Val`. Forgetting one neighbour is a
postcondition error, reading without a guard an index error. Placeholders: `t: array<int>`,
`0 <= j < t.Length`, the sum `n`.

| Experiment | Verifier |
|---|---|
| off R4 `if 0 < j { n := n + t[j - 1]; }` | ✗ postcondition `ensures n == Val(t, j - 1) + Val(t, j + 1)` |
| off R4 `if j + 1 < t.Length { n := n + t[j + 1]; }` | ✗ postcondition `ensures n == Val(t, j - 1) + Val(t, j + 1)` |
| probe `n := t[j - 1];` | ✗ index `n := t[j - 1];` · ✗ postcondition `ensures n == Val(t, j - 1) + Val(t, j + 1)` |

### A formula that stays closed

**R5 · `reveal Price();`** changes the **context**: from here on the body of the `opaque` function is
known. The one method that computes the formula needs it. A method that only passes the value on does
not (`R5_closed` in the guide): equal arguments give equal values, whatever the formula is. Keeping it
closed there saves the verifier the work of unfolding it at every place the name occurs.
Placeholders: `Price(x, y, z)` is `3 * x + 5 * y + 7 * z`.

| Experiment | Verifier |
|---|---|
| probe `assert p == Price(x, y, z);` | ✗ unknown |
| off R5 `reveal Price();` | ✗ postcondition `ensures p == Price(x, y, z)` |

### Splitting the work over methods

**R6 · a `ghost` parameter** changes the **context** of a helper method. Inside a helper, `old(e)` means
`e` when the HELPER was called (the probe), and a caller in the middle of a loop has changed things by
then. So the caller stores the start value in a `ghost var` and passes it in. A ghost parameter
exists only for the verifier: code may not compute with it, and it costs nothing at run time.
Placeholders: `c: array<int>`, whose first number is a counter; `start` is its value when `R6_caller`
started; `k` is the number of calls made so far.

| Experiment | Verifier |
|---|---|
| off R6 `requires c[0] == start + k` | ✗ postcondition `ensures c[0] == start + k + 1` |
| probe `assert old(c[0]) == start;` | ✗ unknown |
| off R6 `R6_helper(c, k, start);` | ✗ invariant maintained `invariant c[0] == start + k` |

**R7 · a named predicate as an invariant** changes the **goal list** once per use. It says "how far the
pass has got" in one place, and the loop invariant and the contracts of helpers share it: a helper
takes `Zeroed(a, j)` to `Zeroed(a, j + 1)`. The verifier unfolds it by itself. It reads the array, so it
needs a `reads` clause. The first row is what a predicate that says too little looks like: the helper
still passes, and the error comes where the missing part is needed. Placeholders: `Zeroed(a, j)` says
that the first `j` numbers of `a` are 0.

| Experiment | Verifier |
|---|---|
| off R7 `&& (forall k :: 0 <= k < j ==> a[k] == 0)` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == 0` |
| off R7 `invariant Zeroed(a, j)` | ✗ precondition `R7_zero_next(a, j);` · ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == 0` |

### Two names that trade places

**R8 · `x, y := y, x;` on array variables** changes the **context**. An array variable holds a
**reference**: it says which array, not what is in it. Both right-hand sides are read first, so the
names trade places and no number moves. In a loop that trades, `x` is not always `p` (the first probe).
The set equation `{x, y} == {p, q}` says "`x` and `y` are `p` and `q`, in one order or the other"; with
`p != q` it gives `x != y` (the second probe). Placeholders: `p q: array<int>` with `p != q`.

| Experiment | Verifier |
|---|---|
| off R8 `invariant {x, y} == {p, q}` | ✗ postcondition `ensures x in {p, q}` |
| probe `assert x == p;` | ✗ unknown |
| probe `assert x != y;` | ✓ known |

### "Or" as an if-expression

**R9 · an if-expression as a condition** changes the **goal**: it says "or" by cases. "Earlier on the
clock" means an earlier hour, or the same hour and an earlier minute. As a condition: if the hours are
equal, compare the minutes, else compare the hours. It can stand wherever a `bool` can: in code, in an
invariant, in a predicate, and as the condition of another `if`, as here. Comparing only the hours gets
the equal case wrong (the probe). Placeholders: `h1`, `m1` and `h2`, `m2` are the hour and minute of two
times; `first` is 1 if the first time is earlier, else 2.

| Experiment | Verifier |
|---|---|
| off R9 `first := if (if h1 == h2 then m1 < m2 else h1 < h2) then 1 else 2;` | ✗ postcondition `ensures first == if 60 * h1 + m1 < 60 * h2 + m2 then 1 else 2` |
| probe `first := if h1 < h2 then 1 else 2;` | ✗ postcondition `ensures first == if 60 * h1 + m1 < 60 * h2 + m2 then 1 else 2` |

### Worked combinations

**W1 · R1 + R2 + R3:** add to every number of a table the OLD number above it, in place, with one line
buffer `top`. The pass goes row by row, left to right. Here the buffer itself holds two versions: at
column `j` it has the old row `i` before `j` (just saved) and the old row `i - 1` from `j` on (still to be
used). For row 0 the row above is all 0, so `top` is cleared first, by a loop that says it writes only
`top`: otherwise the verifier forgets that the table is still old. The outer invariants are R2's two
versions, for whole rows; the inner loop restates them and splits row `i` at `j`. `NumAt(t, r, c)` is the
number in row `r`, column `c` of `t`, or 0 outside `t`.

| Experiment | Verifier |
|---|---|
| off W1 `modifies top` | ✗ invariant on entry `invariant forall r, c :: i <= r < t.Length0 && 0 <= c < t.Length1 ==> t[r, c] == old(t[r, c])` |
| off W1 `invariant forall c :: 0 <= c < j ==> top[c] == old(t[i, c])` | ✗ invariant maintained `invariant forall c :: 0 <= c < top.Length ==> top[c] == old(NumAt(t, i - 1, c))` |
| off W1 `invariant forall c :: j <= c < top.Length ==> top[c] == old(NumAt(t, i - 1, c))` | ✗ invariant maintained `invariant forall c :: 0 <= c < j ==> t[i, c] == old(t[i, c]) + old(NumAt(t, i - 1, c))` |
| off W1 `top[j] := x;` | ✗ invariant maintained `invariant forall c :: 0 <= c < j ==> top[c] == old(t[i, c])` |

**W2 · R7 + R8:** a table read once, row by row, as from a stream: is every number at least as big as
the one above it? `prev` holds the row before, `row` receives the next one, and then the names trade
places. `IsRow(b, t, i)` says that `b` holds row `i` of `t`. The invariant says which row `prev` holds at the
start of a round. Reading the next row into `row` does not disturb it (the probe), because the set
equation of R8, which stands in this loop too, gives `prev != row`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant IsRow(prev, t, i - 1)` | ✗ invariant maintained `invariant ok <==> forall r, c :: 1 <= r < i && 0 <= c < t.Length1 ==> t[r - 1, c] <= t[r, c]` |
| probe `assert IsRow(prev, t, i - 1);` | ✓ known |
| off W2 `prev, row := row, prev;` | ✗ invariant maintained `invariant IsRow(prev, t, i - 1)` |

The exercise combines the two: a table updated in place, and two buffers that trade places.

## Traps

- **Two milestones pass at once.** While `Holds` and `Swept` are `true`, `LoadRow` and `SweepRow` verify
  with empty bodies, because their contracts say nothing. Fill the predicates first.
- **`Swept` has to speak about the old cells too.** The `ensures` does not mention them, but `LoadRow`
  copies old cells and `Neighbours` reads the row below. With the new cells only, both fail (R2).
- **`Swept` has to speak about row `i`.** With "rows before `i` are new, the others old", `SweepRow` fails
  twice: its invariant is not maintained, and its postcondition is not proved.
- **`||` is banned.** "In an earlier row, or in the same row and an earlier column" is an if-expression
  (R9): `if r == i then … else …`. One `forall` per region of the grid, joined with `&&`, works as well
  (the shape of W1's inner invariants). There a clause that reads `a[i, c]` needs `0 <= i < a.Length0`
  in front of it: after the last row `i` is `a.Length0`, and without it you see "index 0 out of range". For
  `x == p || x == q`, write `x in {p, q}`. For the number of rows, write `a.Length0`; `|g|` is banned.
- **The left neighbour in `a` is new.** `a[i, j - 1]` in `Neighbours` compiles and gives a wrong count; the
  error is on its postcondition. Read the buffer.
- **`above` starts with anything in it.** Row `-1` is dead, but `up` may hold live cells from an earlier
  use. Without the clearing loop the invariant about the row above fails on entry.
- **`old(Grid(a))` in a helper is not the grid at the start.** It is the grid when the helper was called.
  With `ensures n == N8(old(Grid(a)), i, j)` in `Neighbours` there are two errors: that postcondition,
  and `SweepRow`'s invariant `Swept` is not maintained. (If you add up the cells in another way, the
  first can be "Verification out of resource (Neighbours)" instead.) Use the ghost parameter (R6).
- **`above != cur` is too weak as an invariant.** The two calls then fail, the first one with "call might
  violate context's modifies clause": the references could be two other arrays. Write the set equation
  (R8).
- **`N8` and `NextCell` are ghost.** `n := N8(g, i, j);` is rejected before verification: "a call to a
  ghost function is allowed only in specification contexts".
- **`N8` is opaque.** Only `Neighbours` has to know what it adds up. The other methods pass the name
  along (R5). That makes the proof cheaper; it is not what keeps it inside the limit (next trap).
- **One big method runs out of resource.** The reference solution with every helper written out inside
  `StepInPlace`, and a `modifies` clause on each inner loop, gives "Verification out of resource
  (StepInPlace)": the guards double the paths through the body, next to all the invariants. (Without
  those clauses you get invariant errors first: each inner loop forgets what the other arrays hold,
  R1.) The counting is the part to keep in a method of its own: with only `Neighbours` split off, the
  same method verifies.
- **Passing without the buffers.** Recursion can hide a second grid: a method that computes the new cell
  `(i, j)`, calls itself for the next cell and only then writes keeps the whole new grid on the call
  stack, and it verifies. A copy of the grid collected cell by cell in a list would give the right cells
  too. The spec cannot reject these, because it sees only the cells, but they need as much memory as a
  second grid. `BANNED` stops only the short versions. Use loops and the two buffers.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe can
  pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what it
  knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop that leaves the other arrays alone | `for … modifies b invariant … { … }` | R1 |
| the state in the middle of an in-place pass | one invariant for the new part, one for the old part | R2, W1 |
| an old value that the pass overwrites | save it first, with an invariant that says which old value it is | R3, W1 |
| "nothing outside the grid" in a spec | a total ghost function that is 0 outside | R3, R4 |
| read a neighbour that may not exist | `if 0 < j { n := n + …; }` | R4 |
| the body of an `opaque` function | `reveal F();`, only in the method that computes it | R5 |
| the start state inside a helper | `ghost var g := Snapshot(a);` in the caller, a parameter `ghost g: T` in the helper | R6 |
| one invariant for loops and helpers | `ghost predicate P(a, …) reads a { … }` | R7 |
| trade two buffers | `x, y := y, x;` in one assignment | R8, W2 |
| "x and y are p and q in some order" | `invariant {x, y} == {p, q}` | R8 |
| "or" without `\|\|` | `if c then A else B`, `x in {p, q}` | R9 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
