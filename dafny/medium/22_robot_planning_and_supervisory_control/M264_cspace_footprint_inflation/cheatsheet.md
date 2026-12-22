# M264 · Configuration space of a square robot: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, datatypes, `for` loops with invariants,
`forall` in specs, and reading an `array2` (M263). **New here:** two nested loops over a
rectangle with one invariant per loop, a witness `assert` that refutes a `forall`, allocating an
`array2` with `new`, and restating the outer invariant in an inner loop that writes the array.

**The domain in one paragraph.** A planner that treats the robot as a single point is simple, but
a real robot has a size. The standard fix is the configuration space: describe the robot by one
reference point (here the cell under its top-left corner) and mark every reference position at
which the robot's body would hit an obstacle or leave the map. Planning the point in that new map
is planning the whole robot. For a k by k square that only translates (no rotation), each obstacle
cell (a, b) blocks exactly the configurations (r, c) with a - k + 1 <= r <= a and
b - k + 1 <= c <= b: the obstacle grown by the footprint (its Minkowski sum with the footprint
reflected through the reference point, offsets -(k-1) .. 0 on each axis). Robot stacks call this
"inflating" the map. The model: `Cell(r, c)` over integers, `occ: array2<bool>` with `true` =
occupied, and the configuration-space map `cf: array2<bool>` with `true` = free, one entry per
configuration whose footprint fits inside `occ` (`occ.Length0 - k + 1` by `occ.Length1 - k + 1`).
`Cell` is word for word the text of E140 (Grid neighbours, 4-connected) and `Free` the text of
M263 (Occupancy-grid path checker); `FootFree` is new here. Rotation, non-square footprints,
inflation by a safety margin and the planner itself are not modelled.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M264` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or, for the end of the method, at the body's opening `{`), what the verifier knows does not imply that `ensures`. Each failing `ensures` is reported once, at one return path | a missing invariant (R1), or a missing witness at `return false` (R2) |
| this invariant could not be proved to be maintained by the loop | one pass of the body can end without the invariant holding for the next pass | for an outer invariant: the inner loop's invariant is missing or too weak (R1), or the inner loop writes the array and does not restate it (R4); for an inner one: the body lacks the test that returns early |
| this loop invariant could not be proved on entry | the invariant is false (or unknown) before the loop's first pass | the invariant of the enclosing loop that would give it (R4, W2) |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| a call to a ghost predicate is allowed only in specification contexts | compiled code calls `FootFree` or `Free` | call `CheckFoot`, or read `occ` directly |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure that goes down on every pass | use `for` loops with an early `return` (see Traps) |
| out-parameter 'ok' (or 'cf'), which is subject to definite-assignment rules, might be uninitialized at this return point | a path ends without assigning the result (the stub's empty body) | assign it on every path |

---

## Part 1 · `CheckFoot`

Statement: given a configuration `x` whose footprint lies inside the grid (the `requires`),
return whether all `k * k` cells of the footprint are `Free`. The `ensures` is an `<==>`, so both
answers need a reason: `true` needs every cell checked, `false` needs one cell that is not `Free`.
`FootFree` is a `ghost predicate` with `reads occ`, a `forall` over `Free`; the code reads
`occ[i, j]` itself. No bounds test is needed: the `requires` puts every footprint cell inside the
grid.

### Scanning a rectangle

**R1 · two nested `for` loops over a rectangle** change the **goal list**: each loop has its own
invariant. The outer one covers the whole rows before `a`; the inner one covers row `a` up to
column `b`. When the inner loop ends (`b` at the last column) its invariant is all of row `a`, and
together with the outer invariant that is the outer invariant at `a + 1`. The inner loop assigns
nothing but `b`, so the outer invariant stays known inside it without being restated (compare
R4). Placeholders: `m: array2<int>`, the bound `cap`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall a', b :: 0 <= a' < a && 0 <= b < m.Length1 ==> m[a', b] <= cap` | ✗ postcondition `ensures ok ==> forall a, b :: 0 <= a < m.Length0 && 0 <= b < m.Length1 ==> m[a, b] <= cap` · ✗ postcondition `return true;` |
| off R1 `invariant forall b' :: 0 <= b' < b ==> m[a, b'] <= cap` | ✗ invariant maintained `invariant forall a', b :: 0 <= a' < a && 0 <= b < m.Length1 ==> m[a', b] <= cap` |
| probe `assert forall b' :: 0 <= b' < m.Length1 ==> m[a, b'] <= cap;` | ✓ known |
| probe `assert forall a', b :: 0 <= a' < a + 1 && 0 <= b < m.Length1 ==> m[a', b] <= cap;` | ✓ known |

The two `✗ postcondition` items of the first row are one error: it points at `return true;` with
the `ensures` as related location. The probes sit after the inner loop: first the whole row `a`,
then the outer invariant for the next pass.

Write the invariants in index form (`forall a, b :: lo <= a < i && … ==> P(a, b)`). For an
`array2` this is the only form: Dafny has no 2-D slice. It is also the form of the spec
(`FootFree`, the third `ensures` of `Inflate`), so each invariant is that same text with the bound
replaced by the loop variable, and at the loop's end the verifier matches the two with no step.

### Refuting a `forall`

**R2 · `assert !Cool(img, Px(u, v), t);`** changes the **context**: it names the pixel that breaks
a `forall`. To prove "not every pixel is Cool" the verifier needs one pixel that is not, and it
tries only terms already in the proof. `img[u, v] >= t` is known (the probe), but the term
`Cool(img, Px(u, v), t)` is not there until you write it; the assert puts it in, and `AllCool`'s
`forall` is then refuted at that pixel. In the exercise the pixel is the occupied cell
`Cell(i, j)` and the predicate is `Free`. Placeholders: `img: array2<int>`, the pixel `(u, v)`
inside the image with a reading `>= t`.

| Experiment | Verifier |
|---|---|
| probe `assert img[u, v] >= t;` | ✓ known |
| off R2 `assert !Cool(img, Px(u, v), t);` | ✗ postcondition `ensures !AllCool(img, t)` |

### Worked combination

**W1 · R1 + R2:** is every pixel of the image `Cool`? Invariants: the rows before `a` are `Cool`,
and row `a` up to column `b` (R1). Body: a hot pixel is the witness; name it, then return `false`
(R2). After the loops the outer invariant at `a = img.Length0` is `AllCool`'s body.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall b' :: 0 <= b' < b ==> Cool(img, Px(a, b'), t)` | ✗ invariant maintained `invariant forall a', b :: 0 <= a' < a && 0 <= b < img.Length1 ==> Cool(img, Px(a', b), t)` |
| off W1 `assert !Cool(img, Px(a, b), t);` | ✗ postcondition `ensures ok <==> AllCool(img, t)` · ✗ postcondition `return false;` |

`CheckFoot` is W1 with the loops moved onto the footprint: rows `x.r` to `x.r + k`, columns `x.c`
to `x.c + k`, and the test `occ[i, j]` for the hot pixel.

## Part 2 · `Inflate`

Statement: allocate a fresh `cf` with `occ.Length0 - k + 1` rows and `occ.Length1 - k + 1`
columns, and fill it so that `cf[r, c]` is `true` exactly when the footprint at `Cell(r, c)` is
free. The size is every configuration whose footprint fits: `r + k <= occ.Length0` means
`r <= occ.Length0 - k`. The `requires 1 <= k <= …` makes both sizes at least 1. `FootFree` is
ghost, so each entry comes from a call to `CheckFoot`; the call's `requires` holds with no step
inside the loops, because `r < cf.Length0` gives `r + k <= occ.Length0`. A method call gives its
`ensures` and nothing about its body (see `ANNOTATION_EFFECTS.md`, "a method call").

### Allocating the map

**R3 · `g := new bool[m, n]`** changes the **context**: afterwards `g.Length0 == m`,
`g.Length1 == n`, and `fresh(g)`, so `g` differs from every array the method was given. A method may
write the cells of an array it allocated without a `modifies` clause. Placeholders: sizes `m n: nat`,
an older array `prev`.

| Experiment | Verifier |
|---|---|
| probe `assert g.Length0 == m && g.Length1 == n;` | ✓ known |
| probe `assert g != prev;` | ✓ known |

### Filling it

**R4 · restate the outer invariant in an inner loop that writes the array.** An inner loop that
writes an array changes the **context** at its head: the verifier forgets every cell of that array,
including the rows the outer invariant was about. Restating the outer invariant as an inner
invariant carries it through. (R1's inner loop writes nothing, so there it is not needed.)
Placeholders: `g: array2<int>` filled with `g[a, b] == a + b`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall a', b' :: 0 <= a' < a && 0 <= b' < n ==> g[a', b'] == a' + b'` | ✗ invariant maintained `invariant forall a', b :: 0 <= a' < a && 0 <= b < n ==> g[a', b] == a' + b` |

The error lands on the outer invariant: after the inner loop, the verifier no longer knows the
earlier rows.

### Worked combination

**W2 · R3 + R4:** a fresh hot-pixel map with `hot[a, b]` exactly when pixel `(a, b)` is not `Cool`.
Allocate it with the image's size (R3). Outer invariant: the rows before `a` are right. Inner
invariants: the outer one restated (R4), and row `a` up to `b`. Writing `hot` never changes
`Cool(img, …)`, because `hot` is fresh, so `hot != img`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall a', b :: 0 <= a' < a && 0 <= b < hot.Length1 ==> (hot[a', b] <==> !Cool(img, Px(a', b), t))` | ✗ postcondition `ensures forall a, b :: 0 <= a < hot.Length0 && 0 <= b < hot.Length1 ==>` · ✗ invariant on entry `invariant forall a', b' :: 0 <= a' < a && 0 <= b' < hot.Length1 ==> (hot[a', b'] <==> !Cool(img, Px(a', b'), t))` |
| off W2 `invariant forall b' :: 0 <= b' < b ==> (hot[a, b'] <==> !Cool(img, Px(a, b'), t))` | ✗ invariant maintained `invariant forall a', b :: 0 <= a' < a && 0 <= b < hot.Length1 ==> (hot[a', b] <==> !Cool(img, Px(a', b), t))` |
| probe `assert Cool(img, Px(a, b), t) == old(Cool(img, Px(a, b), t));` | ✓ known |

Without the outer invariant there are two errors: the postcondition (pointing at the method body's
opening `{`), and the restated invariant can no longer be proved on entry to the inner loop,
because nothing gives it. The probe shows that writing `hot[a, b]` leaves `Cool` unchanged.

`Inflate` is W2 with two changes: the sizes are `occ.Length0 - k + 1` by `occ.Length1 - k + 1`,
and each entry is `CheckFoot`'s answer in place of `img[a, b] >= t`.

## Traps

- **`Free` and `FootFree` are ghost.** `cf[r, c] := FootFree(occ, k, Cell(r, c));` is rejected
  before verification: "a call to a ghost predicate is allowed only in specification contexts".
  Call `CheckFoot`, which reads `occ` itself.
- **`return false` needs a witness.** Without `assert !Free(occ, Cell(i, j));` before it, Dafny
  reports "a postcondition could not be proved on this return path" at `return false;`. The
  verifier knows `occ[i, j]`, but refuting `FootFree`'s `forall` needs the term
  `Free(occ, Cell(i, j))`, which only the assert mentions (R2).
- **Restate or not.** `CheckFoot`'s inner loop writes nothing, so its outer invariant survives with
  no restating; dropping the inner invariant there gives "this invariant could not be proved to be
  maintained by the loop" on the outer invariant. `Inflate`'s inner loop writes `cf`, so it must
  restate the outer invariant (R4): without the restated line, or without the row-`r` invariant,
  the same error lands on the outer loop's invariant.
- **Each failing `ensures` is reported once, at one return path.** In `CheckFoot`, dropping the
  outer invariant, or both invariants, gives one error at `return true;`. The missing witness
  shows at `return false;` only when that is the one failing path.
- **Index form, with the spec's bounds.** Write every invariant as
  `forall a, b :: lo <= a < i && … ==> …` (an `array2` has no slices, so there is no other form):
  it is the spec's text with the bound replaced by the loop variable, so the end of each loop
  closes with no step.
- **`while … && ok` does not terminate by itself.** Scanning with
  `while i < x.r + k && ok` and increasing `i` only when `ok` holds gives "cannot prove
  termination; try supplying a decreases clause for the loop", once per such loop. Use `for`
  loops and `return false` at the first occupied cell.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| scan a rectangle | `for a := lo0 to hi0 { for b := lo1 to hi1 { … } }` | R1 |
| "every row before `a` is good" | `invariant forall a', b :: lo0 <= a' < a && lo1 <= b < hi1 ==> P(a', b)` (outer) | R1 |
| "row `a` is good up to `b`" | `invariant forall b' :: lo1 <= b' < b ==> P(a, b')` (inner) | R1 |
| prove `!(forall … P(…))` at `return false` | `assert !P(bad);` naming the bad element first | R2 |
| a new 2-D array | `g := new bool[m, n];` (then `g.Length0 == m`, `g.Length1 == n`, `fresh(g)`) | R3 |
| keep outer facts across an inner loop that writes `g` | repeat the outer invariant as an inner invariant | R4 |
| writing a fresh array leaves a predicate that reads another array unchanged | nothing: `fresh` gives `g != img` | W2 |
| use a ghost predicate's value in code | call a method whose `ensures` is `ok <==> P(…)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
