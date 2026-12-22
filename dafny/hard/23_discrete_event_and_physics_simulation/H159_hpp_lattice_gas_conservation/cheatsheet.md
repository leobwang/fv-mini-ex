# H159 · The HPP lattice gas conserves mass and momentum exactly: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_price`, R2 `R2_reveal`, R3 `R3_cool` with its helper `SameBill`, R4
`R4_concat`, R5 `R5_swap`, R6 `R6_front`, R7 `R7_slip`, R8 `R8_house` with its helper `BillSplits`,
W1 `W1_ends`, W2 `W2_house` with its helper `SameHouse`). Toggle its step and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices, sequence
comprehensions `seq(n, i requires 0 <= i < n => e)`, induction by a recursive lemma call, and
`assert s == t;` to compare two sequences element by element (M280 has all of these). **New here:** a
function as an argument of another function or lemma, `opaque` functions and `reveal`, a sum that
does not change when its list is moved around a circle, sums on two levels (rows of a grid), and a
proof that you cut into helper lemmas yourself.

**Symbols.** A **lattice gas** is a cellular automaton for a fluid: particles of mass 1 sit in the
cells of a grid and all move at once. In the **HPP** model (Hardy, de Pazzis and Pomeau, 1973) each
particle flies north, east, south or west, one cell per step. A **channel** is one of these four
places in a cell. A quantity is **conserved** when a step does not change its total.

| Name | Meaning |
|---|---|
| `Cell(n, e, s, w)` | one cell: is there a particle flying north, east, south, west? |
| `g`, `h`, `w` | the grid `g` has `h` rows of `w` cells (`Rect(g, h, w)`); row 0 is the north edge, column 0 the west edge |
| `Wrap(i, n)` | the torus: index `-1` is `n - 1`, and index `n` is `0` |
| `Collide(c)` | north + south alone in a cell becomes east + west, and back; any other cell is unchanged |
| `CollideAll(g, h, w)` | `Collide` in every cell |
| `Incoming(g, h, w, i, j)` | the particles that arrive in cell `(i, j)`: the north-flyer from the row below, the east-flyer from the column to the left, and so on |
| `Stream(g, h, w)` | every particle moved on by one cell |
| `Step(g, h, w)` | `Stream` after `CollideAll` |
| `q: Cell -> int` | a quantity: any function that gives a number for a cell |
| `RowSum(r, q)`, `Total(g, q)` | `q` added up over a row, and over the grid |
| `B(b)` | 1 for `true`, 0 for `false` |
| `Mass`, `Px`, `Py` | the number of particles; east-flyers minus west-flyers; north-flyers minus south-flyers |
| `InN`, `InE`, `InS`, `InW` | the four channels as quantities (given, outside the spec) |
| `Sum(s)` | the sum of a list of numbers (given) |
| `FromPrev(s)`, `FromNext(s)` | `s` moved around its circle by one place: place `j` takes the value of place `j - 1`, or `j + 1` (given) |

Two steps on a 3 x 3 grid, with one particle flying east in cell (1, 0) and one flying west in cell
(1, 2):

| After | Particles | `Mass` | `Px` | `Py` |
|---|---|---|---|---|
| 0 steps | east at (1, 0), west at (1, 2) | 2 | 1 - 1 = 0 | 0 |
| 1 step | east and west, both at (1, 1) | 2 | 1 - 1 = 0 | 0 |
| 2 steps | they collided: north at (0, 1), south at (2, 1) | 2 | 0 | 1 - 1 = 0 |

The totals stay. The cells do not: cell (1, 0) has `Px == 1` before the first step and 0 after it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H159` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the missing lemma call or `assert` |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for every index | a call in the body, at that index (W2) |
| a precondition for this call could not be proved (+ related location: the `requires`) | the facts that the lemma needs are not known at the call | a `reveal` (R2); or the lemma is not true for this argument (R1) |
| assertion might not hold | the asserted fact is not known there | a `reveal` in `by { … }` (R6), or check the indexes at both ends |
| index out of range; upper bound below lower bound or above length of sequence | `s[n]` or `s[..n]` with `n` not known to be in range | the case of the empty list first |
| Verification out of resource; or, on a busy machine, Verification of '…' timed out after 30 seconds | the verifier gave up before it found a proof or a gap. It does not say what is missing. The two mean the same here: which limit is hit first depends on the speed of the machine | supply the missing call; if none is missing, move an assert into a lemma of its own: see Traps |

---

## Part 1 · `Conserve`

Statement: one step of the gas keeps the totals of `Mass`, `Px` and `Py`. The two phases do so for
different reasons. A collision keeps each quantity in every single cell, so its total stays. Streaming
changes the cells, but each channel's particles only change places, so the four channel totals stay.
`Mass`, `Px` and `Py` are combinations of the four channels.

### Quantities and hidden bodies (`Conserve`, `CollideTotal`)

**R1 · a function as an argument** changes the **goal list**. A named function written without
arguments, such as `Price`, is a value of type `Dish -> int`, and a lemma can take it for a parameter
`q`. What the lemma requires of every `q` becomes a goal about `Price` at the call. If it can be read off
the bodies (`Price` and `Cool` here), there is nothing to write. For a function that does not fit, the
call itself fails: `Cool` changes `Hot`. Placeholders: `t: Table`, the functions `Price` and `Hot`.

| Experiment | Verifier |
|---|---|
| probe `assert forall d: Dish :: Price(Cool(d)) == Price(d);` | ✓ known |
| probe `R3_cool(t, Hot);` | ✗ precondition `R3_cool(t, Hot);` |
| off R1 `R3_cool(t, Price);` | ✗ postcondition `ensures Bill(CoolAll(t), Price) == Bill(t, Price)` |

**R2 · `reveal CoolAll();`** changes the **context**. The body of an `opaque` function is hidden. Its
`ensures` (the length) is always known; its elements are known only after a `reveal`. The exercise's
`CollideAll`, `Stream`, `FromPrev` and `FromNext` are opaque. That is a help: a lemma that does not
need the cells is not slowed down by them. Placeholders: `t: Table`, an index `i`.

| Experiment | Verifier |
|---|---|
| probe `assert \|CoolAll(t)\| == \|t\|;` | ✓ known |
| probe `assert CoolAll(t)[i] == Cool(t[i]);` | ✗ unknown |
| off R2 `reveal CoolAll();` | ✗ postcondition `ensures CoolAll(t)[i].price == t[i].price` |

**R3 · a congruence lemma** changes the **context**: equal values at every index give equal sums. The
verifier may know every single value and still not know the sum, because that takes an induction. State
it as a lemma of its own (`SameBill`). Its body stays empty, since Dafny does the induction; the step
is the call. The two lists need not be equal, only their `q`-values. Placeholders: `t: Table`,
`q: Dish -> int`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < \|t\| ==> q(CoolAll(t)[i]) == q(t[i]);` | ✓ known |
| off R3 `SameBill(CoolAll(t), t, q);` | ✗ postcondition `ensures Bill(CoolAll(t), q) == Bill(t, q)` |

### A sum of the same numbers in another order (`ShiftSum`)

**R4 · the sum of `s + t`** is an induction on `t`, because `Add` takes the last element off. The
asserts change the **context**: `s + t` without its last element is `s` plus a shorter `t`, and
`s + []` is `s`. In the guide `{:induction false}` turns Dafny's own induction off, so that the
recursive call is a step too; in your lemma you may leave the call out. Placeholders:
`s t: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert s + t == s;` | ✗ postcondition `ensures Add(s + t) == Add(s) + Add(t)` |
| probe `assert (s + t)[\|s + t\| - 1] == t[\|t\| - 1];` | ✓ known |
| off R4 `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | ✗ postcondition `ensures Add(s + t) == Add(s) + Add(t)` |
| off R4 `R4_concat(s, t[..\|t\| - 1]);` | ✗ postcondition `ensures Add(s + t) == Add(s) + Add(t)` |

**R5 · the same pieces in another order.** Two calls of R4 give the sums of `s[k..] + s[..k]` and of
`s[..k] + s[k..]`. The assert changes the **context**: it says that the second one is `s`. Without it
R4's fact is about another expression. Both calls are needed here because each piece can have any length.
Where the second piece is a single number, `a + [x]`, the call is not needed: `Add` takes the last number
off by itself. Placeholders: `s: seq<int>`, `k: nat` with `k <= |s|`.

| Experiment | Verifier |
|---|---|
| off R5 `R4_concat(s[k..], s[..k]);` | ✗ postcondition `ensures Add(s[k..] + s[..k]) == Add(s)` |
| off R5 `R4_concat(s[..k], s[k..]);` | ✗ postcondition `ensures Add(s[k..] + s[..k]) == Add(s)` |
| off R5 `assert s == s[..k] + s[k..];` | ✗ postcondition `ensures Add(s[k..] + s[..k]) == Add(s)` |

**R6 · a comprehension written as a `+`** changes the **context**. R4 speaks only about sums of the
form `Add(a + b)`, so first say which two pieces the comprehension consists of. The assert compares
element by element, and for that it needs the body: `by { reveal Front(); }` shows it to this one assert
only. In a larger proof the verifier can run out of resource although this step is right; then the
equation goes into a lemma of its own (Traps). Placeholders: `x: int`, `s: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert Front(x, s) == [x] + s;` | ✗ unknown |
| off R6 `assert Front(x, s) == [x] + s by { reveal Front(); }` | ✗ postcondition `ensures Add(Front(x, s)) == x + Add(s)` |
| off R6 `R4_concat([x], s);` | ✗ postcondition `ensures Add(Front(x, s)) == x + Add(s)` |

### Two levels (`Linear`, `StreamChannels`)

**R7 · from one recursive sum to another.** `Bill` adds up dishes, `Add` adds up numbers. `Slip(t, q)`
is the list of the numbers, and the lemma says that the bill is their sum. Then every lemma about
lists of numbers is of use for bills. The step changes the **context**: the slip without its last
number is the slip of the table without its last dish. Placeholders: `t: Table`, `q: Dish -> int`.

| Experiment | Verifier |
|---|---|
| probe `assert Slip(t, q)[\|t\| - 1] == q(t[\|t\| - 1]);` | ✓ known |
| off R7 `assert Slip(t, q)[..\|t\| - 1] == Slip(t[..\|t\| - 1], q);` | ✗ postcondition `ensures Bill(t, q) == Add(Slip(t, q))` |

**R8 · one lemma per level** changes the **context**. `BillSplits` is an induction over the dishes of
one table, with an empty body. `R8_house` is an induction over the tables. Dafny does each of the two
alone, but not the first one inside the second: the fact about the last table needs a call.
Placeholders: `ts: seq<Table>`.

| Experiment | Verifier |
|---|---|
| off R8 `BillSplits(ts[\|ts\| - 1]);` | ✗ postcondition `ensures House(ts, Both) == House(ts, Price) + House(ts, Kcal)` |

### Worked combinations

**W1 · R4 + R5 + R7:** two tables of the same length, where the first and the last place have changed
their `q`-values and all others have kept theirs. The relation is given only through `q`, index by index;
the dishes may differ. The plan: write both slips as sums of the same pieces, use the lemma about lists
of numbers for each, and get back to the bills with R7.

| Experiment | Verifier |
|---|---|
| probe `assert Slip(u, q)[0] == v[n];` | ✓ known |
| off W1 `assert v == [v[0]] + (mid + [v[n]]);` | ✗ postcondition `ensures Bill(u, q) == Bill(t, q)` |
| off W1 `assert Slip(u, q) == [v[n]] + (mid + [v[0]]);` | ✗ postcondition `ensures Bill(u, q) == Bill(t, q)` |
| off W1 `R4_concat([v[0]], mid + [v[n]]);` | ✗ postcondition `ensures Bill(u, q) == Bill(t, q)` |
| off W1 `R4_concat([v[n]], mid + [v[0]]);` | ✗ postcondition `ensures Bill(u, q) == Bill(t, q)` |
| off W1 `R7_slip(t, q);` | ✗ postcondition `ensures Bill(u, q) == Bill(t, q)` |
| off W1 `R7_slip(u, q);` | ✗ postcondition `ensures Bill(u, q) == Bill(t, q)` |

**W2 · R2 + R3 on two levels:** every table of the house gets cold. A `forall` statement compares the
two houses table by table. Its body reveals what table `i` is and calls the lemma for one table. Then
`SameHouse`, which is R3 for a list of tables, adds the tables up.

| Experiment | Verifier |
|---|---|
| off W2 `reveal CoolHouse();` | ✗ forall postcondition `ensures Bill(us[i], q) == Bill(ts[i], q)` |
| off W2 `R3_cool(ts[i], q);` | ✗ forall postcondition `ensures Bill(us[i], q) == Bill(ts[i], q)` |
| off W2 `SameHouse(us, ts, q);` | ✗ postcondition `ensures House(CoolHouse(ts), q) == House(ts, q)` |

`Conserve` puts both together: W2's plan with `Collide` for the first phase, and W1's plan for the
second one, inside each row for two channels and across the rows for the other two.

## Traps

- **Cells are not conserved, channels are.** `Mass(Step(g, h, w)[i][j]) == Mass(g[i][j])` is false, and
  so is the same for one row. Only totals are equal, and streaming has to be done one channel at a time:
  for `h, w >= 3` the four channels of a new cell come from four different cells.
- **North and south move whole rows.** `RowSum(t[i], InN)` is not `RowSum(g[i], InN)`, it is the one of
  row `Wrap(i + 1, h)`. The list of the row sums is what moves around its circle.
- **"Verification out of resource" often means a missing fact here.** Each value is tied to that of its
  neighbour, that one to the next, and so on: the verifier can follow the circle until it gives up. A
  shift lemma for rows or grids that lacks any one of its steps ends in this message and no other (or,
  on a busy machine, in "timed out after 30 seconds"). So does the solution's `StreamChannels` without
  one of its four calls after the `forall` statement; with other helpers or another order of the calls,
  some of these four cases give an ordinary postcondition error. First compare the lemma with its plan
  (W1) and look for a missing call.
- **A shift lemma with nothing missing can run out of resource, too.** Measured, for rows and for grids:
  a shift lemma for one direction, with the assert in the form of R6 (`… by { reveal …; }`) and then the
  three calls. For `FromPrev` it verifies. Its mirror image for `FromNext` ends in "Verification out of
  resource". If your plan is complete, change the form: state the equation of the two lists as a lemma of
  its own, with the `reveal` as its body, and call it where the assert was. That verified in all four
  cases, also with the calls in another order. Moving the assert behind the calls, or a plain `reveal`
  before it, helps in some of these lemmas and not in others.
- **Keep shift lemmas small.** Do not treat east and west side by side in the lemma about row `i`.
  Measured in the solution's lemma for one streamed row, with two asserts in the form of R6: the list
  of new east values `== FromPrev(…) by { reveal FromPrev(); }`, and the list of new west values
  `== FromNext(…) by { reveal FromNext(); }`. The second one fails with "assertion might not hold", in
  either order, although it is true; each of them alone verifies. Give the shift a lemma of its own, for
  any `q`, with the relation stated index by index as in W1.
- **Name the functions.** `Total(g, InN)` and `Total(g, (c: Cell) => B(c.n))` have the same value, but
  not for the verifier: it does not see that the two functions are equal. An assert that the two
  totals are equal usually fails with "assertion might not hold", as at the start or the end of the
  solution's `Conserve`. In the middle of it, for the grid after the collisions and next to the call of
  `StreamChannels`, the same assert ends in "Verification out of resource". Use the same named function
  everywhere.
- **The empty list.** `s[|s| - 1]` needs `s != []`. `ShiftSum` without the case split fails with "index
  out of range".
- **`Collide` needs no lemma.** That it keeps `Mass`, `Px` and `Py` in every cell is proved at the
  call of `CollideTotal`, by trying the cells (R1). With a rule that keeps the mass but turns the
  east-flyer the wrong way (east + south instead of east + west), the call for `Px` fails with "a
  precondition for this call could not be proved".
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hand a function to a lemma | its name without arguments: `L(t, Price);` | R1 |
| the body of an opaque function | `reveal F();`, or for one assert `by { reveal F(); }` | R2, R6 |
| equal values, so equal sums | a lemma with `requires forall i :: … q(t[i]) == q(u[i])`, empty body, and a call | R3 |
| the sum of `s + t` | induction on `t`: `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | R4 |
| the sum of the same pieces in another order | two calls of R4, and `assert s == a + b;` | R5 |
| the sum of a comprehension | `assert F(s) == a + b by { reveal F(); }`, then R4 | R6 |
| a complete proof that runs out of resource | the equation of the two lists as a lemma of its own, body `reveal F();`, and a call | Traps |
| a lemma about `seq<int>`, for a list of something else | the list of values, and "this sum is the sum of that list" | R7 |
| a fact about a sum of sums | one lemma for the inner sum, called for the last element of the outer one | R8 |
| compare two grids row by row | `forall i \| 0 <= i < h ensures … { … }`, then R3 one level up | W2 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
