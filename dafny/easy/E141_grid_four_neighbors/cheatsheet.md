# E141 · Grid neighbours, 4-connected: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there
(with the function above it). Toggle its step and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates and lemmas with `requires`/`ensures`, datatypes
with one constructor and named fields, and sets (`{a, b}`, `x in s`, `+`). **New here:** the
topic's grid model (`Cell`, `InGrid`, `Adj4`, reused by the later grid problems), a function whose
`ensures` pins down its set result member by member, set literals of datatype values, and a set
comprehension over a literal of candidates.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E141` checks that. To try a checkpoint of
the SKELETON, edit a copy of `problem.dfy` and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the set the body builds differs from the `ensures` for some `y`: a cell is missing (a candidate left out) or extra (a cell off the grid, or not adjacent) | check the four candidates and the `InGrid` filter |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'y' | rejected before verification: nothing in the range bounds `y` to finitely many values | start the range with `y in <a set literal of candidates>` (R3) |
| Warning: Could not find a trigger for this quantifier (on a comprehension) | the comprehension has no condition besides `y in S`; warnings fail the checker | add the filter, or write the literal `S` itself without a comprehension |
| assertion might not hold | the asserted fact is false, or not known, at that point | the step that would supply it |

---

## Part 1 · `Neighbors`

Statement: a planning grid has `h` rows and `w` columns. A cell is `Cell(r, c)`, row `r` and column
`c`, both `int`. `InGrid(x, h, w)` says `0 <= x.r < h` and `0 <= x.c < w`. `Adj4(a, b)`, the
4-connectivity of grid planners, says one step along a grid axis leads from `a` to `b`: same row and
the columns one apart, or same column and the rows one apart; diagonal cells are not neighbours.
Write the body of `Neighbors(x, h, w)`: exactly the grid cells `y` with `Adj4(x, y)`. A cell in a
corner has two, a cell on an edge three, an inner cell four. `x` itself need not be on the grid: a
cell just outside it still has the grid cells next to it as neighbours.

### What the ensures asks for

**R1 · `ensures forall y :: y in F(..) <==> P(y)`** on a function that returns a set changes the
**goal list**: the body must make both directions true for every `y`. `==>`: every member
satisfies `P` (nothing extra). `<==`: every `y` with `P` is a member (nothing missing). Callers then
know membership from the `ensures`, and an equality with a literal set follows member by member.
Placeholders: `Around(k, n)`, the cells next to `k` on a line of cells `0 .. n - 1`, built here from
two `if`s instead of a comprehension.

| Experiment | Verifier |
|---|---|
| off R1 `+ (if 0 <= k + 1 < n then {k + 1} else {})` | ✗ postcondition `ensures forall j :: j in Around(k, n) <==> 0 <= j < n && (j == k - 1 \|\| j == k + 1)` |
| probe `assert 2 in Around(1, n);` | ✓ known |
| probe `assert Around(0, n) == {1};` | ✓ known |
| probe `assert 3 in Around(1, n);` | ✗ unknown |
| probe `assert \|Around(1, n)\| == 2;` | ✓ known |

The step's row is the "nothing missing" direction failing: `k + 1` satisfies the right-hand side
but is not in the set. The third probe fails because `3` is not next to `1`. The size probe passes
only because this body is two `if`s that the verifier works out at `k = 1`; compare R3's last probe.

### The candidates

**R2 · a set literal of datatype values `{Pt(a, b), Pt(c, d)}`** changes the **context**:
`q in {Pt(a, b), Pt(c, d)}` is `q == Pt(a, b) || q == Pt(c, d)`, and two `Pt` values are equal
exactly when their fields are equal (every `q` is `Pt(q.x, q.y)`). So membership is decided field
by field with no step. Placeholders: points `p`, `q` of type `Pt(x: int, y: int)`.

| Experiment | Verifier |
|---|---|
| off R2 `requires q.x == p.x + 1 && q.y == p.y - 1` | ✗ postcondition `ensures q in {Pt(p.x + 1, p.y + 1), Pt(p.x + 1, p.y - 1)}` |
| probe `assert q == Pt(q.x, q.y);` | ✓ known |
| probe `assert Pt(p.x + 1, p.y + 1) != Pt(p.x + 1, p.y - 1);` | ✓ known |
| probe `assert q == Pt(p.x + 1, p.y + 1);` | ✗ unknown |

### Keeping the candidates on the grid

**R3 · `set q | q in S && P(q)`** (a comprehension over a set of candidates) changes the
**context**: `q` is a member exactly when `q in S` and `P(q)`. The first conjunct bounds `q` by the
finite set `S`, and that is what lets Dafny accept the comprehension: a range that limits `q` only
through a predicate, such as `set q: Pt | InBox(q, h, w)`, is rejected before verification (see
Traps). Placeholders: `Forward(p, h, w)`, the points one step right of or above `p` that lie in the
box `InBox(q, h, w)` (`0 <= q.x < h`, `0 <= q.y < w`).

| Experiment | Verifier |
|---|---|
| off R3 `&& InBox(q, h, w)` | ✗ postcondition `ensures forall q :: q in Forward(p, h, w) ==> InBox(q, h, w)` |
| probe `assert InBox(p, h, w) && p.x + 1 < h ==> Pt(p.x + 1, p.y) in Forward(p, h, w);` | ✓ known |
| probe `assert Pt(p.x, p.y + 1) in Forward(p, h, w);` | ✗ unknown |
| probe `assert Pt(p.x + 1, p.y + 1) !in Forward(p, h, w);` | ✓ known |
| probe `assert \|Forward(p, h, w)\| <= 2;` | ✗ unknown |

Without the filter the comprehension is just `S`, so a candidate outside the box is a member (the
step's row). The editor also shows the warning "Could not find a trigger for this quantifier" on
the comprehension then. The probes: a candidate known to be in the box is a member, one not known
to be is not known to be a member, and a non-candidate is known not to be. The size of a
comprehension is not known, not even `<= |S|`: membership is all you get.

### Worked combination

**W1 · R1 + R2 + R3:** `Diag(p, h, w)`, the diagonal neighbours of `p` in the box (`DiagAdj(p, q)`:
`q.x` and `q.y` both one away from `p`'s). Four diagonal candidates as a literal (R2), the
comprehension keeps those in the box (R3), and the `ensures` asks for nothing extra and nothing
missing (R1). There are no proof steps: each step is part of the body.

| Experiment | Verifier |
|---|---|
| off W1 `Pt(p.x + 1, p.y - 1),` | ✗ postcondition `ensures forall q :: q in Diag(p, h, w) <==> InBox(q, h, w) && DiagAdj(p, q)` |
| off W1 `&& InBox(q, h, w)` | ✗ postcondition `ensures forall q :: q in Diag(p, h, w) <==> InBox(q, h, w) && DiagAdj(p, q)` |
| probe `assert Diag(Pt(0, 0), 3, 3) == {Pt(1, 1)};` | ✓ known |
| probe `assert Diag(Pt(1, 1), 3, 3) == {Pt(0, 0), Pt(0, 2), Pt(2, 0), Pt(2, 2)};` | ✓ known |

The first step's row is a candidate left out ("nothing missing" fails), the second the filter left
out ("nothing extra" fails). The probes are unit tests: a corner point has one diagonal
neighbour, the centre of a 3-by-3 box four. The exercise is the same function with the four
cells one step along an axis instead.

## Traps

- **An unbounded comprehension is rejected.** `set y: Cell | InGrid(y, h, w) && Adj4(x, y)`
  describes a finite set, but Dafny does not see it: its heuristics look for a bound on `y` itself
  (a membership `y in S`, or integer bounds on an `int` variable), and `InGrid` and `Adj4` bound
  only `y`'s fields, inside predicates. The error is "the result of a set comprehension must be
  finite", before verification. That is why the candidates are listed.
- **Both directions count.** The body `{}` satisfies "nothing extra" and fails "nothing missing";
  the literal of four candidates without the filter satisfies "nothing missing" and fails
  "nothing extra" near the border. Both give the same postcondition error.
- **No diagonals.** `Adj4` changes exactly one coordinate by one. Eight candidates fail the
  "nothing extra" direction.
- **`x` need not be on the grid.** The ensures does not require `InGrid(x, h, w)`, so filter every
  candidate; do not assume `x`'s row or column is in range.
- **The size of a comprehension is unknown.** Later problems that count neighbours need a lemma
  for `|Neighbors(x, h, w)| <= 4`; here only membership matters.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a set result pinned down member by member | `ensures forall y :: y in F(x) <==> P(y)` | R1 |
| a set built from optional members | `(if c1 then {a} else {}) + (if c2 then {b} else {})` | R1 |
| a few candidate cells | `{Cell(x.r - 1, x.c), Cell(x.r + 1, x.c)}` (membership field by field, no step) | R2 |
| keep the candidates that satisfy `P` | `set y \| y in {…} && P(y)` | R3 |
| a comprehension over a datatype | bound it by `y in <literal>`; `set y: Cell \| P(y)` is rejected | R3 |
| unit-test a set function | `assert F(Pt(0, 0), 3, 3) == {Pt(1, 1)};` | W1 |
| try a SKELETON checkpoint | edit a copy of `problem.dfy`, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
