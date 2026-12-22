# M271 · Grid robot executes motion primitives without entering an obstacle: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `usize`, `Vec` and
its view `v@`, `struct`, `enum` and `match`, `spec fn`, arithmetic in spec code on `int`; turning a
heading (E146 is the warm-up). **New here:** a flat array index `row * n + s` and its bound,
proved `by (nonlinear_arith)` (a separate proof mode for products of variables); `usize`
subtraction at an edge; an exec test tied to a spec predicate; a step relation with one arm per
command; a loop that logs every state.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M271` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | for `x - 1`: test `x == 0` first (R2); for an array index: bound it (R1); for `x + 1`: a `requires` that bounds `x` |
| assertion failed, on an `assert … by (nonlinear_arith)` | the facts in the assert's own `requires` do not imply it; facts known around it do not count | add the missing fact to that `requires` (R1) |
| assertion failed, on a plain `assert` | the asserted fact is not known there | for a product of two variables: `by (nonlinear_arith)` with a `requires` (R1) |
| requires not satisfied (pointing into the `requires` of an `assert … by (nonlinear_arith)`) | that fact is not known where the `assert` stands | put the `assert` inside the `if` that tests it (R3) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | in a helper: the match arm for that case (R4); after the loop: a missing invariant (R5) |
| precondition not satisfied, pointing at a call and a `requires` line | the caller does not know that `requires` | inside a loop, an invariant that says it (R5, R6) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | `v[i]` is read without `i < v.len()` being known | a range test (R3), a bound (R1), or the length invariant (R5) |
| invariant not satisfied at end of loop body | the invariants, then one pass, do not give this invariant for `i + 1` | an `ensures` on the function the body calls, or another invariant |
| note: function body check: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that function or loop | fix the listed ones and rerun |
| note: recommendation not met | information, printed beside a real error | nothing: look at the errors |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(x)` is the parameter as passed, `clip(usize, e)` is a cast, `v.view().index(k)` is
`v[k]`, and `tmp%` and `tmp%%` are values Verus has no name for. A pair splits into `.0` and `.1`. A
`usize` goal is checked twice, for 32-bit and 64-bit `usize`.

---

## Part 1 · `execute`

Statement: a robot on a map of `cols * rows` cells starts at pose `start` and executes `cmds`. Return
all its poses: `trace[0]` is `start`, and `trace[k + 1]` is `trace[k]` after command `cmds[k]`. `Left`
and `Right` turn on the spot, `Forward` moves one cell if the cell ahead is on the map and free. Prove
also that every pose of the trace is on a free cell.

### Reading a cell of the map

**R1 · `assert(r * n + s < m * n) by (nonlinear_arith) requires s < n, r < m;`** changes the
**context**. In an array of `m` rows with `n` entries each, entry `s` of row `r` has the number
`r * n + s`. That it is below `m * n` needs a product of two variables, and the verifier does not
multiply bounds by itself. Once the fact is known, one `assert` does three jobs: the index is in range,
and neither the `*` nor the `+` overflows, because the length of a `Vec` is itself a `usize`.

The proof of such an `assert` is isolated: it sees the facts in the assert's own `requires` and the types
of the variables, and nothing else. The function's `requires`, the `if` around it and earlier asserts are
invisible to it. Each listed fact is itself checked where the `assert` stands. So a bound written with
`sold.len()` fails until `sold.len() == m * n` is listed too; a bound written with `m * n` does not need
it, and the ordinary verifier makes the link afterwards.
Placeholders: `sold: &Vec<bool>` with `sold.len() == m * n`, `m n r s: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(r * n < m * n);` | ✗ unknown |
| probe `assert(r * n + s < sold.len()) by (nonlinear_arith) requires s < n, r < m;` | ✗ unknown |
| probe `assert(r * n + s < sold.len()) by (nonlinear_arith) requires s < n, r < m, sold.len() == m * n;` | ✓ known |
| off R1 `assert(r * n + s < m * n) by (nonlinear_arith) requires s < n, r < m;` | ✗ overflow `sold[r * n + s]` · ✗ precondition `sold[r * n + s]` · ✘ `clip(usize, r * n) + s < 4294967296` |

**R3 · `ensures b == P(…)`** on an exec test with result `b` puts "`b` is true exactly when `P` holds" in
the caller's **context**. Without it a call tells the caller nothing, whatever the body does. Inside the
test, the range check stands to the left: `A && B` proves the goals of `B` knowing `A`, and `if A { … }`
does the same for its block. Placeholders: `v: &Vec<u8>`, `i: usize`, `ripe(v@, i)` = "entry `i` exists
and is at least 30".

| Experiment | Verifier |
|---|---|
| off R3 `b == ripe(v@, i as int),` | ✗ postcondition `n == if ripe(v@, i as int) { 1int } else { 0 },` |
| off R3 `i < v.len() &&` | ✗ precondition `v[i] >= 30` · ✗ postcondition `b == ripe(v@, i as int),` |
| probe `assert(!b ==> i >= v.len());` | ✗ unknown |

The probe fails for a good reason: `false` has two causes, out of range or not ripe.

### One command

**R2 · `if f == 0 { return f; }` before `f - 1`** changes the **context**: the lines after it know
`f > 0`. Exec `f - 1` on an unsigned type adds `0 <= f - 1` to the **goal list**. Testing the result
afterwards is too late, because the subtraction itself is the error. The spec has no such problem: there
`f - 1` is an `int`, and at `f == 0` it is -1. Placeholders: `f: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(f == 0 ==> f - 1 == -1);` | ✓ known |
| probe `let g = f - 1; if g >= 0 { return g; }` | ✗ overflow `let g = f - 1;` · ✘ `0 <= f - 1` |
| off R2 `if f == 0 { return f; }` | ✗ overflow `f - 1` · ✘ `0 <= f - 1` |

**R4 · `ensures P(before, command, after)`** with a relation `P` that is a `match` on the command puts one
**goal** per arm in the list. The exec code is a `match` with the same arms, and each arm returns the
state its spec arm describes, including the special case. The verifier unfolds `P` by itself. The syntax
`Lamp { level: e, ..l }` is a copy of `l` with the field `level` replaced. Placeholders: `l: Lamp` with
`level` from 0 to 9 and `warm: bool`, the command `b: Press`.

| Experiment | Verifier |
|---|---|
| off R4 `if l.level == 9 { return l; }` | ✗ postcondition `pressed(l, b, m),` · ✘ `m.level == if old(l).level < 9 { old(l).level + 1 } else { old(l).level }` |
| probe `assert((Lamp { warm: !l.warm, ..l }).level == l.level);` | ✓ known |

### The loop that logs

**R5 · a log of states** puts these invariants in the **goal list** of every pass, and in the **context**
of the next one: the length `w.len() == i + 1` (the start is already in), the first entry, and "each logged
neighbour pair is related", with the same relation as in the `ensures` and `i` as the bound. After `i`
passes the last state is `w[i]`. The function's `requires` are not known inside the loop: restate the ones
the body uses. Placeholders: a river's high-water mark; readings `rs: &Vec<u16>`, the log `w: Vec<u16>`,
`peak(a, r, b)` = "`b` is the higher one of `a` and `r`".

| Experiment | Verifier |
|---|---|
| off R5 `w.len() == i + 1,` | ✗ precondition `let last = w[i];` · ✗ invariant maintained `w[0] == start,` · ✗ postcondition `w.len() == rs.len() + 1,` |
| off R5 `w[0] == start,` | ✗ postcondition `w[0] == start,` · ✘ `w.view().index(0) == old(start)` |
| off R5 `forall\|k: int\| 0 <= k < i ==> peak(w[k], #[trigger] rs[k], w[k + 1]),` | ✗ postcondition `forall\|k: int\| 0 <= k < rs.len() ==> peak(w[k], #[trigger] rs[k], w[k + 1]),` · ✘ `peak(w.view().index(k), old(rs).view().index(k), w.view().index(k + 1))` |
| probe `assert(start >= 10);` | ✗ unknown |

**R6 · a `forall` about the entries of a `Vec`** stands in the **context** as a rule. The verifier uses it
at index `i` when the trigger, here `w[k]`, appears at `i`, and reading `w[i]` is such an appearance. No
`assert` is needed. Placeholders: `w: &Vec<u8>`, `i: usize`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| 0 <= k < w.len() ==> #[trigger] w[k] < 100,` | ✗ overflow `w[i] + 1` · ✘ `tmp% + 1 < 256` |
| probe `assert(w[i as int] < 100);` | ✓ known |

### Worked combination

**W1 · R2 + R3 + R4:** an elevator goes one floor down, unless there is no floor below or that floor is
locked. The spec treats both cases in one `if`, on `int`. The code needs two tests: the edge before the
subtraction (R2), then the lock, on a floor number that exists (R3). In both cases it returns the state as
it was (R4). Placeholders: `locked: &Vec<bool>`, `a: Lift` with `floor: usize` and `light: bool`.

| Experiment | Verifier |
|---|---|
| off W1 `if a.floor == 0 { return a; }` | ✗ overflow `let below = a.floor - 1;` · ✘ `0 <= a.floor - 1` |
| off W1 `if locked[below] { return a; }` | ✗ postcondition `lowered(locked@, a, b),` |
| probe `assert(lowered(locked@, a, a));` | ✗ unknown |

The probe stands after both tests: there the lift can move, so staying is no longer a correct step. The
exercise calls a step function like this one from a loop like R5's. A step function has a `requires`, and
the loop must know it on every pass.

## Traps

- **Test the edge before you subtract** (R2). `p.x - 1` at `x == 0` is an error even if the result is
  never used.
- **`x + 1` needs a reason too.** It cannot overflow for a robot that is on the map, because then
  `x < cols`. The helper knows that only from its own `requires`.
- **`by (nonlinear_arith)` knows only its own `requires`** (R1). If the assert is true and still fails,
  look for a fact that you know but did not list.
- **"Off the map" has two sides.** The low side (`x == 0`, `y == 0`) is settled before the subtraction, the
  high side (`x == cols`, `y == rows`) by the range test.
- **Without the test `x < cols` the index can still be in range.** Then `y * cols + x` is a cell of the
  next row: the robot would leave the map in the east and read a cell on the west edge, one row up.
- **y points north.** Heading N is `y + 1`. In image coordinates, and in MiniGrid, it is `y - 1`.
- **The `Right` clause describes the result.** `rot_ccw(dir(q.h)) == dir(p.h)` says that a left turn from
  the new heading gives the old one.
- **The trace has one entry more than `cmds`.** Push `start` before the loop; the invariants then run over
  `trace.len() == i + 1` entries, and over `i` commands.
- **A refused move is still a command.** Push a pose on every pass, also when it did not change.
- **Inside a loop the `requires` are forgotten** (R5), also `g.len() == cols * rows`.
- **`trace[k]` with `k: int` in spec code, `trace[i]` with `i: usize` in exec code.** In spec code a
  `usize` index needs a cast: `trace[i as int]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| entry `s` of row `r` is in range | `assert(r * n + s < m * n) by (nonlinear_arith) requires s < n, r < m;`, with every fact it needs in `requires` | R1 |
| subtract 1 from a `usize` | `if f == 0 { return …; }` first, then `f - 1` | R2 |
| an exec test the caller can use | `fn t(…) -> (b: bool) ensures b == P(…)` | R3 |
| check the range before reading | `i < v.len() && v[i] >= 30`, or `if i < v.len() { … }` | R3 |
| one step of a machine | `ensures P(before, command, after)`, body a `match` with one arm per command | R4 |
| a copy with one field changed | `Lamp { level: e, ..l }` | R4 |
| a loop that logs every state | `invariant w.len() == i + 1, w[0] == start, forall\|k: int\| 0 <= k < i ==> P(w[k], #[trigger] rs[k], w[k + 1])` | R5 |
| a fact about entry `i` from a `forall` | read `w[i]` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
