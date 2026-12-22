# M263 · Occupancy-grid path checker: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, datatypes, sequences, `for` loops with
invariants, `forall` in specs. **New here:** reading an `array2` with a bounds guard, early
`return i` inside a loop to report the first bad position, "every element before `i`" invariants
(one per element, one per consecutive pair), and ghost predicates that read an array.

**The domain in one paragraph.** A mobile robot's planner works on an occupancy grid: the floor is
cut into square cells, and `occ[r, c]` is `true` when cell (row `r`, column `c`) holds an
obstacle. A plan is the sequence of cells the robot will visit, moving one cell up, down, left or
right per step (4-connectivity, `Adj4`). Before executing a plan, a supervisor checks it: no cell
may leave the map or be occupied, and no step may jump. When the plan breaks somewhere, the robot
may still execute the safe start of it, and the planner repairs the plan from the last safe cell,
so the supervisor reports the length `k` of the longest safe start. The model: `Cell(r, c)` over
integers, `array2<bool>` with `true` = occupied. `Cell` and `Adj4` are word for word the text of
E141 (Grid neighbours, 4-connected), and the topic's other grid problems reuse it; `Free` is
fixed here. Time, robot size and diagonal moves are not modelled.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M263` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` (for `p[i - 1]`: `i > 0` is not known) | an early `return` that rules the bad case out first (R1), or a guard `i > 0 && …` (R3) |
| index 0 out of range / index 1 out of range | an `array2` read `t[i, j]`: index 0 (`i`) not known to be in `0 .. t.Length0 - 1`, or index 1 (`j`) not known to be in `0 .. t.Length1 - 1` | test both bounds and return before the read (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return`, what the verifier knows does not imply that `ensures`. Each failing `ensures` is reported once, at one return path, even when several paths fail it | a missing invariant (R2, R3) |
| this invariant could not be proved to be maintained by the loop | one pass of the body can reach its end without the invariant holding for `i + 1` | the body is missing the test that returns early on a bad element |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| a call to a ghost predicate is allowed only in specification contexts | compiled code calls `Free` | test the array directly; keep the ghost predicate for invariants |
| return statement is not allowed in this context (because it is guarded by a specification-only expression), together with assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` whose condition calls a ghost predicate (`if !Free(occ, x) { return i; }`): the whole `if` is ghost, so neither the `return` nor its assignment to `k` may happen in it | the same: write the condition with `occ[x.r, x.c]` and the bounds |

---

## Part 1 · `SafePrefix`

Statement: return `k`, the length of the longest safe start of `p`. The `ensures` say two things.
The first `k` cells are good (every one `Free`, every step between them `Adj4`), and if `k < |p|`,
position `k` is bad. Together they pin `k` down: a smaller `k` has a good position `k`, a larger
one includes a bad cell or step. `Free` is a `ghost predicate` with `reads occ`: it may read the
array, and it exists only for the verifier, so the code tests `occ[x.r, x.c]` itself. `Adj4`
reads nothing and is not ghost, so the code may call it.

### Guards before indices

**R1 · an index adds an in-range goal; an early `return` supplies it.** Every index changes the
**goal list**: `q[0]` adds the goal `0 < |q|`, and an `array2` read `h[i, j]` adds two goals,
index 0 (`0 <= i < h.Length0`) and index 1 (`0 <= j < h.Length1`). After
`if c { return …; }` the verifier knows `!c`, so testing the bad case first and returning
supplies the goals for the lines below. Placeholders: `h: array2<int>`, `q: seq<Pos>`, the
waypoint `z := q[0]`.

| Experiment | Verifier |
|---|---|
| off R1 `if \|q\| == 0 { return false; }` | ✗ index `var z := q[0];` |
| probe `assert 0 <= z.x < h.Length0;` | ✗ unknown |
| probe `assert 0 <= z.x < h.Length0 && 0 <= z.y < h.Length1;` | ✓ known |

The first probe sits before the bounds test, the second after it: they are the two goals of the
read `h[z.x, z.y]`. Deleting the bounds test makes Dafny report "index 0 out of range" and "index
1 out of range" at the read; the bounds test is not a toggle in the guide, because
`guide_sync.py` has no row kind for those two messages. In the exercise the same test comes
before `occ[x.r, x.c]` (SKELETON checkpoint), and `i > 0 &&` before `p[i - 1]` (R3).

### The scan

**R2 · `if c { return i; }` inside a loop** changes the **goal list**: at that `return` every
`ensures` is a goal right there, with `k = i`, and the invariant is not checked on that pass.
After the `if`, `!c` is known. "`k` is the first bad position" is two facts, and each has its
source: the invariant "every element before `i` is good" (the prefix `ensures` with `k` replaced
by `i`) gives the good prefix, and the test that just failed gives "element `i` is bad". So the
early `return i` needs no proof step. After the loop `i = |hs|`, and `return |hs|` needs only the
invariant. Placeholders: `hs: seq<int>`, the bound `cap`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall j :: 0 <= j < i ==> hs[j] <= cap` | ✗ postcondition `ensures forall j :: 0 <= j < k ==> hs[j] <= cap` · ✗ postcondition `return \|hs\|;` |
| probe `assert hs[i] <= cap;` | ✗ unknown |
| probe `assert forall j :: 0 <= j < i + 1 ==> hs[j] <= cap;` | ✓ known |

The two `✗ postcondition` items are one error: it points at `return |hs|;` with the `ensures` as
related location. The probes sit before and after the test: before it, element `i` is unknown;
after it, the invariant for the next pass (`i + 1`) is known.

**R3 · a pair invariant** changes the **goal list** as R2 does. A scan of consecutive pairs meets
the pair (`i - 1`, `i`) when it reaches `i`, so after the pass at `i` every pair inside
`hs[..i + 1]` is checked. The invariant is the pair `ensures` with `k` replaced by `i`:
`forall j :: 0 <= j < i - 1 ==> Gentle(hs[j], hs[j + 1])`. The verifier matches the new pair
(`i - 1`, `i`) with the shape (`j`, `j + 1`) by itself. The guard `i > 0 &&` keeps `hs[i - 1]` in
range on the first pass. Placeholders: `hs: seq<int>`, `Gentle(a, b)` = the heights differ by at
most 1.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall j :: 0 <= j < i - 1 ==> Gentle(hs[j], hs[j + 1])` | ✗ postcondition `ensures forall j :: 0 <= j < k - 1 ==> Gentle(hs[j], hs[j + 1])` · ✗ postcondition `return \|hs\|;` |
| probe `if !Gentle(hs[i - 1], hs[i]) { return i; }` | ✗ index `if !Gentle(hs[i - 1], hs[i]) { return i; }` |
| probe `assert forall j :: 0 <= j < \|hs\| - 1 ==> Gentle(hs[j], hs[j + 1]);` | ✓ known |

The second probe is the test without its guard `i > 0 &&`. The last probe, after the loop, is the
pair `ensures` at `k = |hs|`.

### Worked combination

**W1 · R1 + R2:** the first waypoint of a route that is off the height map or higher than `cap`
(`Below`, a ghost predicate that reads `h`, like `Free`). Invariant: every waypoint before `i` is
`Below` (R2). Body: return `i` if the waypoint is off the map, before reading `h` (R1), then
return `i` if it is too high.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: 0 <= j < i ==> Below(h, q[j], cap)` | ✗ postcondition `ensures forall j :: 0 <= j < k ==> Below(h, q[j], cap)` · ✗ postcondition `return \|q\|;` |
| probe `assert !Below(h, z, cap);` | ✓ known |

The exercise is W1 with two additions: a second invariant for consecutive cells and the
adjacency test (R3), and the occupancy test `occ[x.r, x.c]` in place of the height test.

## Traps

- **`Free` is ghost.** Code that calls it is rejected before verification.
  `k := if |p| > 0 && Free(occ, p[0]) then 1 else 0;` gives "a call to a ghost predicate is
  allowed only in specification contexts". `if !Free(occ, x) { return i; }` gives two stranger errors on the `return`: "return
  statement is not allowed in this context (because it is guarded by a specification-only
  expression)" and "assignment to non-ghost variable is not allowed in this context, because the
  statement is in a ghost context". The ghost call makes the whole `if` ghost. Test `occ`
  directly.
- **Test the bounds before reading `occ`.** `occ[x.r, x.c]` with `x` not known to be inside the
  grid gives two errors, "index 0 out of range" and "index 1 out of range". A cell of `p` may be
  anywhere (its coordinates are any integers): the off-map case is a real input, and `Free`
  rejects it.
- **`i > 0` before `p[i - 1]`.** Without it: "index out of range" at `p[i - 1]`.
- **Two invariants, one per prefix `ensures`.** Dropping one gives "a postcondition could not be
  proved on this return path" for its `ensures`; Dafny shows it at one return path only (here the
  first `return i`), although every return path lacks the fact. Which path it picks can change:
  dropping both invariants gives two such errors, both at `return |p|`. Dropping the occupancy
  test (or the adjacency test) instead gives "this invariant could not be proved to be maintained
  by the loop" on the matching invariant.
- **The result is a position, so a loop is needed.** No single expression computes "the first
  bad position", and the verifier needs the invariants to know the cells before it are good.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read `s[0]` safely | `if \|s\| == 0 { return …; }` first | R1 |
| read `t[i, j]` on an `array2` safely | `if !(0 <= i < t.Length0 && 0 <= j < t.Length1) { return …; }` first | R1 |
| report the first bad position | `for i := 0 to \|s\|` with `if bad(s[i]) { return i; }`, then `return \|s\|;` | R2 |
| "every element before `i` is good" | `invariant forall j :: 0 <= j < i ==> Good(s[j])` | R2 |
| "every pair inside `s[..i]` is good" | `invariant forall j :: 0 <= j < i - 1 ==> Pair(s[j], s[j + 1])`, guard `i > 0 && …` in the body | R3 |
| prove "position `i` is bad" at `return i` | nothing: the test that just failed says it | R2 |
| use a ghost predicate | in `ensures`, invariants and `assert` only; code tests the data directly | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
