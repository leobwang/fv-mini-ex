# M234 · Last-block-done reduction needs a threadfence: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, sequences and
slices, `forall` in specs, helper lemmas called from a proof. **New here:** the last-block-done
pattern (`atomicInc` tickets and `__threadfence`) under a toy visibility rule, an induction lemma
that gives a recursive search function its facts, a `forall` statement with two lemma calls in its
body, sequence extensionality to rewrite a sum, and a witness for an `exists` over several
sequences.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M234` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: an `ensures` about `Ticket(order, b)`) | the verifier knows nothing about the value of the recursive search `Ticket` beyond two unfoldings | your helper lemma about `Ticket`, called at `b` (R1, R2) |
| a postcondition could not be proved on this return path (related location: `ensures Sum(Seen(…)) == Sum(partial)`) | the two sequences are not known to be equal, so `Sum` is not rewritten | `assert Seen(…) == partial;` (R4), after every `view[b]` is known (R3) |
| a postcondition could not be proved on this return path (related location: `ensures exists …`) | no witness is in the proof | `assert WrongTotal(<values>);`, the predicate itself at literals (R5) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary `b` | the missing lemma call in the body, often the helper at a second point (R3) |
| assertion might not hold | the asserted fact is not known there; on an extensionality assert, some element is not known equal; on a witness, the values do not satisfy the predicate (related location: the failing conjunct) | the facts about every element first (R3), or other witness values (R5) |

---

## Part 1 · `OneLast`

Statement: `order[k]` is the block whose `atomicInc` returned `k` (the `k`-th call, counting
from 0, returns `k`), and `IsPerm(order, G)` says `order` lists each of `0 .. G - 1` exactly once.
`Ticket(order, b)` is the position of `b` in `order`, found by a recursive search, and
`Last(order) = order[G - 1]`. Prove that the block whose ticket is `G - 1` (the one that finds
`isLastBlockDone` true and sums all slots) is exactly `Last(order)`. Read over all `b`, this says
exactly one block runs the final sum.

### Facts about a recursive search

**R1 · a recursive call `L(line[1..], p);`** changes the **context**: it is the induction
hypothesis, the lemma's own `ensures` on the shorter sequence. A recursive function with no
`ensures`, such as the guide's `Spot` or the exercise's `Ticket`, is known only by unfolding its
body, about two levels on a symbolic argument. "The result is an index of the sequence and the
sequence holds the searched value there" is an induction along the search: when the first element
is not `p`, the function is `1 +` itself on `line[1..]`, and the call gives the fact there. The
guide lemma carries `{:induction false}` so that the step is visible. Without the attribute Dafny
does this induction by itself, and your helper verifies with an empty body (measured on the
exercise's helper). Placeholders: `line: seq<int>`, `p: int` with `p in line`.

| Experiment | Verifier |
|---|---|
| probe `assert Spot(line, p) >= 0;` | ✗ unknown |
| off R1 `R1_spot(line[1..], p);` | ✗ postcondition `ensures 0 <= Spot(line, p) < \|line\| && line[Spot(line, p)] == p` |

### Using the facts once

**R2 · a lemma call `R1_spot(line, p);`** changes the **context**: R1's `ensures` at `p` become
known, so `Spot(line, p)` is an index holding `p`. Then both directions of "p stands last iff p is
the closer" need no step. If `p` stands at `n - 1`, the closer `line[n - 1]` is `p`. If `p` is the
closer, `line` holds `p` at `Spot(line, p)` and at `n - 1`, and `NoRepeats` at that pair of
indices makes them equal. Before the call, even "`line` holds `p` at `Spot(line, p)`" is unknown
(the first probe fails twice: the index is not known in range, and the value is not known).
Placeholders: `line: seq<int>`, `n: int` its length, `p: int`.

| Experiment | Verifier |
|---|---|
| probe `assert line[Spot(line, p)] == p;` | ✗ unknown |
| off R2 `R1_spot(line, p);` | ✗ postcondition `ensures Spot(line, p) == n - 1 <==> p == Closer(line)` |
| probe `assert Spot(line, p) < n - 1 \|\| p == Closer(line);` | ✓ known |

In the exercise, `order` plays `line`, `G` plays `n`, `Ticket` plays `Spot` and `Last` plays
`Closer`. `IsPerm` contains the no-repeats part, as `forall i, j :: 0 <= i < j < n ==> …`.

## Part 2 · `FenceSum`

Statement: with the fence, `Visible(order, b, r, true)` holds when `b == r` or `b`'s ticket is
below `r`'s, and `Allowed(order, view, r, true)` says `view[b]` is true at every such `b`: the
reader `r` read `partial[b]` there and may have read `stale[b]` elsewhere. `Seen(partial, stale,
view)` is the sequence of values read. Prove that every view allowed for the reader `Last(order)`
gives `Sum(Seen(partial, stale, view)) == Sum(partial)`: the fence makes the last block's total
right. This is the toy rule's meaning of "`__threadfence()` before `atomicInc`": a block's
partial is visible to every block that draws a later ticket.

### All of them, from two calls each

**R3 · `forall p | R(p) ensures Q(p) { L(p); L(c); }`** changes the **context**: afterwards
`forall p :: R(p) ==> Q(p)` is known. The body proves `Q` for an arbitrary `p`, and it may hold
several calls. Write the `ensures`: with more than one statement and no `ensures`, Dafny warns
"the conclusion of the body of this forall statement will not be known outside the forall
statement" (warnings count as errors here), and the `forall` gives you nothing afterwards. Here the fact "`p` boarded before the
closer" compares two `Spot` values, so it needs R1 at `p` inside the body (an index below
`|line|`), and R1 at the closer (the index `|line| - 1`), inside the body or before the `forall`
(measured on the exercise: both placements verify). R2's iff is not enough (the probe): it tells
whether `p` stands at `|line| - 1`, not that it stands below. In the exercise, `OneLast` is that
iff, so `FenceSum` calls your helper, not `OneLast`. Placeholders: `line: seq<int>`, nonempty, no
repeats.

| Experiment | Verifier |
|---|---|
| probe `forall p \| p in line && p != Closer(line) ensures Spot(line, p) < Spot(line, Closer(line)) { R2_closer(line, \|line\|, p); }` | ✗ forall postcondition `ensures Spot(line, p) < Spot(line, Closer(line)) { R2_closer(line, \|line\|, p); }` |
| off R3 `forall p \| p in line && p != Closer(line) ensures Spot(line, p) < Spot(line, Closer(line)) { R1_spot(line, p); R1_spot(line, Closer(line)); }` | ✗ postcondition `ensures forall p :: p in line && p != Closer(line) ==> Spot(line, p) < Spot(line, Closer(line))` |

### From every element to the sum

**R4 · `assert s == t;` on sequences** changes the **context**. The verifier may know
`Shown(…)[p] == live[p]` at every `p` (the probe) and still not rewrite `Points(Shown(…))`: a
function of a whole sequence is rewritten only once the two sequences are known equal. The assert
makes it compare them element by element (extensionality), and afterwards `Points(Shown(…))` is
`Points(live)`. In the exercise the same holds for `Sum(Seen(…))`. Placeholders: `live cached:
seq<int>`, `heard: seq<bool>`, all of one length, every `heard[p]` true.

| Experiment | Verifier |
|---|---|
| probe `assert forall p :: 0 <= p < \|live\| ==> Shown(live, cached, heard)[p] == live[p];` | ✓ known |
| off R4 `assert Shown(live, cached, heard) == live;` | ✗ postcondition `ensures Points(Shown(live, cached, heard)) == Points(live)` |

### Worked combination

**W1 · R3 + R4:** the closer's seat board is right. The board heard the closer and every passenger
who boarded before the closer (the last `requires`, the shape of `Allowed` with `Visible`). A
`forall` statement with R1 at `p` and at the closer shows that this is every passenger; then one
extensionality step gives the total.

| Experiment | Verifier |
|---|---|
| off W1 `forall p \| 0 <= p < \|line\| ensures heard[p] { R1_spot(line, p); R1_spot(line, Closer(line)); }` | ✗ assertion `assert Shown(live, cached, heard) == live;` |
| off W1 `assert Shown(live, cached, heard) == live;` | ✗ postcondition `ensures Points(Shown(live, cached, heard)) == Points(live)` |

Without the `forall` the error moves to the extensionality assert: some `heard[p]` is not known, so
some element of the board is not known to be live.

## Part 3 · `NoFenceFails`

Statement: without the fence, `Visible(order, b, r, false)` holds only for `b == r`, so `Allowed`
asks only `view[r]`: the reader is guaranteed its own slot, and every other slot may be stale.
`WrongTotal(G, order, partial, stale, view)` says a launch is well formed, its view is allowed for
`Last(order)` without the fence, and the total read differs from `Sum(partial)`. Prove that such a
launch exists: without `__threadfence()` the last block can add up the wrong numbers.

### A witness

**R5 · `assert P(c1, c2, …);` before an `exists x, y, … :: P(x, y, …)` goal** changes the
**context**. The verifier never invents a witness: it tries only terms already in the proof, and
the term it needs is the predicate the `exists` is about, applied to your values. On literal
sequences it evaluates the predicate by itself (lengths, indexing, `Shown`, `Points`; in the
exercise also `IsPerm`, `Ticket`, `Allowed`, `Seen` and `Sum`). A witness that is too small fails
as an assertion, with the failing conjunct as the related location (the probe: one passenger's
board shows only the closer's own number, which is live). Any values that satisfy the predicate
will do: the guide's witness uses three passengers, with the middle one's update lost.
Placeholders: the guide's `WrongBoard(n, live, cached, heard)`.

| Experiment | Verifier |
|---|---|
| probe `assert WrongBoard(1, [5], [0], [true]);` | ✗ assertion `&& Points(Shown(live, cached, heard)) != Points(live)` |
| off R5 `assert WrongBoard(3, [3, 1, 4], [3, 9, 4], [true, false, true]);` | ✗ postcondition `ensures exists n, live, cached, heard :: WrongBoard(n, live, cached, heard)` |

## Traps

- **`Ticket` has no `ensures`.** The verifier unfolds it about two levels and knows nothing else,
  not even that it is an index of `order`. Prove its facts once, in a helper lemma by induction
  (R1), and call the helper wherever a ticket is compared. Your helper verifies with an empty
  body, because Dafny does the induction by itself; with `{:induction false}` it needs the call on
  `order[1..]`.
- **`OneLast` is not the fact `FenceSum` needs.** It says whether a ticket is `G - 1`, not that
  every other ticket is below `G - 1`. `forall b | 0 <= b < G ensures view[b] { OneLast(order,
  G, b); OneLast(order, G, Last(order)); }` fails with "possible violation of postcondition of
  forall statement"; so does the helper at `b` alone. You need the helper at `b` inside the
  body, and at `Last(order)` inside it or before the `forall` (R3).
- **Elementwise is not equal.** With every `view[b]` known, `Sum(Seen(partial, stale, view)) ==
  Sum(partial)` still fails until `assert Seen(partial, stale, view) == partial;` (R4).
- **One block is never a counterexample.** With `G = 1` the only slot is the reader's own, which
  is always fresh: `assert WrongTotal(1, [0], [1], [0], [true]);` fails ("assertion might not
  hold", related location: the `Sum` line of `WrongTotal`).
- **Assert the predicate, not its parts.** Asserting each conjunct of `WrongTotal` at your values
  (`IsPerm([0, 1], 2)`, the `Allowed` term, the `Sum` inequality) verifies line by line and
  still leaves "a postcondition could not be proved" on the `exists`: the verifier needs the term
  `WrongTotal(…)` itself (R5).
- **The visibility rule is a toy.** It is frozen in the spec and is not the PTX memory model: it
  only says which slots are guaranteed fresh. The lesson is the shape of the bug: without a fence
  between the partial's store and the ticket, drawing the last ticket says nothing about what the
  other blocks' stores look like to you.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: the helper call, the
  second call in the `forall` body, the extensionality step, or the witness term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the facts of a recursive search `Ticket(order, b)` | a helper `requires b in order ensures 0 <= Ticket(order, b) < \|order\| && order[Ticket(order, b)] == b`, body `if order[0] != b { Helper(order[1..], b); }` | R1 |
| "position `G - 1` iff it is the last entry" | the helper at `b`; distinctness does the rest | R2 |
| "every other ticket is below the last one" | `forall b \| 0 <= b < G ensures … { Helper(order, b); Helper(order, Last(order)); }` | R3 |
| `F(s) == F(t)` from `s[i] == t[i]` everywhere | `assert s == t;` | R4 |
| an `exists` over several sequences | `assert P(<literals>);` with `P` the predicate inside the `exists` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
