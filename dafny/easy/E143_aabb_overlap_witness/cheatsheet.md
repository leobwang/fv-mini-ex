# E143 · An AABB overlap test is exact: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, predicates, `if` statements, `assert`, and
reading an `exists`. **New here:** proving a Boolean result equal to an `exists` (`r <==> exists …`),
a two-variable witness given by an `assert`, and computing that witness with an if-then-else
expression, on the box overlap test of a collision engine.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E143` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `<==>` in the `ensures`) | one direction of `r <==> exists …` is not proved; the message does not say which | if the test is right, the missing direction is `r ==> exists …`: assert a witness (R1, R2). Otherwise fix the test |
| assertion might not hold (+ related location: a comparison inside the predicate) | the asserted point is not known to satisfy that comparison | another witness, or put the assert where `r` is known (R2) |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `r`; the empty stub shows this too | assign `r` first |

---

## Part 1 · `Overlaps`

Statement: an **AABB** (axis-aligned bounding box) is a rectangle with sides parallel to the axes.
Collision engines wrap each object in one and test the boxes before anything more expensive. The
model uses integer coordinates and closed boxes:

| Name | Meaning |
|---|---|
| `Box(minx, maxx, miny, maxy)` | a box, given by its left, right, bottom and top edge |
| `WF(b)` | well-formed: `minx <= maxx` and `miny <= maxy`, so the box contains at least one point |
| `Contains(b, x, y)` | the point `(x, y)` is in `b`, edges included |
| `r <==> exists x, y :: …` | `r` is true exactly when the two boxes have a common point |

The `ensures` does not mention any comparison between edges. It says what overlap **means**, and the
code computes it with four comparisons. **Exact** is both directions of `<==>`: no false alarm
(`r` true, so a common point exists) and no miss (a common point exists, so `r` is true). Because
the boxes are closed, two boxes that share only an edge or a corner overlap.

The idea behind the test is the **separating axis**: two boxes are disjoint exactly when, on the x
axis or on the y axis, one ends before the other starts.

### Proving that something exists

**R1 · a witness for `exists i, j :: P(i, j)`** changes the **context**. The verifier never invents
values for `i` and `j`: it tries only values for which a term `P(_, _)` already appears in the proof.
`assert P(c, d);` proves `P` at the concrete pair and puts that term in. Then the `exists` follows,
with `i = c` and `j = d`. One assert names both values. Placeholders: `Seat(rows, cols, i, j)`, a
hall with rows `1 .. rows` and columns `1 .. cols`.

| Experiment | Verifier |
|---|---|
| probe `assert exists i, j :: Seat(rows, cols, i, j);` | ✗ unknown |
| off R1 `assert Seat(rows, cols, 1, 1);` | ✗ postcondition `ensures exists i, j :: Seat(rows, cols, i, j)` |

### A Boolean result that equals an `exists`

**R2 · `ensures r <==> E`** changes the **goal list**: it is two goals, `r ==> E` and `E ==> r`. When
`E` is an `exists`, only one of them needs help. In `E ==> r` the `exists` is known, so the verifier
has a value to work with. In `r ==> E` the `exists` is the goal and needs a witness (R1). The witness
is right only when `r` holds, so the assert goes inside `if r { … }`, where `r` is known.
Placeholders: `Open(from, close, t)`, open from time `from` to time `close`, both included.

| Experiment | Verifier |
|---|---|
| probe `assert (exists t :: Open(from, close, t)) ==> r;` | ✓ known |
| probe `assert r ==> exists t :: Open(from, close, t);` | ✗ unknown |
| probe `assert Open(from, close, from);` | ✗ unknown |
| off R2 `assert Open(from, close, from);` | ✗ postcondition `ensures r <==> exists t :: Open(from, close, t)` |

The last two rows are the same assert. Before the `if` it fails, because `from <= close` may be
false there; inside the `if` it verifies.

### Computing the witness

**R3 · `if c then e1 else e2`** (an expression, so it can stand on the right of `:=`) picks a value,
and changes the **context**: afterwards `m == e1` is known if `c` holds, and `m == e2` if not. When
`c` compares the two values, `m` is the larger (or the smaller) one. Dafny has no built-in max for
two integers, so write it this way. Placeholders: `p q: int`.

| Experiment | Verifier |
|---|---|
| off R3 `if q > p then q else` | ✗ postcondition `ensures q <= m` |
| probe `assert m == p \|\| m == q;` | ✓ known |
| probe `assert m == q;` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2 + R3:** a meeting. One person is free from time `p`, another from time `q`, and the
building closes at `close`. `r` says whether some time suits both. The first time that suits both is
the later of the two starts: compute it (R3) where `r` is known (R2), then assert that it suits
both (R1).

| Experiment | Verifier |
|---|---|
| probe `assert Open(q, close, p);` | ✗ unknown |
| off W1 `if q > p then q else` | ✗ assertion `assert Open(p, close, t) && Open(q, close, t);` |
| probe `assert exists t :: Open(p, close, t) && Open(q, close, t);` | ✗ unknown |
| off W1 `assert Open(p, close, t) && Open(q, close, t);` | ✗ postcondition `ensures r <==> exists t :: Open(p, close, t) && Open(q, close, t)` |

The first probe shows why the choice is needed: one person's start alone may be too early for the
other. The second probe sits after `t` is computed: having the right value in a variable is not
enough, the verifier must also see `Open(…, t)`.

The exercise has two axes, so its witness is a pair of such values, one per axis. The two boxes also
have separate right and top edges, where W1 has one common closing time.

## Traps

- **Touching boxes overlap.** With `<` instead of `<=` in the test, the postcondition fails: a point
  on the shared edge lies in both boxes, but `r` is false.
- **Looking for a corner of one box inside the other is not exact.** Two boxes can cross like a plus
  sign, with no corner of either inside the other. The test "some corner of `b` is in `a`" fails the
  postcondition.
- **The correct test alone does not verify.** Four right comparisons still give the postcondition
  error, because `r ==> exists …` needs a witness (R1). Do not change the test; add the assert.
- **A corner of `a` is not the witness.** `assert Contains(b, a.minx, a.miny)` fails: `a` may start
  to the left of `b` or below it. Choose each coordinate separately (R3).
- **The witness needs `WF`.** The larger of the two left edges is at most both right edges only
  because each box has `minx <= maxx`. Without the `requires`, the assert of the witness fails.
- **`WF` is a `ghost predicate`.** It may appear in specs and asserts, not in the code's own
  tests: `if WF(a) { … }` with compiled code in the branches is rejected before verification.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists x, y :: P(x, y)` | `assert P(c, d);` at a concrete pair | R1 |
| prove `r <==> exists …` | assign `r`, then `if r { assert P(witness); }` | R2 |
| the direction `(exists …) ==> r` | nothing, when `r`'s test follows from `P` at any point | R2 |
| the larger of two values | `var m := if p >= q then p else q;` | R3 |
| a point common to several ranges | the largest of their lower ends, under the test that it is not past any upper end | W1 |
| "two closed ranges are not apart" | neither one ends before the other starts, with `<=` so that touching counts | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
