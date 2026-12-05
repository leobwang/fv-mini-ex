# E112 · Serial-number comparison is not an order: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires` and `ensures`, `assert`, `predicate`, `const`,
datatypes with plain constructors, and subset types `type T = x: X | P(x)`. **New here:** the
topic's wire-number model (a true number `x` travels as `x % N`), RFC 1982 serial comparison,
proving an `exists` over several variables by a witness that pins every variable, and what the
verifier works out by itself on integer and hex literals.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E112` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `exists` in the `ensures`) | the verifier did not try values that make the body true: some variable of the `exists` was never pinned | assert the whole body of the `exists` at your witness (R1) |
| assertion might not hold | the asserted fact is false, or not known, at that point; for a witness assert: the witness is wrong | work out `SLt` by hand on your numbers and pick others (R1, W1) |
| value does not satisfy the subset constraints of 'Serial' | a literal used as a `Serial` is negative or at least `N` | stay in `[0, N)`; `N` itself, `0x1_0000_0000`, is not a serial (R2's `bad` probe) |

---

## Part 1 · `NotTransitive`

Statement: RFC 1982 serial number arithmetic with `SERIAL_BITS = 32`. A sequence number in a
protocol header has 32 bits, so the true count `x : nat` of a long-lived connection travels as
`x % N`, with `N = 2^32` (`0x1_0000_0000`). `Serial` is the type of those wire values, the ints in
`[0, N)`. Picture them on a circle: after `N - 1` comes `0`. `HALF = 2^31 = N / 2`.

`SLt(a, b)` is RFC 1982's "a is before b": either `a < b` and `b - a < HALF`, or `a > b` and
`a - b > HALF` (then `b` is ahead of `a` by `N - (a - b) < HALF`, going forward past `N - 1`).
In words: going forward around the circle from `a`, you reach `b` in fewer than `HALF` steps.
The given `Agree` says why this is the right rule: if two true numbers `x < y` are less than
`HALF` apart, their wire values compare correctly, `SLt(x % N, y % N)`, whatever the wrap-around.
The verifier proves it with an empty body.

Prove that `SLt` is still not an order. `NotTransitive`: three serials with `SLt(a, b)`,
`SLt(b, c)` and `SLt(c, a)`, a cycle. (In an order, `a < b` and `b < c` give `a < c`, and with
`c < a` that is `a < a`.) The lemmas have no parameters, so there is no induction and no
`{:induction false}`.

### Proving an `exists` over several variables

**R1 · `assert P(t1, t2, t3);` before an `exists x, y, z :: P(x, y, z)` goal** changes the
**context**. The verifier never invents a witness. It tries only values that already occur in the
proof, and only inside the function applications it watches for that `exists` (its *triggers*,
here the `Beats(…, …)` terms). With several variables, **every** variable must be pinned by such
a term. Asserting the whole body at concrete values puts all of them in, and the `exists`
follows. Asserting one conjunct, `Beats(Paper, Rock)`, pins `x` and `y` but never `z`, so the
`exists` stays unproved although that assert verifies. A wrong witness makes the assert itself
fail. Placeholders: `Hand` (Rock, Paper, Scissors), `Beats(x, y)` (hand `x` beats hand `y`).

| Experiment | Verifier |
|---|---|
| probe `assert Beats(Rock, Paper) && Beats(Paper, Scissors) && Beats(Scissors, Rock);` | ✗ unknown |
| off R1 `assert Beats(Paper, Rock) && Beats(Rock, Scissors) && Beats(Scissors, Paper);` | ✗ postcondition `ensures exists x: Hand, y: Hand, z: Hand :: Beats(x, y) && Beats(y, z) && Beats(z, x)` |
| probe `assert Beats(Paper, Scissors);` | ✗ unknown |
| probe `lemma R1_one_conjunct() ensures exists x: Hand, y: Hand, z: Hand :: Beats(x, y) && Beats(y, z) && Beats(z, x) { assert Beats(Paper, Rock); }` | ✗ postcondition `R1_one_conjunct` |

The first probe is the cycle the wrong way round: rock does not beat paper. The third, after the
step, is the point of the entry: Paper beats Rock and Rock beats Scissors, yet Paper does not
beat Scissors. `Beats` is not transitive, and a three-step cycle is the witness.

### Literals and subset types

**R2 · integer literals, `const` and subset types** change nothing by themselves: the
**context** already knows them. `0x100` is 256 in hex, and `_` may separate digits
(`0x1_0000_0000` is `2^32`). A `const` equals its value everywhere. Arithmetic and comparisons
on literals, and predicates applied to literals, are worked out with no step, so a witness
assert on literals needs nothing before it. A literal given a subset type is checked against the
constraint at once. Watch the strict `<` at an edge: `Near(0, 100)` is false. This entry has no
step; every probe is either known or false. Placeholders: `K = 0x100`, `Byte` (ints in
`[0, 256)`), `Near(a, b)` (`b` is above `a` by less than 100).

| Experiment | Verifier |
|---|---|
| probe `assert K == 256;` | ✓ known |
| probe `assert 0x8000 * 2 == 0x1_0000;` | ✓ known |
| probe `var bad: Byte := 0x100;` | ✗ unknown |
| probe `assert Near(0, 99);` | ✓ known |
| probe `assert Near(0, 100);` | ✗ unknown |
| probe `assert !Near(99, 0);` | ✓ known |

The third probe fails with "value does not satisfy the subset constraints of 'Byte'": 256 is one
past the last byte, as `N` is one past the last serial.

## Part 2 · `Incomparable`

Statement: two **different** serials `a != b` with neither `SLt(a, b)` nor `SLt(b, a)`. In a
total order any two different values compare one way or the other. Here the forward distances
from `a` to `b` and from `b` to `a` add up to `N`, so one of them is below `HALF` unless both are
exactly `HALF`.

### Worked combinations

**W1 · R1 + R2:** `Near` is no total order either: two different bytes can be near in neither
direction. Assert the body of the `exists` at a pair (R1); `Near` on literals is evaluated by
itself (R2). A pair exactly 100 apart is the closest tie. A pair 99 apart is no witness: `Near(0,
99)` holds. For `Near` every pair at least 100 apart is a tie; on the serial circle only one
distance is left over.

| Experiment | Verifier |
|---|---|
| probe `assert 0 != 99 && !Near(0, 99) && !Near(99, 0);` | ✗ unknown |
| off W1 `assert 0 != 100 && !Near(0, 100) && !Near(100, 0);` | ✗ postcondition `ensures exists a: Byte, b: Byte :: a != b && !Near(a, b) && !Near(b, a)` |

The exercise is R1 and W1 on the serial circle: three forward steps around it for the cycle, and
the one distance that is neither below nor above `HALF` for the tie.

## Traps

- **The verifier never invents a witness.** An empty body fails with "a postcondition could not
  be proved on this return path" on the `exists`, although true witnesses exist.
- **Pin every variable.** In `NotTransitive`, `assert SLt(0, 0x5000_0000);` verifies and still
  leaves `c` unpinned: the same postcondition error. Assert all three conjuncts (one assert, or
  three in a row).
- **Exactly `HALF` apart is not "before".** Both clauses of `SLt` are strict, so the points
  `0, 0x4000_0000, 0x8000_0000` make no cycle: `SLt(0x8000_0000, 0)` is false, and the witness
  assert fails with "assertion might not hold". That pair is the `Incomparable` witness instead.
- **`N` is not a serial.** `0x1_0000_0000` is one past the last value; using it as a `Serial`
  gives "value does not satisfy the subset constraints of 'Serial'". Wrap it to `0`.
- **Why windows stay below `HALF`.** `Agree` is the only guarantee: serial comparison is right
  for numbers less than `HALF` apart, and this exercise shows it is no order beyond that. So a
  protocol that compares wire numbers must keep every number it compares within less than half
  the space of each other. TCP caps its scaled window at `2^30` for this reason (RFC 7323), and
  the QUIC and Go-Back-N problems of this topic rely on the same half-space rule.
- **Integers, not `bv32`.** Serials are `int` in `[0, N)` with `%`, not 32-bit bitvectors:
  converting between `bv32` and `int` in lemmas runs out of resources at the checker's limit.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists x, y, z :: P(x, y, z)` | `assert P(t1, t2, t3);` with the whole body, every variable given | R1 |
| check a witness is right | the same `assert`: a wrong one gives "assertion might not hold" | R1 |
| a large constant, readable | `0x8000_0000` (hex, `_` between digits) | R2 |
| the value of a predicate on literals | nothing: `assert SLt(…literals…);` is evaluated by itself | R2 |
| a literal of a subset type | stay inside the constraint; `N` is not in `[0, N)` | R2 |
| two different values ordered neither way | assert `a != b && !R(a, b) && !R(b, a)` at a pair on the edge | W1 |
| `SLt(a, b)` in words | forward from `a` to `b` around the circle of `N` takes fewer than `HALF` steps | |
| when serial comparison is right | true numbers less than `HALF` apart (`Agree`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
