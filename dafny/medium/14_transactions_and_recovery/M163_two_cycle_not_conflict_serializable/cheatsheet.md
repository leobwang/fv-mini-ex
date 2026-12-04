# M163 · A two-cycle rules out conflict serializability: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences, tuples, datatypes with
destructors (`h[i].t`), set comprehensions over positions and `PrecEdges` (M161).
**New here:** naming the positions behind a membership with `var i, j :| …`, mentioning a member
so that a set equality is used, a `!P` goal proved by contradiction, and membership facts about a
literal sequence.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M163` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `ensures !ConflictEquiv(h, s)`) | assuming `ConflictEquiv(h, s)`, the verifier found no contradiction with the terms it has | name the positions (R1) and mention both pairs in `COrd(h)` (R2, W1) |
| assertion might not hold, on `assert (h[i], h[j]) in COrd(h);` | the names do not describe a conflicting pair with `i < j` | copy the comprehension's range and test into the `:\|` exactly (R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `:\|` asks for positions that are not known to exist | a predicate that a known membership gives (R1) |
| a precondition for this call could not be proved (related location: a half of `requires (a, b) in PrecEdges(h) && (b, a) in PrecEdges(h)`) | at the call, that edge of `Classic` is not known | mention, in any fact, the positions of that edge first (R4, W2) |
| a postcondition could not be proved on this return path (+ related location: `ensures !ConflictEquiv(Classic, s)`) | nothing gives the goal | a call of `TwoCycle` at the cycle's two transactions (W2) |

---

## Part 1 · `TwoCycle`

The domain. A serial history runs transactions one after another, so each transaction's
operations are contiguous. Conflict equivalence keeps the operations and the order of every
conflicting pair. If `Ta` has an operation before a conflicting operation of `Tb` (edge `(a, b)`),
every conflict-equivalent history keeps that pair in that order, so in a serial one `Ta`'s block
comes first. A second edge `(b, a)` forces `Tb`'s block first. Both cannot hold, so a cycle in the
precedence graph rules out conflict serializability. This lemma proves it for a cycle of length
two, the case every textbook draws. (H096 goes the other way, with a different equivalence: an
acyclic graph gives a serial order with the same final state and the same reads.)

Statement: from two memberships in `PrecEdges(h)` and `Serial(s)`, prove `!ConflictEquiv(h, s)`.
The two orders are different sets: `PrecEdges` holds pairs of transaction ids, `COrd` pairs of
whole operations. Only `COrd` is compared between `h` and `s`, so the proof moves from one to the
other: the positions behind each edge give a pair of operations in `COrd(h)`.

### Naming the positions behind an edge

**R1 · `var i, j :| P(i, j);`** (assign such that) changes the **context**. A known membership in
a set comprehension, `(x, y) in Steps(s)`, says that some positions `i < j` produce `(x, y)`, but
gives them no names. `:|` names them. Its goal is that such `i`, `j` exist, which the membership
gives when `P` copies the comprehension's range and test and says the result is `(x, y)`.
Afterwards `P(i, j)` is known and nothing else about `i` and `j`. With names, later lines can
write terms such as `s[i]`. Placeholders: `s: seq<int>`; `Steps(s)` is the set of pairs
`(s[i], s[j])` of two different values with `i < j`. In the exercise, `P` is
`0 <= i < j < |h| && Conflict(h[i], h[j]) && (h[i].t, h[j].t) == (a, b)`.

| Experiment | Verifier |
|---|---|
| probe `assert s[i] == x && s[j] == y;` | ✓ known |
| probe `assert i + 1 == j;` | ✗ unknown |
| probe `var k :\| 0 <= k < \|s\| && s[k] == x + y;` | ✗ unknown |
| probe `var m, n :\| 0 <= m < n < \|s\| && (s[m], s[n]) == (y, x);` | ✗ unknown |

R1 has no `◀` step: its experiments are the probes. (Commenting out the `:|` line shows
nothing by itself, since no line after it uses the names; with a probe uncommented, Dafny rejects
the unknown name before it verifies anything.) The last two probes fail
with "cannot establish the existence of LHS values that satisfy the such-that predicate":
nothing says such positions exist. Commenting out R1's `requires` gives the same error on the
`:|` line itself, for the same reason. The second probe shows that the names carry only `P`.

### Using a set equality

**R2 · `assert t in A;` before using a known `A == B`** changes the **context**. The verifier uses
a set equality only at members that are mentioned somewhere in the proof. `Vals(s) == Vals(u)`
says nothing about `s[a]` until a line writes `s[a] in Vals(s)` (or `s[a] in Vals(u)`). After the
mention, `s[a]` is known to be in `Vals(u)`, so some position of `u` holds it. Placeholders:
`s u: seq<int>`, `Vals(s)` the set of values of `s`. In the exercise, `A == B` is
`COrd(h) == COrd(s)` and the member is the pair of operations `(h[i], h[j])`.

| Experiment | Verifier |
|---|---|
| off R2 `assert s[a] in Vals(s);` | ✗ postcondition `ensures exists b :: 0 <= b < \|u\| && u[b] == s[a]` |
| probe `assert exists b :: 0 <= b < \|u\| && u[b] == s[a];` | ✗ unknown |
| probe `assert s[a] in Vals(u);` | ✓ known |

The probes sit before the step. The first is the goal itself: unknown until a member is
mentioned. The second is known: it mentions the member, which is all that is needed.

### Proof by contradiction

**R3 · a goal `!P`** changes the **goal**: the verifier proves it by contradiction by itself. It
assumes `P` and looks for a contradiction, using `P`'s quantifier at the terms already in the
proof. Placeholders: `Grouped(s)` (equal values sit together, the shape of `Serial`), and four
positions with `x` at `p` and `q2`, `y` at `q` and `p2`, `p < q`, `p2 < q2`. If `p2 < p`, the
triple `p2, p, q` reads `y x y`; otherwise `p, p2, q2` reads `x y x`. Either breaks `Grouped`, and
the verifier does that case split itself. The step that matters is `x != y`. Without it nothing
breaks. In the exercise, `x != y` is `a != b`, which `Conflict` gives, and the four positions are
where `s` holds the two pairs of operations.

| Experiment | Verifier |
|---|---|
| off R3 `requires s[p] != s[q]` | ✗ postcondition `ensures !Grouped(s)` |
| probe `assert Grouped(s) ==> false;` | ✓ known |
| probe `assert false;` | ✗ unknown |
| probe `if Grouped(s) { assert false; }` | ✓ known |
| probe `assert p2 < p ==> !Grouped(s);` | ✓ known |

`assert false;` fails: the context itself is consistent, and the contradiction appears only once
`Grouped(s)` is assumed. The `if` probe shows the usual hand-written shape of a proof by
contradiction. It verifies, but the goal needed no `if`.

### Worked combination

**W1 · R1 + R2:** carry a fact across a set equality. From `d in Lasts(s)`, name the position `a`
whose value ends in `d` (R1), then mention `s[a]` as a member of `Vals(s)` (R2). The verifier then
finds a position of `u` holding `s[a]`, and so `d in Lasts(u)`. Placeholders: `Lasts(s)`, the set
of last digits `s[a] % 10`.

| Experiment | Verifier |
|---|---|
| off W1 `assert s[a] in Vals(s);` | ✗ postcondition `ensures d in Lasts(u)` |
| probe `assert d in Lasts(u);` | ✗ unknown |

The exercise does W1 twice, once per edge: name the positions in `h` (R1), mention the pair in
`COrd(h)` (R2), and R3 does the rest with `Serial(s)`.

## Part 2 · `ClassicNotConflictSerializable`

The domain. `Ri(x)` is `Read(i, 0)` and `Wi(x)` is `Write(i, 0, v)`: transaction `Ti` reads or
writes key `x`, which is 0. `Classic = R1(x) W2(x) W1(x) W3(x)`: `T1` reads `x`, `T2` writes it,
`T1` writes it, `T3` writes it last. `R1(x)` before `W2(x)` is the edge `(1, 2)`, and `W2(x)`
before `W1(x)` is `(2, 1)`, so the graph has a two-cycle and Part 1 applies.

Two histories are **view-equivalent** when every read reads the value of the same write (or the
initial value) in both, and each key's last write is the same in both. A history is
**view-serializable** when some serial history is view-equivalent to it. `Classic` is: in the
serial order `T1 T2 T3` the read still sees the initial value and `W3(x)` is still the last
write, because `W3(x)` is a blind write (no read of `x` in `T3` before it) that overwrites both
earlier writes before anyone reads them. Conflict serializability is the stricter test, and this
history is the standard example of the gap. That `Classic` is view-serializable is stated here,
not proved: it is not part of the spec.

Statement: for every serial `s`, `!ConflictEquiv(Classic, s)`. The proof is one call of
`TwoCycle`, once its `requires` are known.

### Facts about a literal

**R4 · `assert Row[1] == 14;` on a literal sequence** changes the **context**. A membership in a
comprehension over a literal, `14 in Vals(Row)`, is not found by itself: the verifier never
invents the position. Any fact that mentions `Row[1]` is enough, and positions that are not
mentioned stay unknown. Placeholders: `Row = [3, 14, 25]`. In the exercise, the positions are
0, 1 and 2, the ones the two edges of the cycle use. Which fact mentions them does not matter:
`Conflict(Classic[0], Classic[1])` and `Conflict(Classic[1], Classic[2])` (one per edge) is the
natural choice, but so is `Classic[0].t == 1 && Classic[1].t == 2 && Classic[2].t == 1`, and an
off-by-one fact such as `Conflict(Classic[2], Classic[3])` still mentions position 2.

| Experiment | Verifier |
|---|---|
| off R4 `assert Row[1] == 14;` | ✗ postcondition `ensures 14 in Vals(Row)` |
| probe `assert 14 in Vals(Row);` | ✗ unknown |
| probe `assert 3 in Vals(Row);` | ✗ unknown |

The first probe sits before the step: asserting the membership itself does not help. The second
sits after it: position 0 is still not mentioned.

### Worked combination

**W2 · R4 + a lemma call:** call `W1_transfer` on the literal `Row`. Its `requires` become goals
at the call, and `4 in Lasts(Row)` needs the position of `14` mentioned first (R4). A call at a
digit whose position is not mentioned (`5`, from `25` at position 2) fails at its `requires`.

| Experiment | Verifier |
|---|---|
| off W2 `assert Row[1] == 14;` | ✗ precondition `requires d in Lasts(s)` |
| probe `W1_transfer(Row, u, 5);` | ✗ precondition `requires d in Lasts(s)` |

The exercise mentions the positions both edges of the cycle use (0, 1, 2), then calls
`TwoCycle` at its two transactions.

## Traps

- **Mention both pairs.** With only one of the two `COrd(h)` asserts (either one), the verifier
  reports "a postcondition could not be proved on this return path" on
  `ensures !ConflictEquiv(h, s)`, the same error as with none. The contradiction with `Serial(s)`
  needs the positions in `s` of both pairs.
- **Mention the pairs in `COrd(h)`, not `COrd(s)`.** In the body the verifier does not know
  `ConflictEquiv(h, s)`: it assumes it only when it proves the final `!ConflictEquiv(h, s)`. So
  `assert (h[i], h[j]) in COrd(s);` there cannot be proved: "assertion might not hold" on each
  such assert. Inside an `if ConflictEquiv(h, s) { … }` wrapper, the `COrd(s)` form works too,
  but the wrapper is not needed (R3).
- **`COrd` compares operation values, not positions.** A history that repeats an operation (the
  same `Write(1, 0, 5)` twice) can have `COrd(h) == COrd(s)` with no position-by-position match
  that keeps every conflicting pair in order. So `ConflictEquiv` is coarser than the textbook
  definition there. The textbook condition implies it, so `TwoCycle`'s `!ConflictEquiv` is at
  least as strong as the textbook claim. `Classic` avoids the issue: its four operations are
  distinct (the written values 2, 1, 3 tell the writes apart).
- **Copy the comprehension's test into the `:|`.** Without `Conflict(h[i], h[j])` the names may
  be any two positions, and `assert (h[i], h[j]) in COrd(h);` fails with "assertion might not
  hold". The same happens with the positions swapped (`0 <= j < i`): the earlier operation comes
  first.
- **The multiset half of `ConflictEquiv` is never used.** The proof needs only `COrd(h) ==
  COrd(s)`. The multiset is there because conflict equivalence is defined that way, and it is what
  makes Part 2 say "no reordering of these four operations".
- **An edge of a literal is not proved by asserting it.** `assert (1, 2) in PrecEdges(Classic);`
  fails with "assertion might not hold", like R4's first probe. Assert a fact at the positions
  (`Conflict(Classic[0], Classic[1])`), then the membership follows.
- **There is no case analysis to write.** The two cases (which block of `s` comes first) are the
  verifier's (R3). If `TwoCycle` fails, a term is missing, not a case.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| names for the positions behind `x in (set i, j \| R :: F)` | `var i, j :\| R && F == x;` | R1 |
| use a known `A == B` at a member | `assert t in A;` (mentions `t`) | R2 |
| prove `!P` | nothing: the verifier assumes `P` and refutes it with the terms it has | R3 |
| "these two values differ" for a contiguity argument | from the test that built them (`Conflict` gives `a.t != b.t`) | R3 |
| a membership about a literal sequence | `assert Row[1] == 14;` (name the position) | R4 |
| carry a membership across `A == B` | `var a :\| …;` then `assert s[a] in A;` | W1 |
| a lemma's `requires` about a literal | the R4 facts first, then the call | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
