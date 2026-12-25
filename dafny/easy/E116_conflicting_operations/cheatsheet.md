# E116 · Conflicting operations: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is predicate or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: predicates, lemmas with `requires`/`ensures`, datatypes and their
constructors, `&&`, `||`, `==>`. **New here:** reading a field that only some constructors
declare (and the constructor test `e.C?` that makes it legal), a field shared by every
constructor, a body written as a chain of `&&` clauses one per line, test lemmas whose rows pin a
predicate down, a symmetry lemma, and the transaction model that every problem of this topic
shares: `TxId` and `Key` are `nat`, values are `int`, and `Op = Read | Write | Commit | Abort`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E116` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in a test lemma: the row named in the related location is false for your predicate | the clause that row needs, or a clause that is wrong for it (R2) |
| Related location: this proposition could not be proved (pointing into the predicate's body) | the clause of the body that is false for that row | change or move that clause |
| destructor 'k' can only be applied to datatype values constructed by 'Read' or 'Write' | a field read `a.k` where `a.Read? \|\| a.Write?` is not known | put the constructor test in front of the read: `(a.Read? \|\| a.Write?) && … a.k …` (R1) |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `Conflict`

Statement: a transaction history is a sequence of operations, executed one at a time. `TxId`
(a transaction id) and `Key` are `nat`, values are `int`. `Read(t, k)`: transaction `t` reads key
`k`. `Write(t, k, v)`: `t` writes the value `v` to `k`. `Commit(t)` and `Abort(t)`: `t` ends,
keeping or undoing its writes. `Read` and `Write` are the **data operations**. Every `Op` has a
transaction `t` (the field is declared in all four constructors); only the data operations have a
key `k`. Two operations **conflict** when they are data operations of different transactions on
the same key and at least one of them is a `Write`. Those are exactly the pairs whose order can
change the outcome: swapping a read and a write of `k` changes the value read, and swapping two
writes changes the value left in `k`. Two reads, operations of one transaction (whose own order is
fixed anyway), and operations on different keys can be swapped freely. Conflicts are what a
scheduler must keep in order: the precedence graph, two-phase locking and conflict
serializability are all built on this predicate, and later problems of this topic declare `Op` and
`Conflict` again, byte for byte. The three lemmas `ConflictTable`, `ConflictSym` and `NoConflict`
are frozen with empty bodies, so they are tests: your `Conflict` alone must make them verify.
`NoConflict` lists the pairs that do not conflict, for any `a` and `b`; with the two positive rows
of the table and the symmetry it fixes `Conflict` completely.

### Fields of some constructors

**R1 · `e.spot` (a field that only some constructors declare)** changes the **goal**: it adds
`e.Park? || e.Leave?` (`e` was built by a constructor that has the field) at the place it is
written. A field that every constructor declares, with one name and one type (`e.car`), adds no
goal. A test before the read supplies the goal: `e.Park? || e.Leave?` in front of `&&`, or as the
condition of an `if`. Behind the read it is too late: `&&` checks its right side knowing its left
side, never the other way round. Ruling out the other constructors also works: with three
constructors, `!e.Honk?` decides `e.Park? || e.Leave?`. Placeholders: the guide's
`datatype Ev = Park(car: nat, spot: nat) | Leave(car: nat, spot: nat) | Honk(car: nat)`, in the
lemma `R1_fields(e)`.

| Experiment | Verifier |
|---|---|
| probe `var c := e.car;` | ✓ known |
| probe `var s := e.spot;` | ✗ "destructor 'spot' can only be applied to datatype values constructed by 'Park' or 'Leave'" |
| probe `var s := if e.Park? \|\| e.Leave? then e.spot else 0;` | ✓ known |
| probe `var b := (e.Park? \|\| e.Leave?) && e.spot == 0;` | ✓ known |
| probe `var b := e.spot == 0 && (e.Park? \|\| e.Leave?);` | ✗ "destructor 'spot' can only be applied to datatype values constructed by 'Park' or 'Leave'" |
| probe `var s := if !e.Honk? then e.spot else 0;` | ✓ known |

The fourth and fifth probes are the same condition with its two sides swapped: only the order in
which `&&` checks them differs. In the exercise, `Commit` and `Abort` both lack `k`, so `!a.Commit?`
alone is not enough: `a.Read? || a.Write?` is the test.

### Test lemmas

**R2 · a test lemma** (a lemma whose `ensures` rows are instances of a predicate) changes the
**goal list**: one goal per row. The predicate is not recursive, so the verifier replaces it by its
body at the row's arguments, symbolic ones included, and decides the row with no proof step. Every
clause of the body is there for some row: drop one and the row that needs it is reported, by the
related location of a "postcondition" error. Rows over symbolic values (`c != d`, any spot `s`)
test every pair of that shape at once, so a body that only special-cases a few literal values
cannot pass them. Placeholders: `R2_DoubleBooked(e, f)` (two different cars parked in one spot),
the lemma `R2_Table(c, d, s, r)` with `c != d && s != r`.

| Experiment | Verifier |
|---|---|
| off R2 `&& e.car != f.car` | ✗ postcondition `ensures !R2_DoubleBooked(Park(c, s), Park(c, s))` |
| probe `assert R2_DoubleBooked(Park(1, 7), Park(2, 7));` | ✓ known |
| probe `assert R2_DoubleBooked(Park(c, s), Park(d, r));` | ✗ unknown |

Without the step, one car logged twice counts as a double booking, and the error names exactly
that row. The second probe fails because it is false (`s != r`), and the error's related location
is the clause `&& e.spot == f.spot` that rules it out.

### Symmetry

**R3 · a symmetry lemma `ensures P(e, f) == P(f, e)`**, for all `e` and `f`, changes the
**goal**: both sides unfold to the body, once with `e` and `f` swapped, and they must agree on every
pair. A condition stated for both sides ("at least one of the two honks", `e.Honk? || f.Honk?`)
passes with an empty body. The same condition for one side only (`e.Honk?`) fails: it says "the
first one honks", and the order of the two is then part of the meaning. Placeholders:
`R3_AnyHonk(e, f)`, `R3_Noisy(e, f)` (the same car, and at least one honk), the lemma `R3_Sym(e, f)`.

| Experiment | Verifier |
|---|---|
| off R3 `\|\| f.Honk?` | ✗ postcondition `ensures R3_Noisy(e, f) == R3_Noisy(f, e)` |
| probe `assert (e.Honk? && e.car == f.car) == (f.Honk? && f.car == e.car);` | ✗ unknown |

The probe is the one-sided version written out: it fails because it is false (take `e` a honk and
`f` a park of the same car).

### Worked combination

**W1 · R1 + R2:** the spot changes hands. `W1_Handover(e, f)`: `e` is a `Leave` and `f` a `Park`
of the same spot, by a different car. The constructor tests come first, so the two `.spot` reads
are legal (R1); the test lemma `W1_Table` pins every clause (R2). Here the order of `e` and `f` is
part of the meaning (a leave, then a park), so there is no symmetry lemma, and a row checks that
the swapped pair is not a handover.

| Experiment | Verifier |
|---|---|
| off W1 `&& e.car != f.car` | ✗ postcondition `ensures !W1_Handover(Leave(c, s), Park(c, s))` |

`Conflict` has W1's shape, with tests that do not fix which side is which (R1), and one more
clause, "at least one is a `Write`", stated for both sides as in R3.

## Traps

- **The constructor test goes first.** `&& a.k == b.k` above (or without) the test
  `(a.Read? || a.Write?) && (b.Read? || b.Write?)` fails before any row is tried: two errors
  "destructor 'k' can only be applied to datatype values constructed by 'Read' or 'Write'", at
  `a.k` and at `b.k`.
- **"Not a Commit" is not "a data operation".** `!a.Commit? && !b.Commit?` as the test gives the
  same two destructor errors, and one in `NoConflict`: an `Abort` has no key either. Test
  `a.Read? || a.Write?`.
- **The same transaction never conflicts with itself.** Without `a.t != b.t`, the row
  `!Conflict(Write(t, k, v), Write(t, k, w))` and the second `ensures` of `NoConflict` fail. A
  transaction's own operations keep their program order anyway, so they impose nothing on a
  scheduler.
- **"At least one Write" is on both sides.** `&& a.Write?` alone fails the read-then-write row
  `Conflict(Read(t, k), Write(u, k, w))` and `ConflictSym`. `&& a.Write? && b.Write?` fails the
  same row: a read and a write of one key conflict.
- **`a.t` needs no test.** Every constructor of `Op` declares `t: TxId`, so `a.t` is legal for a
  `Commit` too. Only `k` (and `v`) need the test.
- **The stub is right on every negative row.** `false` already satisfies the four `!Conflict`
  rows, `ConflictSym` and `NoConflict`, so the stub gives one error, at the first positive row
  `ensures Conflict(Read(t, k), Write(u, k, w))`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here, in a test lemma, it usually is false: read the related location.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| which constructor built `a`? | `a.Read?`, `a.Write?` (always allowed) | R1 |
| a field only some constructors have | `(a.Read? \|\| a.Write?) && … a.k …`, the test first | R1 |
| a field every constructor has | `a.t`, no test | R1 |
| a predicate as a chain of clauses | one clause per line: `&& clause` | R2 |
| test a predicate on every pair of a shape | `lemma T(t: nat, u: nat) requires t != u ensures P(A(t), B(u)) ensures !P(…)` | R2 |
| "the order of the two does not matter" | `lemma Sym(a: Op, b: Op) ensures P(a, b) == P(b, a) { }` | R3 |
| "at least one of the two is X" | `(a.X? \|\| b.X?)` | R3 |
| the error at an unguarded field read | "destructor 'k' can only be applied to datatype values constructed by 'Read' or 'Write'" | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
