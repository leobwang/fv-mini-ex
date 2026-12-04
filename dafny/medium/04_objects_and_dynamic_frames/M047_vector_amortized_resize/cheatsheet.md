# M047 · Grow-and-shrink vector: amortized copy cost: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the class or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, arrays, sequences and slices `s[..k]`; and M044's dynamic-frames shape and
growing array: a ghost footprint `Repr`, an invariant `Valid()` that reads only `this, Repr`, ghost
updates, copying into a new array with a forall statement and adding it to `Repr`.
**New here:** ghost cost counters tied to real work by an accounting `ensures` on the array's
identity, an invariant strengthened by a potential so that one call keeps it, and halving with
`c / 2`.

**Terms.** The **capacity** is `data.Length`; `size` of its slots are in use, and `Contents`
(ghost) is their contents, `data[..size]`. A **ghost counter** is a ghost field that counts work:
`ops` counts calls to `Push` and `Pop`, `copies` counts elements moved from the old array into a
new one. A **two-state ensures** relates the state after a call to the state before it through
`old(…)`. An invariant is **inductive** when every method that starts in a state satisfying it
ends in one: the verifier checks exactly this, one call at a time, from any such state. An
**amortized** bound limits the total over any sequence of calls (`copies <= 2 * ops`: on average
at most 2 moves per call) while one call may cost much more. A **potential** is a ghost quantity
`Phi >= 0` (here a formula in `size` and `data.Length`) added to the bound, `copies + Phi <= 2 * ops`:
cheap calls raise `Phi`, and an expensive call pays its cost out of `Phi`. The rule each call must
meet is `moved + Phi_after <= Phi_before + 2`, measured over the whole call (2 is the call's share
of `2 * ops`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M047` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, related location `Valid()`, then `CostInv()`, then one line of your `CostInv` body | at the end of the method that conjunct of `CostInv` is false or unknown | if it is the potential inequality: a missing ghost update (`ops`, `copies`), a wrong resize rule, or a potential that does not pay for the resize (R2); if it is a space implication: a missing shrink |
| the same, related location on `this in Repr && data in Repr`, `0 < data.Length && size <= data.Length` or `Contents == data[..size]` | a representation conjunct of `Valid()` fails | the `Repr` update, the `data.Length >= 2` guard before halving (R3), the forall copy or the ghost update |
| the same, related location on `data != old(data) ==> copies == old(copies) + …` | the method moved the elements into a new array and did not pay exactly that many copies | `copies := copies + size;` in the resize branch, after `size` has its final value (R1) |
| the same, on `data == old(data) ==> copies == old(copies)` | `copies` changed on a path that keeps the array | pay only inside the resize branch (R1) |
| the same, on `ensures copies <= 2 * ops && data.Length <= 4 * \|Contents\| + 3` | `Valid()` (with your `CostInv`) does not imply a public bound | `CostInv` needs the potential inequality (cost half) or the two space implications (space half) |
| index out of range | `data[size]` with `size` not known to be below `data.Length` | grow first, and point `data` at the new array |
| out-parameter 'x', which is subject to definite-assignment rules, might be uninitialized at this return point | `Pop` returns without assigning `x` (the stub) | assign it from `data[size]` after the decrement |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `CostInv`

Statement: the body of `ghost predicate CostInv()`, which reads `this, Repr`. The frozen `Valid()`
is the representation facts (`this` and `data` in `Repr`, `0 < data.Length`, `size <= data.Length`,
`Contents == data[..size]`) plus `CostInv()`. Every method's `requires Valid()` gives you
`CostInv()`, and every `ensures Valid()` makes it a goal. Push and Pop also promise the public
bounds `copies <= 2 * ops` and `data.Length <= 4 * |Contents| + 3`, which must follow from
`Valid()`. `|Contents| == size` follows from `Contents == data[..size]` (equal sequences have equal
lengths), so the space bound comes from facts over `size` alone, with no assert. Only the cost
bound needs help: the space bound is kept by every call as it stands (each resize restores it),
so the solution's two implications are one convenient form; the single conjunct
`data.Length <= 4 * size + 3` verifies too.

### What `copies` counts

**R1 · an accounting `ensures` on the array's identity**,
`ensures cell != old(cell) ==> cost == old(cost) + 1` with
`ensures cell == old(cell) ==> cost == old(cost)`, changes the **goal list**: every path through
the method gets the goal that matches it. A path that points `cell` at an array from `new`, which
differs from every old array, must raise `cost` by exactly the price; a path that keeps the array
must leave `cost` alone. The ghost counter is never updated for you, and it cannot be skipped:
moving without paying fails the first clause, paying without moving fails the second.
Placeholders: class `R1_Box` with a one-slot array `cell`, ghost `Val == cell[0]`, ghost `cost`;
`Move(b)` moves the slot into a new array when `b` holds.

| Experiment | Verifier |
|---|---|
| probe `assert c != old(cell);` | ✓ known |
| off R1 `cost := cost + 1;` | ✗ postcondition `ensures cell != old(cell) ==> cost == old(cost) + 1` |
| probe `cost := cost + 1;` | ✗ postcondition `ensures cell != old(cell) ==> cost == old(cost) + 1` · ✗ postcondition `ensures cell == old(cell) ==> cost == old(cost)` |

The first probe is why the right clause applies: a fresh array is known to differ from the old one.
The last probe pays once more after the `if`, on both paths: the moving path now pays 2 and the
other path pays 1, so both clauses fail. (With the step off as well, only the second clause fails:
the moving path pays exactly 1 again.) In `Vec`, the price is the number of elements moved: `size`
in `Push`'s growth, `size` after the decrement in `Pop`'s shrink. So `copies` measures the real
work of every resize, and `copies <= 2 * ops` is a real cost bound.

### Why the bound needs a potential

**R2 · strengthening an invariant with a potential** changes the **goal**: the verifier checks a
method from *any* state that satisfies the invariant, reachable or not. A bound that is true in
every reachable state (here `w <= n`: work done is at most the number of calls) can still fail
that check, because some unreachable state (`w == n` with a flush due) breaks it. Adding a
potential `p` (work owed but not yet done) to the bound, `w + p <= n`, rules those states out and
makes the invariant inductive. The original bound follows from it.
Placeholders: class `R2_Box` with fields `w` (work done), `n` (calls), `p` (calls since the last
flush); every third `Tick` flushes and costs 3.

| Experiment | Verifier |
|---|---|
| off R2 `w + p <= n &&` | ✗ postcondition `p < 3 && w <= n` |
| probe `assert w + 3 <= n + 1;` | ✓ known |

The probe sits in the flush branch, where `p == 2`: from `w + p <= n` the verifier knows the flush
fits. Uncomment it with the R2 step off as well: "assertion might not hold" on the probe, and that
is the whole gap (the postcondition error disappears, because a failed assert is assumed
afterwards). In `Vec`, `copies <= 2 * ops` plays the part of `w <= n`, and a doubling Push moves
`size` elements in one call: `CostInv` needs a potential that has saved up at least that much,
less the 2 the call itself pays.

### Halving

**R3 · `c / 2`** (division by a literal) changes the **context**: the verifier knows by itself that
`2 * (c / 2) <= c <= 2 * (c / 2) + 1` for `c >= 0` (it rounds down), with no step. It does not know
`c / 2 > 0` unless `c >= 2`: halving 1 gives 0. Placeholders: `c: int`, `h := c / 2`.

| Experiment | Verifier |
|---|---|
| off R3 `requires c >= 2` | ✗ postcondition `ensures h > 0` |
| probe `assert 2 * h <= c <= 2 * h + 1;` | ✓ known |
| probe `assert 2 * h == c;` | ✗ unknown |

A potential may use `data.Length / 2` freely. `Pop` halves the capacity, and needs
`data.Length >= 2` first or `Valid()`'s `0 < data.Length` fails.

### Worked combination

**W1 · R1 + R2:** a batching box. `Add()` raises the logical total `Val` by 1 but keeps the bump
pending in `p`; every third `Add` flushes, writing the new total into a fresh one-slot array, which
costs 3. The flush branch pays (R1); the public bound `cost <= n` alone is not kept by a flush, so
`Inv()` carries the potential `p` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `cost + p <= n &&` | ✗ postcondition `ensures cost <= n` |
| off W1 `cost := cost + 3;` | ✗ postcondition `ensures cell != old(cell) ==> cost == old(cost) + 3` |

`CostInv` is this `Inv()`'s cost line with a different potential: in `W1_Box` the potential is a
counter that rises by 1 per call; in `Vec` it is a formula in `size` and `data.Length` that is
small right after a resize and grows as the vector moves away from half full.

## Part 2 · the constructor

Statement: `Valid()`, `fresh(Repr)`, `Contents == []`, `copies == 0` and `ops == 0`. With both
counters 0, `CostInv` forces the potential of the starting state to be 0, which (with the usual
potential, where an empty vector has `Phi == data.Length / 2`) means **one** slot: two or three
slots fail CostInv's potential inequality. Two slots would be sound for the real cost bound; it is
this `Phi` that rejects them. Then `size`,
`Contents`, both counters, and `Repr := {this, data}` as in M044. Without the `Repr` line: three
postcondition errors (`this in Repr`, `data in Repr`, `fresh(Repr)`).

## Part 3 · `Push`

Statement (besides the standard contract): `Contents == old(Contents) + [x]`,
`ops == old(ops) + 1`, the two accounting clauses with price `|old(Contents)|` (the old `size`),
and the public bounds. The body is M044's `Push` plus two ghost updates: `copies := copies + size;`
inside the growth branch (R1) and `ops := ops + 1;` at the end. Growth must **double**: growing by
one slot keeps `copies` within the accounting clause but breaks CostInv's potential inequality,
because a resize then comes every call. The write `data[size] := x` is in range with no assert:
either `size < data.Length` already, or the growth made `data.Length == 2 * size`.

## Part 4 · `Pop`

Statement: the last element is returned, `Contents` drops it, `ops == old(ops) + 1`, the
accounting clauses with price `|Contents|` (the size *after* the pop), and the public bounds.
Decrement first, read `x`, update `Contents` and `ops`, then shrink when `4 * size <= data.Length`
and `data.Length >= 2` (R3): a new array of `data.Length / 2` slots, a forall copy of the `size`
elements, `data := nd`, `Repr := Repr + {nd}`, and `copies := copies + size` (R1). The copy is in
range with no assert: `4 * size <= data.Length` gives `size <= data.Length / 2`. Without the
shrink: three postcondition errors, two on CostInv's space implications and one on the public
space bound.

## Traps

- **`copies <= 2 * ops` is not inductive.** As `CostInv` (with the space implications) it gives
  two errors, at `Push` and at `Pop`, on that line: one call from a state with `copies == 2 * ops`
  and a full array breaks it. Add a potential (R2).
- **`CostInv` as `true` (the stub)** gives four errors, two at each method, on the public bounds'
  `ensures` line: nothing implies either half.
- **Resize rules are forced by the bounds.** Growing by one slot, or shrinking at half full
  (`2 * size <= data.Length`, after which one Push doubles again: thrashing), fails CostInv's
  potential inequality. Never shrinking fails the space bound. Use: double when full, halve when at
  most a quarter full.
- **Pay after the decrement in `Pop`.** The price is `|Contents|`, the new size. Paying `size + 1`
  fails `data != old(data) ==> copies == old(copies) + |Contents|`.
- **Halve only from `data.Length >= 2`** (R3); otherwise a one-slot array becomes zero slots and
  `0 < data.Length` fails.
- **Start with one slot.** With the usual potential, a larger empty array has positive potential
  with `copies == ops == 0`, so the constructor fails the potential inequality.
- **Ghost counters are never updated for you.** Forgetting `ops := ops + 1;` in `Push` fails both
  `ops == old(ops) + 1` and the potential inequality.
- **A failing `Valid()` shows a chain of related locations:** the `ensures`, then `CostInv()`
  inside `Valid`, then the conjunct of your `CostInv` body. Read the last one.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| pay for moving k elements into a new array | `copies := copies + k;` inside the resize branch | R1 |
| check a new array differs from the old one | `fresh` from `new`: `assert nd != old(data);` holds | R1 |
| make an amortized bound inductive | invariant `cost + Phi <= 2 * ops` with a potential `Phi >= 0` | R2 |
| a piecewise potential | `(if cond then e1 else e2)` inside the inequality | R2 |
| halve a capacity | `c / 2`, known `2 * (c / 2) <= c`; needs `c >= 2` for `c / 2 > 0` | R3 |
| a space bound | implications `size > 0 ==> cap <= 4 * size`, `size == 0 ==> cap <= 3` (or `cap <= 4 * size + 3`) | |
| combine payment and potential | W1's `Inv()` and `Add()` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
