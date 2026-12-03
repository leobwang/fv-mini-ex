# E034 · Double in place: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, arrays, `modifies a` (the method may
write `a`) and `old(e)` (the value of `e` when the method started). **New here:** the aggregate
forall statement, which updates many array elements at once with no loop and no invariant.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E034` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the forall statement is missing, or its range or right-hand side is wrong |
| index out of range | an index `idx` written or read in the forall statement is not known to satisfy `0 <= idx < a.Length` for every `i` in the range | narrow the range (R3), or a `requires` on the length |
| left-hand sides for different forall-statement bound variables might refer to the same location (and right-hand sides might not be equivalent) | two values of `i` may write the same element with different values | write `a[i]`, or another index that is different for different `i` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `DoubleAll`

Statement: double every element of `a` in place: afterwards each `a[i]` is twice its old value.

### Updating every element at once

**R1 · `forall i | R(i) { a[i] := e; }`** (the aggregate forall statement) changes the **context**:
it performs the update `a[i] := e` for every `i` with `R(i)`, all at once, and afterwards the
verifier knows `a[i] == e` for each such `i`. It needs `modifies a`, but no loop and no invariant.
The range `R(i)` must keep every index the statement writes or reads in bounds. Placeholders:
`a: array<int>`, the rule `a[k] == k`.

| Experiment | Verifier |
|---|---|
| probe `assert a.Length > 0 ==> a[0] == 0;` | ✗ unknown |
| probe `forall i \| 0 <= i <= a.Length { a[i] := 0; }` | ✗ index `forall i \| 0 <= i <= a.Length { a[i] := 0; }` |
| off R1 `forall i \| 0 <= i < a.Length { a[i] := i; }` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == k` |
| probe `assert a.Length > 2 ==> a[2] == 2;` | ✓ known |

The range `0 <= i <= a.Length` includes `i = a.Length`, one past the end, so `a[i]` is out of range.

### Reads come before writes

**R2 · right-hand sides read the old array.** Inside a forall statement every right-hand side
reads the array as it was **before** the statement: all reads happen, then all writes. So
`a[i] := a[j]` takes the old `a[j]` even when another `i` writes `a[j]`; nothing is overwritten
before it is read. This changes the **context** after the statement: `a[i]` equals the right-hand
side evaluated in the old state. In `DoubleAll` the right-hand side reads `a[i]` itself, so it is
the old `a[i]`. Placeholders: `a: array<int>`, reverse in place (`a[k]` gets the old
`a[a.Length - 1 - k]`).

| Experiment | Verifier |
|---|---|
| off R2 `forall i \| 0 <= i < a.Length { a[i] := a[a.Length - 1 - i]; }` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[a.Length - 1 - k])` |
| probe `assert a.Length > 1 ==> a[a.Length - 1] == old(a[0]);` | ✓ known |
| probe `assert a.Length > 1 ==> a[a.Length - 1] == old(a[a.Length - 1]);` | ✗ unknown |

The `off R2` row shows the same thing as `off R1`: with no statement nothing is written, so the
`ensures` fails. The R2 experiment is the two probes. A loop doing the same updates one by one would
write `a[0]` first and later copy that new value back into the last element, so the last element
would end with its own old value. The first probe is the evidence that the forall statement does
not do this: the verifier knows the last element now holds the old `a[0]`, the value read before
any write. The second probe fails because the old `a[0]` and the old last element may differ, so
"the last element is unchanged" does not follow from what the verifier knows.

## Part 2 · `ShiftLeft`

Statement: move every element one place to the left (`a[i]` gets the old `a[i + 1]`); the last
element keeps its value.

### Choosing which indices are written

**R3 · the range of a forall statement** changes the **context**: only the indices in the range are
written, and every element outside it keeps its old value. The verifier knows that by itself; no
extra fact is needed. Placeholders: `a: array<int>`, zero the elements at even indices.

| Experiment | Verifier |
|---|---|
| off R3 `&& i % 2 == 0` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length && k % 2 == 1 ==> a[k] == old(a[k])` |
| probe `assert a.Length > 1 ==> a[1] == old(a[1]);` | ✓ known |

Without the second half of the range, every element becomes `0`, and the odd ones no longer keep
their values.

### Worked combinations

**W1 · R2 + R3:** swap neighbours (`a[0]` with `a[1]`, `a[2]` with `a[3]`, …) in an array of even
length, with one forall statement. Each index reads its partner's **old** value (R2). At an even `i`
the right-hand side reads `a[i + 1]`, which is in bounds only because the length is even: the range
and the `requires` together keep every read inside the array (R3).

| Experiment | Verifier |
|---|---|
| off W1 `requires a.Length % 2 == 0` | ✗ index `forall i \| 0 <= i < a.Length { a[i] := if i % 2 == 0 then a[i + 1] else a[i - 1]; }` |
| probe `assert a.Length > 1 ==> a[1] == old(a[0]);` | ✓ known |

The exercise uses the same two facts: `a[i] := a[i + 1]` reads the old neighbour (R2), and a range
that stops before the last index keeps `a[i + 1]` in bounds and leaves the last element alone (R3).

## Traps

- **One past the end.** A range `0 <= i <= a.Length`, or `0 <= i < a.Length` with a read of
  `a[i + 1]`, gives "index out of range". The range must keep every index `idx`, written or read,
  within `0 <= idx < a.Length`.
- **A loop is not a forall statement.** `for i := 0 to a.Length { a[i] := 2 * a[i]; }` does the same
  updates, but without an invariant the verifier forgets what the loop changed, and the
  postcondition fails. The forall statement needs no invariant.
- **Two indices may not write the same element with different values.** `a[i / 2] := i` gives
  "left-hand sides for different forall-statement bound variables might refer to the same
  location". Writing `a[i]` itself never has this problem.
- **The last element of ShiftLeft is not written.** If the range includes it, both "index out of
  range" (on `a[i + 1]`) and a postcondition error (on the last-element `ensures`) appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| update every element at once | `forall i \| 0 <= i < a.Length { a[i] := e; }` | R1 |
| read an element's value from before the update | just read it on the right-hand side: `a[i] := a[j];` | R2 |
| update only the elements whose index satisfies `P(i)` (the condition on the indices to update) | narrow the range: `forall i \| 0 <= i < a.Length && P(i) { … }` | R3 |
| leave the last element alone | `forall i \| 0 <= i < a.Length - 1 { … }` | R3 |
| keep `a[i + 1]` in bounds | a range or `requires` that rules out `i = a.Length - 1` | R3, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
