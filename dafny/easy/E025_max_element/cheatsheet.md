# E025 · Max element value: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with an out-parameter, `requires`/`ensures`, `if`, arrays
(`a.Length`, `a[i]`), `while` loops with invariants and bounded `forall` quantifiers (E008).
**New here:** proving an `exists` (it needs a witness) and ghost variables.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E025` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; for an `exists`, it has no witness | an invariant that carries the missing fact out of the loop; for an `exists`, a known fact that names the witness (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | update every variable the invariant mentions, ghost ones included (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at the first `i` |
| index out of range | `a[w]` or `a[j]` with the index not known to be in `0 .. a.Length - 1`, also inside an invariant | a bound in the invariant (`0 <= w < i`, `1 <= i <= a.Length`) |
| ghost variables such as w are allowed only in specification contexts | compiled code reads a ghost variable (rejected before verification) | read it only in invariants, asserts and other ghost code |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` on a ghost value assigns a compiled variable | make the decision on compiled values |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `MaxElement`

Statement: for a non-empty array `a`, return `m` with two properties: every element is at most `m`
(the `forall` ensures), and `m` is one of the elements (the `exists` ensures). Without the second, a
huge constant would do.

### Proving an `exists`

**R1 · a witness for `exists k :: P(k)`** changes the **goal**: the verifier proves the `exists`
only when it finds a term `t` with `P(t)`. It does not search for `t`: it tries only terms that
already appear in what it knows and that fit the pattern of `P` (`Double(…)` in the guide, `a[…]` in
an `exists` over array indices). A known fact that mentions `Double(t)`, such as
`Double(n / 2) == n`, hands over the witness. In the exercise the fact `a[w] == m` does the same
for `exists i :: 0 <= i < a.Length && a[i] == m`. Placeholders: `n: int` with `n % 2 == 0`,
`Double(k) = 2 * k`.

| Experiment | Verifier |
|---|---|
| probe `assert n == 2 * (n / 2);` | ✓ known |
| probe `assert exists k :: Double(k) == n;` | ✗ unknown |
| off R1 `assert Double(n / 2) == n;` | ✗ postcondition `ensures exists k :: Double(k) == n` |

The verifier knows `n == 2 * (n / 2)`, yet not the `exists`: no known fact contains a term
`Double(…)`, so it has no candidate for `k`.

### A ghost variable as the witness

**R2 · `ghost var g := e;`** changes the **context**: `g == e` is known, as for any variable, but
`g` exists only for the verifier. It is erased from the compiled program, so compiled code may never
read it (`x := k;` is rejected before verification starts). Ghost code (invariants, asserts, ghost
assignments like `k := k + 1;`) may read compiled values. A loop forgets what it changes, ghost
variables included, unless an invariant ties them to the compiled state. So a ghost variable that
records a witness needs an invariant that says what it witnesses, and every assignment that moves
the witnessed value must move the ghost too. Placeholders: `n: nat`, `x` steps by 2 from 0, the
ghost counter `k`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant x == Double(k)` | ✗ postcondition `ensures exists k :: Double(k) == x` |
| off R2 `k := k + 1;` | ✗ invariant maintained `invariant x == Double(k)` |
| probe `assert x == Double(k);` | ✓ known |
| probe `assert k == x / 2;` | ✓ known |

After the loop the invariant gives `x == Double(k)`: that term `Double(k)` is the witness (R1), so
the `exists` ensures holds. In the exercise `w` plays `k`, and `a[w] == m` plays `x == Double(k)`.

The exercise combines the two: a ghost index `w` moved together with `m` (R2), an invariant
`a[w] == m` that keeps it, and that fact as the witness for the `exists` ensures (R1).

## Traps

- **Move the ghost with the value.** Setting `m := a[i]` without `w := i` breaks `a[w] == m`:
  "this invariant could not be proved to be maintained by the loop".
- **Compiled code may not read `w`.** `m := a[w];` gives "ghost variables such as w are allowed only
  in specification contexts"; an `if` on `w` that assigns a compiled variable gives "assignment to
  non-ghost variable is not allowed in this context".
- **An `exists` invariant also works here.** An invariant "some index of the scanned part holds
  `m`", written with `exists`, verifies too, because `m := a[i]` puts the term `a[i]` in front of
  the verifier. The ghost index turns the `exists` into the plain fact `a[w] == m`, which hands
  the witness over explicitly and keeps working when the new witness is not so easy to see.
- **Start at `i := 1`.** The witness invariant says `w < i`, and `w = 0` holds `m = a[0]`, so the
  scan starts after it. Starting at `i := 0` fails "on entry".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists k :: P(k)` | make a fact `P(t)` known, with the term `t` written out | R1 |
| a verification-only variable | `ghost var w := 0;` | R2 |
| update it | `w := i;` (ghost code may read compiled values) | R2 |
| keep it through a loop | an invariant on `w`: its range and what it witnesses (`… && a[w] == …`) | R2 |
| a fact about every element scanned so far | `invariant forall j :: 0 <= j < i ==> P(a[j])` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
