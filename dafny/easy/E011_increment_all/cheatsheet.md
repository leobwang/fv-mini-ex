# E011 · Increment all: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with invariants,
arrays `a[i]` and `a.Length`, and quantifiers `forall k :: lo <= k < hi ==> P(k)`. **New here:**
changing an array in place: `modifies`, `old(e)`, and the frame invariant for the part of the
array a loop has not written.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E011` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant that, at the end of the loop, gives the `ensures` |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next `i` | usually a missing invariant about the elements the body reads (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `a[k]` with `k` not known to be in `0 .. a.Length - 1` | a bound such as `0 <= i <= a.Length` in the invariant, or a bound in the quantifier |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes an array its `modifies` does not list | add the array to `modifies` (R1) |

---

## Part 1 · `IncrementAll`

Statement: add 1 to every element of `a`, in place: at the end each `a[i]` is its value at the
start of the method plus 1.

### Permission to write

**R1 · `modifies a`** changes the **goal list**: the method may write the elements of `a`, and
every other array that existed when the method started must keep its elements. Writing an array
that is not listed is an error. Callers then know that only `a` may have changed. Placeholders:
`a b: array<int>`, both nonempty, `modifies a` only; the caller also requires `a != b` (two
different arrays).

| Experiment | Verifier |
|---|---|
| probe `b[0] := 5;` | ✗ "assignment might update an array element not in the enclosing context's modifies clause" |
| probe `assert b[0] == old(b[0]);` | ✓ known |

The second probe is in `R1_caller`, after the call `R1_modifies(a, b)`: the callee's `modifies a`
tells the caller that `b` kept its elements. Without `requires a != b` it fails, because `a` and
`b` could be the same array.

### The value at the start

**R2 · `old(e)`** is the value `e` had when the method started; `old(a[k])` is element `k` of the
array as it was given. In a loop invariant it relates the array now to the array at the start,
which is what the `ensures` talks about. It changes the **goal list**: the invariant
`a[0] == old(a[0]) + i` is proved at `i = 0` (nothing has changed yet), kept by one pass of the
body, and at `i = n` it is the `ensures`. Placeholders: `a: array<int>` nonempty, a counter kept in
`a[0]`, `n: nat` passes.

| Experiment | Verifier |
|---|---|
| probe `assert a[0] == old(a[0]);` | ✓ known |
| off R2 `invariant a[0] == old(a[0]) + i` | ✗ postcondition `ensures a[0] == old(a[0]) + n` |
| probe `assert a[0] == old(a[0]) + i + 1;` | ✓ known |

Before the loop nothing has been written, so `a[0] == old(a[0])` is known. Without the invariant,
the loop forgets `a[0]` and the `ensures` fails.

### The part the loop has not written

**R3 · a frame invariant `forall k :: lo <= k < hi ==> a[k] == old(a[k])`** changes the **goal
list**. A loop that writes `a` forgets **everything** about `a`'s elements, even the ones it never
writes: after the loop, and at the start of each pass, the verifier knows only what the invariants
say. So the part of the array the loop leaves alone needs its own invariant saying it still holds
its old values. Placeholders: `a: array<int>`, `m <= a.Length`, the loop sets `a[k]` to 0 for
`0 <= k < m` and never touches the `a[k]` with `m <= k < a.Length`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: m <= k < a.Length ==> a[k] == old(a[k])` | ✗ postcondition `ensures forall k :: m <= k < a.Length ==> a[k] == old(a[k])` |
| probe `assert a[i] == old(a[i]);` | ✗ unknown |

The probe is the gap: inside the loop the verifier does not know that `a[i]`, not yet written, still
holds its old value, because no invariant covers `i <= k < m`. Here the body does not read `a[i]`,
so it does not matter; in W1 and in the exercise it does.

### Worked combinations

**W1 · R2 + R3:** shift every element one place to the left (the last element stays). The body
reads `a[i + 1]`, which the loop has not written yet. Two zones: **done**, the first `i` positions
hold the old value of their right neighbour (R2); **untouched**, positions `i` and beyond still hold
their old values (R3), so `a[i + 1]` is still old. This time the untouched zone shrinks as `i`
grows.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k + 1])` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length - 1 ==> a[k] == old(a[k + 1])` |
| off W1 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k + 1])` |
| probe `assert a[i + 1] == old(a[i + 1]);` | ✓ known |

Without the untouched zone, the error is not on the missing invariant but on the done zone: the
body writes `a[i] := a[i + 1]`, and the verifier cannot show that this is `old(a[i + 1])`.

The exercise has the same two zones, with the done zone saying "old value plus one" and the body
reading `a[i]` itself instead of its neighbour.

## Traps

- **A loop invariant must also describe the part of the array you have NOT touched yet** (R3).
  Without it the verifier forgets what `a[i]` was before you increment it, and the error appears on
  the *other* invariant: "this invariant could not be proved to be maintained by the loop" on the
  done zone.
- **A `while` loop knows nothing about `i` but its invariants and the guard** (the guard inside the
  body, its negation after the loop). Without `0 <= i <= a.Length`, the
  done-zone invariant gives two "index out of range" errors (on `a[j]` and on `old(a[j])`). A
  `for i := 0 to a.Length` loop knows the bound by itself.
- **`old` is the start of the method, not the start of the pass.** Inside the loop body `old(a[i])`
  still means the value before the method ran, however many passes have written `a`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| permission to write `a`'s elements | `modifies a` (in the signature) | R1 |
| the value of `a[i]` when the method started | `old(a[i])` | R2 |
| relate the array now to the array at the start | an invariant comparing `a[k]` with an expression of `old(a[k])`, e.g. `invariant a[0] == old(a[0]) + i` | R2 |
| the part the loop has not written is unchanged | `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | R3 |
| an in-place loop over the whole array | a done zone `0 <= k < i` and an untouched zone `i <= k < a.Length` | W1 |
| update one element | `a[i] := a[i] + 1;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
