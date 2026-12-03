# M014 · Linear search: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, arrays,
sequences and slices `a[..]`. **New here:** the bound invariant of a `while` loop, the "nothing
found so far" invariant, returning from inside a loop, and membership `x in s` / `x !in s`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M014` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or at the end), what the verifier knows does not imply that `ensures` | an invariant that carries the missing fact to that point (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | return before the bad element (R3), or a stronger invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range (on an invariant) | the invariant reads `a[j]` with `j` not known to be inside the array | the bound invariant `0 <= i <= a.Length` before it (R1) |

---

## Part 1 · `LinearSearch`

Statement: return the index of the first element of `a` equal to `key`, or `-1` when no element is
`key`. "First" means every element before the returned index differs from `key`; `-1` must mean
`key !in a[..]`.

### The loop and its bound

**R1 · `invariant 0 <= i <= n` on `while i < n`** changes the **context** after the loop. After a
`while` loop the verifier knows only the invariants and the negated guard `i >= n`. The upper bound
`i <= n` turns that into `i == n`, so the other invariants can be read at `n`. It also keeps `a[j]`
with `j < i` inside the array when a later invariant mentions it (W1). Unlike a `for` loop, a
`while` loop gives none of this by itself. Placeholders: `n: nat`, the counter `c`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant 0 <= i <= n` | ✗ postcondition `ensures c == 2 * n` |
| probe `assert i < n;` | ✓ known |
| probe `assert i >= n;` | ✓ known |
| probe `assert i == n;` | ✓ known |

The probes show the three facts: the guard inside the body, its negation after the loop, and, with
the bound, `i == n` after the loop.

### Nothing found so far

**R2 · `invariant forall j :: 0 <= j < i ==> P(a[j])`** changes the **goal list**. It is a claim
about the scanned part `a[..i]` (indices 0 to `i - 1`). It must hold at the start: when `i` starts
at 0 nothing is scanned yet; in `R2_max`, `i` starts at 1 and it holds because `m` starts as `a[0]`.
One pass of the body must extend it to `j == i`, and after the loop (`i == a.Length`, R1) it is
the same claim about the whole array. It is usually a postcondition with the bound (`a.Length`, or
the result index) replaced by `i`. Placeholders: `a: array<int>` nonempty, the running maximum `m`, `P(x)` is
`x <= m`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall j :: 0 <= j < i ==> a[j] <= m` | ✗ postcondition `ensures forall j :: 0 <= j < a.Length ==> a[j] <= m` |
| probe `assert a[i] <= m;` | ✗ unknown |
| probe `assert forall j :: 0 <= j <= i ==> a[j] <= m;` | ✓ known |

Before the `if`, nothing is known about `a[i]`; after it, the claim covers `j == i` too, which is
the invariant for `i + 1`.

### Returning from inside the loop

**R3 · `return e;` inside a loop** changes the **goal list**. At that `return` the verifier proves
the postconditions from what it knows right there: the invariants, the loop guard and the `if`
condition. It does not check the invariants on that path. The code after the `if` knows the
condition is false, and that is what keeps a "nothing bad so far" invariant (R2) true.
Placeholders: `s: seq<int>`, threshold `t`, the result `b: bool`.

| Experiment | Verifier |
|---|---|
| probe `assert forall j :: 0 <= j < i ==> s[j] < t;` | ✓ known |
| off R3 `return false;` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> s[j] < t` |
| probe `assert s[i] < t;` | ✓ known |

Without the `return`, the loop runs on past an element `>= t`, and the invariant "everything scanned
is below `t`" breaks at that element.

### "Not found" as membership

**R4 · `x in s` / `x !in s`** (for an array, `s` is `a[..]`) changes the **context**: once
`forall j :: 0 <= j < |s| ==> s[j] != x` is known, `x !in s` is known too, and the other way round.
So an R2 invariant at `i == a.Length` already gives `x !in a[..]`; no
extra step is needed. Placeholders: `a: array<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R4 `requires forall j :: 0 <= j < a.Length ==> a[j] != x` | ✗ postcondition `ensures x !in a[..]` |
| probe `assert a.Length > 0 ==> a[0] != x;` | ✓ known |
| probe `assert forall k :: 0 <= k < \|a[..]\| ==> a[..][k] != x;` | ✓ known |
| probe `assert a.Length > 0 ==> x !in a[1..];` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** is every element of `a` below `t`? Answer `true` or `false`, and when
`true`, also say that `t` itself does not occur. Loop with the bound (R1); the scanned part is all
below `t` (R2); at the first element `>= t`, return `false` at once (R3); after the loop the R2
invariant at `i == a.Length` gives both postconditions (R4 for the `!in`).

| Experiment | Verifier |
|---|---|
| off W1 `invariant 0 <= i <= a.Length` | ✗ index `invariant forall j :: 0 <= j < i ==> a[j] < t` |
| off W1 `invariant forall j :: 0 <= j < i ==> a[j] < t` | ✗ postcondition `ensures b <==> forall j :: 0 <= j < a.Length ==> a[j] < t` |
| off W1 `return false;` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> a[j] < t` |
| probe `assert t !in a[..];` | ✓ known |

The exercise has the same shape. It returns an index instead of a bool, and its test is "equal to
`key`" instead of "at least `t`".

## Traps

- **The bound invariant is needed twice.** Without `0 <= i <= a.Length`, an invariant that reads
  `a[j]` for `j < i` is reported as "index out of range", and after the loop `i == a.Length` is
  unknown.
- **Return at the hit, inside the loop.** Recording the hit (`idx := i;`) and going on breaks the
  "nothing found so far" invariant at the next pass: "this invariant could not be proved to be
  maintained by the loop".
- **A loop-free shortcut with `:|` fails.** `idx :| 0 <= idx < a.Length && a[idx] == key && …`
  needs the verifier to show that a *first* occurrence exists, which it cannot do without a loop
  or an induction: "cannot establish the existence of LHS values that satisfy the such-that
  predicate", even under `if key in a[..]`. Scan instead.
- **`-1` is only for "not found".** The first postcondition allows `-1`, but the third makes it a
  promise that `key !in a[..]`: return it only after the loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `while` loop over `0 .. n - 1` | `var i := 0; while i < n invariant 0 <= i <= n … { … i := i + 1; }` | R1 |
| `i == n` after the loop | the bound `invariant 0 <= i <= n` | R1 |
| "no element scanned so far is bad" (P: the test an element must pass) | `invariant forall j :: 0 <= j < i ==> P(a[j])` | R2 |
| stop at the first hit (Q: the test for a hit, e.g. `a[i] == key`) | `if Q(a[i]) { return …; }` before `i := i + 1;` | R3 |
| "x does not occur in the array" | `x !in a[..]`, same as `forall j :: 0 <= j < a.Length ==> a[j] != x` | R4 |
| "x occurs" | `x in a[..]` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
