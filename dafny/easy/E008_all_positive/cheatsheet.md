# E008 · All positive: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with an out-parameter, `requires`/`ensures`, assignments and
`if … else`. **New here:** arrays (`a.Length`, `a[i]`), `while` loops with invariants, bounded
`forall` quantifiers, and returning early with `return`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E008` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end of the method), what the verifier knows does not imply that `ensures` | an invariant that carries the missing fact out of the loop, or a fix to the value returned on that path |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1`; this includes an `a[j]` inside an invariant or a quantifier | a bound in the invariant (`0 <= i <= a.Length`), the quantifier's range, or `requires` |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | make the body establish the new element's fact first (an early `return`, R4), or a stronger invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `AllPositive`

Statement: return `b`, which is true exactly when every element of `a` is positive (`> 0`).

### Reading an array

**R1 · `a[i]`, `a.Length`** changes the **goal**: before reading `a[i]` the verifier must prove
`0 <= i < a.Length`. `a.Length` is
the number of elements, and indices run from `0` to `a.Length - 1`. The goal comes from every
`a[i]` in code, in an invariant, or inside a quantifier. `array<int>` is never null in Dafny 4
(the nullable type is `array?<int>`), so `a.Length` can always be read. Placeholders:
`a: array<int>`, `i: int`, the result `x`.

| Experiment | Verifier |
|---|---|
| off R1 `requires 0 <= i < a.Length` | ✗ index `x := a[i];` |
| probe `assert a.Length >= 1;` | ✓ known |

### The loop

**R2 · `while i < n invariant 0 <= i <= n { … }`** changes the **goal list**. The invariant must
hold before the loop and be kept by one pass of the body, which starts knowing the invariant and
the guard `i < n`. After the loop the verifier knows only the invariant and the negated guard:
`0 <= i <= n` and `!(i < n)`, so `i == n`. Without the invariant it keeps only simple facts it
infers itself. Here it still proves `a[i]` in range without the step (it infers `0 <= i` for a
counter that starts at 0 and only grows), but not `i <= n`, so `i == n` is lost.
Placeholders: `a: array<int>`, the index `i` (the out-parameter), `n` is `a.Length`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant 0 <= i <= a.Length` | ✗ postcondition `ensures i == a.Length` |
| probe `assert i < a.Length;` | ✓ known |
| probe `assert !(i < a.Length);` | ✓ known |

### "Every element so far"

**R3 · `forall j :: 0 <= j < k ==> P(a[j])`** ("every element of the prefix `a[0..k)` has `P`")
changes the **context**: the verifier uses it at any index it meets (`a[k - 1]` below). To prove it for
the longer prefix `a[0..k + 1)` it needs `P(a[k])` as well: that one fact grows the prefix by one
element, and it is how a loop keeps an invariant of this shape. Write `==>`, not `&&`: the range
`0 <= j < k` guards the body, and `0 <= j < k && P(a[j])` claims that every integer `j` is in the
range. Placeholders: `a: array<int>`, `k` with `0 <= k < a.Length`, `P` is "even" (`% 2 == 0`).

| Experiment | Verifier |
|---|---|
| off R3 `requires a[k] % 2 == 0` | ✗ postcondition `ensures forall j :: 0 <= j < k + 1 ==> a[j] % 2 == 0` |
| probe `assert 0 < k ==> a[k - 1] % 2 == 0;` | ✓ known |
| probe `assert forall j :: 0 <= j < k && a[j] % 2 == 0;` | ✗ unknown |

### Leaving early

**R4 · `if c { return e; }`** changes the **context**: after it the verifier knows `!c`, because
the paths where `c` holds have left. `return e;` sets the out-parameter to `e` and leaves the
method at once; every `ensures` is proved on that path, with what is known there. Placeholders: `x: int`, the result `r`, `ensures r >= 0`.

| Experiment | Verifier |
|---|---|
| off R4 `if x < 0 { return 0; }` | ✗ postcondition `ensures r >= 0` |
| probe `assert x >= 0;` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** does `a` contain `key`? Scan left to right and return `true` at the
first match. Two invariants: the bound (R2) and "no element scanned so far is `key`" (R3). In the
body, after the early return (R4), `a[i] != key` is known, which grows that prefix by one (R3).
After the loop, `i == a.Length`, so the prefix is the whole array and `return false` is right.
On the `return true` path, `a[i]` is the witness for the `exists`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant 0 <= i <= a.Length` | ✗ index `invariant forall j :: 0 <= j < i ==> a[j] != key` |
| off W1 `invariant forall j :: 0 <= j < i ==> a[j] != key` | ✗ postcondition `ensures r <==> exists j :: 0 <= j < a.Length && a[j] == key` |
| off W1 `if a[i] == key { return true; }` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> a[j] != key` |
| probe `assert a[i] != key;` | ✓ known |
| probe `assert i == a.Length;` | ✓ known |
| probe `assert forall j :: 0 <= j < a.Length ==> a[j] != key;` | ✓ known |

Without the bound invariant, the error is not at `a[i]` in the body but at `a[j]` inside the
second invariant: `j < i` keeps `j` in range only if `i <= a.Length` is known.

The exercise has the same shape: a bound, a prefix invariant with "positive" in place of
"different from `key`", and an early return of `false`.

## Traps

- **The bound invariant matters even if the body's `a[i]` is fine.** Without `0 <= i <= a.Length`
  the `a[j]` inside the prefix invariant is "index out of range", and after the loop `i == a.Length`
  is unknown.
- **Return, don't just assign.** `if a[i] <= 0 { b := false; }` without `return` keeps looping,
  and the prefix invariant is "not maintained". The test must also be `<= 0`, not `< 0`: zero is
  not positive.
- **`==>` inside a bounded `forall`, `&&` inside a bounded `exists`.** `forall j :: 0 <= j < n &&
  P(j)` is false (it claims every integer is in range).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| number of elements, one element | `a.Length`, `a[i]` (needs `0 <= i < a.Length`) | R1 |
| a loop over `0 .. n - 1` | `var i := 0; while i < n invariant 0 <= i <= n { …; i := i + 1; }` | R2 |
| "every element of `a[0..i)` has P" | `forall j :: 0 <= j < i ==> P(a[j])` | R3 |
| grow that prefix by one | know `P(a[i])` before `i := i + 1` | R3 |
| stop at the first bad element | `if !P(a[i]) { return false; }` | R4 |
| "some element is key" | `exists j :: 0 <= j < n && a[j] == key` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
