# E040 · Slice of a slice: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
arrays, sequences and slices `s[..k]`, `s[i..j]`. **New here:** sequence extensionality (asserting
that two differently written sequences are equal), calling a sequence lemma on an array's contents
`a[..]`, and the `a[..a.Length] == a[..]` step after a loop.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E040` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an `assert`, a lemma call or an invariant that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a lemma call in the body (R2), or a stronger invariant |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | the arguments of a lemma call are not known to satisfy its `requires` | fix the arguments, or establish the `requires` first |

---

## Part 1 · `SumSnoc`

Statement: for `0 <= i < |s|`, `Sum(s[..i + 1]) == Sum(s[..i]) + s[i]`. `Sum` peels off the LAST
element: `Sum(s)` is defined from `Sum(s[..|s| - 1])` and `s[|s| - 1]`.

### Sequence extensionality

**R1 · `assert s == t;` on sequences** changes the **context**. A recursive function on a sequence
that peels off the last element unfolds one level by itself whenever the sequence is known to be
nonempty, but the shorter sequence it produces is written as a slice of the original, and for a
sequence that is itself a slice that means a slice of a slice. The verifier does not identify a
slice of a slice with the simpler slice it equals: equal sequences written differently are
different terms to it. `assert s == t;` makes it compare the two element by element (same length,
same element at every index). Afterwards `s == t` is known, so `F(s)` can be rewritten as `F(t)`.
Placeholders: `Count(s)` = how many elements of `s` are even (peels off the last element), a window
`s[i..j]` with `0 <= i < j <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Count(s[i..j]) == Count(s[i..j][..j - i - 1]) + (if s[j - 1] % 2 == 0 then 1 else 0);` | ✓ known |
| probe `assert Count(s[i..j][..j - i - 1]) == Count(s[i..j - 1]);` | ✗ unknown |
| off R1 `assert s[i..j][..j - i - 1] == s[i..j - 1];` | ✗ postcondition `ensures Count(s[i..j]) == Count(s[i..j - 1]) + (if s[j - 1] % 2 == 0 then 1 else 0)` |

The two probes are the whole story: the one-level unfolding is known, and the only missing fact is
that the slice of a slice is the shorter window. In the exercise the window is a prefix `s[..i + 1]`.

## Part 2 · `SumArray`

Statement: return `t == Sum(a[..])`, the sum of all elements of the array `a`, computed by a loop.

### Using the lemma on an array

**R2 · a lemma call `L(a[..], …);`** changes the **context**: `L`'s `ensures`, with its parameters
replaced by the arguments, becomes known at that point, and `L`'s `requires` at those arguments
become goals there. To use a sequence lemma on an array, pass the array's contents `a[..]` (the
whole array as a `seq`). The verifier reads `a[..][i..j]` as `a[i..j]` and `a[..][..i]` as `a[..i]`,
so the lemma's conclusion is directly about the slices of `a`. Placeholders: `R1_window` from R1, an
array `a` and a window `0 <= i < j <= a.Length`.

| Experiment | Verifier |
|---|---|
| probe `assert a[..][i..j] == a[i..j];` | ✓ known |
| probe `R1_window(a[..], i, j + 1);` | ✗ precondition `requires 0 <= i < j <= \|s\|` |
| off R2 `R1_window(a[..], i, j);` | ✗ postcondition `ensures Count(a[i..j]) >= Count(a[i..j - 1])` |

The second probe calls the lemma with an argument that breaks its `requires` (`j + 1` may exceed
`a.Length`): the error is reported at the call, with the lemma's `requires` as related location.

### After the loop

**R3 · `assert a[..a.Length] == a[..];`** changes the **context**. A loop `for i := 0 to a.Length`
with an invariant about `a[..i]` leaves that invariant at `i = a.Length`, about `a[..a.Length]`; a
postcondition usually talks about `a[..]`. Both are the whole array, and the verifier even knows
their lengths agree (the probe), but it identifies the two sequences only after this
extensionality step (R1). Placeholders: `c == Count(a[..a.Length])` given by `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert \|a[..a.Length]\| == \|a[..]\|;` | ✓ known |
| off R3 `assert a[..a.Length] == a[..];` | ✗ postcondition `ensures c == Count(a[..])` |

### Worked combinations

**W1 · R2 + R3 inside a loop:** count the even elements of `a` with a running count `c`, scanning
windows `a[0..j]` that grow by one element per pass. Invariant: `c == Count(a[0..j])`. Body: the
lemma of R1 on the array's contents (R2) unfolds `Count(a[0..j + 1])`. After the loop the scanned
window `a[0..a.Length]` is the whole array, by an R3-style step.

| Experiment | Verifier |
|---|---|
| off W1 `invariant c == Count(a[0..j])` | ✗ postcondition `ensures c == Count(a[..])` |
| off W1 `R1_window(a[..], 0, j + 1);` | ✗ invariant maintained `invariant c == Count(a[0..j])` |
| probe `assert c == Count(a[..]);` | ✗ unknown |
| off W1 `assert a[0..a.Length] == a[..];` | ✗ postcondition `ensures c == Count(a[..])` |

The exercise is W1 with `Sum` for `Count`, the prefixes `a[..i]` for the windows `a[0..j]`, and its
own lemma `SumSnoc` for `R1_window`.

## Traps

- **`Sum` is ghost** (for the specification only). `t := Sum(a[..]);` is rejected before
  verification: "a call to a ghost function is allowed only in specification contexts". The
  `ensures` and the invariants may use it.
- **`Sum` peels off the LAST element.** `Sum(s[..i + 1])` unfolds to `Sum(s[..i + 1][..i]) + s[i]`,
  not to `Sum(s[..i]) + s[i]`: the recursive call sees a slice of a slice (R1).
- **Asserting an equation between two `Sum`s does not trigger extensionality.** Only an equation
  between the *sequences* makes the verifier compare them element by element (the second R1 probe
  fails, the R1 step succeeds).
- **`a[..a.Length]` is not `a[..]` to the verifier** until the R3 step, even though their lengths are
  known to agree.
- **`for i := 0 to n` runs `i = 0 … n - 1`.** After the loop `i` is gone. Facts about the end are
  the invariants at `i = n`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element recursive function on a slice | `assert s[..k + 1][..k] == s[..k];` (the slice of a slice is the shorter slice) | R1 |
| make two differently written sequences equal | `assert s == t;` (compared element by element) | R1 |
| use a sequence lemma on an array | `L(a[..], i);` (its `ensures` then speak of `a[..i]`, `a[i]`) | R2 |
| a running total over an array | `for i := 0 to a.Length invariant t == F(a[..i]) { … }` | W1 |
| turn `a[..a.Length]` into `a[..]` after the loop | `assert a[..a.Length] == a[..];` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
