# E037 · Blit: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays
`a[i]` and `a.Length`, `modifies`, `old(a[i])`, and quantifiers `forall k :: lo <= k < hi ==> P(k)`.
**New here:** slices of an array (`a[lo..hi]`, `a[..k]`, `a[k..]`) as sequences, `old` around a
slice, and aliasing between two array parameters.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E037` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant about the zone of the array that `ensures` talks about |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next `i` | usually a missing invariant about elements the body reads, or a zone with the wrong bound |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `a[k]` with `k` not known to be in `0 .. a.Length - 1` | a bound in the quantifier or in `requires` |
| Argument to 'old' does not dereference the mutable heap, so this use of 'old' has no effect (a warning, which the checker treats as an error) | `old(a)` is the array reference, which never changes | put the whole slice inside: `old(a[k..])`, not `old(a)[k..]` |

---

## Part 1 · `Blit`

Statement: copy all of `src` into `dst`, starting at position `at`; the elements of `dst` before
`at` and after the copied part keep their values. `src` and `dst` are different arrays, and `src`
fits: `at + src.Length <= dst.Length`.

### Slices

**R1 · a slice `a[lo..hi]`** is a **sequence**: the elements `a[lo]`, …, `a[hi - 1]` as they are
now (it reads the heap). `a[..k]` is `a[0..k]`, `a[k..]` is `a[k..a.Length]`, and `a[..]` is the
whole array. Index `j` of the slice is element `lo + j` of the array. An equation between slices as
a **goal** is proved element by element (equal lengths, equal elements at every index), so it needs
the pointwise facts, here given by the `requires`. Notation in the probes: `|s|` is the length of
sequence `s`, and `s + t` is the sequence `s` followed by `t` (concatenation). Placeholders: `a b: array<int>`,
`lo <= hi <= a.Length`, `hi <= b.Length`.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall k :: lo <= k < hi ==> a[k] == b[k]` | ✗ postcondition `ensures a[lo..hi] == b[lo..hi]` |
| probe `assert \|a[lo..hi]\| == hi - lo;` | ✓ known |
| probe `assert forall j :: 0 <= j < hi - lo ==> a[lo..hi][j] == a[lo + j];` | ✓ known |
| probe `assert a[..] == a[..lo] + a[lo..];` | ✓ known |

The second probe is the index shift the exercise needs: position `k` of `src[..]` is position
`at + k` of `dst`.

### The slice at the start of the method

**R2 · `old(a[lo..hi])`** is the slice as it was when the method started: `old` reads the whole
expression inside it in the heap at method entry. A slice equation `a[m..] == old(a[m..])` in an
`ensures` changes the **goal list** like any other: the loop must carry the pointwise frame
invariant `forall k :: m <= k < a.Length ==> a[k] == old(a[k])`, and from it the verifier proves the
slice equation element by element (R1). Placeholders: `a: array<int>`, `m <= a.Length`, the loop
sets `a[0 .. m - 1]` to 0.

| Experiment | Verifier |
|---|---|
| probe `assert a[..] == old(a[..]);` | ✓ known |
| off R2 `invariant forall k :: m <= k < a.Length ==> a[k] == old(a[k])` | ✗ postcondition `ensures a[m..] == old(a[m..])` |
| probe `assert a[m..] == old(a[m..]);` | ✓ known |

The last probe, inside the loop, shows the pointwise invariant giving the slice equation at every
pass, not only at the end.

### Two arrays

**R3 · aliasing (`requires a != b`)** changes the **context**. Two array parameters may be the
**same** array. Writing `b` leaves `a` unchanged only when the verifier knows they are different
arrays, and for parameters only a `requires` can say so. In the exercise this is the spec's
`requires src != dst`: writing `dst` leaves `src` alone, so the copied part of `dst` keeps equalling
`src` (see Traps for why the exercise would verify even without it).
Placeholders: `a b: array<int>`, `b` nonempty, `modifies b`.

| Experiment | Verifier |
|---|---|
| off R3 `requires a != b` | ✗ postcondition `ensures a[..] == old(a[..])` |
| probe `assert b[..] == old(b[..]);` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2:** fill `a[lo..hi]` with `v` and leave the rest of `a` unchanged. The loop runs over
the range itself, so the array splits into three zones, one invariant each: before the range,
unchanged (R2); the part of the range already filled, `v`; from `i` on, unchanged (R2). The two
slice postconditions then follow element by element (R1).

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < lo ==> a[k] == old(a[k])` | ✗ postcondition `ensures a[..lo] == old(a[..lo])` |
| off W1 `invariant forall k :: lo <= k < i ==> a[k] == v` | ✗ postcondition `ensures forall k :: lo <= k < hi ==> a[k] == v` |
| off W1 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ postcondition `ensures a[hi..] == old(a[hi..])` |

Each missing zone shows up only at its own postcondition. The exercise has the same three zones,
but its loop runs over `src`, so the middle zone is shifted by `at`.

## Traps

- **`old(a)[k..]` is not the old slice.** `old(a)` is the array reference, which never changes, so
  `old(a)[k..]` reads the elements as they are now. Dafny warns "Argument to 'old' does not
  dereference the mutable heap, so this use of 'old' has no effect", and the checker treats warnings
  as errors. Write `old(a[k..])`.
- **A loop that writes an array forgets every element it does not have an invariant about**, even
  the ones it never writes. The zone before `at` and the zone after the copied part each need their
  own frame invariant; each missing one shows up as "a postcondition could not be proved" on the
  `ensures` about that zone.
- **Slice equations are proved element by element.** State the invariants pointwise
  (`forall k :: … ==> dst[k] == …`) and let the verifier assemble the slices at the end (R1).
- **Mind the shift.** Element `k` of `src` goes to `dst[at + k]`, and the untouched tail starts at
  `at + i`, not at `i`. With `i <= k < dst.Length` the tail invariant can be false after the first
  write (whenever `at > 0`: the write to `dst[at]` lands in the claimed tail), so Dafny says "this
  invariant could not be proved to be maintained by the loop" on it.
- **`requires src != dst` is not what makes `Blit` verify.** If `src == dst`, then
  `at + src.Length <= dst.Length` forces `at == 0`, and every write `dst[i] := src[i]` changes
  nothing; the verifier finds that case by itself. The `requires` still states the intent, and in
  general (R3) an aliasing `requires` is what lets one array survive writes to another.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the elements `a[lo] … a[hi - 1]` as a sequence | `a[lo..hi]` (also `a[..k]`, `a[k..]`, `a[..]`) | R1 |
| element `j` of a slice | `a[lo..hi][j] == a[lo + j]` | R1 |
| prove a slice equation | pointwise facts `forall k :: lo <= k < hi ==> a[k] == b[k]` | R1 |
| a slice as it was at method entry | `old(a[lo..hi])`, never `old(a)[lo..hi]` | R2 |
| a zone the loop does not write is unchanged | `invariant forall k :: lo <= k < hi ==> a[k] == old(a[k])` | R2 |
| writing `b` cannot change another array `a` | `requires a != b` | R3 |
| a loop that writes one range of an array | one invariant per zone: before, done, after | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
