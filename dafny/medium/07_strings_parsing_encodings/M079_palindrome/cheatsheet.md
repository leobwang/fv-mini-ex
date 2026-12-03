# M079 · Palindrome check: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
`s[i]` and `|s|`. A `string` is a `seq<char>`, so everything about sequences applies to it, and two
`char`s compare with `==` / `!=`. **New here:** two pointers tied by a mirror invariant, a bound
that keeps an invariant's indexes in range, `return` inside a loop, and why scanning half the
string is enough.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M079` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that `return` (or at the end) does not imply that `ensures` | an invariant that supplies the missing fact (R1, R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next pass | an early `return` for the bad case (R3), or a stronger invariant (R1) |
| index out of range (on an invariant) | an index inside the invariant is not known to be in range for every `k` it covers | a bound on the loop index, such as `i <= \|s\|` (R2) |
| index out of range (on code) | `s[i]` or `s[j]` with the index not known to be in `0 .. \|s\| - 1` | the invariant that ties `j` to `i` (R1) and a bound on `i` (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `IsPalindrome`

Statement: return `true` exactly when `s[i] == s[|s| - 1 - i]` for every index `i` of `s`, that is
when `s` reads the same backwards. The exercise asks for a loop that compares from both ends.

### Two pointers

**R1 · two pointers `i, j := 0, n - 1;` / `i, j := i + 1, j - 1;`** changes the **goal list**. `i`
starts at the front and `j` at the back; `n - 1` is `-1` when `n == 0`, which is fine for an `int`.
One assignment moves both inward, each computed from the old values. The loop forgets how `i` and
`j` are related unless an invariant ties them: `invariant j == n - 1 - i` says `j` is `i`'s mirror.
After `while i < j`, the verifier knows `j <= i` (the negated guard): the pointers met or crossed.
Placeholders: `n: nat`, the pointers `i j: int`.

| Experiment | Verifier |
|---|---|
| probe `assert j >= 0;` | ✗ unknown |
| off R1 `invariant j == n - 1 - i` | ✗ postcondition `ensures i + j == n - 1 && j <= i` |
| probe `assert j <= i;` | ✓ known |

The first probe is the empty case: with `n == 0` the back pointer starts at `-1`.

**R2 · a bound on the loop index (`invariant i <= |a|`)** changes the **goal list**. Every index in
an invariant must be in range wherever the invariant is assumed. In
`forall k :: 0 <= k < i ==> r[k] == a[|a| - 1 - k]`, the mirror index `|a| - 1 - k` is at least `0`
only if `k < |a|`, so the loop needs `i <= |a|`. A `while` loop, unlike a `for` loop, knows no bound
on its index by itself. Placeholders: `a: seq<int>`, the result `r` built back to front.

| Experiment | Verifier |
|---|---|
| off R2 `invariant i <= \|a\|` | ✗ index `invariant forall k :: 0 <= k < i ==> r[k] == a[\|a\| - 1 - k]` · ✗ postcondition `ensures \|r\| == \|a\|` |
| probe `assert 0 <= \|a\| - 1 - i < \|a\|;` | ✓ known |

### Stopping early

**R3 · `return` inside a loop** changes the **goal list**. At that `return` the postcondition must
hold from what is known there: the invariants, the loop guard and the `if` test. To refute a
`forall` postcondition the verifier needs one counterexample, and the current index `i` is one.
The early return also keeps the invariant "everything passed so far is fine": a pass that reaches
the end of the body has passed the test. Placeholders: `a: seq<int>`, the test `a[i] <= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k :: 0 <= k < \|a\| && a[k] <= 0;` | ✓ known |
| off R3 `return false;` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] > 0` |

### Half is enough

**R4 · "the pointers met or crossed"** changes the **context**. For a relation that is symmetric
and reflexive (`==` on characters, `SameSign` in the guide), checking the pairs
`(k, |a| - 1 - k)` for `k < i` covers every `k` once `|a| - 1 - i <= i`. An index `k >= i` has its
mirror `|a| - 1 - k <= i`, which is either below `i` (already checked) or `k` itself. The verifier
sees this by itself; it needs only the fact that the pointers met. In the guide that fact is a
`requires`; after `while i < j` with `j == |a| - 1 - i`, it is the negated guard. Placeholders:
`a: seq<int>`, `i` with `0 <= i <= |a|`.

| Experiment | Verifier |
|---|---|
| off R4 `requires \|a\| - 1 - i <= i` | ✗ postcondition `ensures forall k :: 0 <= k < \|a\| ==> SameSign(a[k], a[\|a\| - 1 - k])` |
| probe `assert i < \|a\| ==> SameSign(a[i], a[\|a\| - 1 - i]);` | ✓ known |

The probe is the first index not yet checked: its mirror was checked, or it is its own mirror.

### Worked combinations

**W1 · R1 + R2 + R3:** is `b` the reverse of `a` (same length)? Pointer `i` walks `a` from the
front and `j` walks `b` from the back, tied by the mirror invariant (R1); `i` stays in range (R2);
the first mismatch returns `false` (R3). The loop covers all of `a`: two sequences give no halving,
so R4 does not apply.

| Experiment | Verifier |
|---|---|
| off W1 `invariant j == \|b\| - 1 - i` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == b[\|b\| - 1 - k]` · ✗ index `if a[i] != b[j] { return false; }` · ✗ postcondition `ensures r <==> forall k :: 0 <= k < \|a\| ==> a[k] == b[\|b\| - 1 - k]` |
| off W1 `invariant forall k :: 0 <= k < i ==> a[k] == b[\|b\| - 1 - k]` | ✗ postcondition `ensures r <==> forall k :: 0 <= k < \|a\| ==> a[k] == b[\|b\| - 1 - k]` |
| off W1 `if a[i] != b[j] { return false; }` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == b[\|b\| - 1 - k]` |

Without the mirror invariant, `j` is an arbitrary integer: the comparison may index out of range,
and a mismatch at `b[j]` says nothing about `b[|b| - 1 - i]`. The exercise is W1 on one string,
with the loop stopping when the pointers meet (R4).

## Traps

- **`|s| - 1` is `-1` for the empty string.** That is fine for an `int` pointer: the guard
  `i < j` is false at once and the loop never indexes. Declaring `j: nat` fails with "value does
  not satisfy the subset constraints of 'nat'".
- **The bound `i <= |s|` is needed** (R2). Without it, the passed-pairs invariant gets "index out of
  range", because `s[|s| - 1 - k]` is in range only for `k < |s|`.
- **Without the mirror invariant `j == |s| - 1 - i`** the loop forgets where `j` is (R1): the
  comparison `s[i] != s[j]` indexes out of range and proves nothing about the mirror pair.
- **`while i < j`, not `while i <= j` or `while i < |s|`, is the halfway loop.** The other guards
  also verify with the same invariants, but do extra work: `i <= j` also compares the middle
  character with itself (on odd lengths), and `i < |s|` compares every pair twice.
- **A one-line shortcut verifies.** Dafny compiles a `forall` with bounded range, so
  `b := forall i :: 0 <= i < |s| ==> …;` meets the spec. It skips the exercise: write the two-pointer
  loop the SKELETON describes.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a front and a back pointer | `var i, j := 0, \|s\| - 1;` | R1 |
| move both inward at once | `i, j := i + 1, j - 1;` | R1 |
| keep the pointers mirrored | `invariant j == \|s\| - 1 - i` | R1 |
| a loop that stops when the pointers meet | `while i < j` (afterwards `j <= i` is known) | R1, R4 |
| keep an invariant's mirror index in range | `invariant 0 <= i <= \|s\|` | R2 |
| stop at the first failure | `if bad { return false; }` in the body | R3 |
| "everything passed so far is fine" | `invariant forall k :: 0 <= k < i ==> P(k)` | R3 |
| conclude the whole string from the half | nothing: the negated guard and the passed-pairs invariant suffice | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
