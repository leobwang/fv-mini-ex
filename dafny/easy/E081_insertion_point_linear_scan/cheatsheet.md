# E081 · Insertion point by linear scan: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with `invariant`s, arrays
`a` with length `a.Length` and elements `a[i]`, sequences `s` with length `|s|`, `a[..]` (the
sequence of `a`'s elements), `forall` in specs. **New here:** a loop guard whose second part reads
an element (short-circuit `&&`), what the verifier knows after a loop whose guard has two parts,
and how a sorted precondition turns one element's fact into a fact about the whole tail.

**Modeling (topic 02):** integers are unbounded `int` (no overflow); arrays are `array<int>`.
`Sorted(s)` is the all-pairs form, `s[p] <= s[q]` for every `p < q`. An insertion-point spec
states both sides, everything below `i` is `< key` and everything from `i` on is `>= key`, so `i`
is unique and there is no `-1` "not found".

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E081` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1`: in a guard that reads `a[i]` before testing `i < a.Length`, or in an invariant `forall k :: 0 <= k < i ==> a[k] …` without `i <= a.Length` | test the range on the LEFT of `&&` (R1); add the range invariant (R2) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | after the loop, invariant + negated guard do not give that `ensures` | an invariant that carries the fact out of the loop (R2), or the `requires` that supplies it (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again; in a scan, usually the guard let the loop step past an element it should have stopped at | put the stop test into the guard |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guesses `decreases a.Length - i` from a guard that starts with `i < a.Length`; it found none to guess | write the guard as `i < a.Length && …` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `FirstAtLeast`

Statement: given a sorted array `a` and a value `key`, return the insertion point `i`: the first
index with `a[i] >= key`, or `a.Length` if every element is below `key`. The spec says it from both
sides: `0 <= i <= a.Length`, every `a[k]` with `k < i` is `< key`, every `a[k]` with `k >= i` is
`>= key`.

### The guard

**R1 · `A && B`** changes the **goal list**. `B` is evaluated only when `A` is true, so the checks
inside `B` (an index in range) are proved knowing `A`. Written the other way round, `B && A`, the
check inside `B` is proved knowing nothing, and `s[j]` there may be out of range. `==>` and `||`
short-circuit the same way, left to right. Placeholders: `s: seq<int>`, `j: int`, the result `b`.

| Experiment | Verifier |
|---|---|
| probe `var bad := s[j] == 0 && 0 <= j < \|s\|;` | ✗ index `var bad := s[j] == 0 && 0 <= j < \|s\|;` |
| probe `assert b ==> s[j] == 0;` | ✓ known |

In the second probe `s[j]` is read only when `b` holds, and `b` holds only when `0 <= j < |s|`.

### After the loop

**R2 · `while A && B invariant J { … }`** changes the **context** after the loop. The verifier
knows `J && !(A && B)`, that is `J && (!A || !B)`: two ways out, and not which one was taken. Inside
the body it knows `J`, `A` and `B`. Facts about the loop variable after the loop come only from `J`,
so a range invariant is what gives `i <= |s|` there. Placeholders: `s: seq<int>`, the result
`i: nat`, guard `i < |s| && s[i] != 0` (stop at the first `0`).

| Experiment | Verifier |
|---|---|
| off R2 `invariant i <= \|s\|` | ✗ postcondition `ensures i <= \|s\|` |
| probe `assert s[i] != 0;` | ✓ known |
| probe `assert i == \|s\| \|\| s[i] == 0;` | ✓ known |
| probe `assert i == \|s\|;` | ✗ unknown |

Without the invariant, the guard-false exit gives only `i >= |s|`. The second `ensures`,
`i < |s| ==> s[i] == 0`, needs no invariant: on the exit where `i < |s|`, the guard failed because
`s[i] == 0`.

### Using sortedness

**R3 · `requires Down(s)`** (an all-pairs order predicate) changes the **context**: at the start
the verifier knows `forall p, q :: 0 <= p < q < |s| ==> s[p] >= s[q]`, and it instantiates that
fact by itself at any pair it needs. Knowing `s[i] <= key`, it takes `p = i`, `q = k` and gets
`s[k] <= s[i] <= key` for every `k > i`. A property of the whole tail follows from one element plus
sortedness, with no loop and no invariant. Placeholders: `Down(s)` (non-increasing, the guide's
mirror of `Sorted`), `i: nat` with `i < |s|` and `s[i] <= key`.

| Experiment | Verifier |
|---|---|
| off R3 `requires Down(s)` | ✗ postcondition `ensures forall k :: i <= k < \|s\| ==> s[k] <= key` |
| probe `assert i + 1 < \|s\| ==> s[i + 1] <= s[i];` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3:** on a non-increasing array `b`, the first index `j` with `b[j] <= x`, or
`b.Length` if there is none. Guard: test `j < b.Length` first, then read `b[j]` (R1). Invariants:
`j` stays in range, and everything before `j` is `> x` (R2). After the loop: `j == b.Length`, or
`b[j] <= x`, and `Down(b[..])` gives the whole tail (R3).

| Experiment | Verifier |
|---|---|
| off W1 `invariant 0 <= j <= b.Length` | ✗ postcondition `ensures 0 <= j <= b.Length` · ✗ index `invariant forall k :: 0 <= k < j ==> b[k] > x` |
| off W1 `invariant forall k :: 0 <= k < j ==> b[k] > x` | ✗ postcondition `ensures forall k :: 0 <= k < j ==> b[k] > x` |
| probe `assert j == b.Length \|\| b[j] <= x;` | ✓ known |
| probe `assert forall k :: j <= k < b.Length ==> b[k] <= x;` | ✓ known |

The last probe is the point of W1: the third `ensures` has no invariant behind it. The negated guard
gives `b[j] <= x` on one exit, and the `requires` does the rest (R3).

The exercise is W1 mirrored: an ascending array (`Sorted`), and `<`/`>=` where W1 has `>`/`<=`.

## Traps

- **Range test first.** `while a[i] < key && i < a.Length` reads `a[i]` before `i` is known to be in
  range: two "index out of range" errors at `a[i]` in the guard, plus "cannot prove termination",
  because Dafny guesses the loop's `decreases` from a guard that starts with `i < a.Length`.
- **The stop test belongs in the guard.** With the guard `i < a.Length` alone and the same body, the
  loop runs past the insertion point, and "everything before `i` is `< key`" is not maintained.
- **The upper side needs no invariant.** `forall k :: i <= k < a.Length ==> a[k] >= key` comes after
  the loop from `a[i] >= key` and `Sorted(a[..])` (R3). This works because `Sorted` is the all-pairs
  form. An adjacent-pairs precondition, `forall k :: 0 <= k < a.Length - 1 ==> a[k] <= a[k + 1]`,
  makes the same solution fail on that `ensures`: getting from neighbours to far-apart pairs needs an
  induction.
- **No `-1`.** "Not found" is `i == a.Length`, the place where `key` would be appended. Both sides of
  the spec hold there (everything is `< key`, and the upper side is empty).
- **No shortcut with `:|`.** `i :| 0 <= i <= a.Length && (forall …) && (forall …)` fails: "cannot
  establish the existence of LHS values that satisfy the such-that predicate". The existence of the
  insertion point is what the loop proves.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read an element in a guard safely | `while i < a.Length && a[i] < key` (range test on the left) | R1 |
| what holds after `while A && B` | `J && (!A \|\| !B)`: the invariants, and one of the two exits | R2 |
| keep `i` in range after the loop | `invariant 0 <= i <= a.Length` | R2 |
| "everything before `i` is below `key`" | `invariant forall k :: 0 <= k < i ==> a[k] < key` | W1 |
| the whole tail from one element | `requires Sorted(a[..])` (all-pairs) + `a[i] >= key` | R3 |
| an insertion point | `0 <= i <= a.Length`, below `i` all `< key`, from `i` on all `>= key` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
