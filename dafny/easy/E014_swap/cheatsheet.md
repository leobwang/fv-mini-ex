# E014 · Swap: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`/`modifies`, `old(e)`, `for` loops with
invariants, arrays and the slice `b[..]` (the sequence of all of `b`'s elements), sequence displays
`[x, y, z]`. **New here:** parallel assignment, multisets as "same elements, possibly reordered",
and calling a method as a statement.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E014` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; for a conjunction `A && B` the related location marks the half that failed | find the statement that should supply it: the right values (R1), a call (R3), or the callee's `ensures` it relies on |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the caller does not know the callee's `requires` at these arguments | pass arguments that satisfy it, or add the fact it needs |
| when left-hand sides b[k] and b[0] refer to the same location, they must be assigned the same value | a parallel assignment writes one element twice (the indices may be equal) with possibly different values | make the indices provably different, or the values equal |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Swap`

Statement: exchange `a[i]` and `a[j]`; every other element keeps its value, and `a` holds the same
elements as before (a permutation of its old contents).

### Writing two places at once

**R1 · `p, q, r := e1, e2, e3;` (parallel assignment)** changes the **context**. All right-hand sides
are evaluated first, in the state *before* the statement; then all left-hand sides are written. So
`r := p` inside it reads the old `p`. Array elements may be left-hand sides too
(`b[0], b[1] := …`). Placeholders: `x y z: int`, results `p q r` that start as `x, y, z` and end as
`y, z, x` (rotated one place).

| Experiment | Verifier |
|---|---|
| probe `assert p == x;` | ✓ known |
| off R1 `p, q, r := q, r, p;` | ✗ postcondition `ensures p == y && q == z && r == x` |
| probe `assert r == x;` | ✓ known |

The last probe is the point: `r` got the value `p` had *before* the statement (`x`), not the `y` that
`p` received in the same statement. Without the step the verifier reports the `ensures` twice, once
at the conjuncts `p == y` and `q == z` (`r == x` is false too, but not reported: the verifier does
not promise to list every failing clause).

### Permutations

**R2 · `multiset(s)`** is the bag of the elements of `s`: order forgotten, repetitions counted.
`multiset(s)[v]` is how often `v` occurs in `s`. `multiset(b[..]) == multiset(old(b[..]))` says "`b`
holds the same elements as at the start, possibly reordered". It is a **goal** like any `ensures`.
After writes that only move elements around (such as a parallel assignment of `b`'s own elements),
the verifier proves it by itself. Across a loop it is forgotten unless an invariant keeps it (R2's
step). Placeholders: `b: array<int>` with at least 3 elements, `n: nat` passes, each rotating
`b[0], b[1], b[2]`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset([4, 4, 7])[4] == 2;` | ✓ known |
| probe `assert multiset([4, 7]) == multiset([7, 4]);` | ✓ known |
| probe `assert [4, 7] == [7, 4];` | ✗ unknown |
| off R2 `invariant multiset(b[..]) == multiset(old(b[..]))` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| probe `assert b[..] == old(b[..]);` | ✗ unknown |
| probe `b[0] := b[1];` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |

The loop body needs no step for the multiset: one rotation keeps the bag, and the verifier sees it.
The order does change (`b[..] == old(b[..])` is unknown). Copying one element over another
(`b[0] := b[1];`) loses an element, and the multiset `ensures` fails.

In `Swap`, the frame `ensures` and the multiset `ensures` both follow from the one parallel
assignment with no help, as the rotation's multiset did inside R2's loop.

## Part 2 · `Reverse3`

Statement: reverse an array of exactly three elements, so the new `a[..]` is the old elements in
reverse order, and `a` is a permutation of its old contents. Use `Swap`.

### Calling a method

**R3 · a method call `Bump(b, 1);`** changes the **context**. The callee's `requires` at these
arguments becomes a **goal** at the call. Afterwards its `ensures` at these arguments are known, with
`old` meaning "just before the call". Nothing else about the callee is known: a fact its body keeps
but no `ensures` states is lost to the caller. That is why the guide's `Bump` has a frame `ensures`
(every other element unchanged), and it is one of R3's two steps (the first table row). Placeholders: `b: array<int>` with
`b.Length == 3`; `Bump(b, k)` adds 1 to `b[k]`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures forall m :: 0 <= m < b.Length && m != k ==> b[m] == old(b[m])` | ✗ postcondition `ensures b[..] == [old(b[0]), old(b[1]) + 1, old(b[2])]` |
| probe `Bump(b, 3);` | ✗ precondition `requires 0 <= k < b.Length` |
| off R3 `Bump(b, 1);` | ✗ postcondition `ensures b[..] == [old(b[0]), old(b[1]) + 1, old(b[2])]` |
| probe `assert b[1] == old(b[1]) + 1;` | ✓ known |
| probe `assert b[0] == old(b[0]);` | ✓ known |

The first row comments out a line of `Bump`'s contract, yet the error is in the caller `R3_call`:
`Bump` itself still verifies, but `R3_call` no longer learns that `b[0]` and `b[2]` are unchanged.
`Swap`'s second `ensures` plays that role for `Reverse3`'s middle element.

### Worked combinations

**W1 · R3 + R2:** a caller whose `ensures` is "`b` is a permutation of its old contents" gets it from
one call to `Rotate3`. The verifier does **not** derive it from `Rotate3`'s first `ensures` (the new
`b[..]` as a sequence of the three old values) by itself; it takes `Rotate3`'s multiset `ensures`.

| Experiment | Verifier |
|---|---|
| off W1 `ensures multiset(b[..]) == multiset(old(b[..]))` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| probe `assert b[..] == [old(b[1]), old(b[2]), old(b[0])];` | ✓ known |
| probe `assert multiset(b[..]) == multiset([old(b[1]), old(b[2]), old(b[0])]);` | ✓ known |
| probe `assert old(b[..]) == [old(b[0]), old(b[1]), old(b[2])];` | ✓ known |

The off row comments out the multiset `ensures` of `Rotate3` (a guide object); the failure is the
caller `W1_permute`'s own multiset `ensures`. `Reverse3` is the same situation: its multiset
`ensures` comes from `Swap`'s third `ensures`.

The exercise combines the entries: `Swap` is one parallel assignment (R1) whose permutation fact the
verifier proves (R2); `Reverse3` is one call (R3) whose `ensures`, the multiset one included (W1),
give both of its own.

## Traps

- **Two plain assignments do not swap.** `a[i] := a[j]; a[j] := a[i];` copies: the second line reads
  the *new* `a[i]`. The verifier reports the first `ensures` of `Swap`, at its half
  `a[j] == old(a[i])`. A parallel assignment (R1) or a temporary (`var t := a[i];` first) fixes it.
- **Equal indices in a parallel assignment.** If two left-hand sides may be the same element, Dafny
  requires the values to be equal: `b[0], b[k] := 1, 2;` with `k` possibly `0` fails with "when
  left-hand sides b[k] and b[0] refer to the same location, they must be assigned the same value".
  `Swap` with `i == j` is fine: both sides then get the same value.
- **A caller knows only the callee's `ensures`** (R3, W1). The body of `Swap` is invisible at the
  call; its frame and multiset `ensures` are what make `Reverse3` provable.
- **Sequence equality is order-sensitive, multiset equality is not.** `[4, 7] == [7, 4]` is false;
  `multiset([4, 7]) == multiset([7, 4])` is true (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| assign several places from the old values | `x, y := e1, e2;` (right sides read first) | R1 |
| the elements of `s` as a bag | `multiset(s)`; `multiset(s)[v]` counts `v` | R2 |
| "`b` is a permutation of its old contents" | `multiset(b[..]) == multiset(old(b[..]))` | R2 |
| keep a permutation fact across a loop | `invariant multiset(b[..]) == multiset(old(b[..]))` | R2 |
| use a method's effect | call it as a statement, `M(b, k);`; its `ensures` become known | R3 |
| a callee's element "unchanged" fact | it must be in the callee's `ensures` (a frame clause) | R3 |
| a caller's multiset `ensures` after a call | comes from the callee's multiset `ensures` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
