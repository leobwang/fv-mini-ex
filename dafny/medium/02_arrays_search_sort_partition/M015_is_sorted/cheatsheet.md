# M015 · Is sorted: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, arrays,
sequences. **New here:** quantifiers over two indices (pair quantifiers), the adjacent form versus
the all-pairs form of a property, extending an all-pairs invariant by one element, an early
`return` inside a loop, and loops over adjacent pairs.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M015` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that `return` (or at the end) does not imply that `ensures` | an invariant that carries the fact to the end, or the missing early `return` |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next `i` | an early `return` for the case that breaks it (R3), an `assert` of the fact the step needs (W1), or a stronger invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | handle the case where it is false (the empty array, R4) before the loop |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1` | a bound in the invariant (R4) |

---

## Part 1 · `IsSorted`

Statement: return `true` exactly when every pair of positions `i < j` in `a` has `a[i] <= a[j]`,
looking at each adjacent pair at most once.

### Two forms of one property

**R1 · a pair quantifier `forall p, q :: 0 <= p < q < |s| ==> s[p] == s[q]`** changes the
**context** when it is known. It has two bound variables and one chained range `0 <= p < q < |s|`.
The verifier can use it at any pair of indices, near or far apart. The **adjacent form**
`forall k :: 0 <= k < |s| - 1 ==> s[k] == s[k + 1]` says the same thing mathematically, but it only
relates neighbours: getting from `s[0]` to `s[|s| - 1]` through it takes one step per element (an
induction), which the verifier does not do. It does not even chain two steps unless the middle
element is mentioned. The guide uses "all elements equal"; the exercise's spec is the all-pairs
form of "sorted". Placeholders: `s: seq<int>` with `|s| >= 3`.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall p, q :: 0 <= p < q < \|s\| ==> s[p] == s[q]` | ✗ postcondition `ensures s[0] == s[\|s\| - 1]` |
| probe `assert s[1] == s[\|s\| - 1];` | ✓ known |
| probe `assert s[0] == s[1];` | ✓ known |
| probe `assert s[0] == s[2];` | ✗ unknown |
| probe `assert s[0] == s[\|s\| - 1];` | ✗ unknown |

The first probe is in `R1_pairs` (all-pairs form known), the last three in `R1_adjacent`
(adjacent form known). So a loop whose invariant is in the adjacent form cannot prove an all-pairs
postcondition at the end.

### Extending the scanned part

**R2 · extending an all-pairs fact by one element** changes the **goal**. To go from "all pairs in
`s[0], ..., s[i]` are equal" to "all pairs in `s[0], ..., s[i + 1]` are equal", the only new pairs are `(p, i + 1)`.
One adjacent fact `s[i] == s[i + 1]` is enough: the verifier chains `s[p] == s[i] == s[i + 1]`
(transitivity) by itself, because the all-pairs form gives `s[p] == s[i]` for every `p < i`. The
range ends at `q <= i`: index `i` itself belongs to the scanned part. In a loop this is exactly what
one pass must show. Placeholders: `s: seq<int>`, `i: nat` with `i + 1 < |s|`.

| Experiment | Verifier |
|---|---|
| off R2 `requires s[i] == s[i + 1]` | ✗ postcondition `ensures forall p, q :: 0 <= p < q <= i + 1 ==> s[p] == s[q]` |
| probe `assert forall p :: 0 <= p < i ==> s[p] == s[i];` | ✓ known |

### Leaving the loop early

**R3 · an early `return` inside a loop** changes the **goal list**. At that `return` the
postcondition must follow from what is known there: the invariants, the guard, and the `if`
condition that led to it. The loop's own goals stop there, so the invariant need not hold for the
case that returned. With `ensures b <==> forall k :: … P(k)`, returning `false` means proving the
`forall` false: the element that caused the return is the counterexample, and it is already in the
context. Placeholders: `s: seq<int>`, the property `s[k] >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert !(forall k :: 0 <= k < \|s\| ==> s[k] >= 0);` | ✓ known |
| off R3 `return false;` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> s[k] >= 0` |

Without the `return`, the loop goes on past a negative element, and "all scanned elements are
nonnegative" breaks.

### The loop over adjacent pairs

**R4 · `while i + 1 < |s|` with `invariant 0 <= i < |s|`** changes the **goal list**. In the body,
`s[i]` and `s[i + 1]` are both in range. After the loop, the negated guard `i + 1 >= |s|` and the
invariant give `i == |s| - 1`: the last index has been reached. At `i = 0` the invariant needs
`|s| > 0`, so the empty case is handled first by an early `return`; after it the **context** holds
`|s| > 0`. (`for i := 0 to |s| - 1` does not avoid this: it needs `lo <= hi` and reports "lower bound
must not exceed upper bound".) Placeholders: `s: seq<int>`, a count `c` of rises.

| Experiment | Verifier |
|---|---|
| off R4 `if \|s\| == 0 { return 0; }` | ✗ invariant on entry `invariant 0 <= i < \|s\|` |
| off R4 `invariant 0 <= i < \|s\|` | ✗ postcondition `ensures \|s\| == 0 \|\| c < \|s\|` |
| probe `assert i + 1 < \|s\|;` | ✓ known |
| probe `assert i == \|s\| - 1;` | ✓ known |

The first probe is in the body, the second after the loop.

### Worked combination

**W1 · R4 + R1 + R2:** turn the adjacent form into the all-pairs form with a loop (the loop does the
induction that `R1_adjacent` could not). The empty case and the pair loop come from R4. The
invariant is the all-pairs form on the scanned part `s[0], ..., s[i]`, index `i` included (R1); one pass
extends it by the adjacent fact at `i` (R2). Here that fact comes from a quantified `requires`, and
the verifier uses it at `k = i` only when an `assert` names it. In the exercise the `if` condition
gives it directly. After the loop `i == |s| - 1`, so the scanned part is all of `s`.

| Experiment | Verifier |
|---|---|
| off W1 `if \|s\| == 0 { return; }` | ✗ invariant on entry `invariant 0 <= i < \|s\|` |
| off W1 `invariant 0 <= i < \|s\|` | ✗ index `invariant forall p, q :: 0 <= p < q <= i ==> s[p] == s[q]` · ✗ index `invariant forall p, q :: 0 <= p < q <= i ==> s[p] == s[q]` |
| off W1 `invariant forall p, q :: 0 <= p < q <= i ==> s[p] == s[q]` | ✗ postcondition `ensures forall p, q :: 0 <= p < q < \|s\| ==> s[p] == s[q]` |
| off W1 `assert s[i] == s[i + 1];` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < q <= i ==> s[p] == s[q]` |

The exercise is W1 with `<=` in place of `==`, plus R3: the adjacent fact is not given, so the loop
checks it and returns `false` when it fails.

## Traps

- **The one-line answer skips the exercise.** `b := forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j];`
  verifies (Dafny can compile a quantifier with bounded ranges), but it checks all pairs and
  teaches nothing. Write the one-pass loop over adjacent pairs.
- **The adjacent-form invariant is too weak** (R1).
  `invariant forall k :: 0 <= k < i ==> a[k] <= a[k + 1]` is true, but at the final `return true`
  the verifier cannot turn it into the all-pairs postcondition: "a postcondition could not be
  proved on this return path".
- **Include index `i` in the scanned part.** With `q < i` instead of `q <= i`, the invariant is
  "not maintained" and the postcondition fails too.
- **The empty array.** `0 <= i < a.Length` is false at `i = 0` when `a.Length == 0`: return `true`
  first, or the invariant fails "on entry" (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "any two elements are related" | `forall p, q :: 0 <= p < q < n ==> R(a[p], a[q])` | R1 |
| the same for the scanned part, index `i` included | `forall p, q :: 0 <= p < q <= i ==> R(a[p], a[q])` | R1, R2 |
| a loop over adjacent pairs | `while i + 1 < n invariant 0 <= i < n { … a[i] … a[i + 1] … }` | R4 |
| the empty case before such a loop | `if n == 0 { return …; }` | R4 |
| extend an all-pairs fact by one element (transitive `R`) | the adjacent fact `R(a[i], a[i + 1])` known in the body | R2 |
| stop at a counterexample | `if !R(a[i], a[i + 1]) { return false; }` | R3 |
| use a quantified fact at one index | `assert s[i] == s[i + 1];` (names the instance) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
