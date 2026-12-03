# M028 · Merge two sorted sequences: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with invariants,
sequences and slices `s[..k]`, `multiset(s)` (the elements of `s` with their counts, order
forgotten). **New here:** a `decreases` for a loop with two counters, splitting the multiset of a
growing prefix (sequence extensionality), bound invariants for appending to a sorted sequence, and
guarding an invariant that names the next element.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M028` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact (R2's full-prefix step) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a step in the body (R2), or another invariant that the pass needs (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny could not guess a measure that every pass makes smaller | `decreases e` with `e` shrinking every pass and staying `>= 0` (R1) |
| index out of range | `a[i]` with `i` not known to be in `0 .. \|a\| - 1` | a bound in the invariant, or a guard `i < \|a\| ==>` (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Merge`

Statement: given two sorted sequences `a` and `b`, return a sorted `c` whose multiset of elements is
that of `a` plus that of `b` (every value occurs in `c` as often as in `a` and `b` together).

### The loop

**R1 · `decreases e` on a loop with a two-counter guard** changes the **goal list**. Dafny guesses a
termination measure from a guard like `x < m`, but not from `x < m || y < n`. With `decreases e`,
the goal is that every pass makes `e` smaller and that `e` stays `>= 0`. When each pass moves one of
two counters, the sum of what is left on both sides works. Placeholders: `m n: nat`, counters `x y`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases (m - x) + (n - y)` | ✗ termination `while x < m \|\| y < n` |
| probe `assert x < m \|\| y < n;` | ✓ known |

### The multiset invariant

**R2 · `assert a[..i + 1] == a[..i] + [a[i]];`** changes the **context**. The verifier knows
`multiset(u + v) == multiset(u) + multiset(v)` by itself, but it does not see that `a[..i + 1]` is
`a[..i]` with `a[i]` appended. The assert makes it compare the two sequences element by element
(extensionality). Afterwards `multiset(a[..i + 1])` splits into `multiset(a[..i])` and `a[i]`, so an
invariant about `multiset(a[..i])` is kept by a pass that uses `a[i]`. After the loop,
`assert a[..|a|] == a;` turns the invariant at `i = |a|` into a fact about all of `a`.
Placeholders: `a: seq<int>`, outputs `ev od` (the even and the odd elements).

| Experiment | Verifier |
|---|---|
| probe `assert multiset(ev + [a[i]]) == multiset(ev) + multiset([a[i]]);` | ✓ known |
| probe `assert multiset(a[..i + 1]) == multiset(a[..i]) + multiset{a[i]};` | ✗ unknown |
| off R2 `assert a[..i + 1] == a[..i] + [a[i]];` | ✗ invariant maintained `invariant multiset(ev) + multiset(od) == multiset(a[..i])` |
| probe `assert multiset(ev) + multiset(od) == multiset(a[..\|a\|]);` | ✓ known |
| probe `assert multiset(ev) + multiset(od) == multiset(a);` | ✗ unknown |
| off R2 `assert a[..\|a\|] == a;` | ✗ postcondition `ensures multiset(ev) + multiset(od) == multiset(a)` |

The two probes in the body are the point of R2: concatenation splits by itself, a slice does not.

### The sortedness invariants

**R3 · a bound invariant** changes the **goal list** of a loop that appends to an ascending
sequence. `c := c + [v]` keeps `c` ascending only if every element already in `c` is `<= v`. The
invariant "`c` is ascending" says nothing about `v`, so the loop keeps a second invariant: every
element of `c` is `<= ` the value appended next, `forall k :: 0 <= k < |c| ==> c[k] <= v`. It must
survive the pass too: the new last element must be `<=` the next value. After `c := c + [v]` the
verifier knows `|c|` grew by one, the last element is `v`, and the earlier elements are unchanged.
`Asc(t)` in the guide is the same as the exercise's `Sorted`:
`forall p, q :: 0 <= p < q < |t| ==> t[p] <= t[q]`. Placeholders: `n d: nat`, the next value `v`
(it grows by `d` each pass).

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: 0 <= k < \|c\| ==> c[k] <= v` | ✗ invariant maintained `invariant Asc(c) && \|c\| == i` |
| probe `assert Asc(c + [v]);` | ✓ known |
| probe `assert c[\|c\| - 1] == v;` | ✓ known |

**R4 · the guard `i < |a| ==>`** on an invariant that names the next element `a[i]`. An invariant is
also checked after the last pass, when `i == |a|` and `a[i]` does not exist. With the guard the
invariant says nothing there; without it, it is an index error (and cannot be maintained). The
guard changes the **goal**: the invariant to prove becomes an implication. In the guide, an
ascending `a` is copied into `s`, and `s` stays ascending through an R3 bound whose bound is
`a[i]`. Placeholders: `a: seq<int>` with `Asc(a)`, output `s`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: 0 <= k < \|s\| ==> (i < \|a\| ==> s[k] <= a[i])` | ✗ invariant maintained `invariant Asc(s) && \|s\| == i` |
| probe `invariant forall k :: 0 <= k < \|s\| ==> s[k] <= a[i]` | ✗ invariant maintained `invariant forall k :: 0 <= k < \|s\| ==> s[k] <= a[i]` · ✗ index `invariant forall k :: 0 <= k < \|s\| ==> s[k] <= a[i]` |

The exercise has one such bound for each input: the next element of `a`, and the next element of
`b`, each guarded by its own index.

### Worked combination

**W1 · R2 + R3 + R4:** split an ascending `a` into its even elements `ev`, kept ascending, and its
odd elements `od`, in any order. `Asc(ev)` is kept because every element of `ev` is `<=` the next
element of `a` (R3), guarded for the last pass (R4). The multiset invariant is kept by the
growing-prefix step, and after the loop `a[..|a|]` is `a` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `invariant multiset(ev) + multiset(od) == multiset(a[..i])` | ✗ postcondition `ensures multiset(ev) + multiset(od) == multiset(a)` |
| off W1 `invariant forall k :: 0 <= k < \|ev\| ==> (i < \|a\| ==> ev[k] <= a[i])` | ✗ invariant maintained `invariant Asc(ev)` |
| off W1 `assert a[..i + 1] == a[..i] + [a[i]];` | ✗ invariant maintained `invariant multiset(ev) + multiset(od) == multiset(a[..i])` |
| probe `assert multiset(od) + multiset(ev) == multiset(a);` | ✗ unknown |
| off W1 `assert a[..\|a\|] == a;` | ✗ postcondition `ensures multiset(ev) + multiset(od) == multiset(a)` |

The exercise adds R1: two inputs, so two indices, a two-counter guard and a `decreases`.

## Traps

- **Two counters, no guessed measure.** `while i < |a| || j < |b|` gives "cannot prove termination"
  until you write a `decreases` (R1).
- **The verifier does not split `multiset(a[..i + 1])` by itself** (R2). Without the growing-prefix
  step the multiset invariant is "not maintained", even though it is true. It is needed in each
  branch, for the sequence that branch advances.
- **`Sorted(c)` alone is too weak to be an invariant.** Appending `x` needs every element of `c` to
  be `<= x`; that is the bound invariant (R3), one for `a` and one for `b`.
- **An invariant that names `a[i]` needs `i < |a|`** (R4). It is checked at `i == |a|` too.
- **After the loop, `a[..|a|]` and `a` are different text to the verifier** until the R2 step, for
  both `a` and `b`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop until both inputs are used up | `while i < \|a\| \|\| j < \|b\| invariant … decreases … { … }` | R1 |
| termination for a two-counter guard | `decreases (\|a\| - i) + (\|b\| - j)` | R1 |
| append one element | `c := c + [x];` | R3 |
| multiset of a concatenation | known: `multiset(u + v) == multiset(u) + multiset(v)` | R2 |
| split `multiset(a[..i + 1])` | `assert a[..i + 1] == a[..i] + [a[i]];` before using `a[i]` | R2 |
| turn `a[..\|a\|]` into `a` | `assert a[..\|a\|] == a;` after the loop | R2 |
| keep an appended-to sequence sorted | `invariant forall k :: 0 <= k < \|c\| ==> c[k] <= next` | R3 |
| an invariant naming `a[i]` | guard it: `i < \|a\| ==> …` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
