# H010 · Merge sort: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with invariants,
sequences, slices `s[..k]` and `s[k..]`, concatenation `s + t`, and `multiset(s)`: the elements of
`s` with their counts, ignoring order (`multiset(r) == multiset(s)` says `r` is a permutation of
`s`; `multiset{x}` is the multiset holding `x` once; `A + B` adds counts; `A <= B` says every
count in `A` is at most the one in `B`).
**New here:** a recursive method on the two halves of a sequence and its base case, splitting
`multiset(s)` by extensionality, `decreases` for a loop with two counters, growing a prefix inside
a loop, and the bound invariant that keeps an appended sequence sorted.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H010` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an extensionality step (R2, R4) or an invariant that supplies the missing fact |
| decreases clause might not decrease (at a recursive call) | the argument of that call is not shown to be shorter than the input | a base case that catches the short inputs first (R1) |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny could not guess a measure from the loop guard | `decreases e` with an `e` that every pass makes smaller (R3) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (here: a half may be empty) | a base case (R1), or an `assert` of the missing fact |
| this loop invariant could not be proved on entry | the invariant is false before the first pass, with the loop's starting values | start the counters so the invariant holds (e.g. an empty prefix), or weaken the invariant |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a step in the body (R4), or an extra invariant (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| decreases expression must be bounded below by 0 at end of loop iteration | the loop measure (e.g. `\|a\| - i + \|b\| - j`) might go negative | a range invariant `0 <= i <= \|a\| && 0 <= j <= \|b\|` (R3, Traps) |
| upper bound below lower bound or above length of sequence | a slice `a[..i]` with `i` not known to be in `0 .. \|a\|` | a range invariant `0 <= i <= \|a\|` |
| index out of range | `a[i]` with `i` not known to be in `0 .. \|a\| - 1` | a bound in the invariant or a guard |

---

## Part 1 · `MergeSort`

Statement: return a sorted permutation of `s`: `Sorted(r)` (any two positions are in order) and
`multiset(r) == multiset(s)`. The milestone `Merge` combines two sorted sequences into one sorted
sequence holding both; MergeSort needs only its contract.

### Recursion on the halves

**R1 · a recursive method on `s[..mid]` and `s[mid..]`** changes the **goal list**: every recursive
call must make the termination measure (`decreases |s|`) smaller, and must meet the method's own
`requires`. With `mid := |s| / 2`, both halves are shorter than `s` only when `|s| >= 2`, so a base
case must handle the short inputs first. After a call `var x := M(t);`, `M`'s `ensures` at `t` are
known (**context**): the call gives facts about the half, not about `s`. Placeholders:
`s: seq<int>` nonempty, the result `m` (the largest element).

| Experiment | Verifier |
|---|---|
| off R1 `if \|s\| == 1 { return s[0]; }` | ✗ precondition `var x := R1_max(s[..mid]);` |
| probe `assert x in s[..mid];` | ✓ known |
| probe `var z := R1_max(s);` | ✗ termination `var z := R1_max(s);` |

Without the base case, `|s| == 1` gives `mid == 0` and an empty first half, which `requires |s| > 0`
rejects. In `W1` (no `requires`) the same deletion shows the termination goal instead. The second
probe recurses on `s` itself: not smaller, so not allowed.

### Splitting a multiset

**R2 · `assert t == t[..m] + t[m..];`** changes the **context**. The verifier knows
`multiset(u + v) == multiset(u) + multiset(v)` by itself, but it does not see that `t` is the
concatenation of its two slices. The assert makes it compare the two sequences element by element
(extensionality). Afterwards facts about `multiset(t)` split into facts about the slices.
Placeholders: `t: seq<int>`, `m: nat` with `m <= |t|`; the lemma says that rotating `t` is a
permutation.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(t[m..] + t[..m]) == multiset(t[m..]) + multiset(t[..m]);` | ✓ known |
| probe `assert multiset(t[..m] + t[m..]) == multiset(t);` | ✗ unknown |
| off R2 `assert t == t[..m] + t[m..];` | ✗ postcondition `ensures multiset(t[m..] + t[..m]) == multiset(t)` |

The second probe is the gap: `t[..m] + t[m..]` and `t` are different terms to the verifier until
the step.

### The merge loop

**R3 · `decreases e` on a loop with two counters** changes the **goal list**. Dafny guesses a
termination measure from a guard such as `i < n`, but not from `x > 0 || y > 0`. With
`decreases x + y` the goal is: every pass makes `x + y` smaller, and it stays at least 0. A merge
loop advances `i` or `j` on each pass, so the measure counts what is left in both sequences.
Placeholders: `x y: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases x + y` | ✗ termination `while x > 0 \|\| y > 0` |
| probe `assert x + y > 0;` | ✓ known |

**R4 · `assert a[..i + 1] == a[..i] + [a[i]];`** changes the **context**. An invariant about
`multiset(a[..i])` must be proved again for `a[..i + 1]`, and the verifier does not see that
`a[..i + 1]` is `a[..i]` with `a[i]` appended. After the assert, `multiset(a[..i + 1])` splits as
in R2. After the loop, `assert a[..|a|] == a;` turns the invariant at `i = |a|` into a fact about
all of `a`. Placeholders: `a: seq<int>`, the result `v` (a reversed copy).

| Experiment | Verifier |
|---|---|
| probe `assert multiset(a[..i + 1]) == multiset(a[..i]) + multiset{a[i]};` | ✗ unknown |
| off R4 `assert a[..i + 1] == a[..i] + [a[i]];` | ✗ invariant maintained `invariant multiset(v) == multiset(a[..i])` |
| probe `assert multiset(v) == multiset(a[..\|a\|]);` | ✓ known |
| probe `assert multiset(v) == multiset(a);` | ✗ unknown |
| off R4 `assert a[..\|a\|] == a;` | ✗ postcondition `ensures multiset(v) == multiset(a)` |

**R5 · a bound invariant** changes the **goal list** of a loop that appends to a sorted sequence.
`Asc(c + [v])` needs every element of `c` to be `<= v`, and `Asc(c)` says nothing about `v`. So
the loop keeps one more invariant, "every element of `c` is `<=` the next value to be appended",
`forall k :: 0 <= k < |c| ==> c[k] <= m`. In a merge the next value is one of two heads, so there
is one such invariant per input, each guarded by "that input still has a head". Placeholders:
`a: seq<int>` nonempty, the running maximum `m`, the guide's `Asc` (ascending, comparing any two
positions).

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall k :: 0 <= k < \|c\| ==> c[k] <= m` | ✗ invariant maintained `invariant Asc(c) && \|c\| == i` |
| probe `assert Asc(c + [m]);` | ✓ known |
| probe `assert Asc(c + [a[i]]);` | ✗ unknown |

The last probe appends a value the bound says nothing about, so sortedness is unknown.

### Worked combinations

**W1 · R1 + R2:** keep the even elements of `t`, by recursion on the two halves. The base case
comes first (R1); the recursive calls give facts about the halves (R1); the split assert turns
them into a fact about `t` (R2). The result is a sub-multiset (`<=`) of `t`.

| Experiment | Verifier |
|---|---|
| off W1 `if \|t\| <= 1 { return if \|t\| == 1 && t[0] % 2 == 0 then t else []; }` | ✗ termination `var x := W1_evens(t[..mid]);` · ✗ termination `var y := W1_evens(t[mid..]);` |
| probe `assert multiset(x) <= multiset(t[..mid]);` | ✓ known |
| probe `assert multiset(x + y) <= multiset(t);` | ✗ unknown |
| off W1 `assert t == t[..mid] + t[mid..];` | ✗ postcondition `ensures multiset(u) <= multiset(t)` |

**W2 · R4 + R5:** keep each element of `a` that is at least everything kept so far (the record
highs). `Asc(c)` is kept by the bound invariant `c[k] <= hi` (R5); `multiset(c) <= multiset(a[..i])`
is kept by the growing-prefix step (R4); after the loop `a[..|a|]` becomes `a` (R4 again).

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: 0 <= k < \|c\| ==> c[k] <= hi` | ✗ invariant maintained `invariant Asc(c)` |
| off W2 `invariant multiset(c) <= multiset(a[..i])` | ✗ postcondition `ensures multiset(c) <= multiset(a)` |
| off W2 `assert a[..i + 1] == a[..i] + [a[i]];` | ✗ invariant maintained `invariant multiset(c) <= multiset(a[..i])` |
| off W2 `assert a[..\|a\|] == a;` | ✗ postcondition `ensures multiset(c) <= multiset(a)` |

The exercise uses W1's shape for `MergeSort` (with `Merge` as the combining step) and W2's two
kinds of invariant, once per input sequence, for `Merge`'s loop (with R3 for its `decreases`).

## Traps

- **The base case must catch length 1.** With `mid := |s| / 2`, `|s| == 1` gives `mid == 0`, and
  `s[mid..]` is as long as `s`: "decreases clause might not decrease" at that call.
- **`Sorted` only talks about positions.** Appending `x` keeps `Sorted(c)` only when every element
  of `c` is `<= x`, so the merge loop needs "every element of `c` is `<=` the next element of `a`"
  (and the same for `b`), guarded by `i < |a|` (and `j < |b|`) so that `a[i]` exists (R5).
- **A method call shows only the contract.** `MergeSort` sees `Merge`'s `ensures`, never its body,
  so `Merge` must state both sortedness and the multiset fact.
- **The range invariant `0 <= i <= |a| && 0 <= j <= |b|` is needed.** Without it the slices
  `a[..i]` and `b[..j]` give "upper bound below lower bound or above length of sequence", and the
  loop's `decreases` is not bounded below.
- **The verifier does not split `multiset(s)` by itself** (R2), nor `multiset(a[..i + 1])` (R4).
  The statement is true; the extensionality step is the missing fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recurse on the two halves | `if \|s\| <= 1 { return s; }` first, then `var x := M(s[..mid]);` | R1 |
| `multiset(s)` from the two halves | `assert s == s[..mid] + s[mid..];` | R2 |
| `multiset` of a concatenation | known: `multiset(u + v) == multiset(u) + multiset(v)` | R2 |
| terminate a loop with two counters | `decreases x + y`: a sum that every pass makes smaller | R3 |
| keep `multiset(c) == multiset(a[..i]) + …` after `i := i + 1` | `assert a[..i + 1] == a[..i] + [a[i]];` before appending | R4 |
| turn `a[..\|a\|]` into `a` after the loop | `assert a[..\|a\|] == a;` | R4 |
| keep a sequence sorted while appending | `invariant forall k :: 0 <= k < \|c\| ==> c[k] <= next` (guarded when `next` may not exist) | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
