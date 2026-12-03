# H015 · Counting sort: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices `s[..i]`, `s[i..]`; `multiset(a[..]) == multiset(old(a[..]))` for "a
permutation of" (M029, H009); a call to a helper method with its own contract, whose caller sees
only the `ensures` (H009 R1); a ghost function that peels the last element, unfolded on an array
prefix with `assert a[..i + 1][..i] == a[..i];` (M020 R3); `assert b[..b.Length] == b[..];`
(M020 W1, repeated here as R2).
**New here:** an array of counts indexed by value, initializer lambdas (`new T[n](x => e)`),
multiplicities `multiset(s)[x]` as numbers, an invariant that fixes the count of every value at
once, `downto` loops, a lemma by induction that ties a recursive count to `multiset`, a `forall`
statement that applies a lemma at every value, and getting a length out of a multiset equation.

**Modeling (topic 02):** integers are unbounded `int` (no overflow); arrays are `array<int>`.
`Sorted(s)` is the all-pairs form, `s[p] <= s[q]` for every `p < q`. A sort's spec says sorted
AND a permutation (`multiset(b[..]) == multiset(a[..])`), so neither a constant array nor a copy
passes. Counting sort is a bounded-key sort: the keys lie in `[0, K)`, with `K: nat` a parameter.
The two phases are frozen with their own contracts. `CountPhase` is specified by the ghost
function `Count`, which compiled code cannot call and which is not `multiset` (so neither
`Count(a[..], v)` nor `multiset(a[..])[v]` in an initializer lambda meets it). `Emit` receives
only the count array, so its result must be built from the counts, and a comparison sort cannot
replace it. `CountingSort` has the generic sort contract: composing the two phases is the
intended solution, not something its spec forces. The exercise is W1 mirrored (`CountPhase`),
W3 mirrored with W2 as the milestone `EmitRun` (`Emit`), then R4 mirrored (the milestone
`CountIsMultiplicity`), R5, R6 and R1 (`CountingSort`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H015` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the fact to the end of the loop, or a step after it (R2, R6); in a lemma, the missing step of the induction (R4) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the caller does not know the callee's `requires` | an invariant that holds the fact at every call (W3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a step in the body (M020's unfolding step), or a stronger invariant alongside (W2's bound) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | start values the verifier knows, e.g. counts from an initializer lambda (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (R6: the multiset equation first; R5: the lemma at every value) |
| index out of range | an index is not known to be in bounds, here often inside a lambda | `requires 0 <= j < \|s\|` in the lambda, before the `=>` (R1) |
| a call to a ghost function is allowed only in specification contexts | compiled code (here an initializer lambda) calls `Count` or `Tally`; reported before verification | compute the value in code (a loop) and use the ghost function only in invariants |
| out-parameter 'c', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub's empty body never assigns the result | write the body |

---

## Part 1 · `CountPhase`

Statement: return a fresh array `c` of length `K` with `c[v] == Count(a[..], v)` for every `v` in
`[0, K)`. `Count(s, v)` is how many times `v` occurs in `s`, defined by peeling off the last
element; it is ghost. Every key of `a` is in `[0, K)` (the `requires`), so `c[a[i]]` is always in
range.

### Starting from known values

**R1 · `new T[n](x => e)` (an initializer lambda)** changes the **context**: afterwards the new
array has length `n`, every element `x` holds `e`, and the array is fresh. `new nat[n]` alone fills
the array with default values that the verifier does **not** know. The lambda body is checked on
its own, so a lambda that indexes a sequence needs `requires 0 <= j < |s|` before the `=>`; that
`requires` must hold for every index below `n`. The lambda is compiled code, so it may not call a
ghost function. Placeholders: `n: nat`; a sequence `s`, doubled into `b`.

| Experiment | Verifier |
|---|---|
| probe `z := new nat[n];` | ✗ postcondition `ensures z.Length == n && forall x :: 0 <= x < n ==> z[x] == 0` |
| probe `var bad := new int[\|s\|](j => 2 * s[j]);` | ✗ index `var bad := new int[\|s\|](j => 2 * s[j]);` |

The first probe re-allocates `z` without the lambda, after the line with it: the cells are now
unknown and the postcondition fails. The second is the lambda without its `requires`.

### After the loop

**R2 · `assert b[..b.Length] == b[..];`** changes the **context**. A loop
`for i := 0 to b.Length` ends with its invariant about `b[..b.Length]`, while the postcondition
talks about `b[..]`. The verifier treats them as different terms until the assert compares them
element by element. Placeholders: `b: array<int>`; `n` counts the zeros of `b`.

| Experiment | Verifier |
|---|---|
| probe `assert n == multiset(b[..b.Length])[0];` | ✓ known |
| off R2 `assert b[..b.Length] == b[..];` | ✗ postcondition `ensures n == multiset(b[..])[0]` |

The loop's invariant is about `multiset(b[..i])`, and on an array prefix `multiset(b[..i + 1])`
splits into `b[..i]` and `b[i]` with no step.

### Worked combination

The guide's count is `Tally(s, x)`: how many times `x` occurs in `s`, defined by peeling off the
**first** element, `(if s[0] == x then 1 else 0) + Tally(s[1..], x)`. It is ghost, like `Count`.

**W1 · R1 + Tally:** tally the values of `b`, all in `[0, k)`, into a fresh count array `z`,
scanning from the **right** (`for i := b.Length downto 0` runs `i = b.Length - 1, …, 0`). Start:
every count `0` (R1). Body: add 1 to `z[b[i]]`. Invariant: `z[x] == Tally(b[i..], x)`, the counts
of the scanned suffix. `Tally` peels the first element, so on the suffix `b[i..]` it unfolds to
`b[i]` and `Tally(b[i + 1..], x)` by itself (the probe), and the body needs no step. After the loop
`i = 0`, and `b[0..]` is `b[..]` with no step.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall x :: 0 <= x < k ==> z[x] == Tally(b[i..], x)` | ✗ postcondition `ensures forall x :: 0 <= x < k ==> z[x] == Tally(b[..], x)` |
| probe `assert Tally(b[i..], b[i]) == 1 + Tally(b[i + 1..], b[i]);` | ✓ known |

`CountPhase` is W1 mirrored: count from the left over `a[..i]`. `Count` peels the **last**
element, so `Count(a[..i + 1], v)` unfolds to `Count(a[..i + 1][..i], v)`, and M020's step
`assert a[..i + 1][..i] == a[..i];` is needed first in the body (without it: "this invariant
could not be proved to be maintained by the loop"). After the loop it needs R2.

## Part 2 · `Emit` (and the milestone `EmitRun`)

Statement: from the counts `c`, return a sequence `r` that is `Sorted`, holds exactly `c[v]`
copies of each `v` in `[0, c.Length)`, and nothing else: every value with a positive count in `r`
lies in `[0, c.Length)`. The milestone `EmitRun(r, v, n)` appends `n` copies of `v` to a sorted
`r` whose elements are all `<= v`.

### Fixing every count at once

**R3 · a multiplicity-shaped invariant** `forall x :: multiset(t)[x] == (if C(x) then e else 0)`
changes the **goal list**: the verifier proves it at entry, proves that one pass keeps it, and
proves the code after the loop from it. `multiset(s)[x]` is a number: how many times `x` occurs in
`s`, `0` if it never does. One invariant fixes the count of **every** value, including the values
that must not occur (count `0`, negative values included), so `C(x)` must exclude them: when `x`
ranges over `int`, bound it on both sides (`0 <= x < v`, not `x < v`). Appending one element changes one
count, so the invariant is kept with no step. Known with no step (`R3_known`): the count after
appending one element, and `0` for a value that no element can equal (from a `requires` that
bounds every element). Placeholders: a value `v`, `n: nat`; `t` gets `n` copies of `v`; in
`R3_known`, `s: seq<int>` with every element in `[0, k)`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall x :: multiset(t)[x] == if x == v then i else 0` | ✗ postcondition `ensures forall x :: multiset(t)[x] == if x == v then n else 0` |
| probe `assert multiset(t)[v] == i + 1;` | ✓ known |
| probe `assert multiset(s + [v])[v] == multiset(s)[v] + 1;` | ✓ known |
| probe `assert multiset(s)[k] == 0;` | ✓ known |
| probe `assert multiset(s)[-1] == 0;` | ✓ known |

The probe `multiset(t)[v] == i + 1` sits after `t := t + [v];`: the invariant at `i` plus the
append give the count at `i + 1`.

### Worked combinations

The guide's order is **descending**: `Desc(s)` says `s[p] >= s[q]` for every pair `p < q`.

**W2 · R3 + Desc:** append `n` copies of `v` to a descending `s` whose elements are all `>= v`.
Three invariants: the order, the bound (all elements `>= v`, which is what keeps the order when
`v` is appended), and R3's shape with the counts of `s` as the base.

| Experiment | Verifier |
|---|---|
| off W2 `invariant Desc(t)` | ✗ postcondition `ensures Desc(t) && forall j :: 0 <= j < \|t\| ==> t[j] >= v` |
| off W2 `invariant forall j :: 0 <= j < \|t\| ==> t[j] >= v` | ✗ postcondition `ensures Desc(t) && forall j :: 0 <= j < \|t\| ==> t[j] >= v` · ✗ invariant maintained `invariant Desc(t)` |
| off W2 `invariant forall x :: multiset(t)[x] == multiset(s)[x] + (if x == v then i else 0)` | ✗ postcondition `ensures forall x :: multiset(t)[x] == multiset(s)[x] + (if x == v then n else 0)` |

Without the bound, the order invariant is no longer maintained: appending `v` keeps the order
only if everything before it is `>= v`.

**W3 · W2 in an outer loop:** from counts `z`, emit `z[x]` copies of every `x`, largest value
first. `for v := z.Length downto 0` runs `v = z.Length - 1, …, 0`; the invariants are about the
value of `v` at the loop head, where the values `v … z.Length - 1` are done. The body is one call
to `W2_run`, and its `requires` must be carried by invariants: the order and the bound.

| Experiment | Verifier |
|---|---|
| off W3 `invariant Desc(t)` | ✗ postcondition `ensures Desc(t)` · ✗ precondition `t := W2_run(t, v, z[v]);` |
| off W3 `invariant forall j :: 0 <= j < \|t\| ==> t[j] >= v` | ✗ precondition `t := W2_run(t, v, z[v]);` |
| off W3 `invariant forall x :: multiset(t)[x] == if v <= x < z.Length then z[x] else 0` | ✗ postcondition `ensures forall x :: multiset(t)[x] == if 0 <= x < z.Length then z[x] else 0` |

`Emit` is W3 mirrored (`for v := 0 to c.Length`, values done are `0 … v - 1`, every element is
`< v`), and `EmitRun` is W2 mirrored (sorted ascending, every element `<= v`).

## Part 3 · `CountingSort` (and the milestones `CountIsMultiplicity`, `CopyToArray`)

Statement: return a fresh array `b` with `b.Length == a.Length`, `Sorted(b[..])` and
`multiset(b[..]) == multiset(a[..])`. The milestone `CountIsMultiplicity(s, v)` says
`Count(s, v) == multiset(s)[v]`; the milestone `CopyToArray(r)` returns a fresh array with
`b[..] == r`.

### From a recursive count to `multiset`

**R4 · a lemma by induction** whose `ensures` is `Tally(s, x) == multiset(s)[x]` changes the
**context** at every call: afterwards that equation is known for the `s` and `x` of the call.
`Tally` and `multiset` are different functions, so the verifier needs the proof. For `|s| > 0`
the body has two steps: the recursive call on the shorter `s[1..]` (the induction hypothesis:
`Tally(s[1..], x) == multiset(s[1..])[x]`) and the split `s == [s[0]] + s[1..]`, after which
`multiset(s)` is known to be `multiset([s[0]]) + multiset(s[1..])` (R3's append facts). Without
the split the verifier does not relate `multiset(s)` to `multiset(s[1..])` (the probe). The guide
lemma carries `{:induction false}`, which turns off Dafny's own induction, so the recursive call
is a visible step. Placeholders: `s: seq<int>`, a value `x`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s)[x] == (if s[0] == x then 1 else 0) + multiset(s[1..])[x];` | ✗ unknown |
| off R4 `R4_tally_is_multiplicity(s[1..], x);` | ✗ postcondition `ensures Tally(s, x) == multiset(s)[x]` |
| off R4 `assert s == [s[0]] + s[1..];` | ✗ postcondition `ensures Tally(s, x) == multiset(s)[x]` |

`CountIsMultiplicity` is R4 mirrored: `Count` peels the **last** element, so the recursive call is
on `s[..|s| - 1]` and the split is `s == s[..|s| - 1] + [s[|s| - 1]]`. The milestone has no
`{:induction false}`, so there Dafny's automatic induction also supplies the hypothesis (the
split is still needed).

### A lemma at every value

**R5 · `forall x | R(x) { L(x); }`** (a `forall` statement whose body is one lemma call) changes
the **context**: afterwards `forall x :: R(x) ==> (L's ensures at x)` is known. A single call
`L(3)` gives the fact at `3` only. Placeholders: arrays `b` (data) and `z` (counts, length `k`),
with `z[x] == Tally(b[..], x)` for every `x` in `[0, k)`.

| Experiment | Verifier |
|---|---|
| off R5 `forall x \| 0 <= x < k { R4_tally_is_multiplicity(b[..], x); }` | ✗ postcondition `ensures forall x :: 0 <= x < k ==> z[x] == multiset(b[..])[x]` |

In `CountingSort` the same statement, on `a[..]` and every `v` in `[0, K)`, turns `CountPhase`'s
`ensures` into counts in `multiset` form.

### A length from a multiset equation

**R6 · `assert multiset(s) == multiset(t);`** changes the **context**. As a goal, an equation
between multisets is proved value by value (extensionality): equal counts for every `x` suffice.
Equal counts do not give equal **lengths** by themselves. The size `|multiset(s)|` is `|s|`, but
the verifier uses that only where the term `|multiset(s)|` appears. For two sequences, assert the
equation, then the equation of the sizes. When one side is an array slice `b[..]`, the equation
alone is enough. Placeholders: `s t: seq<int>` with equal counts for every `x`; in `R6_array`, a
sequence `s` and an array `b`.

| Experiment | Verifier |
|---|---|
| probe `assert \|multiset(s)\| == \|s\|;` | ✓ known |
| off R6 `assert multiset(s) == multiset(t);` | ✗ assertion `assert \|multiset(s)\| == \|multiset(t)\|;` |
| off R6 `assert \|multiset(s)\| == \|multiset(t)\|;` | ✗ postcondition `ensures \|s\| == \|t\|` |
| off R6 `assert multiset(s) == multiset(b[..]);` | ✗ postcondition `ensures \|s\| == b.Length` |

In `CountingSort`, after `CountPhase`, the R5 `forall` and `Emit`, every count agrees (for `v` in
`[0, K)` both are `c[v]`; outside, both are `0`), so `multiset(b[..]) == multiset(a[..])` follows
by itself. The length `ensures` needs R6, and one equation is enough there because `a[..]` is an
array slice. `CopyToArray` is R1: one initializer lambda reading `r`, with its `requires`.

## Traps

- **`Count` cannot fill the array.** `c := new nat[K](v reads a => Count(a[..], v));` is rejected
  before verification ("a call to a ghost function is allowed only in specification contexts").
  With `multiset(a[..])[v]` in the lambda instead, `CountPhase`'s `ensures` fails: the verifier
  does not know that `multiset` and `Count` agree. A recount per value can be made to verify with
  extra lemmas, but it costs K·n work instead of n + K and is not counting sort: write the loop.
- **Which end a function peels decides the step.** `Count` peels the last element, so on the
  array prefix `a[..i + 1]` it needs M020's `assert a[..i + 1][..i] == a[..i];`. `Tally` peels the
  first, so on a suffix `b[i..]` it unfolds by itself (W1's probe). `multiset` of an array prefix
  splits by itself (R2's loop); `multiset(s)` of a whole sequence needs the split of R4.
- **`new nat[K]` leaves the counts unknown.** With it, the counting invariant is "could not be
  proved on entry". Start from `new nat[K](v => 0)` (R1).
- **`CountIsMultiplicity` verifies without its recursive call.** Dafny's automatic induction
  supplies the hypothesis when the lemma has no `{:induction false}`. The split assert is still
  needed ("a postcondition could not be proved", on the lemma's `ensures`).
- **Without the R5 `forall`, `CountingSort` fails at the multiset assert** ("assertion might not
  hold"): `CountPhase` gives `Count`, `Emit` gives `multiset`, and nothing connects them.
- **Inlining `CopyToArray` needs one more step.** With `b := new int[|r|](i requires 0 <= i < |r|
  => r[i]);` written directly in `CountingSort`, the last `ensures` fails ("a postcondition could
  not be proved", on `Sorted(b[..]) && multiset(b[..]) == multiset(a[..])`): the elements are
  known, but `b[..]` and `r` are different terms. Add `assert b[..] == r;`. As the milestone's
  own `ensures` (a goal), `b[..] == r` needs no step.
- **Equal counts do not give equal lengths** (R6). Without `assert multiset(r) ==
  multiset(a[..]);`, only `b.Length == a.Length` fails. Between two sequences, the size equation
  is a second step.
- **Emit's invariants must carry EmitRun's `requires`.** Without "every element is below `v`" the
  call's precondition fails, even though the multiplicity invariant implies it in principle: the
  verifier does not derive a bound on positions from counts.
- **A one-sided condition in the multiplicity invariant.** `forall x` ranges over every `int`, so
  in `Emit` the condition `x < v` (no `0 <=`) gives "index out of range" at `c[x]` and "this loop
  invariant could not be proved on entry": at `x = -1` it claims `c[-1]` copies. Write
  `0 <= x < v`.
- **`r :| …` in `Emit` is rejected** before verification ("non-ghost variable cannot be assigned a
  value that depends on a ghost"), so there is no `BANNED:` line.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an array whose cells are all known | `z := new nat[n](x => 0);` | R1 |
| an array holding a sequence | `b := new int[\|s\|](j requires 0 <= j < \|s\| => s[j]);` | R1 |
| from `b[..b.Length]` to `b[..]` | `assert b[..b.Length] == b[..];` | R2 |
| count the values of an array | `z[b[i]] := z[b[i]] + 1;` with `invariant forall x :: 0 <= x < k ==> z[x] == Tally(…, x)` | W1 |
| unfold a last-element count on a prefix | `assert a[..i + 1][..i] == a[..i];` (a first-element count on a suffix: no step) | M020 R3, W1 |
| how many times `x` occurs in `s` | `multiset(s)[x]` (a `nat`, `0` if absent) | R3 |
| fix the count of every value | `invariant forall x :: multiset(t)[x] == if C(x) then e else 0` (`C` bounds `x` on both sides) | R3 |
| append copies, keeping the order | invariants: order, bound on every element, multiplicity | W2 |
| a loop whose body is one call | invariants that give the call's `requires` at every pass | W3 |
| a loop from `n - 1` down to `0` | `for v := n downto 0` (invariants about the head value `v`) | W1, W3 |
| a recursive count equals `multiset` | lemma: recursive call on the shorter sequence + `assert s == [s[0]] + s[1..];` | R4 |
| a lemma's fact at every value | `forall x \| R(x) { L(x); }` | R5 |
| two multisets are equal | `assert multiset(s) == multiset(t);` (proved count by count) | R6 |
| equal lengths from equal multisets | then `assert \|multiset(s)\| == \|multiset(t)\|;` (array slice: not needed) | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
