# M040 · All distinct: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u8`/`u64`/`usize`, `Vec` and its view `v@`, loop isolation (a loop sees only its invariant, M037),
an early `return` from inside a loop (M030), and `return false` against an
`ensures b <==> (forall …)` (M032; R4 recaps it). **New here:** nested loops and what the inner
loop sees, the "row so far" invariant, and the two-index "rows done" invariant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M040` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | an invariant that supplies the missing fact (R3) |
| precondition not satisfied, on `v[i]` (`failed precondition` in `std_specs/vec.rs`) | the index is not known to be below `v.len()` | restate `n == v.len()` (or `i < v.len()`) in the loop's invariant (R1) |
| note: recommendation not met (pointing at `std_specs/vec.rs`), on a `v[k]` inside an invariant or `forall` | a spec index `v[k]` is not known to be in bounds; a warning, not an error: only the `verification results:: N verified, M errors` line counts | as for the precondition row: restate `n == v.len()` in the loop's invariant (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for the next index | a stronger invariant of the inner loop (R2), or an early `return` on the bad path (R4) |
| invariant not satisfied before loop | the invariant is false where the loop starts | the enclosing loop must know it: add it to the outer invariant too |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `all_distinct`

Statement: return `true` exactly when no two positions `i < j` of `v` hold the same value.
Quadratic nested loops are fine.

In R2, R3 and the Cheatsheet, `rel(x, y)` stands for the relation each pair must satisfy: the guide
uses `rel(x, y) = x <= y`; the exercise needs another one.

### The inner loop

**R1 · a nested `for j in (i + 1)..n`** changes the **context** inside the inner loop. Like every
loop it is isolated: it does not see the outer loop's invariant, so `n == v.len()` must be restated
before `v[i]` and `v[j]` can be read. It does see its own range, `i + 1 <= j < n`, which gives `i < j`
and so `i < n` with no invariant. Placeholders: `v: &Vec<u8>`, `n = v.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `n == v.len(),` | ✗ precondition `if v[i] < v[j] {` |
| probe `assert(i < j && j < n);` | ✓ known |

### One row

**R2 · the row invariant `forall|q: int| i < q < j ==> rel(v[i], v[q])`** changes the **goal list**
of a loop over `j` from `i + 1`: "the part of row `i` scanned so far is right". It holds at
`j = i + 1` (an empty range), one pass adds `q = j`, and at the end of the loop it covers the whole
row. Placeholders: a fixed `i < v.len()`, `rel(x, y) = x <= y`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|q: int\| i < q < j ==> v[i as int] <= v[q],` | ✗ postcondition `b ==> forall\|q: int\| i < q < v.len() ==> v[i as int] <= v[q]` |
| probe `assert(forall\|q: int\| i < q < v.len() ==> v[i as int] <= v[q]);` | ✓ known |

### All rows

**R3 · the two-index invariant `forall|p: int, q: int| 0 <= p < i && p < q < v.len() ==> rel(v[p], v[q])`**
changes the **goal list** of the outer loop: "every pair whose smaller index is below `i` is
right" (rows `0 .. i-1` done). Inside the inner loop it is not known (isolation). After the inner
loop it is known again, since the inner loop modifies neither `v` nor `i`, and row `i` is known
from R2's invariant at `j = v.len()`: together they give the invariant for `i + 1`. At
`i = v.len()` it covers every pair `p < q`. Placeholders: `rel(x, y) = x <= y`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|p: int, q: int\| 0 <= p < i && p < q < v.len() ==> v[p] <= v[q],` | ✗ postcondition `b ==> forall\|p: int, q: int\| 0 <= p < q < v.len() ==> v[p] <= v[q]` |
| probe `assert(forall\|p: int, q: int\| 0 <= p < i && p < q < v.len() ==> v[p] <= v[q]);` | ✗ unknown |
| probe `assert(forall\|p: int, q: int\| 0 <= p <= i && p < q < v.len() ==> v[p] <= v[q]);` | ✓ known |

### Returning the counterexample

**R4 · `return false;` against `ensures b <==> (forall|k| …)`** changes the **goal list**: on that
path the loop ends, and the postcondition becomes "the `forall` is false", proved right there from
what is known. That needs a counterexample, and the verifier finds it by itself when the bad entry
was just read: the test `v[i] == 0` puts the term `v[i]` in the context, and the `forall` is tried at
`k = i`. Placeholders: `v: &Vec<u8>`, the property `v[k] != 0`.

| Experiment | Verifier |
|---|---|
| off R4 `return false;` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] != 0` |
| probe `assert(!(forall\|k: int\| 0 <= k < v.len() ==> v[k] != 0));` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** do two Vecs `a` and `b` share no value? Every pair `(p, q)` with `p` in
`a` and `q` in `b` is checked: a full rectangle, so the inner loop runs over all of `b`
(`0..b.len()`). Outer invariant: the rows below `i` are done (R3). Inner invariant: `i < a.len()`
restated (R1), and row `i` so far (R2). On a match, `return false` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `forall\|p: int, q: int\| 0 <= p < i && 0 <= q < b.len() ==> a[p] != b[q],` | ✗ postcondition `r <==> (forall\|p: int, q: int\| 0 <= p < a.len() && 0 <= q < b.len() ==> a[p] != b[q])` · ✘ `!(old(a).view().index(p) == old(b).view().index(q))` |
| off W1 `i < a.len(),` | ✗ precondition `if a[i] == b[j] {` · ✗ postcondition `r <==> (forall\|p: int, q: int\| 0 <= p < a.len() && 0 <= q < b.len() ==> a[p] != b[q])` |
| off W1 `forall\|q: int\| 0 <= q < j ==> a[i as int] != b[q],` | ✗ invariant maintained `forall\|p: int, q: int\| 0 <= p < i && 0 <= q < b.len() ==> a[p] != b[q],` |
| off W1 `return false;` | ✗ invariant maintained `forall\|q: int\| 0 <= q < j ==> a[i as int] != b[q],` |

Unlike the triangle `(i + 1)..n` of R1, the rectangle's range `0..b.len()` says nothing about `i`,
so `i < a.len()` must be restated; without it `a[i]` may be out of bounds, and on the
`return false` path the pair `(i, j)` is not known to be a pair of positions, so the
counterexample is lost too. The exercise is the triangle: each pair once, `p < q`.

## Traps

- **The inner loop sees nothing of the outer one** (R1). `n == v.len()` must be in its invariant, or
  `v[i]` and `v[j]` are "precondition not satisfied".
- **A copy of the rows-done fact in the inner invariant is not needed.** It is used only after the
  inner loop, and facts about variables the inner loop does not modify survive it (R3). Copying it
  is harmless.
- **The row invariant starts at `i < q`, not `0 <= q`.** The inner loop starts at `j = i + 1`, so
  row `i` covers only the larger indices; the smaller ones are rows already done.
- **`v[i as int]` in spec code.** `i` is a `usize`; spec indexing takes an `int`, and `i < q` with
  `q: int` widens `i` by itself.
- **`return false` needs no extra proof** (R4): the test `v[i] == v[j]` already names the pair, and
  the verifier tries the `forall` of the postcondition at it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| every pair `p < q` once | `for i in 0..n { for j in (i + 1)..n { … } }` | R1 |
| `v[i]`, `v[j]` in bounds in the inner loop | inner `invariant n == v.len()` | R1 |
| "row `i` scanned so far is right" | `invariant forall\|q: int\| i < q < j ==> rel(v[i as int], v[q])` | R2 |
| "every pair with smaller index below `i` is right" | `invariant forall\|p: int, q: int\| 0 <= p < i && p < q < n ==> rel(v[p], v[q])` (`n == v.len()`) | R3 |
| `false` for `b <==> (forall …)` at a counterexample | `if !rel(v[i], v[j]) { return false; }` (the test, in exec code) | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
