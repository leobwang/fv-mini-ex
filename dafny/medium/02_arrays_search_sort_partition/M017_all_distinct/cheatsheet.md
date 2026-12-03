# M017 · All distinct: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
`forall`/`exists` quantifiers. **New here:** returning from inside a loop, nested loops (what an
inner loop forgets), and pair invariants (a `forall` over two indices that grows row by row).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M017` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that `return` (or at the end) does not imply that `ensures` | an invariant that supplies the missing fact; at an early `return`, check the `if` condition really is a witness |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body (and any inner loop), do not give the invariant for `i + 1` | an inner-loop invariant that carries the fact (R2), or an early `return` that cuts off the bad case (R1) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the range in the invariant (e.g. `i < q < j` vs `i <= q < j`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter ... might be uninitialized at this return point | some path ends without assigning the result | `return true;` / `return false;` on every path |

---

## Part 1 · `AllDistinct`

Statement: return `true` exactly when no two different indices hold the same value. Check the pairs
with two nested loops.

### Leaving early

**R1 · `return` inside a loop** changes the **goal list** and the **context**. At the `return`,
the postcondition must hold with what is known there: the invariants, the loop bound, and the `if`
condition that led to it. The code after the loop is not run on that path. On the path that does not
return, the rest of the body knows the `if` condition is false; that is what lets the invariant
"nothing found so far" be kept. A `return` inside an inner loop leaves both loops at once.
Placeholders: `a: array<int>`, the value `x` searched for.

| Experiment | Verifier |
|---|---|
| probe `assert exists k :: 0 <= k < a.Length && a[k] == x;` | ✓ known |
| off R1 `return true;` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] != x` |
| probe `assert a[i] != x;` | ✓ known |

The first probe sits just before `return true;`: `a[i] == x` is known there, and `i` is the witness
the verifier finds for the `exists`. Without the `return`, the body goes on with `a[i] == x`, so
the invariant cannot be extended to `i + 1`.

### Nested loops

**R2 · an inner loop** changes the **context** of the outer body. Like every loop, it forgets the
facts about the variables *it assigns*, unless its own invariants restate them. Facts about
everything else (the outer index, arrays that nothing writes) survive it unchanged, so an outer
invariant that mentions only those need not be repeated inside. After the inner loop, its invariants
hold at its end value (`j = m`). Placeholders: `n m: nat`, the counter `c`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant c == i * m + j` | ✗ invariant maintained `invariant c == i * m` |
| probe `assert i < n;` | ✓ known |
| probe `assert c == i * m;` | ✗ unknown |
| probe `assert c == i * m + m;` | ✓ known |

`i < n` survives the inner loop because the inner loop does not assign `i`. `c == i * m` (the outer
invariant) is not known inside the inner loop: the inner loop assigns `c`, so only its own invariant
says where `c` is. In the exercise the inner loop assigns only `j`, so the outer invariant survives.

### Pair invariants

**R3 · a pair invariant `forall p, q :: 0 <= p < i && … ==> P(p, q)`** changes the **goal**: it
is the "rows done" fact, one row per first index `p`. One pass of the outer loop keeps it by
finishing row `i`: the rows before `i` and row `i` together are the rows before `i + 1`. The
verifier makes that step by itself once it knows row `i`, which in a loop is the inner invariant at
its end value. Here both facts are `requires`, so row `i` can be toggled. Placeholders:
`a b: array<int>`, the row `i < a.Length`, the relation `a[p] < b[q]`.

| Experiment | Verifier |
|---|---|
| off R3 `requires forall q :: 0 <= q < b.Length ==> a[i] < b[q]` | ✗ postcondition `ensures forall p, q :: 0 <= p < i + 1 && 0 <= q < b.Length ==> a[p] < b[q]` |
| probe `assert forall p, q :: 0 <= p < a.Length && 0 <= q < b.Length ==> a[p] < b[q];` | ✗ unknown |

The probe fails: the rows after `i` are not checked yet. Only at `i = a.Length` does the pair
invariant cover every pair.

### Worked combination

**W1 · R1 + R2 + R3:** decide "every element of `a` is below every element of `b`" with two nested
loops, row by row. Outer invariant: the rows `p < i` are done (R3). Inner invariant: the part of row
`i` scanned so far is done (R2). Inner body: return `false` at the first bad pair (R1). The inner
loop assigns only `j`, so the outer invariant survives it without being repeated.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length ==> a[p] < b[q]` | ✗ postcondition `ensures r <==> forall p, q :: 0 <= p < a.Length && 0 <= q < b.Length ==> a[p] < b[q]` |
| off W1 `invariant forall q :: 0 <= q < j ==> a[i] < b[q]` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length ==> a[p] < b[q]` |
| probe `assert forall p, q :: 0 <= p < i && 0 <= q < b.Length ==> a[p] < b[q];` | ✓ known |
| off W1 `if a[i] >= b[j] { return false; }` | ✗ invariant maintained `invariant forall q :: 0 <= q < j ==> a[i] < b[q]` |
| probe `assert forall q :: 0 <= q < b.Length ==> a[i] < b[q];` | ✓ known |

The second row is R3 inside a loop: without the inner invariant, row `i` is not known after the
inner loop, so the outer invariant is not kept. The first probe (inside the inner body) shows the
outer invariant survives the inner loop. The last probe (after the inner loop) is row `i`, the fact
R3 needs.

The exercise is W1 on one array: the pairs are `(p, q)` with `p < q`, so row `i` starts just after
`i`, not at `0`.

## Traps

- **Each row starts after its own index.** Starting the inner loop at `j := i` compares `a[i]`
  with itself and returns `false` on every nonempty array: "a postcondition could not be proved on
  this return path" at `return false;`.
- **The inner invariant's range must be empty on entry.** With `j` starting at `i + 1`, the range
  is `i < q < j`. Writing `i <= q < j` claims `a[i] != a[i]`: "this loop invariant could not be
  proved on entry".
- **Repeating the outer invariant in the inner loop is not needed here** (R2). The inner loop
  assigns only `j`, so the outer facts survive. It *is* needed when the inner loop assigns
  something the outer invariant mentions (the counter `c` in R2, or an array it writes).
- **A `return` inside the inner loop leaves both loops.** No flag or `break` is needed, and the
  postcondition is checked right there (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| stop at the first witness | `if Bad(i, j) { return false; }` inside the loops | R1 |
| loop over each pair once | `for i := 0 to n { for j := i + 1 to n … { … } }` | R2 |
| an inner loop's own fact | `invariant forall q :: lo <= q < j ==> P(i, q)` on the inner loop | R2 |
| keep a fact across the inner loop | nothing, if the inner loop does not assign what it mentions; else restate it in the inner invariant | R2 |
| "every row p < i is done" | `invariant forall p, q :: 0 <= p < i && … ==> P(p, q)` on the outer loop | R3 |
| finish a row, extend the pair invariant | the inner invariant at its end value; the verifier joins it to the rows before `i` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
