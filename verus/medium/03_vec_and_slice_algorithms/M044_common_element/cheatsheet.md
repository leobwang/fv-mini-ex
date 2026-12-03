# M044 · Common element of sorted Vecs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants,
`u64`/`usize`, `Vec` and its view `v@`, `spec fn`, `forall`/`exists`. **New here:** a `while` loop
over two indices with a summed `decreases`, loop isolation for a predicate on an input, an invariant
over pairs of indices (an L-shaped region), witnesses for an `exists` over two indices.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M044` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | an invariant (R3) or an `assert` that supplies the missing fact or witness (R4) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | restate the `requires` the step relies on (R2), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = j = 0` |
| loop must have a decreases clause | a `while` loop has no termination measure; reported before any verification | `decreases (n - i) + (m - j)` (R1) |
| decreases not satisfied at end of loop | a pass does not make the measure smaller, or lets it go below 0 | a measure every pass shrinks: with two indices, their summed distances (R1) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a fact in the invariant that bounds it (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function, and `tmp%` stands for a subterm it named.

---

## Part 1 · `has_common`

Statement: given two Vecs `a`, `b` of `u64`, each sorted in non-decreasing order, return `true`
exactly when some `a[i]` equals some `b[j]`. GOAL asks for one linear pass with two indices.

### Two indices, one loop

**R1 · `while i < n && j < m`, `invariant i <= n, j <= m`, `decreases (n - i) + (m - j)`** change the
**goal list**. The loop stops as soon as either index runs out. Each pass moves only **one** index, so
neither `n - i` nor `m - j` shrinks on every pass, but their sum does: that sum is the measure.
After the loop the negated guard `!(i < n && j < m)` and the bounds give `i == n || j == m`.
Placeholders: `n m: usize`, the indices `i j: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `i <= n, j <= m,` | ✗ postcondition `r.0 == n \|\| r.1 == m` |
| off R1 `decreases (n - i) + (m - j),` | ✗ termination `while i < n && j < m` |
| probe `assert(i < n && j < m);` | ✓ known |
| probe `assert(i == n \|\| j == m);` | ✓ known |

Without `decreases` the message is "loop must have a decreases clause", reported before anything
else is verified. In the exercise the bounds `i <= a.len(), j <= b.len()` are harmless but not
needed: the solution verifies without them (the guard gives `i < a.len()` and `j < b.len()` in
every pass).

### Inputs inside the loop

**R2 · loop isolation for a predicate on an input** changes the **context** inside a loop: the
function's `requires` are **not** known there, and that includes `ascending(v@)` although `v` never
changes. Restated in the invariant, it holds trivially at the start and is known in every pass.
Here it is what makes the exec subtraction `v[last] - v[i]` safe. Placeholders: `v: &Vec<u64>`
with `requires ascending(v@)`.

| Experiment | Verifier |
|---|---|
| off R2 `ascending(v@),` | ✗ overflow `let d: u64 = v[v.len() - 1] - v[i];` |
| probe `assert(v[i as int] <= v[v.len() - 1]);` | ✓ known |

### The pairs already ruled out

**R3 · an invariant over pairs of indices, `forall|p: int, q: int| … && (p < i || q < j) ==> R(p, q)`**
changes the **goal list**. It records the pairs already ruled out: an L-shaped region of the
`a.len() × b.len()` grid, the rows above `i` together with the columns left of `j`. Moving `i`
past row `i` keeps it only when `R(i, q)` holds for **every** `q`; moving `j` past column `j` only
when `R(p, j)` holds for every `p`. When the loop stops, `i == a.len()` or `j == b.len()`, so the
region is the whole grid. Placeholders: `a b: &Vec<u64>`, the relation `R(p, q) = a[p] == 0 || b[q] == 0`
(row `i` is ruled out at once when `a[i] == 0`).

| Experiment | Verifier |
|---|---|
| off R3 `forall\|p: int, q: int\| 0 <= p < a.len() && 0 <= q < b.len() && (p < i \|\| q < j) ==> (a[p] == 0 \|\| b[q] == 0),` | ✗ postcondition `all <==> forall\|p: int, q: int\| 0 <= p < a.len() && 0 <= q < b.len() ==> a[p] == 0 \|\| b[q] == 0` · ✘ `old(b).view().index(q) == 0` |
| probe `assert(forall\|q: int\| 0 <= q < b.len() ==> a[i as int] == 0 \|\| b[q] == 0);` | ✓ known |

The probe sits in the branch `a[i] == 0`: there the whole row `i` is ruled out, which is what moving
`i` needs.

### Witnesses for `exists`

**R4 · witnesses for `exists|x: int, y: int| P(x, y)`** change the **context**. An `exists` goal is
proved by values of `x` and `y` that make `P` true, and the verifier only tries terms it has seen
(the `s[..]` and `t[..]` already in the context). When the right ones never occur, an `assert` that
mentions them brings them in: `s[k] == t[k]` adds `s[k]` and `t[k]`, and `(k, k)` is the witness.
In exec code, `return true` right after `if a[i] == b[j]` has its witnesses at hand: the test
mentioned `a[i]` and `b[j]`. Placeholders: `s t: Seq<u64>`, `k: int` with `s[x] == t[x]` for every
common index.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s[k] == t[k]);` | ✗ postcondition `exists\|x: int, y: int\| 0 <= x < s.len() && 0 <= y < t.len() && s[x] == t[y]` |

### Worked combination

**W1 · R2 + R3:** is every element of `a` at most every element of `b`, with `b` ascending? `b[0]`
is the smallest element of `b`, so `a[i] <= b[0]` rules out the whole row `i` at once:
`a[i] <= b[0] <= b[q]`, using `ascending(b@)` restated in the invariant (R2). The invariant is a
region of pairs (R3) that grows by one row per pass; when `a[i] > b[0]`, the pair `(i, 0)` is the
counterexample, and the test mentioned both terms.

| Experiment | Verifier |
|---|---|
| off W1 `ascending(b@),` | ✗ invariant maintained `forall\|p: int, q: int\| 0 <= p < i && 0 <= q < b.len() ==> a[p] <= b[q]` |
| off W1 `forall\|p: int, q: int\| 0 <= p < i && 0 <= q < b.len() ==> a[p] <= b[q],` | ✗ postcondition `below <==> forall\|p: int, q: int\| 0 <= p < a.len() && 0 <= q < b.len() ==> a[p] <= b[q]` · ✘ `old(a).view().index(p) <= old(b).view().index(q)` |
| probe `assert(a[i as int] <= b[0]);` | ✗ unknown |
| probe `assert(forall\|q: int\| 0 <= q < b.len() ==> a[i as int] <= b[q]);` | ✓ known |

The first probe sits before the test, the second after it: the `if` with its early `return` is what
puts `a[i] <= b[0]` in the context.

The exercise grows W1's region in two directions: a row when `a[i] < b[j]` (by `sorted(b@)`), a
column when `a[i] > b[j]` (by `sorted(a@)`), inside R1's two-index loop.

## Traps

- **`requires` are forgotten inside loops** (R2), even `sorted(a@)` and `sorted(b@)` about inputs
  that never change. Restate both in the invariant: advancing `i` needs `sorted(b@)`, advancing `j`
  needs `sorted(a@)`.
- **A `while` loop needs `decreases`.** With two indices that move one at a time, use the sum
  `a.len() - i + b.len() - j` (R1); neither distance alone shrinks on every pass.
- **The region is `p < i || q < j`, an `||`.** With `&&` it would only cover the pairs where both
  indices are behind, and after the loop (only one index at its end) it would not be every pair.
- **Advance the side with the smaller value.** If `a[i] < b[j]`, then `a[i]` is below every `b[q]`
  with `q >= j`, so row `i` holds no match; advancing `j` instead could skip a match.
- **A quadratic scan also meets the spec**, but GOAL asks for one linear pass with two indices.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over two indices that stops when either runs out | `while i < a.len() && j < b.len() invariant … decreases …` | R1 |
| termination when each pass moves one of two indices | `decreases a.len() - i + b.len() - j` | R1 |
| a `requires` fact about an input inside the loop | restate it in the invariant: `sorted(a@), sorted(b@)` | R2 |
| "every pair behind i or behind j is ruled out" | `invariant forall\|p: int, q: int\| … && (p < i \|\| q < j) ==> …` | R3 |
| prove `exists\|x, y\| P(x, y)` | make the witness terms appear: an `if` test on them, or `assert(P(x0, y0));` | R4 |
| rule out a whole row with one comparison | compare with the smallest remaining element of the sorted side | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
