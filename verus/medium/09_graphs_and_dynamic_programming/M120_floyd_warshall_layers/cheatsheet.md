# M120 · All-pairs shortest paths (Floyd-Warshall): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, recursive spec fns; loop
isolation and "every entry pushed so far is right" (M037); nested views `t[x][k]` and
`t.deep_view()` (M109); `#[verifier::loop_isolation(false)]` (M010, recalled in R1 for loops
that only read a table). **New here:** `clone` of a `Vec<Vec<u64>>`; which term a row-length
fact must be triggered on; a round loop that rebuilds a whole matrix and replaces it (`d = nd;`);
`saturating_add` as the INF-aware addition.

**The INF convention of this topic:** `u64::MAX` (INF) means "no edge / no walk". The frozen
`plus_inf(a, b)` is INF when `a` or `b` is INF or when `a + b` reaches INF, and `a + b` otherwise.
That is exactly what exec `a.saturating_add(b)` returns, so exec code never computes `INF + w`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M120` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that supplies the missing fact (W1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for the next pass | an invariant of the inner loop that describes what it built (R4, W1) |
| precondition not satisfied, at a read `d[u]`, `d[u][k]` or `t[i][j]` (`note: failed precondition`) | the row index is not known to be below the table's length, or the column index below the row's length. There is no ✘ tree: `--expand-errors` prints the failed clause alone under `note: diagnostics via expansion`, e.g. `u < d.view().len()` (row index) or `k < tmp%.view().len()`, where `tmp%` is Verus's name for the row `d[u]` being indexed (column index) | `loop_isolation(false)` so the inner loop sees the table's length and row lengths (R1), and a row-length fact triggered on `t[x]@` (R3) |
| possible arithmetic underflow/overflow, on `d[u][k] + d[k][v]` | an entry may be INF (or the sum may pass `u64::MAX`) | `saturating_add` (R5) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met, on a spec read `d[x][y]` | printed next to real errors, not an error itself: a spec index Verus could not show in bounds at that point (a spec read out of bounds is still a value) | nothing; only the `verification results:: N verified, M errors` line counts |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `t[x][y]` as
`t.view().index(x).view().index(y)`; `old(t)` is `t` at the start of the function.

---

## Part 1 · `floyd_warshall`

Statement: `d0` is an `n x n` matrix (`n = d0.len()`, every row of length `n`): `d0[u][v]` is the
weight of the edge `u -> v`, INF for "no edge". `fw(d0, k, u, v)` is the Floyd-Warshall
recurrence: round 0 is `d0[u][v]`; round `k` is `min2` (the smaller) of round `k - 1`'s `u -> v`
and `plus_inf` of round `k - 1`'s `u -> k-1` and `k-1 -> v`. In words, round `k` is the weight of
a lightest walk from `u` to `v` **with at least one edge** whose inner vertices are all below `k`,
capped at INF: a walk whose weight reaches `u64::MAX` is reported as INF, like no walk (the spec
does not state this; the recurrence is the specification). Round 0 is the one-edge walk, so the
empty walk (weight 0) never counts: on one vertex with no edge, `fw(d0, 1, 0, 0)` is INF, and with
a self-loop of weight 5 it is 5. Only when every `d0[u][u] == 0` (the textbook setup) is
`fw(d0, n, u, v)` the usual shortest-path distance. Return `d` with `n` rows of length `n` and
`d[u][v] == fw(d0.deep_view(), n, u, v)`. Each round reads only the previous round, so it is
computed into a fresh matrix.

### Loops that only read a table

**R1 · `#[verifier::loop_isolation(false)]` above a fn** changes the **context** inside its
loops: a loop also sees every fact that held before it about the variables it does not modify.
By default (loop isolation) the inner loop of `for i … { for j … { t[i][j] } }` knows neither the
`requires` on `t`'s rows nor the outer loop's `i < t.len()`, and every fact would have to be
restated in its invariant. In the exercise the `u` and `v` loops only read `d`, so they see the
round loop's invariants about `d` as they are. The attribute goes above the fn, outside the spec
region. Placeholders: `t: &Vec<Vec<u64>>` whose rows all have length `m`.

| Experiment | Verifier |
|---|---|
| off R1 `#[verifier::loop_isolation(false)]` | ✗ precondition `if t[i][j] == 0 {` |
| probe `assert(i < t.len());` | ✓ known |

### Round 0 is a copy

**R2 · `t.clone()` on a `Vec<Vec<u64>>`** changes the **context**: the copy `t2` has the same
`deep_view` and the same entries `t2[x][y] == t[x][y]`, so a fact stated on `t.deep_view()` (like
`fw(d0.deep_view(), 0, x, y)`, which is `d0.deep_view()[x][y]`) is a fact about the copy's
entries. Its rows are new `Vec`s, though: `t2@ == t@`, an equality between two sequences of
`Vec`s, is not known. On a `Vec<u64>` (R4's `s.clone()`) the copy's view equals the original's.
Placeholders: `t: &Vec<Vec<u64>>`.

| Experiment | Verifier |
|---|---|
| probe `assert(t2@ == t@);` | ✗ unknown |
| probe `assert(forall\|x: int, y: int\| 0 <= x < t.len() && 0 <= y < t[x]@.len() ==> #[trigger] t2[x][y] == t[x][y]);` | ✓ known |

### Row lengths and their trigger

**R3 · a row-length fact `forall|x| … ==> #[trigger] t[x].len() == m`** changes the **context**
only where its trigger appears. An exec read `t[r][c]` needs `c < t[r]@.len()`, and the term it
produces is the row `t[r]@`, not `t[r].len()` (which Verus writes `spec_vec_len(t[r])`). So the
fact, true as it is, never fires at the read. Asserting the trigger term at `r` fires it. Better,
write the fact with the trigger on the row: `forall|x: int| 0 <= x < n ==> #[trigger] d[x]@.len() == n`
fires at every read `d[u][…]` by itself. The exercise's invariants are written that way.
Placeholders: `t: &Vec<Vec<u64>>`, `r < t.len()`, `c < m`.

| Experiment | Verifier |
|---|---|
| probe `assert(t[r as int]@.len() == m);` | ✗ unknown |
| off R3 `assert(t[r as int].len() == m);` | ✗ precondition `t[r][c]` |

### One round into a fresh Vec

**R4 · a round loop that rebuilds a `Vec`** changes the **goal list**. The round loop keeps
"`t` is round `k`": `t[x] == lift(s@, k, x)` for every `x`. Its body fills a fresh `nt` with round
`k + 1`, read from `t`, and ends with `t = nt;`. After that assignment `t`'s facts are `nt`'s, so
the inner loop's invariant at its exit is the round invariant at `k + 1`. The inner invariant says
so: `nt.len() == i` and `nt[y] == lift(s@, k + 1, y)` for `y < i`. `lift` at round `k + 1`
unfolds one level by itself (a recursive spec fn mentioned in an invariant, recursing on the
integer `k`), so the body needs no assert. Placeholders: `lift(s, k, x)`: round 0 is `s[x]`;
round `k` raises entry `x` to entry `k - 1` of round `k - 1` when that is larger.

| Experiment | Verifier |
|---|---|
| probe `assert(t@ == s@);` | ✓ known |
| off R4 `forall\|y: int\| 0 <= y < i ==> #[trigger] nt[y] == lift(s@, k + 1, y),` | ✗ invariant maintained `forall\|x: int\| 0 <= x < n ==> #[trigger] t[x] == lift(s@, k as int, x)` |
| probe `assert(nt[i as int] == lift(s@, k + 1, i as int));` | ✓ known |
| probe `assert(forall\|x: int\| 0 <= x < n ==> #[trigger] t[x] == lift(s@, k + 1, x));` | ✓ known |

### Adding distances that may be INF

**R5 · `a.saturating_add(b)`** changes the **goal list**: unlike exec `a + b` on `u64`, it adds no
overflow goal, and afterwards its result is known to be `a + b` when that is below `2^64` and
`u64::MAX` otherwise. So `u64::MAX` absorbs: anything plus INF is INF, which is what `plus_inf`
says. Placeholders: `capped(p, q)`: `p + q`, or `u64::MAX` when the sum reaches it.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = a + b;` | ✗ overflow `let bad: u64 = a + b;` · ✘ `a + b < 18446744073709551616` |
| probe `assert(b == u64::MAX ==> r == u64::MAX);` | ✓ known |

### Worked combination

**W1 · R1 + R3 + R4 + R5:** one fresh table `nt` from `t`, built row by row, where `nt[x][y]` is
`t[x][y]` plus `t[0][y]`, capped (`bump`). The row loop (`for i in 0..n`) keeps `nt.len() == i`,
the rows' lengths (trigger on the row, R3) and the entries of the rows so far. The column loop
(`for j in 0..n`) keeps `row.len() == j` and the entries so far. With `loop_isolation(false)`
both loops read `t`'s rows from the `requires`. This is the exercise's `u` and `v` loops, for one
round.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|x: int\| 0 <= x < i ==> #[trigger] nt[x]@.len() == n,` | ✗ postcondition `forall\|x: int\| 0 <= x < t.len() ==> #[trigger] nt[x]@.len() == t.len()` · ✘ `nt.view().index(x).view().len() == spec_vec_len(old(t))` |
| off W1 `forall\|x: int, y: int\| 0 <= x < i && 0 <= y < n ==> #[trigger] nt[x][y] == bump(t.deep_view(), x, y),` | ✗ postcondition `nt[x][y] == bump(t.deep_view(), x, y)` · ✘ `nt.view().index(x).view().index(y) == bump(old(t).deep_view(), x, y)` |
| off W1 `row.len() == j,` | ✗ invariant maintained `forall\|y: int\| 0 <= y < j ==> #[trigger] row[y] == bump(t.deep_view(), i as int, y)` · ✗ invariant maintained `forall\|x: int\| 0 <= x < i ==> #[trigger] nt[x]@.len() == n` |
| off W1 `forall\|y: int\| 0 <= y < j ==> #[trigger] row[y] == bump(t.deep_view(), i as int, y),` | ✗ invariant maintained `forall\|x: int, y: int\| 0 <= x < i && 0 <= y < n ==> #[trigger] nt[x][y] == bump(t.deep_view(), x, y)` |

The exercise wraps W1's two loops in R4's round loop: the round invariant on `d` (round `k`), the
`u` loop's invariants on `nd` (round `k + 1`), and `d = nd;` at the end of each round. Its reads
are `d[u][k]`, `d[k][v]` and `d[u][v]` instead of W1's `t[i][j]` and `t[0][j]`.

## Traps

- **A row-length fact triggered on `d[x].len()` does not fire at `d[u][k]`** (R3). The read needs
  `k < d[u]@.len()`. Write the invariants `#[trigger] d[x]@.len() == n` and
  `#[trigger] nd[x]@.len() == n`. In the exercise, writing both with `.len()` triggers (the form
  of the `ensures`) gives "precondition not satisfied" at `d[u][k]` and `d[k][v]`.
- **Loop isolation hides the round invariant from the inner loops.** Without
  `#[verifier::loop_isolation(false)]` (R1) the reads `d[u]` and `d[u][k]` in the `v` loop give
  "precondition not satisfied", unless `d`'s three invariants (and `k < n`, plus `u < n` in the
  `v` loop) are restated in both inner loops. The attribute goes above `fn floyd_warshall`, outside the spec region.
- **INF + w overflows.** `d[u][k] + d[k][v]` gives "possible arithmetic underflow/overflow";
  `saturating_add` (R5) is the INF-aware sum and equals `plus_inf`.
- **`d2@ == d0@` is not known after a clone of a `Vec<Vec<u64>>`** (R2): compare `deep_view`s or
  entries instead. The round-0 invariant needs only the entries, and they are known.
- **`fw(…, k + 1, …)` needs no unfolding assert:** it recurses on the integer `k`, and a mention
  unfolds it one level. (Specs that peel `drop_last` need the `=~=` step of M037; this one does not.)
- **The inner loops need their own "built so far" invariants** even with `loop_isolation(false)`:
  it makes the loops see facts about what they do not modify, never about `nd` or `row`, which they
  build.
- **Names.** `k` is the round (the pivot `k` of the textbook), `u`, `v` are the exec row and
  column indices, and `x`, `y` are the bound variables of the invariants. Never use the loop
  variable as a `forall` variable.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| inner loops see the facts about a table they only read | `#[verifier::loop_isolation(false)]` above the fn | R1 |
| round 0 = the input matrix | `let mut d: Vec<Vec<u64>> = d0.clone();` | R2 |
| row lengths that fire at exec reads | `forall\|x: int\| 0 <= x < n ==> #[trigger] d[x]@.len() == n` | R3 |
| "the table is round k" | `forall\|x: int, y: int\| 0 <= x < n && 0 <= y < n ==> #[trigger] d[x][y] == fw(d0.deep_view(), k as int, x, y)` | R4 |
| next round into a fresh matrix | `let mut nd = Vec::new(); for u … { let mut row = Vec::new(); for v … { row.push(…); } nd.push(row); } d = nd;` | R4 W1 |
| INF-aware sum of two distances | `a.saturating_add(b)` | R5 |
| the smaller of two `u64`s | `a.min(b)` or `if a < b { a } else { b }` (`std::cmp::min(a, b)` is unsupported) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
