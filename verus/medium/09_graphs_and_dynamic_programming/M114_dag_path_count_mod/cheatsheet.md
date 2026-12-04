# M114 · Count paths in a DAG, bottom-up: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `spec fn`, recursive spec fns with `decreases`, loop
isolation, a `Vec<Vec<usize>>` with its views `g[u][k]` and `g.deep_view()` (M109). **New here:**
`vec![x; n]` and `set`; a countdown `while` loop that fills a table from the top; loop isolation of
an inner loop; the bridge assert from an exec read to a deep-view trigger; reducing mod a prime
after every addition; a pair of mutually recursive spec fns as the frozen recurrence.

**The graph conventions of this topic** (every graph problem in `09` uses them): the vertices are
`0..n-1` with `n = g.len()`; `g[u]` is the list of `u`'s out-neighbours (adjacency lists), with
repeats (multi-edges) allowed. The spec looks at `g` through `g.deep_view()`, a `Seq<Seq<usize>>`.
`forward(g)` says every edge goes from a smaller vertex to a larger one: `u < g[u][k] < g.len()`,
with trigger `g[u][k]`. So a forward graph has no cycle, and `0, 1, …, n-1` is a topological order.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M114` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that supplies the missing fact (R2) |
| invariant not satisfied before loop | the invariant is false at the start, or nothing known there proves it; for an inner loop, often an outer fact that was not restated | restate the fact in the loop before (R3), or fix the start values |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a missing invariant the body relies on (R3), or a step in the body |
| precondition not satisfied, at `t[x][k]`, `w[v]` or `w.set(u, …)` | the index may be past the end | restate the bound in the inner loop (R3), bridge the read (R4), keep `i <= n` (R2) |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64`'s range: one operand has no known bound | reduce mod P after every addition and keep both operands `< P` (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `e as u64`
as `clip(u64, e)`, and an operand it already computed as `tmp%`.

---

## Part 1 · `count_paths`

Statement: given a forward graph `g` and a target vertex `t < g.len()`, return the table `c` with
`c.len() == g.len()` and `c[u] == npaths(g.deep_view(), t, u)` for every vertex `u`. The recurrence
is frozen as two spec fns that call each other:

- `npaths(g, t, u)` is `1` when `u == t`, and otherwise `nsum(g, t, u, g[u].len())`;
- `nsum(g, t, u, k)` is `(nsum(g, t, u, k - 1) + npaths(g, t, v)) % modulus()` with
  `v = g[u][k - 1]`, and `0` for `k == 0`. It adds `npaths` over the first `k` entries of row `u`,
  so a multi-edge counts once per copy. `modulus()` is `P = 1_000_000_007`.

`npaths(g, t, u)` is the number of walks from `u` to `t`, modulo `P`; the spec states only the
recurrence. The guard `u < v < g.len()` inside `nsum` and the out-of-range branch of `npaths` are
there so the `decreases` measure `g.len() - u, …` is valid for every input; under `forward` the guard
is always true. Because every edge goes up, `npaths(u)` depends only on larger vertices: fill `c`
from the last vertex down (R2, W1), and each row is a fold over `g[u]` (W2).

How one row step is proved, with no lemma: the invariant `acc == nsum(…, k)` at `k + 1` mentions
`nsum(…, k + 1)`, which the verifier unfolds one level into `nsum(…, k)` (the old `acc`) and
`npaths(…, v)`. The entries invariant at `x = v`, triggered by the read `c[v]`, says
`c[v] == npaths(…, v)`, and `forward` (fired by the bridge, R4) makes the guard true. The bounds
`acc < P` and `c[v] < P` also come for free: `nsum`'s body ends in `% modulus()`, and `npaths` is
`1`, `0` or a value of `nsum`.

### The table

**R1 · `vec![x; n]` and `w.set(i, x)`** change the **context**: `vec![0; n]` has length `n` and
every entry `0`. After `set`, `w@` is the old `w@` with entry `i` replaced by `x`; it needs
`i < w.len()`. The length and every other entry are unchanged, and the verifier knows that by
itself. Placeholders: `n: usize` with `n > 2`, the table `w: Vec<u64>`.

| Experiment | Verifier |
|---|---|
| off R1 `w.set(2, 7);` | ✗ postcondition `w[2] == 7` · ✘ `w.view().index(2) == 7` |
| probe `assert(w[1] == 0);` | ✓ known |

### Filling from the top

**R2 · a countdown loop** `while i > 0 invariant … decreases i { let u = i - 1; …; i = u; }`
changes the **goal list**. Its invariant says the **suffix** is done,
`forall|x: int| i <= x < n ==> #[trigger] w[x] == F(x)`: empty at `i = n`, everything at `i = 0`
(after the loop `!(i > 0)` is known, so `i == 0`). `i <= n` keeps `u = i - 1` an index of `w`.
`decreases i` is required on a `while` ("loop must have a decreases clause" without it). Placeholders:
`n: usize`, `w: Vec<u64>`, the rule `F(x) = x`.

| Experiment | Verifier |
|---|---|
| off R2 `i <= n,` | ✗ precondition `w.set(u, u as u64);` |
| off R2 `forall\|x: int\| i <= x < n ==> #[trigger] w[x] == x,` | ✗ postcondition `forall\|x: int\| 0 <= x < n ==> #[trigger] w[x] == x` · ✘ `w.view().index(x) == x` |
| probe `assert(i == 0);` | ✓ known |

In the exercise the order matters: an edge `u -> v` has `v > u`, so when row `u` is filled every
`c[v]` it reads is already in the done suffix.

### The row loop inside

**R3 · loop isolation of an inner loop** changes the **context**: the inner loop's body knows only
the inner invariant and its own range. Nothing the outer body knew survives: not the outer guard,
not the outer invariant, not the function's `requires`. Whatever the inner body needs is restated in
the inner invariant. After the inner loop, facts about variables it does not change (`z <= x`) are
known again. Placeholders: the table `t: Vec<Vec<u32>>`, a row index `x`, a counter `z`.

| Experiment | Verifier |
|---|---|
| off R3 `x < t.len(),` | ✗ precondition `if t[x][k] == 0 {` |
| probe `assert(z <= x);` | ✗ unknown |

In the exercise the row loop restates four facts: `forward`, `u < g.len()`, `c.len() == g.len()`
and "every entry above `u` is final" (with `u < x` in place of the outer loop's `i <= x`).

### Reading an entry of a row

**R4 · the bridge assert** `assert(t.deep_view()[x as int][k as int] == v);` after
`let v = t[x][k];` changes the **context**. The exec read gives the plain-view fact
`t@[x]@[k] == v`, which matches no trigger of a fact about `t.deep_view()`. The bridge writes the
deep-view term `t.deep_view()[x][k]`, the trigger of `below(t.deep_view(), …)` (and of `forward` in
the exercise), so the fact about `v` becomes known. Placeholders: `t: &Vec<Vec<usize>>` with
`below(t.deep_view(), w.len())`, `w: &Vec<u64>`.

| Experiment | Verifier |
|---|---|
| probe `assert(t[x as int][k as int] == v);` | ✓ known |
| off R4 `assert(t.deep_view()[x as int][k as int] == v);` | ✗ precondition `w[v]` |

The probe verifies, yet without R4 the read `w[v]` fails: the plain-view fact was known all along
and fires nothing.

### Arithmetic mod P

**R5 · reduce after every addition**, `acc = (acc + w[i]) % 1_000_000_007;`, changes the **goal**:
the overflow goal of `acc + w[i]` holds once both operands are below `P`, since `2P` is far below
`2^64`. Exec `%` by a literal gives the new `acc < P` by itself. Here the bound on `acc` is an
invariant; in W1, W2 and the exercise it comes from a spec fn whose body ends in `% P`.
Placeholders: `w: &Vec<u64>` with every entry `< P`.

| Experiment | Verifier |
|---|---|
| off R5 `acc < 1_000_000_007,` | ✗ overflow `acc = (acc + w[i]) % 1_000_000_007;` · ✗ postcondition `acc < 1_000_000_007` · ✘ `tmp% + tmp% < 18446744073709551616` |
| probe `assert(acc + w[i as int] < 2 * 1_000_000_007);` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R5:** the table of suffix sums `w[x] == suf(s, x)` mod `P`, filled from the end.
`w` has one extra entry `w[s.len()] == 0`, so the `w[u + 1]` the body reads is always final. The
bound `w[u + 1] < P` needs no invariant: it comes from `w[u + 1] == suf(s@, u + 1)`, whose body ends
in `% 1_000_000_007`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|x: int\| i <= x <= s.len() ==> #[trigger] w[x] == suf(s@, x),` | ✗ overflow `w.set(u, (w[u + 1] + s[u] as u64) % 1_000_000_007);` · ✗ postcondition `forall\|x: int\| 0 <= x <= s.len() ==> #[trigger] w[x] == suf(s@, x)` · ✘ `tmp% + clip(u64, tmp%) < 18446744073709551616` |
| probe `assert(w[u + 1] < 1_000_000_007);` | ✓ known |

**W2 · R3 + R4 + R5:** fold row `x` of `t` into `acc == rowtot(t, w, x, k)`, the sum mod `P` of
`w[v]` over the first `k` entries `v` of the row. Invariants: the three `requires` restated (R3) and
the running total. Body: read `v`, bridge it (R4), add `w[v]` and reduce (R5).

| Experiment | Verifier |
|---|---|
| off W2 `below(t.deep_view(), w.len() as int),` | ✗ precondition `acc = (acc + w[v]) % 1_000_000_007;` · ✗ overflow `acc = (acc + w[v]) % 1_000_000_007;` |
| off W2 `forall\|j: int\| 0 <= j < w.len() ==> #[trigger] w[j] < 1_000_000_007,` | ✗ overflow `acc = (acc + w[v]) % 1_000_000_007;` · ✘ `tmp% + tmp% < 18446744073709551616` |
| off W2 `x < t.len(),` | ✗ precondition `let v = t[x][k];` · ✗ assertion `assert(t.deep_view()[x as int][k as int] == v);` |
| off W2 `acc == rowtot(t.deep_view(), w@, x as int, k as int),` | ✗ overflow `acc = (acc + w[v]) % 1_000_000_007;` · ✗ postcondition `acc == rowtot(t.deep_view(), w@, x as int, t[x as int].len() as int)` · ✘ `tmp% + tmp% < 18446744073709551616` |
| off W2 `assert(t.deep_view()[x as int][k as int] == v);` | ✗ precondition `acc = (acc + w[v]) % 1_000_000_007;` · ✗ overflow `acc = (acc + w[v]) % 1_000_000_007;` |
| probe `assert(acc < 1_000_000_007);` | ✓ known |

The exercise puts W2 inside W1: the outer countdown fills `c[u]`, and for `u != t` the value is
W2's fold over `g[u]`, where `c` plays the role of `w`. The entries invariant replaces W2's
"every `w[j] < P`": it gives both `c[v] == npaths(…, v)` and `c[v] < P`, since `npaths` is `1`, `0` or a value of
`nsum`, whose body ends in `% P`.

## Traps

- **The inner loop forgets the outer loop** (R3). The row loop needs `forward`, `u < g.len()`,
  `c.len() == g.len()` and the entries above `u`, all restated. Missing ones show up as
  "precondition not satisfied" on a read, as the `acc` invariant "not satisfied at end of loop
  body", or (a missing `u < g.len()`) as "assertion failed" on the bridge assert of R4.
- **An exec read does not fire `forward`** (R4). After `let v = g[u][k];`, write
  `assert(g.deep_view()[u as int][k as int] == v);`. Asserting `g[u as int][k as int] == v` verifies
  but fires nothing.
- **Fill order.** A loop over `u` upward reads `c[v]` for `v > u` before it is written. Count down.
- **`npaths(t)` is `1`** even when `t` has out-edges (in a forward graph no walk leaves `t` and
  comes back). The `u == t` branch must not fold the row.
- **Reduce after every addition**, as `nsum` does. Summing first and reducing at the end can
  overflow, and it matches the spec only through a modular-arithmetic lemma.
- **Casts in spec calls.** `nsum` takes `int`s: write `nsum(g.deep_view(), t as int, u as int, k as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a table of `n` zeros, then one entry | `let mut c: Vec<u64> = vec![0; n]; c.set(u, x);` | R1 |
| fill a table from the top | `let mut i = n; while i > 0 invariant i <= n, … decreases i { let u = i - 1; …; i = u; }` | R2 |
| "every entry from `i` up is done" | `forall\|x: int\| i <= x < n ==> #[trigger] c[x] == F(x)` | R2 |
| a fact the inner loop's body needs | restate it in the inner invariant | R3 |
| fire a deep-view fact on an exec read | `let v = g[u][k]; assert(g.deep_view()[u as int][k as int] == v);` | R4 |
| a running total mod P in `u64` | `acc = (acc + x) % 1_000_000_007;` with `acc < P` and `x < P` known | R5 |
| a bound from a spec fn ending in `% P` | the equality `acc == f(…)` alone gives `acc < P` | W1, W2 |
| fold one row into a spec sum | `invariant acc == nsum(…, k as int)`; it unfolds one level by itself | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
