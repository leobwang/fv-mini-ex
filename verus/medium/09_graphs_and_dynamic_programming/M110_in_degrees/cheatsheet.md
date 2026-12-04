# M110 · In-degree of every vertex: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push` and `vec![x; n]`, `spec fn`,
`proof fn`, recursive spec fns on `Seq`. From M109: a `Vec<Vec<usize>>`, its nested views
`g[u]@`, `g[u][k]` and `g.deep_view()`, loop isolation. **New here:** a loop inside a loop (the
inner one is isolated from the outer one too); `d.set(v, d[v] + 1)` and an invariant over every
bucket where one bucket changes per pass; the bridge assert from an exec read `g[u][k]` to
`wf(g.deep_view())`; a spec that recurses on a row index (`in_upto`) around one that recurses on a
sequence (`count`); an overflow bound with two loop counters.

**The graph conventions of this topic** (every graph problem in `09` uses them): the vertices are
`0..n-1` with `n = g.len()`; `g[u]` is the list of `u`'s out-neighbours (adjacency lists), and
repeats (multi-edges) and `u` itself (self-loops) are allowed. The spec looks at `g` through
`g.deep_view()`, a `Seq<Seq<usize>>`, and `wf(g.deep_view())` (well-formed) says every entry of
every row is a vertex: `g[u][k] < g.len()` for the `Seq` `g` it is given. Applied to
`g.deep_view()`, its trigger is therefore `g.deep_view()[u][k]`, not the exec read `g[u][k]` and not
the spec Vec index `g[u as int][k as int]` (R3).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M110` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact |
| invariant not satisfied before loop | the invariant is false at the start, or nothing known there proves it; for an inner loop, the outer loop's invariant does not mention it | restate the fact in the outer loop's invariant too (R2), or fix the start values |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for the next index | a step in the body (R4), after the inner loop (R5), or a stronger invariant (R6) |
| precondition not satisfied, at `d[v]`, `h[v]` or `g[u][k]` | the index may be past the end of the Vec | the bridge assert (R3) for `d[v]`; the restated `u < g.len()` (R2) for `g[u][k]` |
| possible arithmetic underflow/overflow, at `d[v] + 1` | nothing bounds the bucket | the bound invariant (R6), or `v` is not known to be a bucket (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `h[x]` as `h.view().index(x)`, a
parameter `v` as `old(v)` (also for by-value parameters), and an operand it already computed as
`tmp%`.

---

## Part 1 · `in_degrees`

Statement: given the adjacency lists `g` of a graph with `wf(g.deep_view())`, at most `1_000_000`
vertices and at most `1_000_000` entries per row, return `d` with `d.len() == g.len()` and
`d[v] == indeg(g.deep_view(), v)` for every vertex `v`. The in-degree counts edges with repeats:
`count(s, v)` is how often `v` occurs in the sequence `s` (it peels off the last entry, like `hits`
in the guide), `in_upto(g, u, v)` adds `count(g[x], v)` over the rows `x < u` (it recurses on the
row index, like `cells` in the guide), and `indeg(g, v) = in_upto(g, g.len(), v)`. The postcondition
is an exact `==` per vertex, so a set of neighbours without repeats, or out-degrees, fails.

### Buckets

**R1 · `vec![0u64; m]` and `h.set(v, h[v] + 1)`** change the **context**. After `vec!`, `h` has `m`
entries, all `0`. `h.set(v, e)` needs `v < h.len()`. Afterwards `h[v] == e`, the length is the same
and every other entry is unchanged, and the verifier knows that by itself. `h[v] + 1` is exec
arithmetic, so it also adds an overflow goal. Placeholders: the buckets `h: Vec<u64>`, the bucket
`v < m`.

| Experiment | Verifier |
|---|---|
| probe `assert(h[v as int] == 0);` | ✓ known |
| off R1 `h.set(v, h[v] + 1);` | ✗ postcondition `h[v as int] == 1` · ✘ `h.view().index(old(v)) == 1` |

So in the exercise a counts invariant `forall|x| … d[x] == …` needs work only for the bucket `v`
that changed; `d.len() == g.len()` survives every `set`.

### A loop inside a loop

**R2 · loop isolation, nested** changes the **context** inside the inner loop: it sees neither the
function's `requires`, nor the outer loop's invariant, nor the outer index's range `r < t.len()`.
Whatever the inner loop needs is restated in **its** invariant, and to hold before the inner loop
it must also be known there, so a `requires` fact is restated in both loops. Placeholders: the
table `t: &Vec<Vec<u32>>` with `requires t.len() <= 1000`, the row `r`, the position `k`.

| Experiment | Verifier |
|---|---|
| off R2 `r < t.len(),` | ✗ precondition `t[r][k]` |
| probe `assert(t.len() <= 1000);` | ✗ unknown |

The probe sits in the inner loop: `t.len() <= 1000` is a `requires` and an outer invariant, yet the
inner loop does not know it.

### Reading an entry of a row

**R3 · `assert(t.deep_view()[r as int][k as int] == v);`** after the exec read `let v = t[r][k];`
changes the **context**. The read gives a fact about `t@[r]@[k]`. A `requires` on
`t.deep_view()` (here `fits`, in the exercise `wf`) is a `forall` whose trigger, on that argument,
is `t.deep_view()[x][k]`. Neither the read's term nor the spec Vec index `t[r as int][k as int]`
instantiates it (second probe). The assert mentions the `deep_view` term, the `forall` fires, and
`v < m` becomes known. Placeholders: `t: &Vec<Vec<usize>>` with `fits(t.deep_view(), h.len())`, the
buckets `h`.

| Experiment | Verifier |
|---|---|
| probe `assert(v < h.len());` | ✗ unknown |
| probe `assert(t[r as int][k as int] < h.len());` | ✗ unknown |
| off R3 `assert(t.deep_view()[r as int][k as int] == v);` | ✗ precondition `h[v]` |

Both probes sit above the step: before the bridge, `v < h.len()` is not known, and stating the
entry with the Vec index does not help. This is one-way. M109's R5 went the other direction: there
an invariant with trigger `t[x][k]` on the Vec proved `below(t.deep_view(), 100)`, because the
verifier rewrites a `deep_view` entry into the Vec entry. It never rewrites a Vec entry into a
`deep_view` entry, so reading an entry needs the `deep_view` term written out.

### Unfolding `count` along a row

**R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
A recursive spec fn on sequences (`hits` in the guide, `count` in the exercise) peels off the last
entry. So unfolding `hits(s.subrange(0, k + 1), c)` needs "the longer prefix without its last entry
is the shorter prefix". The verifier does not see that by itself. `=~=` makes it compare the two
sequences element by element (extensionality), and afterwards the unfolding works. Placeholders:
`s: Seq<usize>`, `k: int` with `0 <= k < s.len()`, the value `c: int`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `hits(s.subrange(0, k + 1), c) == hits(s.subrange(0, k), c)` |

**R5 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**: the prefix of full
length is the whole sequence. After a loop over all of `s`, an invariant about the prefix then
becomes a fact about `s`. In the exercise, after the inner loop, it turns the count over the prefix
of row `u` into `count(g.deep_view()[u as int], x)`, which is what `in_upto` at `u + 1` adds.
Placeholders: `s: Seq<usize>`, `c: int`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `hits(s.subrange(0, s.len() as int), c) == hits(s, c)` |

### A bound with two counters

**R6 · `c <= r * 1000` (outer) and `c <= r * 1000 + k` (inner)** change the **goal list**: one more
invariant per loop, and in exchange `c + 1` cannot overflow. `1000` bounds every row's length, so
at the end of the inner loop `k` has reached at most `1000` and `c <= (r + 1) * 1000`, the outer
invariant for the next row. Both are linear (a variable times a literal), so the verifier proves
them without help. Placeholders: `t` with at most `1000` rows of at most `1000` entries, the counter
`c: u32`.

| Experiment | Verifier |
|---|---|
| off R6 `c <= r * 1000 + k,` | ✗ overflow `c = c + 1` · ✗ invariant maintained `c <= r * 1000,` · ✘ `c + 1 < 4294967296` |

In the exercise the bound is `d[x] <= u * 1_000_000` (outer) and `d[x] <= u * 1_000_000 + k`
(inner), over every bucket, and it needs the row bound `g[u as int].len() <= 1_000_000` restated in
the inner loop.

### Worked combinations

**W1 · R1 + R4 + R5:** a histogram. `h[x]` counts how often `x` occurs in `s`, for every `x < m`.
Invariant: every bucket is right for the scanned prefix (one `forall` over all buckets), plus a
bound `h[x] <= i`. Body: unfold `hits` one entry (R4), then bump bucket `v` (R1); only that bucket
changes. After the loop, the scanned prefix is all of `s` (R5).

| Experiment | Verifier |
|---|---|
| off W1 `forall\|x: int\| 0 <= x < m ==> #[trigger] h[x] == hits(s@.subrange(0, i as int), x),` | ✗ postcondition `forall\|x: int\| 0 <= x < m ==> #[trigger] h[x] == hits(s@, x)` · ✘ `h.view().index(x) == hits(old(s).view(), x)` |
| off W1 `forall\|x: int\| 0 <= x < m ==> #[trigger] h[x] <= i,` | ✗ overflow `h.set(v, h[v] + 1);` · ✘ `tmp% + 1 < 18446744073709551616` |
| off W1 `assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));` | ✗ invariant maintained `h[x] == hits(s@.subrange(0, i as int), x)` |
| off W1 `assert(s@.subrange(0, s.len() as int) =~= s@);` | ✗ postcondition `h[x] == hits(s@, x)` |

**W2 · R2 + R6:** count the entries of a table exactly. The outer invariant is `cells` of the rows
done; the inner one adds the `k` entries of row `r` seen so far. Both loops restate what they need
(R2) and carry R6's bound. After the inner loop, `cells` at `r + 1` unfolds by itself: it recurses
on an `int` index, and the call `cells(…, r + 1)` in the outer invariant is unfolded one level, so
no step is needed there.

| Experiment | Verifier |
|---|---|
| off W2 `c == cells(t.deep_view(), r as int),` | ✗ invariant on entry `c == cells(t.deep_view(), r as int) + k` · ✗ postcondition `c == cells(t.deep_view(), t.len() as int)` |
| off W2 `c == cells(t.deep_view(), r as int) + k,` | ✗ invariant maintained `c == cells(t.deep_view(), r as int),` |
| probe `assert(cells(t.deep_view(), r + 1) == cells(t.deep_view(), r as int) + t[r as int].len());` | ✓ known |

The exercise combines the two: W2's two loops over the rows, where the inner loop is W1's histogram
over row `u`, added to the counts `in_upto(…, u, x)` of the rows before it.

## Traps

- **The inner loop does not know the outer loop's facts** (R2). Restate `u < g.len()`, the row
  bound and `wf(g.deep_view())` in the inner invariant, and keep the `requires` in the outer one,
  or the inner copies are "not satisfied before loop".
- **An exec read does not fire `wf`** (R3). After `let v = g[u][k];` write
  `assert(g.deep_view()[u as int][k as int] == v);`, or `d[v]` has "precondition not satisfied".
- **`count` on the longer prefix of row `u` unfolds one level, but to the wrong sequence** (R4).
  It gives `count(prefix(k + 1).drop_last(), x) + …`, and the verifier does not know that
  `prefix(k + 1).drop_last()` is `prefix(k)`. Without the `=~=` step the inner counts invariant is
  "not satisfied at end of loop body", even though it is true.
- **After the inner loop the prefix is not yet the row** (R5). Without the full-length `=~=` the
  outer counts invariant is "not satisfied at end of loop body".
- **`in_upto` at `u + 1` needs no step.** The same one-level unfolding as for `count` gives
  `in_upto(…, (u + 1) - 1, x) + count(row u, x)`, and `(u + 1) - 1` is `u` by arithmetic, with no
  sequence equality to supply (W2's probe).
- **Overflow needs both bounds** (R6): `d[x] <= u * 1_000_000` outside and
  `d[x] <= u * 1_000_000 + k` inside, with the row bound restated in the inner loop.
- **Write the row as `g.deep_view()[u as int]`** in the invariants, the form `in_upto` and `count`
  use; the bridge assert (R3) ties the exec read to it.
- **`subrange` takes `int`.** In spec code `k + 1` on a `usize` is already an `int`, but a bare `k`
  is a `usize`: write `subrange(0, k as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `m` buckets, all zero | `let mut d: Vec<u64> = vec![0u64; m];` | R1 |
| add one to bucket `v` | `d.set(v, d[v] + 1);` (needs `v < d.len()`; other buckets unchanged) | R1 |
| a fact inside the inner loop | restate it in the inner invariant (and in the outer one, so it holds on entry) | R2 |
| `v = g[u][k]` is a vertex | `assert(g.deep_view()[u as int][k as int] == v);` after the read | R3 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R4 |
| turn the full prefix into the whole sequence | `assert(s.subrange(0, s.len() as int) =~= s);` | R5 |
| a counter in two nested loops cannot overflow | `invariant c <= r * K` (outer), `c <= r * K + k` (inner), `K` = row bound | R6 |
| every bucket right for the part scanned | `invariant forall\|x: int\| 0 <= x < m ==> #[trigger] d[x] == …` | W1 |
| a spec recursing on a row index, one row more | nothing: `f(…, r + 1)` unfolds by itself | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
