# E104 · Neighbour lookup in adjacency lists: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, `v[i]` in exec
and spec code, `spec fn`, `assert`, `forall` with `#[trigger]`, `Seq::contains`.
**New here:** a `Vec<Vec<T>>` and its two views (`g[u][k]`, which is `g@[u]@[k]`, and
`g.deep_view()`), and the one bridge assert that connects a fact stated over `g.deep_view()` to a
value read from `g`.

- **Adjacency lists.** A graph on the vertices `0 .. n - 1` is `g: &Vec<Vec<usize>>` with
  `n = g.len()`; `g[u]` lists the neighbours of `u` (the targets of the edges out of `u`), in any
  order. Repeated neighbours (multi-edges) and `u` itself (self-loops) are allowed.
- **`g.deep_view()`** is `g` viewed all the way down, a `Seq<Seq<usize>>`. The graph specs of this
  topic (`wf`, `edge`, walks, reachability) are stated over it, so they speak about sequences,
  not `Vec`s.
- **`wf(g)`** (well-formed): every listed neighbour is a vertex, `g[u][k] < g.len()`.
  **`edge(g, u, v)`**: `u` and `v` are vertices and `v` occurs in `g[u]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E104` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, pointing at `mark[v]` or `t[i][j]` (`failed precondition` in `std_specs/vec.rs`) | an index is not known to be in range; the tree line under it (`v < mark.view().len()`, `j < tmp%.view().len()`) names the bound | a `requires` for an input index (R1); for a value read from the table, the bridge assert that fires `wf` (R3) |
| postcondition not satisfied (`failed this postcondition` under the `edge(…)` or `.contains(…)` clause) | the `contains` inside it has no witness: no term `g.deep_view()[u][k]` in the context | the bridge assert (R4) |
| note: recommendation not met, at `mark[g[u as int][k as int] as int]` in the `ensures` | not an error: spec indexing recommends an in-range index, and Verus shows this note when the function has a real error | fix the real error; the note goes with it |
| assertion failed | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `neighbour_mark`

Statement: for a well-formed graph `g` (`wf(g.deep_view())`), a vector `mark` of one `bool` per
vertex, a vertex `u` and an index `k < g[u].len()`, return `mark[v]` for the `k`-th neighbour
`v = g[u][k]`, and prove `edge(g.deep_view(), u, v)`.

### Reading a nested Vec

**R1 · `t[i][j]` on a `Vec<Vec<u8>>`** changes the **goal list**: two index goals, `i < t.len()` for
the outer read and `j < t[i].len()` for the inner one. Afterwards the value read is
`t[i as int][j as int]` in spec code, that is `t@[i]@[j]`: the view of row `i` of the view of `t`.
Placeholders: `t: &Vec<Vec<u8>>`, `i j: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `j < t[i as int].len(),` | ✗ precondition `t[i][j]` |

The tree under the error reads `j < tmp%.view().len()`: `tmp%` is the row `t[i]` already read.
In the exercise both index goals come from the `requires` (`u < g.len()`, `k < g[u as int].len()`).

### Two views of the same table

**R2 · `t.deep_view()`** is the table as a `Seq<Seq<u8>>`, views all the way down. It changes the
**context** only where it is mentioned: `t.deep_view().len() == t.len()`, row `i` equals `t[i]@`,
and entry `(i, j)` equals `t[i][j]`, each known as soon as an assert names it. They are equal
**values** written as different **terms**, and a `forall` cares about terms (R3). Placeholders: the
read `x = t[i][j]`, the ensures `x == t.deep_view()[i as int][j as int]`, which verifies with no
help.

| Experiment | Verifier |
|---|---|
| probe `assert(t.deep_view().len() == t.len());` | ✓ known |
| probe `assert(t.deep_view()[i as int] == t[i as int]@);` | ✓ known |

### The bridge assert fires a forall over the deep view

**R3 · `assert(t.deep_view()[i as int][j as int] == x);`** changes the **context**. `all_small`
(every cell `< 100`) is stated over `t.deep_view()`, and its `forall` fires only on a term
`t.deep_view()[i][j]`. Reading `t[i][j]` puts the term `t[i as int][j as int]` in the context:
equal, but not that term, so nothing about `x` follows yet. The assert names the deep-view entry;
the `forall` fires there, and with R2's equality `x < 100` is known. Placeholders:
`requires all_small(t.deep_view())`, the ensures `x < 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(x < 100);` | ✗ unknown |
| off R3 `assert(t.deep_view()[i as int][j as int] == x);` | ✗ postcondition `x < 100,` |

The probe sits before the bridge. In the exercise the same happens with `wf`: without the bridge,
`v < g.len()` is unknown, so `mark[v]` gives "precondition not satisfied".

### A contains goal needs a witness term

**R4 · the same bridge assert as the witness of `contains`** changes the **goal**
`t.deep_view()[i as int].contains(x)`. `s.contains(x)` means "some index `k` has `s[k] == x`", an
`exists`, and the verifier does not search for `k`: it needs a term `s[k]` in the context. For the
row `t[i]@` the read `t[i][j]` supplies one (`t@[i]@[j]`), so the probe is known. For the row
`t.deep_view()[i]` only a term `t.deep_view()[i][j]` does, which is what the bridge assert names.

| Experiment | Verifier |
|---|---|
| probe `assert(t[i as int]@.contains(x));` | ✓ known |
| off R4 `assert(t.deep_view()[i as int][j as int] == x);` | ✗ postcondition `t.deep_view()[i as int].contains(x),` |

In the exercise this is the `g[u].contains(v as usize)` inside `edge(g.deep_view(), u, v)`.

### Worked combinations

**W1 · R1 + R3 + R4:** read a cell `x = t[i][j]`, use it to index a 100-entry price list, and show
that row `i` contains the cell. One bridge assert does both jobs: it fires `all_small`, so
`x < 100 == price.len()`, and it is the witness of the `contains`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(t.deep_view()[i as int][j as int] == x);` | ✗ precondition `price[x as usize]` · ✗ postcondition `t.deep_view()[i as int].contains(t[i as int][j as int]),` |

The exercise is W1 with the graph `g` for the table, `wf` for `all_small`, `mark` for the price
list, and the `contains` wrapped in `edge` (whose range facts `0 <= u, v < g.len()` the verifier
gets by itself once `wf` has fired).

## Traps

- **Bridge over the deep view, not the plain view.** `assert(g[u as int][k as int] == v);` verifies,
  but it names the wrong term: `wf` does not fire, and the errors stay ("precondition not
  satisfied" on `mark[v]`, "postcondition not satisfied" on `edge`). Write
  `g.deep_view()[u as int][k as int]`.
- **`g@[u]@` and `g.deep_view()[u]` are equal, and the verifier knows it** (R2), but only once a term
  of each appears. A `forall` is used only at its trigger terms.
- **Spec indices are `int`.** Write `g[u as int][k as int]` and `mark[v as int]` in spec code; in exec
  code `g[u][k]` and `mark[v]` take `usize`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read the `k`-th neighbour of `u` | `let v = g[u][k];` (needs `u < g.len()`, `k < g[u].len()`) | R1 |
| that value in spec code | `g[u as int][k as int]` (= `g@[u]@[k]` = `g.deep_view()[u][k]`) | R1, R2 |
| use a fact stated over `g.deep_view()` at `(u, k)` | `assert(g.deep_view()[u as int][k as int] == v);` | R3 |
| prove `g.deep_view()[u].contains(v)` | the same assert: it names the witness entry | R4 |
| index a per-vertex Vec with a neighbour | `mark[v]` after the bridge (wf gives `v < g.len()`) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
