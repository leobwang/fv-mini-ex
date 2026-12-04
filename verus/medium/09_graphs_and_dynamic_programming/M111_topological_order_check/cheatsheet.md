# M111 · Check a topological order: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `vec![x; n]` and `v.set(i, x)`,
`spec fn`; M109's nested views `t[x][k]` and `t.deep_view()`; M010's
`#[verifier::loop_isolation(false)]`. **New here:** using isolation off so that later loops that
only read what an earlier loop built skip restating its facts; a position array (the inverse of a sequence) with a sentinel; a
`bool` result specified with `<==>`, where every `return false` needs a counterexample; the
bridge assert from an exec read of `g[u][k]` to `g.deep_view()`; proving `s.contains(x)` for every
`x` with `assert forall … by { }` and a witness position.

**The graph conventions of this topic** (every graph problem in `09` uses them): the vertices are
`0..n-1` with `n = g.len()`; `g[u]` is the list of `u`'s out-neighbours (adjacency lists), and
repeats (multi-edges) and `u` itself (self-loops) are allowed. The spec looks at `g` through
`g.deep_view()`, a `Seq<Seq<usize>>`; `wf(g.deep_view())` (well-formed) says every entry of every
row is a vertex, and `edge(g, u, v)` says `u -> v` is an edge (`g[u].contains(v)`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M111` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r <==> P`, at a `return false` | the verifier cannot show `!P` there: it has no counterexample | assert the trigger term of `P`'s `forall` at the counterexample (R3) |
| postcondition not satisfied, on `r <==> P`, at `true` | some clause of `P` is not known at the end | the invariant that gives it, or a witness (R5) |
| precondition not satisfied, at `pos[v]`, `ord[i]`, `w[x as usize]` | the index is not known to be in bounds | the length in the invariant, isolation off (R1), or the bridge assert (R4) |
| assertion failed, on an `assert forall … implies s.contains(x)` | the block does not supply a position where `x` sits | assert the entry at that position inside the block (R5) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | the inner loop's invariant (W1), or a step in the body |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | for `<==>`, see the Traps: the marks are not reliable per return |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and a
parameter `s` as `old(s)`.

---

## Part 1 · `is_topological_order`

Statement: given a well-formed graph `g` and a sequence `ord`, return `r` with
`r <==> is_topo(g.deep_view(), ord@)`. `is_topo` has four clauses: every `ord[i]` is a vertex
(`< n`); `ord.no_duplicates()`; every vertex `v < n` appears (`ord.contains(v)`); and every edge
`ord[i] -> ord[j]` has `i < j`. Coverage is stated directly, so no counting argument is needed:
together the clauses force `ord.len() == n`, but the exercise never proves that. The `<==>` pins
the answer both ways: `false` must come with a reason, and `true` must prove all four clauses.

### Loops that only read

**R1 · `#[verifier::loop_isolation(false)]`** above a fn changes the **context** inside its
loops: a loop also sees every fact that held before it about variables the loop does not modify.
Variables it modifies are still described only by its invariant. So after one loop builds a Vec,
a later loop that only reads it sees the first loop's invariant at its exit, and a nested loop
sees the outer loop's invariant. In the exercise only the first loop writes (`pos`); the two edge
loops then need invariants only about the edges they have checked. Placeholders: `n: usize`, a Vec
`w` built by `push`, a count `c`.

| Experiment | Verifier |
|---|---|
| off R1 `#[verifier::loop_isolation(false)]` | ✗ precondition `if w[i] == 1 {` |
| probe `assert(w.len() == n);` | ✓ known |

### The position array

**R2 · a position array** changes the **goal list**. `who = vec![m; n]` starts every slot at
`m = s.len()`, a value no position can have, so `who[x] == m` means "empty". The loop writes
`who[s[i]] = i` with `set`, and keeps both directions of "`who` is the inverse of `s`": every
entry placed so far is found (`who[s[j]] == j` for `j < i`), and every slot is empty or right
(`who[x] == m || (who[x] < i && s[who[x]] == x)`). Placeholders: the seat list `s` (all below
`n`, no repeats), the array `who`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < i ==> #[trigger] who[s[j] as int] == j,` | ✗ postcondition `forall\|j: int\| 0 <= j < s.len() ==> #[trigger] who[s[j] as int] == j,` · ✘ `who.view().index(old(s).view().index(j)) == j` |
| off R2 `forall\|x: int\| 0 <= x < n ==> #[trigger] who[x] == m \|\| (who[x] < i && s[who[x] as int] == x),` | ✗ postcondition `forall\|x: int\| 0 <= x < n ==> #[trigger] who[x] == s.len() \|\| (who[x] < s.len() && s[who[x] as int] == x),` · ✘ `old(s).view().index(who.view().index(x)) == x` |

In the exercise the sentinel is `m = ord.len()` and the loop checks before it writes, in one
`if v >= n || pos[v] != m { return false; }`: `v >= n` is out of range, and `pos[v] != m` is a
duplicate (the slot is taken, by the second invariant at the position `pos[v] < i`). This
`return false` needs no witness: the reads `ord[i]` and `pos[v]` already put the trigger terms
in the context.

### Every `return false` needs a counterexample

**R3 · `return false` under `ensures r <==> P`**, where `P` is a `forall`, changes the **goal**: it
needs `!P`, a counterexample. The verifier does not search for one. It refutes a `forall` only at
a term that matches its trigger, so assert the trigger term at the counterexample: the assert
proves it and puts the term in the context. In the exercise: `assert(!ord@.contains(u));` for a
missing vertex (the coverage clause's trigger is `ord.contains(v)`), and
`assert(edge(g.deep_view(), …));` at the positions `pos[u]`, `pos[v]` for a backward edge.
Placeholders: `s: Vec<u32>`, positions `b <= a` with `s[b] == s[a] + 1`, and
`steps_forward(s)` = every `step(s, i, j)` (`s[j] == s[i] + 1`) has `i < j`.

| Experiment | Verifier |
|---|---|
| probe `assert(!steps_forward(s@));` | ✗ unknown |
| off R3 `assert(step(s@, a as int, b as int));` | ✗ postcondition `r <==> steps_forward(s@),` · ✘ `steps_forward(old(s).view())` |

The probe is the goal itself, asked before the step: unknown until the trigger term is there.

### Reading a neighbour

**R4 · `assert(t.deep_view()[r as int][k as int] == x);`** after `let x = t[r][k];` changes the
**context**. The read gives a fact about `t[r][k]` (the plain view), but a `forall` stated on
`t.deep_view()`, like `below(t.deep_view(), b)` here or `wf(g.deep_view())` in the exercise,
fires only on a `deep_view` term. The bridge assert names that term, so the bound reaches `x`. The
same term is the witness for `t.deep_view()[r].contains(x)`, which is what `edge` needs.
Placeholders: the table `t: Vec<Vec<u32>>`, the Vec `w` indexed by its entries.

| Experiment | Verifier |
|---|---|
| probe `assert(t[r as int][k as int] == x);` | ✓ known |
| off R4 `assert(t.deep_view()[r as int][k as int] == x);` | ✗ precondition `w[x as usize]` |
| probe `assert(t.deep_view()[r as int].contains(x));` | ✓ known |

The first probe verifies but fires nothing: the plain-view fact was already known.

### `return true`: a witness for every vertex

**R5 · `assert forall|x| R(x) implies s.contains(x) by { assert(s[e] == x); }`** changes the
**context**: afterwards "every `x` with `R(x)` occurs in `s`" is known. `s.contains(x)` is an
`exists` over positions, and the verifier does not search for the position: inside the block,
assert the entry at the position `e` where `x` sits. In the exercise `e` is `pos[x]`.
Placeholders: the seat list `s`, the array `who` with `s[who[x]] == x` for every `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(s@.contains(x));` | ✗ unknown |
| off R5 `assert(s@[who[x as int] as int] == x);` | ✗ assertion `assert forall\|x: usize\| x < who.len() implies s@.contains(x) by {` |

The other three clauses of `is_topo` need no step at `return true`: range and no-duplicates follow
from the position array's invariants, and every edge `ord[i] -> ord[j]` from the edge loops'
invariant `pos[x] < pos[g[x][k]]` with `pos[ord[i]] == i`.

### Worked combinations

**W1 · R1 + R4 + R3 on nested loops:** check that every entry of row `x` of a table `t` is above
`lo[x]`, with `r <==> rows_rise(t.deep_view(), lo@)`. With isolation off (R1) the inner loop sees
the outer invariant and `lo.len() == t.len()`. Outer invariant: the rows before `x` are done;
inner invariant: the first `i` entries of row `x` are done. A bad entry is the counterexample, and
its bridge assert (R4) is the trigger term `rows_rise` needs (R3).

| Experiment | Verifier |
|---|---|
| off W1 `forall\|y: int, k: int\| 0 <= y < x && 0 <= k < t[y].len() ==> lo[y] < #[trigger] t[y][k],` | ✗ postcondition `r <==> rows_rise(t.deep_view(), lo@),` · ✘ `rows_rise(old(t).deep_view(), old(lo).view())` |
| off W1 `forall\|k: int\| 0 <= k < i ==> lo[x as int] < #[trigger] t[x as int][k],` | ✗ invariant maintained `forall\|y: int, k: int\| 0 <= y < x && 0 <= k < t[y].len() ==> lo[y] < #[trigger] t[y][k],` |
| off W1 `assert(t.deep_view()[x as int][i as int] == e);` | ✗ postcondition `r <==> rows_rise(t.deep_view(), lo@),` |

**W2 · R2's array + R3 + R5:** given the inverse `who` of a seat list `s` (as R2 builds it), check
that every seat is taken, with `r <==> all_seated(s@, who.len())`. An empty seat `x`
(`who[x] == s.len()`) is the counterexample: `all_seated`'s trigger is `s.contains(x)`, so assert
`!s@.contains(x)` (R3). The loop's invariant "every seat before `x` is taken" is what R5's witness
needs after the loop.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|y: int\| 0 <= y < x ==> #[trigger] who[y] < s.len(),` | ✗ assertion `assert(s@[who[x as int] as int] == x);` · ✗ assertion `assert forall\|x: usize\| x < who.len() implies s@.contains(x) by {` |
| off W2 `assert(!s@.contains(x));` | ✗ postcondition `r <==> all_seated(s@, who.len()),` · ✘ `all_seated(old(s).view(), spec_vec_len(old(who)))` |
| off W2 `assert(s@[who[x as int] as int] == x);` | ✗ assertion `assert forall\|x: usize\| x < who.len() implies s@.contains(x) by {` |

The exercise combines them: R2's loop with two early returns, then W1's nested loops over the
rows of `g`, whose outer loop also does W2's missing-vertex check (`pos[u] == m`), then W2's
`assert forall` before `return true`.

## Traps

- **Isolation off is a choice outside the spec region.** The attribute goes above
  `// BEGIN SPEC`, right before `fn is_topological_order`. Without it every edge-loop invariant
  must restate what it uses: the outer loop `wf`, `n == g.len()`, `m == ord.len()`,
  `pos.len() == n` and both position-array facts; the inner loop the same minus the
  every-entry fact, plus `u < n` and `pos[u] < m` (the first loop also restates the two
  lengths). It still verifies, with 8 invariant clauses in each edge loop instead of 2 and 1
  (measured; dropping any one of them fails).
- **The sentinel must not be a position.** With `vec![n; n]` and `n` as "empty", the
  every-slot invariant cannot tell an empty slot from position `n` when `ord.len() > n`, and ruling
  that case out is a counting argument. `m = ord.len()` is above every position, so it never
  clashes.
- **Two of the four ways to fail need an assert, two do not.** Out of range and duplicate (the
  first loop's one `return false`) are found by the verifier from the reads `ord[i]` and `pos[v]`.
  A missing vertex needs `assert(!ord@.contains(u))` and a backward edge needs `assert(edge(…))`
  (R3).
- **The backward-edge witness has two positions.** `edge` is asserted at `ord[pos[u]]` and
  `ord[pos[v]]`, which the every-slot invariant makes `u` and `v`; `pos[v] <= pos[u]` is the
  failing `i < j`. A self-loop `u -> u` is caught here too (`pos[u] <= pos[u]`).
- **Bridge the read `g[u][i]` first** (R4). Without it `pos[v]` has "precondition not satisfied"
  (the verifier does not know `v < n`) and `edge` lacks its `contains` witness.
- **Use the trigger `g[x][k]`** in the edges invariant, `pos[x] < pos[#[trigger] g[x][k] as int]`:
  it is the term `edge`'s `contains` becomes, so the final clause of `is_topo` follows with no
  extra step.
- **The ✔/✘ tree of a `<==>` is not reliable per return.** At a wrong `return false` it may also
  mark the other direction. Look at which `return` the error points to.
- **Loop variables are not bound variables.** The inner loop is `for i in …`, so its invariant
  quantifies over `k`; the outer loop is `for u in …`, so the outer invariant uses `x`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| later loops see what an earlier loop built | `#[verifier::loop_isolation(false)]` above the fn | R1 |
| the position of every entry of `s` | `let mut who = vec![m; n]; … who.set(s[i], i);` with `m = s.len()` | R2 |
| its invariants | `forall\|j\| j < i ==> who[s[j]] == j` and `forall\|x\| x < n ==> who[x] == m \|\| (who[x] < i && s[who[x]] == x)` | R2 |
| `return false` under `r <==> forall …` | `assert(<trigger term at the counterexample>); return false;` | R3 |
| `x` does not occur in `s` (counterexample to coverage) | `assert(!s@.contains(x));` | R3, W2 |
| a nested read reaches a `deep_view` fact | `let x = t[r][k]; assert(t.deep_view()[r as int][k as int] == x);` | R4 |
| `t.deep_view()[r].contains(x)` | the same bridge assert is the witness | R4 |
| every `x < n` occurs in `s` | `assert forall\|x: usize\| x < n implies s@.contains(x) by { assert(s@[e] == x); }` | R5 |
| nested loops over the rows of a table | outer: rows before `x` done; inner: entries before `i` of row `x` done | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
