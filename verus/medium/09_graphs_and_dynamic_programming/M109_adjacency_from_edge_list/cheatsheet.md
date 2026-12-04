# M109 · Adjacency lists from an edge list: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, `proof fn`, recursive
spec fns on `Seq`. **New here:** a `Vec<Vec<usize>>` and its nested views `g[u]@`, `g[u][k]` and
`g.deep_view()`; pushing onto one inner Vec (`g[u].push(v)`); invariants about every row
(`forall|x|`) and every entry (`forall|x, k|`); loop isolation; sequence extensionality (`=~=`).

**The graph conventions of this topic** (every graph problem in `09` uses them): the vertices are
`0..n-1` with `n = g.len()`; `g[u]` is the list of `u`'s out-neighbours (adjacency lists), and
repeats (multi-edges) and `u` itself (self-loops) are allowed. The spec looks at `g` through
`g.deep_view()`, a `Seq<Seq<usize>>`, and `wf(g.deep_view())` (well-formed) says every entry of
every row is a vertex: `g[u][k] < g.len()`, with trigger `g[u][k]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M109` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact |
| invariant not satisfied before loop | the invariant is false at the start, or nothing known there proves it | an invariant of the loop before (R1), or fix the start values |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R4), or a stronger invariant |
| precondition not satisfied, at `g[u].push(v)` or `t[v[i]]` | the index may be past the end of the outer Vec | `g.len() == n` and the restated `requires` in the invariant (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `g[x]@` as `g.view().index(x).view()`,
and `old(g)`/`final(g)` of a `&mut` parameter as `mut_ref_current(old(g))`/`mut_ref_future(old(g))`.

---

## Part 1 · `build_adjacency`

Statement: given `n` and an edge list `edges` whose endpoints are all below `n`, return `g` with
`g.len() == n`, `wf(g.deep_view())`, and every row `g[u]@ == targets(edges@, u)`: the targets `v`
of the edges `(u, v)` leaving `u`, in edge-list order and with repeats. The rows clause is an `==`
against `targets`, which keeps order and repeats, so each row is pinned exactly: dropping repeats,
skipping self-loops or reordering a row fails. `targets` is defined by peeling off the last edge,
as `evens` is in the guide, which is why it needs the R4 step to unfold.

### Empty rows first

**R1 · a loop that pushes `Vec::new()` n times** keeps the invariant "every row pushed so far is
empty", `forall|x: int| 0 <= x < i ==> #[trigger] t[x]@ == Seq::<u32>::empty()`, beside
`t.len() == i`. It changes the **goal list**: one more invariant to prove, and in exchange the code
after the loop knows all `n` rows, not only the last one pushed. Placeholders: `n: usize`, the
table `t: Vec<Vec<u32>>`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|x: int\| 0 <= x < i ==> #[trigger] t[x]@ == Seq::<u32>::empty(),` | ✗ postcondition `forall\|x: int\| 0 <= x < n ==> #[trigger] t[x]@ == Seq::<u32>::empty()` · ✘ `t.view().index(x).view() =~= empty()` |
| probe `assert(t[i as int]@ == Seq::<u32>::empty());` | ✓ known |

In the exercise this invariant is what the edge loop's invariants start from: without it they are
"not satisfied before loop".

### The edge loop

**R2 · loop isolation** changes the **context** inside a loop: the function's `requires` are **not**
known there. The body and the invariant see only the invariant and the loop's own facts. A
precondition the loop needs is restated in the invariant, where it holds trivially at the start.
Placeholders: `t: &Vec<u32>`, `v: &Vec<usize>` with every `v[j] < t.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < v.len() ==> #[trigger] v[j] < t.len(),` | ✗ precondition `if t[v[i]] == 0 {` |

**R3 · `t[r].push(p)`** on `t: &mut Vec<Vec<u32>>` changes the **context**: the outer `Vec` hands
out row `r` for writing, and afterwards `t[r]@` is the old row with `p` appended. It needs
`r < t.len()`. The number of rows and every other row are unchanged, and the verifier knows that
by itself. Placeholders: the table `t`, the row `r`, the value `p`.

| Experiment | Verifier |
|---|---|
| off R3 `t[r].push(p);` | ✗ postcondition `final(t)[r as int]@ == old(t)[r as int]@.push(p)` · ✘ `(mut_ref_future(old(t))).view().index(old(r)).view() =~= (mut_ref_current(old(t))).view().index(old(r)).view().push(old(p))` |
| probe `assert(t[r as int].len() == old(t)[r as int].len() + 1);` | ✓ known |

So in the exercise `g.len() == n` survives every push, and a row invariant `forall|x|` needs work
only for the row that changed.

### Unfolding the spec function

**R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
A recursive spec fn on sequences (`evens` in the guide, `targets` in the exercise) peels off the
last element. So unfolding `evens(s.subrange(0, k + 1))` needs "the longer prefix without its last
element is the shorter prefix". The verifier does not see that by itself. `=~=` makes it compare the
two sequences element by element (extensionality), and afterwards the unfolding works.
Placeholders: `s: Seq<u32>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `evens(s.subrange(0, k + 1)) == if s[k] % 2 == 0 { evens(s.subrange(0, k)).push(s[k]) } else { evens(s.subrange(0, k)) }` |

### Every entry is a vertex

**R5 · a two-variable invariant `forall|x: int, k: int| … ==> #[trigger] t[x][k] < 100`** changes
the **goal list**: "every entry of every row is below 100", kept across pushes into one row. The
trigger `t[x][k]` is also the term that `t.deep_view()[x][k]` becomes (the deep view of a
`Vec<Vec<u32>>` is the `Seq<Seq<u32>>` of its rows' views), so a property of `t.deep_view()` stated
with that trigger, here `below(t.deep_view(), 100)` and in the exercise `wf(g.deep_view())`,
follows from the invariant with no extra step. Placeholders: the table `t`, the row `r`, the values
`v` (all below 100).

| Experiment | Verifier |
|---|---|
| off R5 `forall\|x: int, k: int\| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] < 100,` | ✗ postcondition `below(final(t).deep_view(), 100)` |
| probe `assert(below(t.deep_view(), 100));` | ✓ known |

### Worked combinations

**W1 · R4 on a loop:** keep the even elements of `v`, in order, in a new `Vec` `w`. Invariant: `w`
is `evens` of the scanned prefix. Body: unfold `evens` one element (R4), then push if even. After
the loop the scanned prefix is `v@.subrange(0, v.len())`, and one more `=~=` makes that `v@`.

| Experiment | Verifier |
|---|---|
| off W1 `w@ == evens(v@.subrange(0, i as int)),` | ✗ postcondition `w@ == evens(v@)` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `w@ == evens(v@.subrange(0, i as int))` |
| probe `assert(w@ == evens(v@));` | ✗ unknown |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `w@ == evens(v@)` |

**W2 · R1 + R2 + R3 + R5:** `n` empty rows (R1), then every value `x = v[i]` (all below `n`) is
pushed onto row `x` (R3). The second loop restates the `requires` (R2), keeps `t.len() == n`, and
keeps the two-variable "every entry of row `x` is `x`" (R5's shape).

| Experiment | Verifier |
|---|---|
| off W2 `forall\|x: int\| 0 <= x < i ==> #[trigger] t[x]@ == Seq::<usize>::empty(),` | ✗ invariant on entry `forall\|x: int, k: int\| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] == x` |
| off W2 `forall\|j: int\| 0 <= j < v.len() ==> #[trigger] v[j] < n,` | ✗ precondition `t[x].push(x);` |
| off W2 `t.len() == n,` | ✗ precondition `t[x].push(x);` · ✗ postcondition `t.len() == n` |
| off W2 `forall\|x: int, k: int\| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] == x,` | ✗ postcondition `forall\|x: int, k: int\| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] == x` · ✘ `t.view().index(x).view().index(k) == x` |

The exercise combines the two: W2's loops, where each row also grows like W1's `w`, so the row
invariant is W1's, once per row: `forall|x: int| 0 <= x < n ==> g[x]@ == targets(<prefix>, x)`.

## Traps

- **`requires` are forgotten inside loops** (R2). Restate the bound on `edges` in the edge loop's
  invariant, or `g[u].push(v)` has "precondition not satisfied".
- **The rows' starting value comes from the first loop.** Without its "every row pushed so far is
  empty" invariant (R1), the edge loop's invariants are "not satisfied before loop".
- **`targets` does not unfold by itself** on `edges@.subrange(0, i + 1)` (R4). Without the step the
  rows invariant is "not satisfied at end of loop body", even though it is true.
- **After the loop the prefix is not yet `edges@`.** `edges@.subrange(0, edges.len() as int)` and
  `edges@` are equal, but only `=~=` shows it (W1's last step).
- **`wf` needs its own invariant.** The rows invariant says what each row is, but not that its
  entries are below `n` (that would need a lemma about `targets`). The two-variable invariant on
  `g[x][k]` (R5) gives `wf(g.deep_view())` directly.
- **Use the trigger `g[x][k]`** in the two-variable invariant: it is the term `wf`'s trigger
  becomes, so the postcondition follows with no bridge.
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `edges@.subrange(0, i as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `n` empty rows | a loop around `t.push(Vec::new());` with `invariant t.len() == i, forall\|x: int\| 0 <= x < i ==> #[trigger] t[x]@ == …` | R1 |
| a `requires` fact inside the loop | restate it in the invariant | R2 |
| append `p` to row `r` | `t[r].push(p);` (needs `r < t.len()`; other rows unchanged) | R3 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R4 |
| every entry of every row is below a bound | `invariant forall\|x: int, k: int\| … ==> #[trigger] t[x][k] < …` | R5 |
| a `deep_view` property from it | nothing more: `t.deep_view()[x][k]` is `t[x][k]` | R5 |
| turn the full prefix into the whole sequence | `assert(s.subrange(0, s.len() as int) =~= s);` | W1 |
| one row's content | `t[r]@` (a `Seq`); in the tree `t.view().index(r).view()` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
