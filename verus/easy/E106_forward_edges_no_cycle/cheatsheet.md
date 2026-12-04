# E106 · Forward edges never return: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `if`, `assert`, `Seq`
(`s[i]`, `s.len()`, `s.last()`), and a proof fn that calls itself on a smaller argument as an
induction (E010, E094). **New here:** induction over a sequence by dropping its last element
(`s.drop_last()`, `decreases s.len()`), and a `forall` whose trigger is a spec fn call, which fires
only on a term of exactly that shape.

- A **graph** here is a list of adjacency lists `g: Seq<Seq<usize>>` on the vertices
  `0 .. g.len() - 1`: `g[u]` lists the targets of `u`'s edges. `edge(g, u, v)` says both are
  vertices and `v` occurs in `g[u]` (`g[u].contains(v as usize)`). Repeated entries (multi-edges) and
  `u` in `g[u]` (a self-loop) are allowed by `edge`; `forward` rules out self-loops.
- A **walk** `p: Seq<int>` is a non-empty sequence of vertices with an edge from each entry to the
  next: `is_walk(g, p)`. It has `p.len() - 1` edges. A **cycle** is a walk with at least one edge
  that ends where it starts.
- `forward(g)`: every entry `g[u][k]` satisfies `u < g[u][k] < g.len()`, so every edge goes from a
  smaller vertex to a larger one. A forward graph is acyclic, and `0, 1, …, n - 1` is a
  topological order of it.
- A **trigger** is the term pattern marked `#[trigger]` in a `forall`. The verifier uses a `forall`
  fact from the context only at terms that match the pattern. `is_walk`'s edge clause has the
  pattern `edge(g, p[i], p[i + 1])`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E106` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `p[0] < p.last()`) | at the end of the body the facts in force do not give the ensures: the hypothesis for the shorter walk is missing, or the last edge's fact did not fire | the recursive call on `p.drop_last()` (R2), and the last edge named by its trigger term (R3) |
| precondition not satisfied (`failed precondition` on `p.len() >= 2`; tree `tmp%.len() >= 2 ✘`) | the recursive call is made where the shorter walk may have no edge; `tmp%` is the argument `p.drop_last()` | make the call only when `p.len() > 2` (R1) |
| assertion failed (tree: `….contains(clip(usize, p.last())) ✘`) | the assert mentions an edge, but not in the shape `edge(g, p[i], p[i + 1])`, so `is_walk` says nothing about it; `clip(usize, e)` is `e as usize` | name the index, `let i: int = p.len() - 2;`, and assert `edge(g, p[i], p[i + 1])` (R3) |
| could not prove termination (pointing at the recursive call) | the shorter sequence is not known to be shorter: `s.drop_last()` of an empty `s` has no known length | guard the call; with `requires s.len() >= 1` (or `>= 2`) it is shorter (R1) |
| recursive function must have a decreases clause | a proof fn calls itself without a measure. In the exercise the measure is frozen, so this appears only in the guide | `decreases s.len(),` before the body (R1) |

In the trees Verus writes the parameters of a lemma as `old(g)`, `old(p)`.

---

## Part 1 · `forward_walk_increases`

Statement: for a graph `g` with `forward(g)` and a walk `p` in `g` with at least one edge
(`p.len() >= 2`), prove `p[0] < p.last()`. In words: a walk in a forward graph ends at a larger
vertex than it starts, so it never returns to its start, and the graph has no cycle. The measure
`decreases p.len()` is part of the frozen signature.

### Recursion on a shorter sequence

**R1 · `decreases s.len()` with a call on `s.drop_last()`** changes the **goal list**. `s.drop_last()`
is `s` without its last entry. The call adds two goals: `s.drop_last()` is shorter than `s`, which
holds when `s.len() >= 1`, and the lemma's own `requires` at `s.drop_last()`. In the guide that
requires is `s.drop_last().len() >= 1`, so the call must sit in a branch where `s.len() > 1`.
Placeholders: `r1_shorten(s: Seq<int>)` with `requires s.len() >= 1`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases s.len(),` | ✗ termination `proof fn r1_shorten(s: Seq<int>)` |
| probe `r1_shorten(s.drop_last());` | ✗ precondition `s.len() >= 1,` · ✗ precondition `r1_shorten(s.drop_last());` |

Without the clause the error is "recursive function must have a decreases clause". The probe is a
second, unguarded call: at `s.len() == 1` the shorter sequence is empty and breaks the `requires`.
In the exercise the `requires` is `p.len() >= 2`, so the guard is `p.len() > 2`.

### The call on the shorter sequence is the hypothesis

**R2 · a recursive call on `s.drop_last()`** changes the **context**: its ensures at `s.drop_last()`
is the induction hypothesis. vstd knows how `s.drop_last()` relates to `s`: one entry fewer, and
the same entry at every index that is left. So the hypothesis `s.drop_last()[0] <
s.drop_last().last()` is a fact about `s[0]` and `s[s.len() - 2]`. The call's `requires`
`hops(d, s.drop_last())` is proved without help. Placeholders: `d: Seq<int>`, a list of allowed jump
lengths; `hop(d, a, b)` = `d.contains(b - a)`; `positive(d)` = every entry of `d` is `> 0`;
`hops(d, s)` = each entry of `s` is one hop from the entry before it.

| Experiment | Verifier |
|---|---|
| probe `assert(hops(d, s.drop_last()));` | ✓ known |
| probe `assert(s.drop_last()[0] < s.drop_last().last());` | ✗ unknown |
| off R2 `r2_rises(d, s.drop_last());` | ✗ postcondition `s[0] < s.last(),` |
| probe `assert(s.drop_last().last() == s[s.len() - 2]);` | ✓ known |
| probe `assert(s[0] < s[s.len() - 2]);` | ✓ known |

The first two probes sit before the call: the shorter sequence is already known to satisfy
`hops`, but the hypothesis is not known yet. The last two sit after it. In the exercise
`is_walk(g, p.drop_last())` is proved without help in the same way.

### Which term fires the edge fact

**R3 · a `forall` whose trigger is a spec fn call** changes the **context** only where a term of
exactly that shape appears. `hops`'s trigger is `hop(d, s[i], s[i + 1])`, so it says something about
the last hop only once a term `hop(d, s[x], s[x + 1])` appears for some `x`. Name the index,
`let i: int = s.len() - 2;`, and mention the term in an assert. `hop` then unfolds to "`d` contains
`s[i + 1] - s[i]`": a position `k` of `d` holding that length. The term `d[k]` fires `positive`, so
the hop goes up. `s.last()` and `s[s.len() - 1]` are the same entry as `s[i + 1]`, but not the same
term, so they do not fire the forall. Placeholders: `r3_last_hop` with ensures
`s[s.len() - 2] < s.last()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[i] < s[i + 1]);` | ✗ unknown |
| probe `assert(hop(d, s[s.len() - 2], s.last()));` | ✗ unknown |
| probe `assert(hop(d, s[s.len() - 2], s[s.len() - 1]));` | ✗ unknown |
| off R3 `assert(hop(d, s[i], s[i + 1]));` | ✗ postcondition `s[s.len() - 2] < s.last(),` |

The first probe asks for the conclusion without the term. The other two write the term with the
index spelled out: the pattern's `s[x + 1]` does not match `s.last()` or `s[s.len() - 1]`. In the
exercise `edge(g, p[i], p[i + 1])` unfolds to `g[p[i]].contains(p[i + 1] as usize)`. Its position
`k` gives the term `g[p[i]][k]`, which fires `forward`: `p[i] < p[i + 1]`.

### Worked combinations

**W1 · R1 + R2 + R3:** every allowed jump length is a positive integer, so at least 1, and after
`s.len() - 1` hops `s` has climbed at least `s.len() - 1`: `s[0] + (s.len() - 1) <= s.last()`. The
base case is `s.len() == 1`, so the guard is `s.len() > 1` (R1). The call on `s.drop_last()` gives
the climb over all but the last hop (R2), and the last hop is named by its trigger term (R3).

| Experiment | Verifier |
|---|---|
| off W1 `w1_climbs(d, s.drop_last());` | ✗ postcondition `s[0] + (s.len() - 1) <= s.last(),` |
| off W1 `assert(hop(d, s[i], s[i + 1]));` | ✗ postcondition `s[0] + (s.len() - 1) <= s.last(),` |

The exercise is R2's shape with `edge` for `hop` and `forward` for `positive`: the base case is a
single edge, and the last-edge assert comes after the `if`, so both cases use it.

## Traps

- **Guard the call with `p.len() > 2`**, not `p.len() > 1`: the shorter walk must still have an
  edge, or the call's `requires p.len() >= 2` fails ("precondition not satisfied", R1).
- **Name the index.** `assert(edge(g, p[p.len() - 2], p.last()));` fails: `is_walk`'s forall fires
  only on a term `edge(g, p[x], p[x + 1])`. Write `let i: int = p.len() - 2;` and
  `assert(edge(g, p[i], p[i + 1]));` (R3).
- **Assert the edge, not its consequence.** `assert(p[i] < p[i + 1]);` fails on its own: nothing
  mentions the edge term, so neither `is_walk` nor `forward` fires (R3).
- **The base case needs the edge assert too.** Put it after the `if`, so it serves both cases.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recursion on a sequence | `decreases s.len(),` and a call on `s.drop_last()` | R1 |
| keep the call's `requires` | the call inside `if s.len() > 2 { … }` (for `requires s.len() >= 2`) | R1 |
| the fact for the walk without its last vertex | call the lemma on it: `lemma(g, p.drop_last());` | R2 |
| relate `s.drop_last()` to `s` | nothing: `s.drop_last()[k] == s[k]` and its length are known | R2 |
| use a forall whose trigger is `f(s[i], s[i + 1])` | `let i: int = …; assert(f(s[i], s[i + 1]));` | R3 |
| induction with a base case of one element | guard `if s.len() > 1`, last step inside the `if` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
