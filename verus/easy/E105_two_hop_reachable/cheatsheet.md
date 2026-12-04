# E105 · Reachability by an explicit walk: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `spec fn`, `Seq<T>` with `s.len()`,
`s[i]` and `s.last()`, `forall`/`exists` in spec code. **New here:** proving an `exists` by naming a
witness, sequence literals `seq![…]` as witnesses, and how the `#[trigger]` of an `exists` decides
which assert counts.

**The model.** This topic's graphs are adjacency lists. In exec code a graph is
`g: &Vec<Vec<usize>>`; its spec view `g.deep_view()` is a `Seq<Seq<usize>>`, and that is the `g` of
this problem. The vertices are `0 .. n - 1` with `n = g.len()`; `g[u]` lists the targets of `u`'s
edges, so multi-edges (a target listed twice) and self-loops (`u` in `g[u]`) are allowed. The
frozen vocabulary, reused by later graph problems:

| Spec | Meaning |
|---|---|
| `edge(g, u, v)` | `u` and `v` are vertices and `v` occurs in `g[u]` (`g[u].contains(v as usize)`) |
| `is_walk(g, p)` | `p: Seq<int>` has at least one vertex, every `p[i]` is a vertex, and `edge(g, p[i], p[i + 1])` for every consecutive pair. Its length is `p.len() - 1` edges; `seq![s]` is the walk with no edge |
| `walk_from_to(g, p, s, t)` | `is_walk(g, p)`, `p[0] == s` and `p.last() == t` |
| `reachable(g, s, t)` | `exists\|p: Seq<int>\| #[trigger] walk_from_to(g, p, s, t)`: some walk goes from `s` to `t` |

The guide works on a different graph shape, an adjacency **matrix** `m: Seq<Seq<bool>>` with
`linked`, `trail`, `trail_from_to` and `connected` in the same four roles.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E105` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `reachable(g, a, c)`, with the tree `(exists \|p\| walk_from_to(…))` and nothing under it | no witness walk was named: the verifier does not search for one | `assert(walk_from_to(g, w, a, c));` at a concrete walk `w` (R1, R3) |
| the same error although an assert of `is_walk(g, w) && w[0] == a && …` verified | the assert proved the definition's body but never mentioned the trigger term `walk_from_to(g, w, a, c)` | assert `walk_from_to(…)` itself (R3) |
| assertion failed on `walk_from_to(g, w, a, c)`, with `✘` under `edge(g, [..].view().index(i), …)` | some consecutive pair of `w` is not known to be an edge | a walk through the vertices the `requires` connect (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees a literal `seq![u, w]` is printed as `[u, w].view()`, `p[i]` as `p.view().index(i)`
or `p.index(i)`, `v as usize` as `clip(usize, v)`, and a parameter `x` as `old(x)`.

---

## Part 1 · `two_hop`

Statement: in the graph `g`, if `a -> b` and `b -> c` are edges, then `c` is reachable from `a`:
some walk starts at `a` and ends at `c`.

**R1 · `assert(P(w));` for a goal `exists|p| P(p)`** changes the **goal**. The verifier never
searches for a witness: it proves the `exists` only when `P` holds at a term it has already seen.
Asserting `P` at a concrete `w` puts that term in front of it, and the `exists` follows.
Placeholders: the matrix `m`, a vertex `s`, the witness `seq![s]` (one vertex, no edge).

| Experiment | Verifier |
|---|---|
| probe `assert(connected(m, s, s));` | ✗ unknown |
| off R1 `assert(trail_from_to(m, seq![s], s, s));` | ✗ postcondition `connected(m, s, s),` |

The probe sits before the step: with no witness in sight, the `exists` is not known, even though
it is true.

**R2 · `seq![u, v, w]`** changes the **context**: its length (3), every entry (`p[0] == u`,
`p[1] == v`, `p[2] == w`) and `p.last() == w` are known. So a `forall` over its consecutive pairs
comes down to one fact per pair, here `linked(m, u, v)` and `linked(m, v, w)`, and each is needed.
Placeholders: vertices `u`, `v`, `w` with both edges in `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(p.len() == 3 && p[1] == v && p.last() == w);` | ✓ known |
| off R2 `linked(m, v, w),` | ✗ postcondition `trail(m, seq![u, v, w]),` |
| probe `assert(trail(m, seq![u, w]));` | ✗ assertion `assert(trail(m, seq![u, w]));` · ✘ `linked(m, [u, w].view().index(i), [u, w].view().index(i + 1))` |

The second probe skips `v`: the pair `(u, w)` is not known to be an edge, and the tree puts `✘`
on that pair's `linked`. A witness must be a real walk, edge by edge.

**R3 · the `#[trigger]` of an `exists`** changes which assert counts as a witness, so it changes
the **goal** an R1 step must prove. `connected`'s `exists` is marked
`#[trigger] trail_from_to(m, p, s, t)`, so the assert must contain that very term. In `r3_one_edge`
the first assert, `trail(m, p) && p[0] == u && p.last() == v`, proves `trail_from_to`'s body for
`p` and verifies, but it never mentions `trail_from_to(m, p, u, v)`, so it gives no witness.
Placeholders: one edge `u -> v`, the witness `p = seq![u, v]`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(trail_from_to(m, p, u, v));` | ✗ postcondition `connected(m, u, v),` |

### Worked combination

**W1 · R2 + R3 + R1:** three edges `a -> b -> c -> d`, so `d` is connected to `a`. The witness is
the four-vertex literal (R2), named through the trigger term (R3) in one assert (R1).

| Experiment | Verifier |
|---|---|
| off W1 `assert(trail_from_to(m, p, a, d));` | ✗ postcondition `connected(m, a, d),` |

The exercise is the same move on adjacency lists, with two edges.

## Traps

- **The verifier never guesses a witness.** `reachable` is an `exists` over walks: without a named
  walk the postcondition fails, even though the two edges make it true (R1).
- **Assert the trigger term, not its unfolding.** `walk_from_to` is not recursive, so asserting
  its body verifies, but the `exists` only fires on the term `walk_from_to(g, p, a, c)` (R3).
- **The witness must contain every vertex.** `seq![a, c]` is not a walk: `a -> c` is not known to
  be an edge (R2).
- **A walk is a `Seq<int>`.** Write the literal from the `int` parameters, `seq![a, b, c]`; to use
  an index such as `p[i + 1]` later, name `i: int` (a bare `p[0 + 1]` is a type error).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|p\| P(p)` | `assert(P(w));` at a concrete `w` | R1 |
| a walk through given vertices | `let p = seq![a, b, c];` (length, entries and `last()` known) | R2 |
| a walk with one vertex and no edge | `seq![s]` | R1 |
| make `p` the witness of `reachable(g, s, t)` | `assert(walk_from_to(g, p, s, t));` (the trigger term itself) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
