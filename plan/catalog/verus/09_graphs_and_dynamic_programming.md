# Verus 09 · Graphs and dynamic programming

Catalog section for `verus/medium|hard/09_graphs_and_dynamic_programming/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E104, E105, E106, M109; learner on M109: solved on the first `./check` run, 0 hints, about 10-12 min)

- **Graph shape.** Exec graphs are `g: &Vec<Vec<usize>>`. Specs are stated over `g.deep_view()` (`Seq<Seq<usize>>`). Lemmas about graphs take `g: Seq<Seq<usize>>` directly (E105, E106). Use the names `n`, `u`, `v`, `k` (k = position in a row), `p` (walk) and `s`, `t` (endpoints, in spec code). An edge list is `edges: &Vec<(usize, usize)>` with `edges[i] = (u, v)`.
- **Frozen spec fns.** Copy these verbatim from the pilot: `wf` (E104/M109 text, trigger `#[trigger] g[u][k]`), `edge` and `walk_from_to`/`reachable` (E105), `forward` (E106: `u < #[trigger] g[u][k] < g.len()`) and `targets(es, u)` (M109, recursive on `drop_last`). Problems declare plain `spec fn`, not `pub open`.
- **`is_walk` trigger: needs a decision.** E106 has `#[trigger] edge(g, p[i], p[i + 1])`. E105 and the catalog's Modeling rules have `edge(g, #[trigger] p[i], p[i + 1])`. I measured both on scratch copies:
  - E105's solution verifies under E106's trigger.
  - Under E105's trigger, E106's solution needs only the recursive call, so its R3 lesson (the named-index edge assert) disappears.
  - Recommendation: use E106's form everywhere and change E105 and the catalog rule to match.
- **File layout.**
  - Paths: `verus/easy/E1NN_name/` and `verus/medium|hard/09_graphs_and_dynamic_programming/XNNN_name/`. The cheatsheet links `ANNOTATION_EFFECTS.md` with `../../` (easy) or `../../../` (medium/hard).
  - `problem.rs` in order: header line `// ID | Title | time | tags`, GOAL, GUIDE (lists entries R1–Rn), `use vstd::prelude::*;`, `verus! {`, `/* SKELETON · fn_name … */`, `// BEGIN SPEC` … `// END SPEC`, stub, `} // verus!`, HINTS H1–H3 (H3 = the whole solution).
  - Preferred SKELETON position is directly above a BEGIN SPEC block that holds the spec fns plus the signature (E104, M109). The split form (E105, E106) is also accepted.
  - Stubs: `false // TODO`, `Vec::new() // TODO`, or an empty proof body.
  - The solution carries `// WHY:` comments on its non-obvious asserts.
- **SKELETON phrasing.**
  - Numbered steps, with the entry tags (R1 …, W1) right-aligned at the end of each step.
  - Then one paragraph `Checkpoints.`: "Without step N: <Verus message> on <clause>", one per removable step. The learner confirmed all five M109 checkpoints.
  - Quote Verus's headline: "postcondition not satisfied" (Verus also labels the clause "failed this postcondition"), "precondition not satisfied", "invariant not satisfied before loop" / "at end of loop body", "assertion failed".
- **Loop and bound-variable names.** Exec loop index: `i`. Bound variable for a restated requires: `j`. Bound variables over rows and entries: `x`, `k`. Never reuse the loop variable as a `forall` bound variable. The learner hit `forall|x| 0 <= x < x` when a draft SKELETON said "for x in 0..n"; it is fixed in M109 now.
- **Guide placeholder objects.** A guide never uses `g`, `edge`, `wf`, `walk` or `targets`. Its own spec fns are `pub open spec fn`.
  - E104: table `t: Vec<Vec<u8>>`, `all_small`, a price list.
  - E105: adjacency matrix `m: Seq<Seq<bool>>` with `linked`, `trail`, `trail_from_to`, `connected`.
  - E106: jump lengths `d: Seq<int>` with `hop`, `positive`, `hops`.
  - M109: `evens(s: Seq<u32>)`, `below(t, b)`, `t: Vec<Vec<u32>>`, `v`.
  - Later problems: tables are `t`, filter or recurrence specs get a non-graph name, and weighted or DP stand-ins use `u32`/`u64` cells.
- **Measured: bridge assert for exec reads.** An exec read `g[u][k]` does not fire `wf(g.deep_view())`. Bridge it with `assert(g.deep_view()[u as int][k as int] == v);`. Asserting the plain view `g[u as int][k as int] == v` verifies but fires nothing. The same bridge term is the witness for `g.deep_view()[u].contains(v)`.
- **Measured: no bridge for spec-level `g[x][k]`.** An invariant or `requires` with trigger `g[x][k]` (spec index on the Vec) gives `wf(g.deep_view())` with no bridge (M109 R5). Give every "entries < n" invariant that trigger.
- **Measured: `g[u].push(v)`.** It needs `u < g.len()`. The row count and every other row are known unchanged with no help (frame is automatic).
- **Measured: last-element recursive specs** (`targets`, and any DP spec over prefixes).
  - Each iteration needs `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i as int));`.
  - After the loop: `assert(s.subrange(0, s.len() as int) =~= s);`.
  - Write `subrange(0, i as int)`: a bare `usize` there mis-types, while `i + 1` is already `int`.
- **Measured: loop isolation.** `for` loops do not see the function's `requires`; restate them in the invariant.
- **Measured: rows built by push.** A loop that pushes `n` rows needs `g.len() == i` plus `forall|x: int| 0 <= x < i ==> #[trigger] g[x]@ == Seq::<usize>::empty()`. Without it the next loop's invariants fail "before loop".
- **Measured: walks and `drop_last`.**
  - `p.drop_last()`'s entries, length and `is_walk` are automatic.
  - Prove `reachable` by asserting the trigger term `walk_from_to(g, p, s, t)` at a concrete witness (e.g. `seq![a, b, c]`). Asserting its unfolded body gives no witness.
  - Name indices with `let i: int = p.len() - 2;` before `p[i + 1]`; `p[0 + 1]` mis-types.
  - Guard a recursive call with `if p.len() > 2` when the lemma `requires p.len() >= 2`.
- **`&mut` contracts** in guides are written `old(t)` / `final(t)` (verifies at this pin).
- **Learner friction to avoid.** `tools/check-file` accepts only problem, solution, guide and cheatsheet paths. It rejects scratch copies ("not a problem file"), so 5 learner calls ran nothing. Add one line to the guide header: "to try a checkpoint, edit problem.rs in place and restore it."
- **Timing.** M109 was measured at 1 verifier run, about 10-12 min, so the 10-15 min label is right. Mediums of similar size should need at most 5 SKELETON steps and at most 4 loop invariants each.

I edited no repository files. The trigger test used scratch copies under `/tmp/claude-1000/-home-leobwang-code-learn-fv-mini-ex/5935efc7-6df7-4337-b446-a02cf334d427/scratchpad/` (`e105a.rs`, `e106a.rs`, `e106b.rs`, `e106c.rs`).


**Scope:** Verified graph algorithms and dynamic programming on Vec-based inputs: adjacency lists (Vec<Vec<usize>>, weighted Vec<Vec<(usize, u64)>>), walks and reachability as spec predicates with ghost witnesses, search with termination arguments, union-find over a parent forest with a ghost representative map, and bottom-up, rolling-row, one-row, memoized, interval and all-pairs DP tables matched against frozen recurrence specs (or against the real optimum where it has a direct meaning). Boundary: generic Vec/slice sorts and searches belong to 03; Box/PPtr heaps and the binary heap itself to 06 (Dijkstra here uses an O(n^2) min-scan); Tracked/PCell resources to 07; bit-level encodings to 10.

**Libraries and features:** vstd::prelude (Vec views, nested views `g@[u]@`, `g.deep_view()`, Seq/Set/Map, `vec![x; n]`, Vec::clone/insert/set/push, nested `g[u].push(v)` and `t[i].set(j, x)`, `std::mem::swap`, `u64::checked_add`/`saturating_add`, Option/Result returns, `std::collections::VecDeque` push_back/pop_front); vstd::set_lib::{set_int_range, lemma_int_range, lemma_len_subset} for visited-set termination counts; `Seq::unique_seq_to_set` (no_duplicates => to_set().len() == len); `choose` for walk witnesses; recursive and mutually recursive spec fns with lexicographic `decreases`; recursive exec fns over `&mut Vec<Option<u64>>` and `&mut self` with a decreases measure read from Ghost fields; `#[derive(Clone, Copy, PartialEq, Eq)]` enums stored in Vec. Not available at this pin: `std::cmp::min/max`, `std::mem::take` (use if-else and mem::swap).

**Modeling rules** (every problem in this topic states these):

- A graph is `g: &Vec<Vec<usize>>` (adjacency lists); vertices are 0..n with n = g.len(); the spec view is `g.deep_view(): Seq<Seq<usize>>`. Well-formedness `wf(g)` (every neighbour < n, trigger `g[u][k]`) is a frozen `requires`. Multi-edges and self-loops are allowed unless a problem's spec says otherwise. Facts about `g@[u]@[k]` reach `wf(g.deep_view())` only through an explicit bridge assert such as `assert(g.deep_view()[u as int][k as int] == v)` (probed); cards must show it.
- Shared frozen definitions, copied verbatim into every problem that needs them: `edge(g, u, v)` = 0 <= u < n && 0 <= v < n && g[u].contains(v as usize); `is_walk(g, p)` = p.len() >= 1, every p[i] in range (trigger p[i]), and edge(g, p[i], p[i + 1]) for 0 <= i < p.len() - 1 (trigger p[i]); its length is p.len() - 1 edges; `walk_from_to(g, p, s, t)` = is_walk && p[0] == s && p.last() == t; `reachable(g, s, t)` = exists|p| #[trigger] walk_from_to(g, p, s, t).
- Weighted graphs are `Vec<Vec<(usize, u64)>>` (target, weight), weights capped by a literal in `requires` (w <= 1_000_000). Because multi-edges may carry different weights, a weighted walk is a vertex sequence p PLUS an edge-index sequence ks with ks.len() == p.len() - 1 and g[p[i]][ks[i]].0 == p[i + 1]; its weight is the recursive spec sum of g[p[i]][ks[i]].1. No floats anywhere.
- INF = u64::MAX is the sentinel for 'no walk / unreachable / impossible'. Every spec that uses it says in words and in the contract what INF means, and exec code must never compute INF + w. Where a recurrence itself adds possibly-infinite values (Floyd-Warshall), the frozen spec uses saturating `plus_inf(a, b)` = INF if a or b is INF or a + b >= INF, else a + b.
- Acyclicity, when it is a precondition (DAG DP), is the frozen `forward(g)` predicate: every edge u -> v has u < v < n. This fixes a topological order so DP problems do not also need a topological sort; general DAGs appear only in the Kahn hard problem.
- Topological order is the frozen `is_topo(g, ord)`: every ord[i] < n, ord has no duplicates, every v < n occurs in ord (exists i, ord[i] == v), and edge(ord[i], ord[j]) ==> i < j. Coverage is stated directly (not as ord.len() == n) so that no problem needs a pigeonhole argument; len == n is a consequence, noted in words.
- DP problems freeze the recurrence as a recursive spec fn over prefix lengths or indices with an explicit `decreases` (lexicographic when two spec fns call each other); the exec table must equal it entrywise. Recurrences that are themselves the definition (LCS, edit distance, knapsack, subset sum, Floyd-Warshall) are the specification; problems whose optimum has a direct meaning (max subarray) state the meaning (exists witness + forall bound) instead.
- Overflow is excluded by literal size caps in `requires` (n <= 1_000_000, values <= 1_000_000_000, ...); counts that grow exponentially are taken mod P = 1_000_000_007 (spec fn `modulus()`), so u64 sums of two residues never overflow.
- Termination is required of every exec fn: `#[verifier::exec_allows_no_decreases_clause]` is never used, because partial correctness would admit `loop {}`. Search loops terminate by a ghost visited Set whose size is bounded by n (set_lib lemmas). Do not write `s.finite()` (deprecated at this pin: every Set is finite).
- Safety only: postconditions about the returned values; no complexity or liveness claims. Path compression is specified by its observable effect (x points directly at its root after find); union-find's forest representation is forced by a frozen `link` that writes exactly one parent entry.
- Exec min/max are written `if a <= b { a } else { b }` (std::cmp::min is unsupported); index arithmetic like `p[i + 1]` uses a named `i: int` (a bare `p[0 + 1]` mis-types).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E104 | Neighbour lookup in adjacency lists | easy | 1-2 min |  |
| E105 | Reachability by an explicit walk | easy | 1-2 min |  |
| E106 | Forward edges never return | easy | 2-3 min |  |
| M109 | Adjacency lists from an edge list | medium | 10-15 min |  |
| M110 | In-degree of every vertex | medium | 15-20 min |  |
| M111 | Check a topological order | medium | 15-20 min |  |
| M112 | Expand one BFS frontier | medium | 15-20 min |  |
| M113 | Quick-find union | medium | 10-15 min |  |
| M114 | Count paths in a DAG, bottom-up | medium | 15-20 min |  |
| M115 | Longest path in a DAG, memoized | medium | 15-20 min |  |
| M116 | Minimum number of coins | medium | 15-20 min |  |
| M117 | Maximum subarray sum (Kadane) | medium | 15-20 min |  |
| M118 | Subset-sum table | medium | 15-20 min |  |
| M119 | Longest palindromic subsequence (interval DP) | medium | 15-20 min |  |
| M120 | All-pairs shortest paths (Floyd-Warshall) | medium | 15-20 min |  |
| H057 | LCS length by DP | hard | 45-90 min | H10 |
| H058 | 0/1 knapsack in one array | hard | 45-90 min |  |
| H059 | Edit distance with an edit script | hard | 1-2 h |  |
| H060 | BFS shortest distances | hard | 1-2 h |  |
| H061 | Union-find with path compression | hard | 1-2 h |  |
| H062 | Dijkstra, dense O(n^2) version | hard | 1-2 h |  |
| H063 | Kahn's algorithm with a cycle certificate | hard | 1.5-2 h |  |

#### E104 · Neighbour lookup in adjacency lists

`neighbour_lookup` · easy · 1-2 min

- **Spec:** Given wf(g.deep_view()), mark.len() == g.len(), u < g.len() and k < g[u].len(), `fn neighbour_mark(g: &Vec<Vec<usize>>, mark: &Vec<bool>, u: usize, k: usize) -> (r: bool)` returns the mark of the k-th neighbour of u: ensures r == mark@[g@[u as int]@[k as int] as int] and edge(g.deep_view(), u as int, g@[u as int]@[k as int] as int).
- **Constructs:** nested Vec view g@[u]@[k], deep_view, bridge assert to instantiate a two-variable wf forall and a contains witness
- **Notes:** Probed: `let v = g[u][k]; mark[v]` alone FAILS (index precondition and edge postcondition); adding `assert(g.deep_view()[u as int][k as int] == v);` verifies. Stub `false // TODO` fails. Lesson: g@[u]@ and g.deep_view()[u] are equal but the verifier must be shown the term that triggers wf.

#### E105 · Reachability by an explicit walk

`two_hop_reachable` · easy · 1-2 min

- **Spec:** With the shared definitions edge / is_walk / walk_from_to / reachable over g: Seq<Seq<usize>>, prove `proof fn two_hop(g: Seq<Seq<usize>>, a: int, b: int, c: int)` requires edge(g, a, b), edge(g, b, c); ensures reachable(g, a, c).
- **Constructs:** reachable as an exists over walks, supplying the walk witness seq![a, b, c] so the walk_from_to trigger fires
- **Notes:** Probed: empty body fails; `let p = seq![a, b, c]; assert(walk_from_to(g, p, a, c));` verifies. Introduces the frozen walk vocabulary used by BFS and Dijkstra. Replaces the draft's relax_with_infinity, which duplicated E05 (saturating add / u64::MAX comparison).

#### E106 · Forward edges never return

`forward_edges_no_cycle` · easy · 2-3 min

- **Spec:** With forward(g) (every g[u][k] satisfies u < g[u][k] < g.len()) and is_walk(g, p) with p.len() >= 2, prove `proof fn forward_walk_increases(g: Seq<Seq<usize>>, p: Seq<int>)` ensures p[0] < p.last(). Corollary in words: a forward graph has no cycle.
- **Constructs:** induction over a walk with decreases p.len() and p.drop_last(), naming the index as int to fire the edge trigger
- **Notes:** Probed by the draft: empty body fails; solution is a recursive call on p.drop_last() (when p.len() > 2) plus `let i: int = p.len() - 2; assert(edge(g, p[i], p[i + 1]));`. Card must warn that `p[0 + 1]` mis-types (re-confirmed). Walk push/concat lemmas are automatic, so they are guide facts, not exercises.

#### M109 · Adjacency lists from an edge list

`adjacency_from_edge_list` · medium · 10-15 min

- **Spec:** `fn build_adjacency(n: usize, edges: &Vec<(usize, usize)>) -> (g: Vec<Vec<usize>>)` requires every edges[i].0 < n and edges[i].1 < n; ensures g.len() == n, wf(g.deep_view()) and, for every u < n, g@[u]@ == targets(edges@, u), where the frozen spec `targets(es, u)` (recursive on drop_last) is the sequence of es[i].1 with es[i].0 == u, in edge-list order.
- **Constructs:** nested mutation g[u].push(v), vec of empty rows built by push, drop_last =~= unfolding of a recursive spec, per-row forall invariant
- **Notes:** Exact spec (order and multiplicity pinned by targets) rules out deduplicating or contains-only answers. Invariant: forall u < n: g[u]@ == targets(edges@.subrange(0, i), u); needs `assert(edges@.subrange(0, i + 1).drop_last() =~= edges@.subrange(0, i))`. wf follows from a second invariant (every row entry < n).

#### M110 · In-degree of every vertex

`in_degrees` · medium · 15-20 min

- **Spec:** `fn in_degrees(g: &Vec<Vec<usize>>) -> (d: Vec<u64>)` requires wf, g.len() <= 1_000_000 and every g[u].len() <= 1_000_000; ensures d.len() == g.len() and d[v] == indeg(g.deep_view(), v) for every v < n, where indeg(g, v) = in_upto(g, n, v), in_upto(g, u, v) = sum over u' < u of count(g[u'], v) and count(s, v) counts occurrences of v in s (both frozen recursive specs), so multi-edges count with multiplicity.
- **Constructs:** nested loops over ragged rows, two nested recursive count specs, per-bucket invariant with one bucket changing, overflow bound by lemma
- **Notes:** Unlike M40 (byte histogram over one flat Vec) the count is two-level over ragged rows and needs a bound lemma. Invariant: d[v] == in_upto(g, u, v) + count(g[u]@.subrange(0, k), v) for all v. Overflow: count(s, v) <= s.len() and in_upto(g, u, v) <= u * 1_000_000 (literal multiplier, linear). Groundwork for the Kahn hard problem.

#### M111 · Check a topological order

`topological_order_check` · medium · 15-20 min

- **Spec:** `fn is_topological_order(g: &Vec<Vec<usize>>, ord: &Vec<usize>) -> (r: bool)` requires wf and g.len() <= 1_000_000; ensures r <==> is_topo(g.deep_view(), ord@), with the frozen is_topo: every ord[i] < n, no duplicates, every v < n occurs in ord, and for all i, j: edge(ord[i], ord[j]) ==> i < j.
- **Constructs:** position array vec![n; n] with n as the 'not yet seen' sentinel, duplicate and coverage detection, double loop over all edges, <==> with explicit counterexample witnesses on each false branch
- **Notes:** Trap: every `return false` needs a witness (the out-of-range index, the duplicate pair, the missing vertex, the backward edge's indices). Invariant pos[ord[i]] == i turns the edge condition into pos[u] < pos[v]. A long ord with entries in range must contain a duplicate, but the exec finds it, so no pigeonhole proof is needed. Self-loop u -> u makes every order invalid, which the spec states correctly.

#### M112 · Expand one BFS frontier

`bfs_frontier_expand` · medium · 15-20 min

- **Spec:** `fn expand(g: &Vec<Vec<usize>>, vis: &mut Vec<bool>, frontier: &Vec<usize>) -> (next: Vec<usize>)` requires wf, old(vis).len() == g.len(), every frontier[i] < n; ensures final(vis).len() == n; for every v < n, final(vis)[v] == (old(vis)[v] || exists i: edge(g.deep_view(), frontier[i], v)); next@.no_duplicates(); and for every v, next@.contains(v) <==> (v < n && final(vis)[v] && !old(vis)[v]) (next lists exactly the newly discovered vertices).
- **Constructs:** &mut Vec<bool> marked set, nested loop frontier x ragged row, exists-witness invariant (index pair), no_duplicates of a pushed Vec via 'every entry already marked'
- **Notes:** Reshaped from the draft's bfs_reachable_sound, which needed soundness + closedness (membership-in-queue exists invariant) + ghost-Set termination: honestly 25-45 min, over the medium band. One layer has no termination issue and is the building block of the layered BFS hard. Spec rules out marking everything (exact characterisation of final vis) and returning a superset (next == new marks). Invariant: vis[v] == old[v] || exists i < fi: edge(frontier[i], v) || exists k < ki: g[frontier[fi]][k] == v; every next entry is marked and was unmarked in old(vis).

#### M113 · Quick-find union

`quick_find_union` · medium · 10-15 min

- **Spec:** Disjoint sets as labels id: Vec<usize>, same(id, x, y) = id[x] == id[y]. `fn union(id: &mut Vec<usize>, a: usize, b: usize)` requires a, b < old(id).len(); ensures length unchanged and for all x, y < n: same(final, x, y) <==> same(old, x, y) || (same(old, x, a) && same(old, y, b)) || (same(old, x, b) && same(old, y, a)).
- **Constructs:** relabelling loop with &mut Vec, saving id[a]/id[b] before the loop, two-variable forall postcondition over old/final
- **Notes:** Classic trap: reading id[a] inside the loop after it has been overwritten. Spec forbids merging more than the two classes and forbids splitting. Contrast with the union-find hard (forest + path compression, where a frozen single-write link rules out this quick-find representation).

#### M114 · Count paths in a DAG, bottom-up

`dag_path_count_mod` · medium · 15-20 min

- **Spec:** With forward(g), g.len() <= 1_000_000 and t < g.len(), `fn count_paths(g: &Vec<Vec<usize>>, t: usize) -> (c: Vec<u64>)` ensures c.len() == g.len() and c[u] == npaths(g.deep_view(), t, u) for all u < n, where npaths(u) = 1 if u == t, else nsum(u, g[u].len()), and nsum(u, k) = (nsum(u, k - 1) + npaths(g[u][k - 1])) % 1_000_000_007 (frozen, mutually recursive, guard u < v < n inside nsum), so multi-edges count separately.
- **Constructs:** table filled in decreasing u (reverse topological order), inner fold over an adjacency list matching a mutually recursive spec, mod arithmetic keeping u64 sums < 2P
- **Notes:** Spec decreases must be `g.len() - u, if 0 <= u < g.len() { g[u].len() + 1 } else { 0 }` (probed; constant second component fails). forward(g) makes the guard vacuous for the exec. Table invariant: forall x > u: c[x] == npaths(x). The spec is the recurrence; that it counts walks is stated in words only.

#### M115 · Longest path in a DAG, memoized

`dag_longest_path_memo` · medium · 15-20 min

- **Spec:** With forward(g) and g.len() <= 1_000_000, `fn longest(g: &Vec<Vec<usize>>, u: usize, memo: &mut Vec<Option<u64>>) -> (r: u64)` requires u < n, old(memo).len() == n and every Some entry of old(memo) at x equals lp(g, x); ensures r == lp(g.deep_view(), u), memo length kept, and every Some entry of final(memo) equals lp. lp(u) = max over neighbours v of lp(v) + 1, 0 for a sink (frozen, mutual with lpmax over the list).
- **Constructs:** top-down recursive exec fn with decreases g.len() - u, &mut memo threaded through recursion, memo-soundness invariant, bound lemma lp(u) <= n - u for the + 1
- **Notes:** Probed by the draft: full solution ~40 lines verified at rlimit 10. The `decreases` line sits between two spec regions so the learner writes it. Overflow needs lp_le (two mutually inductive proof fns, same decreases as the specs). Lesson differs from path counting: top-down recursion with a mutable memo vs bottom-up table.

#### M116 · Minimum number of coins

`coin_change_min_coins` · medium · 15-20 min

- **Spec:** Coins: Vec<usize>, all >= 1; amount <= 1_000_000. `fn min_coins(coins: &Vec<usize>, amount: usize) -> (r: u64)` ensures (mc(coins@, amount) is None ==> r == u64::MAX) and (mc(coins@, amount) == Some(x) ==> r == x), where mc(c) = mcj(c, coins.len()) and mcj(c, j) = Some(0) if c == 0, None if j == 0, else the better of mcj(c, j - 1) and mc(c - coins[j - 1]) + 1 when 1 <= coins[j - 1] <= c (frozen; mc decreases c, coins.len() + 1, mcj decreases c, j).
- **Constructs:** 1D table with INF sentinel mirroring an Option-valued spec, inner min over coins, bound invariant dp[c] != INF ==> dp[c] <= c
- **Notes:** Spec termination probed (r7_twohop.rs). Trap: dp[c - coin] + 1 when dp[c - coin] == INF. The bound lives in the table invariant (no separate lemma). This is the topic's INF-sentinel exercise (replaces the dropped easy relax).

#### M117 · Maximum subarray sum (Kadane)

`max_subarray_kadane` · medium · 15-20 min

- **Spec:** `fn max_subarray(a: &Vec<i32>) -> (r: i64)` requires 1 <= a.len() <= 0x7FFF_FFFF; ensures there exist 0 <= i < j <= n with sum(a@.subrange(i, j)) == r, and for all 0 <= i < j <= n, sum(a@.subrange(i, j)) <= r (sum: frozen recursive spec over Seq<i32> returning int, on drop_last). Nonempty subarrays only.
- **Constructs:** DP proved against the real optimum (exists witness + forall bound) rather than a recurrence, ghost witness indices, suffix-sum lemma sum(i..k+1) == sum(i..k) + a[k], i64 bound lemma
- **Notes:** Invariants: cur == best sum of a subarray ending at k (with ghost start index), best == best subarray inside a[0..k] (with ghost witness pair). Overflow: |sum(s)| <= s.len() * 2^31 < 2^62 (induction; literal multiplier). All-negative input returns the largest element. Differs from M44 (plateau) by the suffix-sum DP step.

#### M118 · Subset-sum table

`subset_sum_table` · medium · 15-20 min

- **Spec:** `fn subset_sum_table(w: &Vec<usize>, s_max: usize) -> (t: Vec<Vec<bool>>)` requires s_max <= 100_000, w.len() <= 1_000; ensures t.len() == w.len() + 1, every row has length s_max + 1, and t[i][s] == ss(w@, i, s) for all i <= n, s <= s_max, where ss(w, 0, s) = (s == 0) and ss(w, i, s) = ss(w, i-1, s) || (w[i-1] <= s && ss(w, i-1, s - w[i-1])).
- **Constructs:** 2D table built by pushing completed rows, nested-view invariant t@[k]@[s], row construction reading the previous row by index
- **Notes:** The one problem that keeps the whole 2D table bottom-up (contrast: LCS keeps one row, knapsack updates one row in place, edit distance keeps the table for traceback). Reading t[i - 1] while building row i needs the outer invariant over all earlier rows.

#### M119 · Longest palindromic subsequence (interval DP)

`longest_palindromic_subsequence` · medium · 15-20 min

- **Spec:** `fn lps(a: &Vec<u8>) -> (r: u64)` requires a.len() <= 10_000; ensures r == lps_spec(a@, 0, a.len()), where lps_spec(a, i, len) (frozen, decreases len) is 0 for len 0, 1 for len 1, lps_spec(a, i+1, len-2) + 2 when a[i] == a[i+len-1], else max(lps_spec(a, i+1, len-1), lps_spec(a, i, len-1)).
- **Constructs:** interval DP iterated by length, rows indexed by length with row len of size n - len + 1, dependency two rows back, index arithmetic i + len - 1 with usize
- **Notes:** Teaches iteration order by interval length (not by prefix). Keep rows[len - 1] and rows[len - 2] (or the whole table). Bound lps_spec(i, len) <= len carried in the row invariant.

#### M120 · All-pairs shortest paths (Floyd-Warshall)

`floyd_warshall_layers` · medium · 15-20 min

- **Spec:** Input: an n x n matrix d0: Vec<Vec<u64>> (u64::MAX = no edge), n <= 1_000. `fn floyd_warshall(d0: &Vec<Vec<u64>>) -> (d: Vec<Vec<u64>>)` requires every row has length n; ensures d has n rows of length n and d[i][j] == fw(d0.deep_view(), n, i, j) for all i, j < n, where fw(k = 0) = d0[i][j] and fw(k) = min(fw(k-1, i, j), plus_inf(fw(k-1, i, k-1), fw(k-1, k-1, j))) (frozen, decreases k; plus_inf saturates at INF). Each round k builds a fresh matrix from the previous one.
- **Constructs:** three-index recurrence, matrix of rows rebuilt per round (rolling 2D table), INF-aware saturating min-plus step, triple-nested invariants over deep_view
- **Notes:** New: replaces the draft's lis_quadratic, which duplicated coin change's 'best over earlier entries' shape; the graph side lacked an all-pairs DP. Spec and step probed (r8_fw.rs). Out-of-place rounds keep it medium; the in-place version (row/column k unchanged in round k) is a possible later hard. The spec is the recurrence; that it equals the shortest-walk weight is stated in words only.

#### H057 · LCS length by DP

`lcs_dp` · hard · 45-90 min, was H10

- **Spec:** lcs(a, b, i, j) (frozen, decreases i + j) is the length of a longest common subsequence of a[..i] and b[..j]; `fn lcs_len(a: &Vec<u8>, b: &Vec<u8>) -> (r: u64)` requires a.len(), b.len() <= 1_000_000 and ensures r == lcs(a@, b@, a.len() as nat, b.len() as nat), computed bottom-up keeping one row of the table at a time (row i from row i - 1).
- **Constructs:** recursive spec on prefixes with decreases i + j, rolling rows replaced whole, table invariant over a row, bound lemma lcs <= i for the + 1
- **Milestones:**
  1. lemma_lcs_le: lcs(a, b, i, j) <= i (induction with decreases i + j on the three smaller pairs).
  2. next_row: row i - 1 in (prev[j] == lcs(i - 1, j)), row i out (cur[j] == lcs(i, j)).
- **Notes:** Absorbed from verus/hard/H10_lcs_dp.rs (title 'LCS length by DP'; spec region kept byte-identical). Migration to the folder format drops the REFERENCE card and NOTE line; the NOTE (restate b.len() <= 1_000_000 in loop invariants) moves into the guide's checkpoints. Solution path (existing, verified): row 0 of zeros, then `for i in 1..a.len() + 1 { prev = next_row(a, b, &prev, i); }`, answer prev[b.len()]. Placed first among the hards: it is the DP entry point.

#### H058 · 0/1 knapsack in one array

`knapsack_01_one_row` · hard · 45-90 min

- **Spec:** `fn knapsack(w: &Vec<usize>, v: &Vec<u64>, cap: usize) -> (r: u64)` requires w.len() == v.len() <= 1_000_000, cap <= 1_000_000, every v[i] <= 1_000_000_000; ensures r == knap(w@, v@, w.len(), cap), where knap(w, v, 0, c) = 0 and knap(w, v, i, c) = knap(i-1, c) if w[i-1] > c, else max(knap(i-1, c), knap(i-1, c - w[i-1]) + v[i-1]). The exec keeps a single Vec<u64> of length cap + 1 updated in place.
- **Constructs:** in-place DP with a descending inner loop, mixed-level split invariant, value bound lemma knap(i, c) <= i * 1_000_000_000 (literal multiplier, linear)
- **Milestones:**
  1. Bound lemma: knap(w, v, i, c) <= i * 1_000_000_000 (induction on i).
  2. Mixed-level invariant of the inner loop: entries above the cursor are already knap(i + 1, .), entries at or below it are still knap(i, .).
  3. One item pass: if dp[c] == knap(i, c) for all c on entry, after the descending pass dp[c] == knap(i + 1, c) for all c (entries below w[i] are unchanged and already correct).
- **Notes:** Lesson: why the inner loop must descend (ascending reuses item i, i.e. unbounded knapsack, and the spec fails on a 1-item instance). Solution path: dp = vec![0; cap + 1]; for each item, `let mut c = cap + 1; while c > w[i] { c -= 1; dp[c] = max(dp[c], dp[c - w[i]] + v[i]); }` with decreases c; return dp[cap]. Traps: `c -= 1` at 0, w[i] > cap, w[i] == 0 (dp[c - 0] is dp[c] itself, still correct).

#### H059 · Edit distance with an edit script

`edit_distance_with_script` · hard · 1-2 h

- **Spec:** Frozen enum Op { Keep, Sub(u8), Ins(u8), Del }; frozen spec apply(ops, a) -> Option<Seq<u8>> consumes a from the front (Keep emits a[0], Sub(x) emits x, both consume a[0]; Ins(x) emits x; Del consumes a[0]; Keep/Sub/Del on empty a is None; empty ops gives Some(empty) only when a is empty, else None); cost(ops) counts non-Keep ops; ed(a, b, i, j) = j if i == 0, i if j == 0, ed(i-1, j-1) if a[i-1] == b[j-1], else 1 + min(ed(i-1, j), ed(i, j-1), ed(i-1, j-1)) (decreases i + j). `fn edit_script(a: &Vec<u8>, b: &Vec<u8>) -> (res: (u64, Vec<Op>))` requires a.len(), b.len() <= 10_000; ensures res.0 == ed(a@, b@, a.len(), b.len()), apply(res.1@, a@) == Some(b@) and cost(res.1@) == res.0.
- **Constructs:** full 2D table (rows pushed), traceback loop from (n, m) to (0, 0) prepending ops with Vec::insert(0, op), suffix invariant over apply, cost accounting against the table, Copy enum in Vec
- **Milestones:**
  1. Table: t[i][j] == ed(a, b, i, j) for all i <= n, j <= m, with the bound ed(i, j) <= i + j.
  2. Prepend lemma: apply(seq![op] + ops, a.subrange(i - 1, n)) unfolds one step (Keep/Sub/Del consume a[i - 1], Ins does not).
  3. Traceback invariant at (i, j): apply(ops, a[i..n]) == Some(b[j..m]) and cost(ops) + ed(i, j) == ed(n, m).
  4. Base cases: from (i, 0) emit i Del, from (0, j) emit Ins of b[0..j].
- **Notes:** Fixed in review: the draft's apply had no rule for ops running out or for Keep/Del on an empty input; now Option-valued and must consume all of a, so a script cannot leave a free untouched suffix. The number is tied to a concrete witness, so a wrong table cannot pass. Optimality over all scripts is not claimed (the recurrence is the definition). Solution path: fill the table by pushing rows, then walk back choosing a neighbour that achieves t[i][j]; Op enum, apply and ops.insert(0, o) probed (draft p11_ops.rs).

#### H060 · BFS shortest distances

`bfs_shortest_distances` · hard · 1-2 h

- **Spec:** `fn bfs(g: &Vec<Vec<usize>>, s: usize) -> (dist: Vec<u64>)` requires wf, s < n, n <= 1_000_000; ensures dist.len() == n, dist[s] == 0; for every v, dist[v] == u64::MAX <==> !reachable(g, s, v); every finite dist[v] has a walk from s to v with exactly dist[v] edges; and every walk p from s to v has p.len() - 1 >= dist[v].
- **Constructs:** layered or queue BFS, potential certificate dist[w] <= dist[u] + 1 on processed edges, walk induction, choose witnesses, ghost visited Set + set_lib for termination
- **Milestones:**
  1. Potential lemma: if dist[s] == 0 and every edge u -> w with dist[u] finite has dist[w] <= dist[u] + 1, then every walk from s to v ends at a finite vertex and has length >= dist[v] (induction on the walk via drop_last).
  2. Layer (or queue) invariant: discovered vertices are exactly those with finite dist; dist on the frontier/queue is d (queue: nondecreasing, last <= first + 1); every vertex of an earlier layer has all out-edges satisfying the potential inequality.
  3. Witnesses: every finite dist[v] has a walk of exactly dist[v] edges (choose for the parent's walk, push v).
  4. Termination: ghost Set of discovered vertices strictly grows each nonempty layer and is a subset of 0..n (set_lib lemma_len_subset).
- **Notes:** Solution path: layered BFS calling the bfs_frontier_expand medium per layer (dist = d for the new vertices), or a queue BFS with dist as the visited marker; at exit every discovered vertex is processed, so the potential lemma gives optimality and unreachable <==> INF. Shares the potential-certificate idea with Dijkstra; the BFS lesson is the layer/monotone-queue invariant with unit weights.

#### H061 · Union-find with path compression

`union_find_path_compression` · hard · 1-2 h

- **Spec:** Frozen struct UnionFind { parent: Vec<usize>, rank: Ghost<Seq<nat>>, max_rank: Ghost<nat>, rep: Ghost<Seq<int>> }; learner writes spec fn wf(&self). new(n) ensures wf, parent.len() == n and rep[x] == x; find(&mut self, x) ensures wf, result == old rep[x], rep unchanged, final parent[x] == result and parent[result] == result; link(&mut self, ra, rb) requires wf, ra != rb both roots (parent[ra] == ra, parent[rb] == rb) and ensures wf, final parent == old parent with exactly one entry updated (parent.update(ra, rb) or parent.update(rb, ra)) and rep merges the classes of ra and rb, nothing else; union(&mut self, a, b) ensures wf and the same-class relation of rep changes exactly as in quick-find union.
- **Constructs:** learner-written struct invariant over a parent forest, recursive &mut self method with decreases on Ghost fields, ghost rank/rep updates with Seq::new, trigger management on parent[x], single-write link spec that rules out a quick-find representation
- **Milestones:**
  1. wf: parent[x] < n, rep[x] == rep[parent[x]], parent[x] == x ==> rep[x] == x, parent[x] != x ==> rank[x] < rank[parent[x]], rank[x] <= max_rank, all under one trigger self.parent[x].
  2. find: recursive with decreases old(self).max_rank@ - old(self).rank@[x]; returns a root r with rank[r] >= rank[x] and rep[x] == r.
  3. Compression step: parent.set(x, r) keeps wf (frame argument for the other entries, forced with `let _ = old(self).parent[y]`).
  4. link: parent.set(ra, rb), ghost rank[rb] := max(rank[rb], rank[ra] + 1), max_rank raised if needed, rep' = Seq::new(n, |y| if rep[y] == ra { rb } else { rep[y] }); union = find, find, link when different.
- **Notes:** Probed in review (r6_uf_link.rs): find with path compression AND the single-write link with a ghost max_rank verify at rlimit 10, 2 verified. This resolves the draft's open question on rank bounds (ghost max_rank field, so no union-by-rank size argument) and closes a loophole: with only find/union specs, a quick-find implementation (parent = class label, O(n) relabel) passed every clause. Splitting wf into several foralls triggered on rep caused an rlimit blow-up in the draft's probe.

#### H062 · Dijkstra, dense O(n^2) version

`dijkstra_dense` · hard · 1-2 h

- **Spec:** `fn dijkstra(g: &Vec<Vec<(usize, u64)>>, s: usize) -> (dist: Vec<u64>)` requires wf (targets < n), s < n, n <= 100_000, every weight <= 1_000_000; ensures dist.len() == n, dist[s] == 0; every finite dist[v] is the weight of some weighted walk (vertex seq + edge-index seq, per the modeling rules) from s to v; for every edge (u -> v, w) with dist[u] finite, dist[v] <= dist[u] + w; and for every weighted walk from s to v, dist[v] != u64::MAX and dist[v] <= its weight (so dist[v] == u64::MAX iff v is unreachable).
- **Constructs:** settled flags with min-scan selection, settled <= unsettled invariant, edge constraint for settled vertices, weighted walk witnesses via choose, ghost counter bound dist <= cnt * 1_000_000 (linear), weighted potential lemma, ghost settled Set for termination
- **Milestones:**
  1. Weighted potential lemma: dist[s] == 0 and dist[v] <= dist[u] + w on every edge out of a finite u imply every weighted walk from s to v ends finite with weight >= dist[v] (walk induction).
  2. Selection invariant: every settled dist is <= every unsettled dist, and a settled dist never changes afterwards (relaxing from u gives dist[u] + w >= dist[u] >= every settled value).
  3. Bound invariant: every finite dist[v] <= cnt * 1_000_000 where cnt is the ghost number of settled vertices, so dist[u] + w never overflows (n * W = 10^11).
  4. Termination and exit: each round settles a new finite vertex or exits (ghost settled Set, set_lib); at exit every finite vertex is settled, so the edge constraint holds everywhere.
- **Notes:** Fixed in review: walk weight was ambiguous with multi-edges of different weights (now vertex + edge-index sequences), and the lower-bound clause now also says dist[v] is finite for reachable v. Solution path: loop: scan for the unsettled vertex with least finite dist (break if none), settle it, relax its out-edges with an INF-aware comparison; invariants as in the milestones. Binary-heap version deferred to after topic 06.

#### H063 · Kahn's algorithm with a cycle certificate

`kahn_toposort_or_cycle` · hard · 1.5-2 h

- **Spec:** `fn topo_sort(g: &Vec<Vec<usize>>) -> (r: Result<Vec<usize>, Vec<bool>>)` requires wf, n <= 1_000_000, each g[u].len() <= 1_000_000; r is Ok(ord) ==> is_topo(g, ord@) (frozen, as in the topological-order check: in range, no duplicates, covers 0..n, edges go forward); r is Err(rem) ==> rem.len() == n, some rem[v] is true, and every v with rem[v] has some u with rem[u] and edge(u, v) (a nonempty set where every vertex has a predecessor inside it, which forces a cycle).
- **Constructs:** in-degree array tracking edges from not-yet-removed vertices (two-level count spec), queue of zero in-degree vertices, removed/queued flags giving distinctness and coverage, positive count ==> exists predecessor lemma, ghost Set termination
- **Milestones:**
  1. Initial in-degrees equal indeg_alive(g, all alive, v) (reuse the in-degree medium).
  2. Removal lemma: removing u lowers indeg_alive(g, alive, v) by count(g[u], v) for every v.
  3. Certificate lemma: indeg_alive(g, alive, v) > 0 <==> exists u with alive[u] and edge(u, v).
  4. Queue invariant: queued vertices are alive with in-degree 0 and queued once; ord lists exactly the removed vertices; no alive vertex has an edge into a removed one; edge(ord[i], ord[j]) ==> i < j.
- **Notes:** Solution path: compute in-degrees, enqueue zeros, pop/append/decrement neighbours (inner invariant d[v] == indeg_alive + count(g[u][k..], v), so no underflow), enqueue on hitting zero; termination by a ghost Set of queued vertices (subset of 0..n); at the end scan the removed flags: if all removed return Ok(ord) (coverage from the flags, no pigeonhole thanks to the coverage form of is_topo), else Err(not removed) using the certificate lemma. Riskiest hard: if the pilot overruns 2 h, freeze indeg_alive and the statements of the removal and certificate lemmas in the skeleton so the learner proves them and the queue invariants only.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| nested Vec view and indexing g@[u]@[k], g[u][k], g[u].len() with a two-variable wf forall | yes | draft p1_nested.rs: `forall\|u: int, k: int\| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u]@[k] < g.len()` + `let v = g[u][k]; mark[v]` verified |
| deep_view on Vec<Vec<usize>> with wf stated over g.deep_view() (re-verified, easy E-lookup) | yes | r1_easy_lookup.rs: body `let v = g[u][k]; mark[v]` FAILS (precondition of mark[v] + edge postcondition); r1b.rs adding `assert(g.deep_view()[u as int][k as int] == v);` verifies (1 verified). So the easy is not automatic and its lesson is that one bridge assert. |
| nested mutation g[u].push(v) and t[i].set(j, x) with precise frame specs | yes | draft p2_nestedmut.rs: `g[u].push(v)` ensures `final(g)@[u as int]@ == old(g)@[u as int]@.push(v)`; `t[i].set(j, 5)` ensures `.update(j as int, 5)` verified |
| std::mem::swap on a Vec row | yes | draft p2_nestedmut.rs: `std::mem::swap(&mut row, &mut t[i]);` verified |
| std::mem::take (re-verified) | **no** | r5_take.rs: rejected, verifier suggests `pub assume_specification<T> [std::mem::take] (_0: &mut T) -> T` (forbidden in learner code). Use mem::swap or clone. |
| std::cmp::min / max (re-verified) | **no** | r4_minmax.rs: rejected, suggests `pub assume_specification<T> [std::cmp::min] (_0: T, _1: T) -> T`. Problems use `if a <= b { a } else { b }`. |
| vec![x; n], Vec::clone, tuple elements in Vec<Vec<(usize, u64)>> | yes | draft p2_nestedmut.rs: `vec![false; n]` ensures `r@ == Seq::new(n as nat, \|i: int\| false)`; `let (v, w) = g[u][k];` verified |
| u64::checked_add, u64::saturating_add, Result return | yes | draft p2_nestedmut.rs verified; re-used in r8_fw.rs: `a.saturating_add(b)` inside `step` proving `r == min2(c, plus_inf(a, b))` verified |
| std::collections::VecDeque push_back / pop_front with view (re-verified) | yes | r2_vecdeque.rs: `use std::collections::VecDeque;` (before verus!), `d.push_back(x); d.push_back(y); assert(d@ == seq![x, y]); let r = d.pop_front(); assert(d@ == seq![y]);` ensures r == Some(x): 1 verified |
| walk extension / concatenation lemmas (tier check) | yes | draft p3_walk.rs, p4_concat.rs: is_walk(g, p.push(v)) and is_walk(g, p + q.drop_first()) verify with an EMPTY body, so they are guide facts, not exercises |
| proving reachable by an explicit walk witness (new easy) | yes | r7_twohop.rs: `two_hop_empty` with empty body FAILS (postcondition not satisfied); `let p = seq![a, b, c]; assert(walk_from_to(g, p, a, c));` verifies. Also confirmed `assert(p[0 + 1] == b)` is a type error (mismatched types). |
| induction over a walk via drop_last (forward edges => p[0] < p.last()) | yes | draft p5_forward.rs / p5b.rs: empty-body stub fails; recursive call on p.drop_last() + `let i: int = p.len() - 2; assert(edge(g, p[i], p[i + 1]));` verifies |
| choose a walk witness and extend it (BFS soundness) | yes | draft p9b.rs: `let p = choose\|p: Seq<int>\| #[trigger] walk_from_to(gs, p, s as int, u as int); assert(walk_from_to(gs, p.push(w as int), s as int, w as int));` verified |
| vstd::set_lib set_int_range / lemma_int_range / lemma_len_subset (re-verified) | yes | r3_setlib.rs: `use vstd::set_lib::*;` `let r = set_int_range(0, n); lemma_int_range(0, n); lemma_len_subset(s, r);` proves s.len() <= n (verified). Warning: `Set::finite` is deprecated (every Set is finite) - do not put it in specs. |
| Seq::unique_seq_to_set | yes | r3_setlib.rs: `requires p.no_duplicates() ensures p.to_set().len() == p.len() { p.unique_seq_to_set(); }` verified (available if a solution wants a counting argument; no spec needs it) |
| mutually recursive spec fns with lexicographic decreases over adjacency lists | yes | draft p6_dag.rs: `decreases g.len() - u, if 0 <= u < g.len() { g[u].len() + 1 } else { 0 }` and `decreases g.len() - u, k` verified; a constant second component fails (multi-edges) |
| Option-valued mutually recursive coin-change spec (mc / mcj) with lexicographic decreases | yes | r7_twohop.rs: `spec fn mc(coins, c) decreases c, coins.len() + 1` calling `mcj(coins, c, coins.len())`, `spec fn mcj(coins, c, j) decreases c, j` calling mcj(c, j - 1) and mc(c - coin) under guard `1 <= coin <= c`: accepted (termination proved) |
| Floyd-Warshall spec fw(d0, k, i, j) decreases k with saturating plus_inf | yes | r8_fw.rs: spec + exec `step(a, b, c)` with `if a == u64::MAX \|\| b == u64::MAX { u64::MAX } else { a.saturating_add(b) }` ensures `r == min2(c, plus_inf(a, b))`: 2 verified |
| recursive exec fn with &mut Vec<Option<u64>> memo table (top-down DP) | yes | draft p6_dag.rs: `fn longest(g, u, memo: &mut Vec<Option<u64>>) -> u64 ... decreases g.len() - u` with memo invariant verified end to end |
| union-find: find with path compression + frozen single-write link, decreases on Ghost max_rank (re-verified and extended) | yes | r6_uf_link.rs: struct UF { parent: Vec<usize>, rank: Ghost<Seq<nat>>, max_rank: Ghost<nat>, rep: Ghost<Seq<int>> }; find `decreases old(self).max_rank@ - old(self).rank@[x as int]` with `self.parent.set(x, r)`; link(ra, rb) ensuring `final(self).parent@ == old(self).parent@.update(ra as int, rb) \|\| ... update(rb as int, ra)` and the rep merge, ghost rank bump + `self.rep@ = Seq::new(n, ..)`: 2 verified at rlimit 10, first try. Needs trigger-forcing `let _ = self.parent[x as int];`. |
| #[verifier::exec_allows_no_decreases_clause] under --no-cheating | yes | draft p9b.rs accepted; NOT used in this topic (would admit `loop {}`) |
| spec const in verus! | yes | `spec const P: int = 1_000_000_007;` compiles (non_snake_case warning); prefer `spec fn modulus() -> int` |
| Vec of a Copy enum, Vec::insert(0, op), apply spec over Seq<Op> | yes | draft p11_ops.rs: `#[derive(Clone, Copy, PartialEq, Eq)] enum Op { Keep, Sub(u8), Ins(u8), Del }`; `ops.insert(0, o)` ensures `final(ops)@ == seq![o] + old(ops)@` verified |

**Open questions for the topic pilot:**

- Dijkstra with a binary heap: add a heap-based hard once topic 06's binary heap exists (lazy deletion makes the settled invariant harder), or let the dense O(n^2) version stand alone?
- Floyd-Warshall in place (row and column k unchanged during round k) would be a natural extra hard; worth adding beyond the 7-hard target, or leave the out-of-place medium alone?
- Kahn hard may exceed 2 h: the agreed fallback is to freeze indeg_alive and the removal/certificate lemma statements in the skeleton. Confirm after a pilot timing.
- BFS hard: guide should recommend the layered version built on bfs_frontier_expand (simpler invariants) or the queue version (the classic algorithm)? Both satisfy the frozen spec.
- Shared definitions (edge, is_walk, walk_from_to, reachable, wf, forward, is_topo, weighted walk) are copied into each problem; should the topic cheatsheets cross-reference one canonical text so the copies never drift (and should the checker hash them as one block)?
- H10 migration: keep its frozen spec byte-identical (freeze hash) while dropping the REFERENCE/NOTE lines per the folder rules; confirm the checker's freeze tolerates the header changes.

<details><summary>Reviewer's changes to the draft</summary>

- Re-verified risky features: VecDeque (ok), set_lib lemmas (ok; Set::finite is deprecated, removed from guidance), std::cmp::min and std::mem::take (confirmed unsupported, both suggest assume_specification), deep_view bridging (needs one explicit assert, recorded as the easy's lesson). New probes: union-find link + ghost max_rank, two-hop reachability witness, coin-change mutual spec termination, Floyd-Warshall spec + saturating step, Seq::unique_seq_to_set.
- Easy: replaced relax_with_infinity (duplicate of existing E05 saturating add) with two_hop_reachable (probed: empty body fails, one witness assert passes), which introduces the walk/reachable vocabulary; INF-sentinel practice now lives in coin change.
- Easy neighbour_lookup: recorded that the bare body fails and the one-line deep_view bridge assert is the lesson (probed), so the tier is honest.
- Medium: reshaped bfs_reachable_sound (soundness + closedness + queue-membership exists + ghost-Set termination, honestly 25-45 min) into bfs_frontier_expand (one BFS layer, exact characterisation of new marks, no termination issue), which the BFS hard can reuse.
- Medium: replaced lis_quadratic (same 'best over earlier table entries' shape as coin change) with floyd_warshall_layers, an all-pairs graph DP with a saturating plus_inf spec (probed); the graph side lacked a 3-index DP.
- Topological order: changed frozen is_topo from 'ord.len() == n' to an explicit coverage clause so neither the checker medium nor Kahn needs a pigeonhole argument; Kahn's Ok branch now comes from a final scan of removed flags.
- Union-find hard: added a frozen single-write link(ra, rb) spec and a ghost max_rank field. Without it a quick-find representation satisfied every clause; the ghost bound resolves the draft's rank-measure open question. Whole design probed (2 verified at rlimit 10).
- Dijkstra hard: walk weight was ambiguous with multi-edges of different weights; weighted walks now carry edge indices (new modeling rule). Lower-bound clause now also requires dist[v] finite for every reachable v; termination via ghost settled Set made explicit.
- Edit distance hard: apply had no rule for running out of ops or Keep/Del on empty input; now Option-valued and must consume all of a, so a script cannot leave a free untouched suffix.
- Knapsack hard: gave a concrete underflow-free descending loop (`c = cap + 1; while c > w[i] { c -= 1; .. }`), noted the w[i] == 0 case, removed 'monotonicity not needed' from constructs.
- BFS hard: milestones restated to allow layered BFS on top of the frontier medium; added the witness milestone; walk-length clause stated as p.len() - 1 >= dist[v].
- Kahn hard: time set to 1.5-2 h, added queued-once flags and ghost-Set termination, made the certificate lemma an iff (its converse gives 'in-degree 0 ==> no alive predecessor', which the topo-order invariant needs).
- Reordered hards in teaching order with the absorbed H10 (title 'LCS length by DP', existing_id H10, verified against verus/hard/H10_lcs_dp.rs and its solution) first.
- Duplicate check against verus/INDEX.md: in_degrees noted as distinct from M40 (two-level ragged count + bound lemma), Kadane distinct from M44 (suffix-sum DP step); no other overlaps. Counts: 3 easy, 12 medium, 7 hard.

</details>
