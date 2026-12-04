# Dafny 06 · Graphs and dynamic programming

Catalog section for `dafny/medium|hard/06_graphs_and_dynamic_programming/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1)

- **Status:** the pilot built E092–E095 and M068. E092 differs from its catalog card. As built it is `function AdjMatrix(g: seq<seq<nat>>): (M: seq<seq<bool>>)` with `requires ValidGraph(g)` and `ensures |M| == |g| && SquareB(M)`. It has no `array2` and no `set<(nat, nat)>`. Fix the card. The `array2` initializer lambda is still untaught: a later problem that needs it must teach it in its own R entry. M068's header time is 15-20 min, and the learner confirmed it.
- **Frozen names, repeated verbatim inside each spec region (never imported):**
  - `ValidGraph(g)`, with the body `forall u, i :: 0 <= u < |g| && 0 <= i < |g[u]| ==> g[u][i] < |g|`.
  - `SquareB(M)`, `forall u :: 0 <= u < |M| ==> |M[u]| == |M|`, for `seq<seq<bool>>`.
  - `Square(W)`, the same shape for `seq<seq<nat>>`.
  - `IsWalk`: exactly E093's quantifier text. `WalkFromTo`, `Reachable`, `Distinct` as in the Modeling rules.
  - `Weight`: a `ghost function` with `requires Square(W)` and `requires forall i :: 0 <= i < |p| ==> p[i] < |W|`, body `if |p| <= 1 then 0 else W[p[0]][p[1]] + Weight(W, p[1..])`.
  - `Closed(g, S)` as in E093.
  - Spec predicates are `ghost predicate`. Counts with multiplicity are `multiset(s)[x]`: membership (`in`) is too weak once parallel edges matter.
- **Variable names:** `g` (graph), `h` (built graph), `u`, `v`, `x` (vertices), `i` (index into `g[u]`), `p` (walk), `W` (weights), `M` (matrix), `T` (DP `array2`), `S` (vertex set).
  - Graph loops are `for u := 0 to |g|`, then `for i := 0 to |g[u]|` with `var v := g[u][i];`.
  - A row is updated as `h := h[v := h[v] + [u]];`. Writing `h[v] := …` on a seq is a resolution error.
- **Files:**
  - Easy problems go in `dafny/easy/E0NN_slug/`, mediums and hards in `dafny/<tier>/06_graphs_and_dynamic_programming/<ID>_slug/`. Each folder has `problem.dfy`, `solution.dfy`, `guide.dfy` and `cheatsheet.md`.
  - No `include`s and no module in problem or solution. The guide is `module <ID>Guide { … }`.
  - The cheatsheet links `ANNOTATION_EFFECTS.md` via `../../` (easy) or `../../../` (medium/hard).
  - The header line is `// ID | Title | time | tags`, followed by GOAL, GUIDE, `/* SKELETON · Name … */`, `// BEGIN SPEC` … `// END SPEC`, the stub body, and HINTS H1–H3.
  - The stub is an empty body, or `[] // TODO` for a function.
  - Frozen lemmas carry `{:induction false}` and an explicit `decreases`.
  - In the solution, mark non-obvious lines with `// WHY:`.
- **SKELETON:**
  - Numbered steps, each ending in its R/W entry tags.
  - Then one `Checkpoints.` paragraph. It quotes Dafny's exact message (e.g. "a postcondition could not be proved on this return path", "this invariant could not be proved to be maintained by the loop", "this loop invariant could not be proved on entry", "index out of range", "a precondition for this call could not be proved", "decreases clause might not decrease") and names the clause it lands on.
  - **Learner lesson:** error counts and kinds depend on how the learner writes the invariant guards (`v < |g|` vs `v < |h|`). A checkpoint must either name the exact invariant form it assumes or list both outcomes, as M068 now does. Better still, checkpoint a removal whose result does not depend on how invariants are phrased.
  - When an outer invariant survives an inner update with no assert, say so in the step and point at the guide probe that shows why. M068 step 4 ties this to R2's second and third probes.
- **Guide placeholders (never the exercise's graph or table):** tables `T` built by `seq(r, i => seq(c, j => 10 * i + j))`; `Up`/`Linked`/`Shut` over `seq<int>` and an edge set `E: set<(int, int)>`; `Dist`/`Travel` (positions on a number line) as the front-recursive sum over consecutive pairs; `M: array2<int>` with row `r`, column `c`, block `k`; `AllBelow`, buckets `b`, and a flat edge list `e: seq<(nat, nat)>`. Part W's header says which exercise objects it avoids ("no graphs, no adjacency lists", "no transpose").
- **Facts measured with Dafny 4.11.0:**
  - **Nested `seq` comprehensions:** only the lambda that indexes with its own parameter needs a `requires`. The inner lambda sees the outer one's.
  - **Slices:** predicates defined by `forall` (IsWalk, Up) carry over to `p[..|p| - 1]` with no step. This is why `IsWalk` is quantifier-based. A recursive definition would need lemmas.
  - **Closure facts:** a closure `forall` fires one edge at a time, so a fixed number of edges chains by itself. A walk of unknown length needs induction: the call on the prefix, guarded by `if |p| > 1`.
  - **Auto-induction:** Dafny's automatic induction does not prove ClosedTraps. It does prove WeightSnoc once the extensionality assert is there. That is why frozen lemmas get `{:induction false}`. Guide lemmas about recursive functions also carry it: without it a failed proof shows "Verification out of resource" instead of the postcondition error.
  - **Front-recursive Weight past an append:** needs `assert (p + [v])[1..] == p[1..] + [v];` plus the call on `p[1..]` under `if |p| >= 2`. Either step alone fails. Dijkstra reuses WeightSnoc.
  - **`multiset` over a prefix:** needs two asserts, `s[..i + 1] == s[..i] + [s[i]]` before the update and `s[..|s|] == s` after the loop. `in` needs neither.
  - **Nested loops:** an inner loop that assigns `h` forgets the outer facts about `h`. Restate `|h| == |g|` and each bound or count. The bound is `< u` in the outer loop and `<= u` in the inner one.
  - **`array2`:** an aggregate `forall i | 0 <= i < T.Length0 { … }` frames the unwritten cells (`old`) for free. A `for` loop without invariants loses every cell, so all `ensures` fail. A `forall` range with no lower bound is rejected before verification. Length0 counts rows, Length1 columns. Nothing says the table is square.
- **Cheatsheet:**
  - Sections in order: Assumed/New here, How to read an entry, Reading the verifier output, Part 1 · Name, Rk sections with Experiment|Verifier tables, Worked combinations, Traps, `## Cheatsheet`.
  - The first problem that uses a model states it in prose. M068 has a "graph model" paragraph, and E094 states the Weight model in Part 1.
  - Include the Traps entries "A passing `assert` is a known fact…" and "Could not be proved does not mean false".


**Scope:** Dafny topic 06 covers verified graph algorithms and dynamic programming. It teaches graph representations (adjacency lists, boolean and weight matrices, walks as vertex sequences), induction over walks, pigeonhole and cardinality arguments, ghost witnesses and certificates, optimality specs (a witness plus a bound over all candidates), DP tables (1-D in place, array2 row-major and interval order, memo maps) and union-find with a ghost partition. Boundaries: sorting and plain array algorithms belong to 02. Set-valued worklist termination (H005) and generic opaque/trigger engineering belong to 01. Distance-vector routing and Bellman-Ford belong to 12, precedence-graph serializability and waits-for cycles to 14, register-allocation coloring to 08. String DP with its own encodings (KMP and similar) belongs to 07.

**Libraries and features:** Dafny 4.11.0 core language only, with no standard-library imports. Features used: seq/set/map, `seq(n, i => e)` and `seq(n, i requires ... => e)`, set cardinality `|S|`, `array<T>`, `array2<T>` with a two-argument initializer lambda, the aggregate `forall` statement, datatypes with `match`, `least predicate`/`least lemma` (M44), `{:trigger}`, `{:induction false}`, ghost variables, ghost parameters and ghost out-parameters, lemmas with out-parameters (`returns`), `:|`, `for ... downto`, and named ghost predicates that wrap an existential to break a matching loop.

**Modeling rules** (every problem in this topic states these):

- Vertices are the naturals 0..n-1, where n = |g| (or the matrix side). Unweighted digraphs are adjacency lists `g: seq<seq<nat>>` under `ValidGraph(g) := forall u, i :: 0 <= u < |g| && 0 <= i < |g[u]| ==> g[u][i] < |g|`. Duplicate edges and self-loops are allowed. A problem that uses a matrix says so: a square `seq<seq<bool>>` (SquareB) or `array2<bool>`.
- A walk is a `seq<nat>` of vertices, and every problem uses the same frozen text: `IsWalk(g, p) := |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |g|) && (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in g[p[i]])`. The definition is quantifier-based, not recursive. A walk has |p| - 1 edges. `WalkFromTo(g, p, s, t) := IsWalk(g, p) && p[0] == s && p[|p| - 1] == t`. `Reachable(g, s, t) := exists p :: WalkFromTo(g, p, s, t)`. A cycle is a walk with |p| >= 2 and p[0] == p[|p| - 1]. `Distinct(p) := forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]`.
- Weighted graphs are complete digraphs with `nat` weights given as a square `seq<seq<nat>>` (`Square(W)`). The weight of a walk is the front-recursive `Weight(W, p) := if |p| <= 1 then 0 else W[p[0]][p[1]] + Weight(W, p[1..])`. There are no negative weights, no infinity and no 'large number' sentinel. Missing edges are not modeled.
- Unreachability is encoded explicitly: -1 in an `array<int>` (BFS and the certificate), or a boolean result with a certificate (a cycle for topological sort). Specs state both directions: a value is witnessed and optimal, and 'none' implies no candidate exists.
- A DP spec is one of two kinds, and each problem says which. (a) The textbook recurrence, frozen as a recursive spec function (LCS, coin ways, matrix chain, grid paths). (b) A semantic optimality or existence statement over explicit objects: chains, bit masks, edit scripts or slices, stated as a witness plus a bound over all candidates. Recurrences used only in proofs of kind (b) are milestones, not frozen.
- Integers only (`nat`/`int`), with no `real` anywhere. Spec functions whose termination depends on data (coin values) carry the needed `requires` (every coin > 0).
- Frozen signatures never carry `decreases *`, so every loop and recursion must be proved to terminate (probe: a `decreases *` loop inside a method without it is a resolution error).
- Union-find has the abstract state `ghost root: seq<nat>`: x and y are in the same class iff root[x] == root[y]. Quick-find uses the label array itself. A union is specified as a partition join: Same'(x,y) <==> Same(x,y) || (Same(x,a) && Same(y,b)) || (Same(x,b) && Same(y,a)).
- Specs state safety and functional correctness only, never time or memory. When a technique is the lesson (in-place update, memoization), the signature enforces what it can (`modifies T` on a given array, a memo map threaded through) and a `BANNED:` line does the rest. Each card says honestly what the spec cannot force.
- Each problem file is self-contained: it repeats the shared definitions verbatim inside its spec region. Other topics' problems are never imported.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E092 | Adjacency matrix from an edge set | easy | 1-2 min |  |
| E093 | A closed set traps every walk | easy | 2-3 min |  |
| E094 | Weight of an extended walk | easy | 2-3 min |  |
| E095 | DP table borders | easy | 1-3 min |  |
| M068 | Transpose a graph | medium | 10-15 min |  |
| M069 | Reachability | medium | 12-18 min | M44 |
| M070 | Shortest-path certificate | medium | 15-20 min |  |
| M071 | Simple walks suffice | medium | 5-10 min |  |
| M072 | Long walks repeat a vertex | medium | 12-18 min |  |
| M073 | Topological order check | medium | 15-20 min |  |
| M074 | Critical path in a task DAG | medium | 15-20 min |  |
| M075 | Quick-find union | medium | 8-12 min |  |
| M076 | Memoized grid paths | medium | 8-12 min |  |
| M077 | Coin change ways, in place | medium | 10-15 min |  |
| M078 | Subset sum | medium | 15-20 min |  |
| H039 | Maximum subarray | hard | 30-60 min | H08 |
| H040 | BFS shortest distances | hard | 75-120 min |  |
| H041 | Union-find with ranks and path compression | hard | 60-120 min |  |
| H042 | Longest common subsequence | hard | 40-75 min | H10 |
| H043 | Matrix-chain order | hard | 40-75 min |  |
| H044 | Edit distance with an optimal script | hard | 60-120 min |  |
| H045 | Dijkstra on a dense graph | hard | 90-120 min |  |
| H046 | Topological sort with a cycle certificate | hard | 75-120 min |  |

#### E092 · Adjacency matrix from an edge set

`adjacency_matrix_from_edges` · easy · 1-2 min

- **Spec:** `method AdjMatrix(n: nat, E: set<(nat, nat)>) returns (M: array2<bool>)` with `ensures fresh(M) && M.Length0 == n && M.Length1 == n` and `ensures forall i, j :: 0 <= i < n && 0 <= j < n ==> (M[i, j] <==> (i, j) in E)`. It builds the n-by-n adjacency matrix of a directed edge set.
- **Constructs:** array2 allocation with a two-argument initializer lambda `new bool[n, n]((i, j) => ...)`, Length0/Length1, fresh, tuple membership in a set
- **Notes:** A one-line solution exists, and nested loops are also fine. New compared with E33 (1-D initializer) and M33 (array2 by loops): the two-index initializer form. The stub assigns `M := new bool[0, 0];` so it type-checks and fails.

#### E093 · A closed set traps every walk

`closed_set_traps_walks` · easy · 2-3 min

- **Spec:** `Closed(g, S) := forall u, v :: u in S && 0 <= u < |g| && v in g[u] ==> v in S` for `S: set<nat>`. Prove `lemma {:induction false} ClosedTraps(g: seq<seq<nat>>, S: set<nat>, p: seq<nat>)` with `requires Closed(g, S) && IsWalk(g, p) && p[0] in S`, `ensures p[|p| - 1] in S` and `decreases |p|`: a walk that starts in a successor-closed set never leaves it.
- **Constructs:** induction on a walk by dropping its last vertex (recursive call on p[..|p| - 1])
- **Notes:** Reviewer probe r7_closed.dfy: the empty body fails both with and without {:induction false}, and the one-line recursion verifies. This is the topic's first walk induction; the certificate, topological-order and BFS problems reuse its shape. It replaces the draft's 'inductive invariant checker' medium, whose method half duplicated M45-style nested-loop checks. Distinct from 01's H005, which is about a worklist's termination measure, not walks.

#### E094 · Weight of an extended walk

`walk_weight_snoc` · easy · 2-3 min

- **Spec:** Given `Square(W)` and the front-recursive `Weight(W, p)` from the topic model, prove `lemma {:induction false} WeightSnoc(W: seq<seq<nat>>, p: seq<nat>, v: nat)`. It requires Square(W), |p| >= 1, v < |W| and every p[i] < |W|, and it ensures `Weight(W, p + [v]) == Weight(W, p) + W[p[|p| - 1]][v]`.
- **Constructs:** induction lemma on a seq (recursive call on p[1..]) plus the seq extensionality step `(p + [v])[1..] == p[1..] + [v]`
- **Notes:** Reviewer probe r4_weight.dfy: the empty body fails with and without {:induction false}; the recursion alone still fails; recursion plus the extensionality assert verifies. So the card must show the assert shape (E40 taught extensionality). Dijkstra reuses this fact.

#### E095 · DP table borders

`dp_table_borders` · easy · 1-3 min

- **Spec:** `method InitBorders(T: array2<nat>)` with `requires T.Length0 >= 1 && T.Length1 >= 1` and `modifies T`. It ensures `T[i, 0] == i` for every row i, `T[0, j] == j` for every column j, and `T[i, j] == old(T[i, j])` for every interior cell (i >= 1, j >= 1). These are the base cases of the prefix edit-distance table.
- **Constructs:** aggregate `forall i | ... { T[i, 0] := i; }` statement on an array2 (no loop invariants), old on array2 cells
- **Notes:** Probe: two aggregate forall statements verify and the empty stub fails. E34 taught the 1-D aggregate forall; the new part is array2 plus the frame on the interior. A for loop also works, but the card teaches the aggregate form.

#### M068 · Transpose a graph

`graph_transpose` · medium · 10-15 min

- **Spec:** `method Transpose(g: seq<seq<nat>>) returns (h: seq<seq<nat>>)` with `requires ValidGraph(g)`, `ensures |h| == |g| && ValidGraph(h)` and `ensures forall u, v :: 0 <= u < |g| && 0 <= v < |g| ==> (u in h[v] <==> v in g[u])`. It reverses every edge of an adjacency-list digraph.
- **Constructs:** seq-of-seq construction `seq(n, _ => [])`, nested update `h[v := h[v] + [u]]`, nested for loops with membership invariants over a prefix `g[u][..i]`
- **Notes:** Probe solution: about 20 lines. The inner invariant is `x in h[v] <==> (x < u && v in g[x]) || (x == u && v in g[u][..i])`, and after the inner loop it needs `assert g[u][..|g[u]|] == g[u]`. Not M33 (array2 matrix transpose): the lesson is adjacency lists and membership specs.

#### M069 · Reachability

`reachability` · medium · 12-18 min, was M44

- **Spec:** Existing problem, spec unchanged. `least predicate Ev(n: int) { n == 0 || Ev(n - 2) }` and `least predicate CanReach(x: int, y: int) { x == y || CanReach(x + 3, y) || CanReach(x + 5, y) }`. Prove EvSound (least lemma: Ev(n) ==> n >= 0 && n % 2 == 0), EvComplete (nat n with n % 2 == 0 ==> Ev(n)), ReachForward (least lemma: CanReach(x, y) ==> x <= y && y != x + 1) and ReachFar (n >= 8 ==> CanReach(x, x + n), decreases n), all {:induction false}.
- **Constructs:** least predicate, least lemma (induction on derivations), building derivations by recursion
- **Notes:** Absorbed from dafny/medium/M44_reachability.dfy (solution in dafny/solutions/medium/), moved into this topic folder with its spec frozen as is. It is the topic's only inductive-definition view of reachability: an implicit graph on Z with edges x->x+3 and x->x+5. The guide may frame it that way, but its specs stay byte-identical.

#### M070 · Shortest-path certificate

`shortest_path_certificate` · medium · 15-20 min

- **Spec:** Two lemmas, the checker half of a certifying BFS. Hypotheses: ValidGraph(g), `dist: seq<int>` with |dist| == |g|, s < |g| and dist[s] == 0. Triangle: for every edge u->v with dist[u] >= 0, `0 <= dist[v] <= dist[u] + 1`. Tight: every v != s with dist[v] >= 0 has a u with v in g[u] and `0 <= dist[u] == dist[v] - 1`. Lemma LowerBound: under Triangle, every walk p with p[0] == s has `0 <= dist[p[|p| - 1]] <= |p| - 1`. Lemma Witness (a lemma with out-parameter p): under Tight, for v < |g| with dist[v] >= 0 it returns p with `WalkFromTo(g, p, s, v) && |p| - 1 == dist[v]`.
- **Constructs:** walk induction on a prefix (lower bound), a lemma with an out-parameter that builds a walk by recursion on `decreases dist[v]`, `:|` to pick the tight predecessor
- **Notes:** Probe: both verify in about 15 lines. Trap found in probing: without `0 <= dist[u]` in Tight, the recursion's precondition fails, so the frozen spec keeps it. Together the lemmas mean that dist is exactly the shortest distance and that -1 means unreachable. The BFS hard reuses LowerBound as its final step.

#### M071 · Simple walks suffice

`simple_walks_suffice` · medium · 5-10 min

- **Spec:** Prove `lemma Simple(g: seq<seq<nat>>, p: seq<nat>, s: nat, t: nat) returns (q: seq<nat>)` with `requires WalkFromTo(g, p, s, t)` and `ensures WalkFromTo(g, q, s, t) && Distinct(q) && |q| <= |p|`: every walk can be shortened to one that repeats no vertex, by cutting out the segment between two repeats.
- **Constructs:** strong induction on |p| through a lemma out-parameter (`decreases |p|`), `:|` on a negated universal (`var i, j :| 0 <= i < j < |p| && p[i] == p[j]`), cutting `p[..i] + p[j..]`
- **Notes:** Reviewer probes r8_simple.dfy and r8b.dfy: the stub `q := p;` fails. The solution is about 5 lines, and the verifier re-establishes IsWalk of the cut walk by itself, without the index-split forall proof the draft expected. It is split off from the draft's long_walks_repeat, which bundled this cut with pigeonhole and exceeded the medium budget. Low end of medium: the lesson is strong induction with a constructed witness.

#### M072 · Long walks repeat a vertex

`long_walks_repeat` · medium · 12-18 min

- **Spec:** Prove `lemma LongWalkRepeats(g: seq<seq<nat>>, p: seq<nat>)` with `requires IsWalk(g, p) && |p| > |g|` and `ensures exists i, j :: 0 <= i < j < |p| && p[i] == p[j] && IsWalk(g, p[i..j + 1])` (pigeonhole: a walk with more than n vertices contains a cycle segment).
- **Constructs:** set cardinality `|S|` with a recursive element-set function, a CardBelow induction (|S| <= n when S lies below n), a distinctness-implies-cardinality lemma, proof by contradiction on Distinct(p)
- **Notes:** Probes: subset-cardinality monotonicity is NOT automatic (r2_card.dfy), and a `set x | x in p` comprehension resisted proof, so H2/H3 steer to a recursive `Elems(p)` with ElemsIn, DistinctCard (|Elems(p)| == |p| when distinct), ElemsBelow and CardBelow (about 25 lines). The cycle clause `IsWalk(g, p[i..j + 1])` is automatic once i and j are found (r8_simple.dfy). Combined with simple_walks_suffice, it gives walks of at most n vertices. The BFS, Dijkstra and topological-sort hards reuse CardBelow.

#### M073 · Topological order check

`topological_order_check` · medium · 15-20 min

- **Spec:** Assume `IsPermutation(order, n)` with n = |g|, stated redundantly so that no pigeonhole is needed: |order| == n, every entry is < n, all entries are distinct, and every v < n occurs in order. `TopoOrder(g, order) := forall i, j :: 0 <= i <= j < |order| ==> order[i] !in g[order[j]]`, so every edge goes strictly forward. `method CheckTopo(g, order) returns (ok: bool)` with ValidGraph(g) and IsPermutation, `ensures ok <==> TopoOrder(g, order)`. Lemma TopoNoCycle: TopoOrder(g, order) and IsWalk(g, p) with |p| >= 2 imply p[0] != p[|p| - 1].
- **Constructs:** inverse-position array `pos[order[i]] := i` with its invariant (suggested), nested loop over adjacency lists, a potential function along a walk (position strictly increases), ghost index lookup `var k :| 0 <= k < n && order[k] == v`
- **Notes:** Probe: the strict-increase lemma takes 6 lines and its stub fails. The permutation precondition is deliberately redundant (surjectivity stated outright). Self-loops are excluded by the i <= j case. Honest caveat: the spec cannot force the O(n + m) inverse-array checker; a quadratic double loop over (i, j) with membership tests also satisfies it, so the inverse array is a hint, not a requirement. 14's waits-for problems use a similar potential argument, but on timestamps, not a given order.

#### M074 · Critical path in a task DAG

`critical_path_dag` · medium · 15-20 min

- **Spec:** Tasks 0..n-1 with a square `adj: seq<seq<bool>>`, where adj[u][v] means u must finish before v starts. Precondition DAG: |adj[u]| == n, and adj[u][v] ==> u < v (tasks are numbered in topological order). Durations `dur: seq<nat>` with |dur| == n. `Chain(adj, p)` is a nonempty walk in adj (bounds-guarded), and `Before(dur, p)` is the summed duration of every chain task except the last (recursive on the last element). `method EarliestStart(adj, dur) returns (es: seq<nat>)` ensures |es| == n; for every v < n, `exists p :: Chain(adj, p) && p[|p| - 1] == v && Before(dur, p) == es[v]`; and for every chain p, `Before(dur, p) <= es[p[|p| - 1]]`.
- **Constructs:** DP over a DAG in topological order, inner max loop over predecessors carrying a ghost witness chain, a ghost seq of witnesses W, the seq extensionality step `w[..|w| - 1] == W[u]`, a walk-induction upper-bound lemma, `{:trigger}` on the pair invariant
- **Notes:** Reviewer probe r1_dag_plain.dfy (corrects the draft): plain invariants verify at the 5M solution limit (7 verified), and no opaque bundling is needed. Without `assert w[..|w| - 1] == W[u]`, the exists postcondition fails (r1b.dfy), which is the problem's trap and a card NOTE. The pair invariant `forall u, x {:trigger adj[u][x], es[x]} :: 0 <= u < x < v && adj[u][x] ==> es[u] + dur[u] <= es[x]` needs the explicit trigger. Kind (b) DP: optimality over explicit chains, computed in DAG order. It differs from the certificate medium, which only checks given values.

#### M075 · Quick-find union

`quick_find_union` · medium · 8-12 min

- **Spec:** Quick-find union-find: id[x] is the label of x's class. `method Union(id: array<nat>, a: nat, b: nat)` requires a, b < id.Length, modifies id, and ensures for all x, y < id.Length: `id[x] == id[y] <==> old(id[x] == id[y]) || (old(id[x] == id[a]) && old(id[y] == id[b])) || (old(id[x] == id[b]) && old(id[y] == id[a]))`, which is exactly the join of the two classes.
- **Constructs:** partition-join spec with old, a relabelling loop with a single 'processed prefix vs untouched suffix' invariant, snapshotting values before a loop
- **Notes:** Reviewer re-ran p17_qf.dfy: the empty stub fails, and the solution is one loop with one invariant. The card's NOTE must give the classic trap: id[a] changes during the loop, so read `la, lb := id[a], id[b]` BEFORE it. It introduces the partition-join spec that the union-find hard reuses over a ghost root.

#### M076 · Memoized grid paths

`memoized_grid_paths` · medium · 8-12 min

- **Spec:** A rectangular `blocked: seq<seq<bool>>` (all rows of equal length). `Paths(blocked, i, j)` is the recurrence for monotone (down/right) paths from (0,0) to (i,j) that avoid blocked cells: 0 if (i,j) is blocked, 1 at the origin, otherwise the up value plus the left value, with `decreases i + j`. `MemoOK(blocked, memo) := forall k :: k in memo ==> k is in range && memo[k] == Paths(blocked, k.0, k.1)`. `method PathsMemo(blocked, i, j, memo: map<(nat, nat), nat>) returns (v: nat, memo': map<(nat, nat), nat>)` requires (i, j) in range and MemoOK(blocked, memo), and ensures `MemoOK(blocked, memo') && v == Paths(blocked, i, j) && (i, j) in memo' && memo.Keys <= memo'.Keys`.
- **Constructs:** top-down memoization: a map invariant threaded through recursive method calls, map update `m[k := v]`, method recursion with decreases, early return on a memo hit
- **Notes:** Probe p18_memo.dfy verifies at 5M with no extra lemmas. Honest caveat for the card: the spec forces storing results and growing the memo but cannot force consulting it, since exponential recursion that threads the memo also passes. The hints steer to a hit check first. It is the topic's only top-down DP.

#### M077 · Coin change ways, in place

`coin_change_ways_in_place` · medium · 10-15 min

- **Spec:** `Ways(coins, i, x)` counts multisets of coins from coins[..i] (unlimited supply, order irrelevant) that sum to x: 1 if x == 0, 0 if i == 0, otherwise Ways(i-1, x) + (if coins[i-1] <= x then Ways(i, x - coins[i-1]) else 0). It has `requires i <= |coins| && forall t :: 0 <= t < |coins| ==> coins[t] > 0` and `decreases i, x`. `method CountWays(coins: seq<nat>, T: array<nat>)` requires every coin > 0, modifies T (whose initial contents are arbitrary), and ensures `forall x :: 0 <= x < T.Length ==> T[x] == Ways(coins, |coins|, x)`.
- **Constructs:** in-place 1-D rolling DP: a two-generation invariant (the prefix holds generation i+1, the suffix still holds generation i), reading an already-updated cell T[x - c], a BANNED keyword
- **Notes:** Card line: `BANNED: new` (forces the in-place update; the checker's matcher is word-bounded). Reviewer probe r6_ways.dfy: without the positive-coins requires on Ways, termination fails ('decreases clause might not decrease'), so it is part of the frozen spec. p8_coins.dfy verifies at 5M with the two invariants and a one-line body. Lesson: ascending x reuses the coin (unbounded supply). Honest caveat: copying T[..] into a ghost-free seq still allows a two-row solution.

#### M078 · Subset sum

`subset_sum_table` · medium · 15-20 min

- **Spec:** `Picked(items, mask)` sums items[k] over the k with mask[k], for |mask| <= |items|, recursive on the last bit. `method SubsetSum(items: seq<nat>, target: nat) returns (ok: bool)` ensures `ok <==> exists mask: seq<bool> :: |mask| == |items| && Picked(items, mask) == target`, so a false answer proves that no subset works.
- **Constructs:** boolean DP that decides an existential spec, a row-by-row table as `seq<bool>` built with `seq(n, s requires ... => ...)`, a two-direction step lemma (`:|` elimination on the last bit, witness extension `m + [b]` with `(m + [b])[..i] == m`)
- **Notes:** Probe p15_subset.dfy: 45 lines, verifies at 5M. The heart is the Step lemma: Makes(i+1, s) <==> Makes(i, s) || (items[i] <= s && Makes(i, s - items[i])), where Makes is the learner's own existential predicate. It is the topic's 'DP decides an existential' problem, as opposed to optimization or counting. Upper edge of the band: if pilot timing exceeds 20 min, freeze `Makes(items, i, s)` as a given spec predicate (it still has to be proved about).

#### H039 · Maximum subarray

`max_subarray` · hard · 30-60 min, was H08

- **Spec:** Existing problem, spec unchanged. `Sum(s, lo, hi)` is the sum of s[lo..hi) (it peels off the last element). `method MaxSubarray(a: array<int>) returns (best: int, lo: int, hi: int)` ensures `0 <= lo <= hi <= a.Length && best == Sum(a[..], lo, hi)` and `forall p, q :: 0 <= p <= q <= a.Length ==> Sum(a[..], p, q) <= best`. The empty slice is allowed. One pass (Kadane).
- **Constructs:** Kadane's two-layer invariant (best ending here / best so far), optimality over all slices, witness indices
- **Milestones:**
  1. BestEndingAt(s, i, cur, curLo): 0 <= curLo <= i, cur == Sum(s, curLo, i), and every slice ending at i has sum <= cur (existing milestone).
  2. ExtendAll(s, i): for every p <= i, Sum(s, p, i + 1) == Sum(s, p, i) + s[i] (existing milestone).
- **Notes:** Absorbed from dafny/hard/H08_max_subarray.dfy and its solution; it moves into this topic folder unchanged. The topic's easiest hard and its 1-D 'optimality over a family' DP, first in hard teaching order.

#### H040 · BFS shortest distances

`bfs_shortest_distances` · hard · 75-120 min

- **Spec:** `method BFS(g: seq<seq<nat>>, s: nat) returns (dist: array<int>)` requires ValidGraph(g) and s < |g|. It ensures fresh(dist) and dist.Length == |g|; every `dist[v] >= -1`; `dist[v] >= 0 ==> exists p :: WalkFromTo(g, p, s, v) && |p| - 1 == dist[v]`; and `forall v, p :: 0 <= v < |g| && WalkFromTo(g, p, s, v) ==> 0 <= dist[v] <= |p| - 1`. So -1 means unreachable, and every other value is the exact shortest distance.
- **Constructs:** FIFO queue in a fixed-size array with head/tail, a ghost discovered set with a cardinality bound, ghost witness walks, a layered queue invariant, termination measure n - head, a final walk-induction lemma
- **Milestones:**
  1. CardBelow: a set of naturals below n has at most n elements, so tail <= n and the queue array never overflows.
  2. QueueLayered(q, head, tail, dist): dist is nondecreasing along q[0..tail), and dist[q[tail-1]] <= dist[q[head]] + 1 while head < tail.
  3. Processed: for every processed u = q[k] with k < head, every neighbour w of u is discovered and 0 <= dist[w] <= dist[u] + 1.
  4. Witnesses: a ghost seq P with WalkFromTo(g, P[v], s, v) and |P[v]| - 1 == dist[v] for each discovered v (P[w] := P[u] + [w]).
  5. FinalLowerBound: once every discovered vertex is processed, every walk from s ends at a discovered vertex with dist <= |p| - 1 (walk induction, as in the certificate medium).
- **Notes:** Solution path: a queue array q of size n and a ghost set D of discovered vertices with |D| == tail <= n by CardBelow; the milestones serve as loop invariants, with decreases n - head, and FinalLowerBound applies when head == tail. A discovered vertex never changes dist, which keeps Processed stable. It differs from the certificate medium in the queue invariants, the termination argument and computing the values.

#### H041 · Union-find with ranks and path compression

`union_find_forest` · hard · 60-120 min

- **Spec:** State: arrays parent and rank (n entries, parent != rank) and `ghost root: seq<nat>`. The frozen `Valid(parent, rank, root)` says: all lengths are n and all values < n; root[parent[i]] == root[i]; parent[root[i]] == root[i]; parent[i] == i ==> root[i] == i; parent[i] != i ==> rank[parent[i]] > rank[i]. `MakeSets(n)` returns fresh arrays and a root that is the identity. `Find(parent, rank, ghost root, x) returns (r)` modifies parent only, keeps Valid with the same root, and ensures r == root[x] && parent[x] == r (x is compressed). `Union(parent, rank, ghost root, a, b) returns (ghost root')` modifies both arrays and ensures Valid(parent[..], rank[..], root') and the partition-join spec on root'.
- **Constructs:** ghost abstraction (root map) of a pointer forest in arrays, a termination measure from a ghost bound (MaxRank - rank[r]), a lemma that rank increases toward the root, path compression that preserves the invariant, ghost seq update with `seq(n, i requires ... => ...)`
- **Milestones:**
  1. MaxRank(rank) with rank[i] <= MaxRank(rank), plus RankBelowRoot: rank[x] <= rank[root[x]], strictly when x != root[x].
  2. The Find loop to the root with `decreases MaxRank(rank) - rank[r]` (not `rank[root[x]] - rank[x]`, which hits the nat subtraction trap).
  3. CompressOne: setting parent[x] := root[x] preserves Valid (needs RankBelowRoot).
  4. Link(ra, rb) for two distinct roots: attach ra under rb, bump rank[rb] when needed, and let root' redirect ra's class to rb. Union is Find, Find, then Link when the roots differ.
- **Notes:** Probe p6_uf.dfy (re-run by reviewer, 10 verified at 5M) covers the Valid design, Find with the MaxRank measure and Link with the partition-join ensures; Link is automatic. The meat is termination and compression. Solution path: the MaxRank lemmas, then a Find loop plus one compression write justified by CompressOne, then Union from two Finds and Link. Compressing the whole path is optional. It reuses the quick-find medium's partition-join spec over the ghost root.

#### H042 · Longest common subsequence

`longest_common_subsequence` · hard · 40-75 min, was H10

- **Spec:** Existing problem, spec unchanged. `LCS(a, b, i, j)` is the exponential recurrence on prefixes (with Max). `method LCSLength(a: seq<int>, b: seq<int>) returns (len: nat)` ensures `len == LCS(a, b, |a|, |b|)`, computed bottom-up in an (m+1) x (n+1) array2 table.
- **Constructs:** array2 DP table equal to a recursive spec, nested-loop invariants (rows above, row prefix), `{:trigger T[p, q]}` against matching loops, loop modifies frames
- **Milestones:**
  1. Filled(T, a, b, i, j): all rows above i, and row i left of column j, equal LCS (existing milestone).
  2. LCSTwoRows: the same answer with only the previous row, O(|b|) memory (existing milestone).
- **Notes:** Absorbed from dafny/hard/H10_lcs.dfy and its solution; it moves into this topic folder unchanged, trigger NOTE included. It is the topic's row-major table-equals-recurrence hard. Matrix chain then adds interval order, and edit distance adds optimality over scripts.

#### H043 · Matrix-chain order

`matrix_chain_order` · hard · 40-75 min

- **Spec:** Matrix t has shape d[t] x d[t+1]. Frozen recurrence (`Min` on nat given): `Cost(d, i, j)` (i < j < |d|) is 0 if j == i + 1, else `Best(d, i, j, i + 1)`. `Best(d, i, j, k0)` (i < k0 < j) is the minimum over k in [k0, j) of `Cost(d, i, k) + Cost(d, k, j) + d[i] * d[k] * d[j]`, recursive in k0. The measures are `decreases j - i, j - i` for Cost and `decreases j - i, j - k0` for Best. `method ChainCost(d: seq<nat>) returns (c: nat)` requires |d| >= 2 and ensures `c == Cost(d, 0, |d| - 1)`.
- **Constructs:** interval DP filled by increasing length (not row-major) in an array2, a length-indexed table invariant, an inner min loop running downward to match a recursive helper, `{:trigger T[p, q]}` on table invariants
- **Milestones:**
  1. Done(T, d, len, i): every interval shorter than len, and every interval of length len starting before i, holds Cost (state it with {:trigger T[p, q]}).
  2. BestOf(d, T, i, j) returns v: given Done for all lengths below j - i, a loop with k running from j - 1 down to i + 1 and `invariant v == Best(d, i, j, k)` gives v == Cost(d, i, j).
  3. BestUp (optional): the same minimum computed upward, via a lemma relating an upward running min to Best.
- **Notes:** Retiered from medium: the probe solution (p7_mcm.dfy, re-run at 5M) has three nested loops, a downward min loop, explicit triggers and `assert v == Cost(d, i, j)`. It is as heavy as H10's main loop, which is itself a 40-75 min hard, so 15-20 min was not honest. Termination trap: the first spec draft's `decreases j - i, 0` failed, so the probed measures are frozen. Solution path: an outer len loop with the Done invariant, an i loop, BestOf for each cell, then T[0, m].

#### H044 · Edit distance with an optimal script

`edit_distance_with_script` · hard · 60-120 min

- **Spec:** `datatype Op = Keep | Sub(c: int) | Ins(c: int) | Del`. The relational `Edits(ops, a, b)` says the script turns a into b, read left to right: [] edits only [] to []; Keep needs a and b nonempty with a[0] == b[0]; Sub(c) needs a and b nonempty with b[0] == c; Ins(c) needs b nonempty with b[0] == c; Del needs a nonempty. `Cost(ops)` counts every op except Keep. `method EditDistance(a: seq<int>, b: seq<int>) returns (d: nat, ops: seq<Op>)` ensures `Edits(ops, a, b) && Cost(ops) == d` and `forall ops' :: Edits(ops', a, b) ==> Cost(ops') >= d`.
- **Constructs:** semantic optimality over a datatype of scripts, a lower-bound lemma by induction on the script with match, an array2 table filled backward (downto) over suffixes, a recursive traceback that builds the witness script, suffix-slice extensionality
- **Milestones:**
  1. ED(a, b): the suffix recurrence (|b| if a is empty, |a| if b is empty, else Min3 of the keep/sub branch at cost 0 or 1, 1 + ED(a[1..], b) and 1 + ED(a, b[1..])), with decreases |a| + |b|. It is a milestone, not frozen.
  2. LowerBound: Edits(ops, a, b) ==> Cost(ops) >= ED(a, b) (probe: 10 lines, one recursive call per match case).
  3. Table: T[i, j] == ED(a[i..], b[j..]) for all cells, filled from i = |a| and j = |b| downward.
  4. Trace(i, j): returns ops with Edits(ops, a[i..], b[j..]) and Cost(ops) == T[i, j], recursing on (|a| - i) + (|b| - j).
- **Notes:** Solution path: define ED, prove LowerBound by induction on the script, fill the table backward (far-end base cases T[|a|, j] == |b| - j and T[i, |b|] == |a| - i), trace back recursively, and call LowerBound for the forall ensures. Keep is one option inside Min3 rather than forced when a[0] == b[0], so LowerBound needs no exchange argument (p4_edit.dfy re-run at 5M). It differs from H10: optimality over explicit scripts plus a witness traceback, not a table equal to a frozen recurrence.

#### H045 · Dijkstra on a dense graph

`dijkstra_dense` · hard · 90-120 min

- **Spec:** A complete digraph with `nat` weights (Square(W)). `Path(W, p, s, t)` means p is nonempty, every vertex is < |W|, p[0] == s and p[|p| - 1] == t. `method Dijkstra(W: seq<seq<nat>>, s: nat) returns (d: array<nat>)` requires Square(W) and s < |W|. It ensures fresh(d) and d.Length == |W|; for every v, `exists p :: Path(W, p, s, v) && Weight(W, p) == d[v]`; and `forall v, p :: 0 <= v < |W| && Path(W, p, s, v) ==> d[v] <= Weight(W, p)`. This is the O(n^2) array version: each round settles the unsettled vertex with minimum d.
- **Constructs:** greedy invariant over a settled set (bool array plus ghost set), ghost witness paths, splitting a path at its first exit from a set, cardinality to show that an unsettled vertex exists, relaxation loop
- **Milestones:**
  1. WeightSplit: Weight(W, p) == Weight(W, p[..k+1]) + Weight(W, p[k..]) for 0 <= k < |p|.
  2. FirstExit: a path from a vertex in S to a vertex not in S has an index k with p[..k+1] inside S and p[k+1] not in S.
  3. SettledBound: if every settled u has d[u] <= the weight of every path to u, and every unsettled v has d[v] <= d[u] + W[u][v] for all settled u, then the unsettled minimum m has d[m] <= the weight of every path to m.
  4. CardBelow, used to show that while fewer than n vertices are settled, some vertex is unsettled.
- **Notes:** Solution path: settle s first (d[s] = 0, d[v] = W[s][v], P[v] = [s, v]). Then, while some vertex is unsettled (decreases n - |S|), scan for the unsettled minimum m, apply SettledBound via FirstExit and WeightSplit, settle m, and relax each unsettled v (d[v] := min(d[v], d[m] + W[m][v]), P[v] := P[m] + [v] using WeightSnoc). Invariants: witnesses for all v, the lower bound for settled vertices, the relaxation bound for unsettled ones. Modeling: a complete graph with nat weights and no infinity; missing edges are deliberately out of scope (frozen).

#### H046 · Topological sort with a cycle certificate

`topological_sort_with_cycle_certificate` · hard · 75-120 min

- **Spec:** A square adjacency matrix `adj: seq<seq<bool>>` (SquareB). `method TopoSort(adj) returns (ok: bool, order: seq<nat>)`. If ok: |order| == n, all entries are < n and pairwise distinct, and `forall i, j :: 0 <= i <= j < n ==> !adj[order[j]][order[i]]` (every edge goes strictly forward; no self-loops). If not ok: `exists p :: CycleIn(adj, p)`, where CycleIn means |p| >= 2, all vertices < n, consecutive edges present and p[0] == p[|p| - 1]. Kahn's idea: repeatedly remove a vertex that has no predecessor among the remaining ones; if none exists, extract a cycle.
- **Constructs:** remaining-set bookkeeping (a removed flag seq plus ghost set R), a source scan with a 'no predecessor' invariant, a backward walk built by prepending, pigeonhole to extract a cycle, early exit with a failure certificate, a named predicate to break a matching loop
- **Milestones:**
  1. FindSource(adj, removed) returns (found, v): found ==> v is remaining with no remaining predecessor; !found ==> every remaining x satisfies HasPred(adj, R, x), where `HasPred(adj, R, x) := exists u :: u in R && u < |adj| && x < |adj[u]| && adj[u][x]`.
  2. Forward: an invariant that order is distinct, edges inside order go forward, and no remaining vertex has an edge into order (this gives the ok ensures).
  3. BackwardWalk(adj, R, v, k) returns p: if every vertex in R has HasPred, there is a walk with k + 1 vertices inside R ending at v (recursion on k, p := q + [v]).
  4. RepeatGivesCycle: a walk with n + 1 vertices below n has p[i] == p[j] for some i < j (CardBelow pigeonhole, as in long_walks_repeat), and p[i..j+1] is a CycleIn.
- **Notes:** Reshaped from the draft's in-degree version: the solution path scans for a source directly (O(n^3)) and keeps the in-degree array optional, which removes the set-comprehension cardinality bookkeeping that made the draft's timing exceed 2 h. Reviewer probe r9b.dfy verifies FindSource and BackwardWalk at 5M. Trap for the card's NOTE (r9_kahn.dfy): stating the hypothesis as `forall x :: x in R ==> exists u :: u in R && adj[u][x]` is a matching loop that runs out of resource, so wrap the existential in HasPred. Solution path: n rounds of FindSource; on success append v, mark it removed and maintain Forward; on failure call BackwardWalk with k = n, then RepeatGivesCycle. It differs from topological_order_check (which checks a given order) by constructing the order or a certificate.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| array2 allocation with a two-argument initializer lambda, plus fresh and Length0/Length1 | yes | draft p1_basics.dfy: `M := new bool[n, n]((i, j) => (i, j) in E);` verifies `ensures fresh(M) && M.Length0 == n && M.Length1 == n` and `forall i, j :: ... ==> (M[i, j] <==> (i, j) in E)` |
| Walk concatenation is automatic under the quantified IsWalk (so it cannot be an easy problem) | yes | draft p1_basics.dfy: `lemma Concat(...) requires IsWalk(g,p) && IsWalk(g,q) && p[\|p\|-1]==q[0] ensures IsWalk(g, p + q[1..]) {}` verifies with an empty body |
| Walk induction for the closed-set easy (re-probed by reviewer) | yes | review/r7_closed.dfy: with `Closed(g, S) := forall u, v :: u in S && 0 <= u < \|g\| && v in g[u] ==> v in S`, the empty body fails with and without {:induction false}; the one-line body `if \|p\| > 1 { ClosedTraps(g, S, p[..\|p\| - 1]); }` with `decreases \|p\|` verifies |
| Front-recursive Weight: WeightSnoc needs recursion AND a seq extensionality step (re-probed by reviewer) | yes | review/r4_weight.dfy: the empty body fails with and without {:induction false}; recursion alone (`WeightSnoc(W, p[1..], v)`) still fails; `assert (p + [v])[1..] == p[1..] + [v]; WeightSnoc(W, p[1..], v);` verifies |
| Subset cardinality monotonicity is not automatic (re-probed by reviewer) | **no** | review/r2_card.dfy: `requires A <= B ensures \|A\| <= \|B\| {}` fails with 'a postcondition could not be proved'. review/r3_card2.dfy: the one-line body `assert B == A + (B - A);` proves it, and `CardBelow(S, n)` (\|S\| <= n when every x in S is < n) by `if n > 0 { CardBelow(S - {n - 1}, n - 1); }` verifies |
| Automatic set-cardinality facts | yes | draft p5_misc.dfy, all with empty bodies: `x in A ==> \|A - {x}\| == \|A\| - 1`; `\|A\| == 0 ==> A == {}`; set-comprehension minus {x} |
| Nested sequence update and seq comprehension (graph transpose) | yes | draft p11_graph_med.dfy: `h := seq(\|g\|, _ => []); ... h := h[v := h[v] + [u]];` with nested `for` invariants and `assert g[u][..\|g[u]\|] == g[u]` proves `u in h[v] <==> v in g[u]` |
| Pigeonhole on walks via a recursive Elems | yes | draft p11_graph_med.dfy: recursive `Elems(p)` plus ElemsIn, DistinctCard, ElemsBelow and CardBelow prove LongWalkRepeats. A `set x \| x in p` comprehension version did not verify without much more work, so the hints steer to a recursive Elems. review/r8_simple.dfy: `Cycle(g, p[i..j + 1])` from `p[i] == p[j]` verifies with an empty body, so that clause is free |
| Cutting a repeated segment out of a walk (strong induction with a lemma out-parameter; re-probed by reviewer) | yes | review/r8_simple.dfy: `lemma Simple(...) returns (q) ensures WalkFromTo(g, q, s, t) && Distinct(q) && \|q\| <= \|p\| decreases \|p\|` with body `if Distinct(p) { return p; } var i, j :\| ...; q := Simple(g, p[..i] + p[j..], s, t);` verifies. review/r8b.dfy: it verifies even WITHOUT the index-split `assert IsWalk(g, r) by { forall k ... }` block the draft thought necessary. The stub `q := p;` fails |
| Unweighted shortest-path certificate lemmas | yes | draft p11_graph_med.dfy: LowerBound (induction on p[..\|p\|-1]) and UpperBound (recursion `decreases dist[v]`, returns a walk) verify. Without `0 <= dist[u]` in the tight-predecessor precondition, the recursive call's precondition fails |
| Critical-path DP with a semantic spec at the 5M solution limit, plain invariants (re-probed by reviewer; corrects the draft) | yes | review/r1_dag_plain.dfy: plain witness invariants `Chain(adj, W[x]) && W[x][\|W[x]\| - 1] == x && Before(dur, W[x]) == es[x]` plus `assert w[..\|w\| - 1] == W[u];` and an Upper lemma verify at --resource-limit 5000000 (7 verified). No opaque bundling is needed (the draft claimed it was). review/r1b.dfy: without the extensionality assert, the `exists p` postcondition fails |
| Matching loop in 'every remaining vertex has a remaining predecessor' (Kahn BackwardWalk; found by reviewer) | **no** | review/r9_kahn.dfy: `requires forall x :: x in R ==> exists u :: u in R && adj[u][x]` gives 'Verification out of resource (BackwardWalk)' at 5M. review/r9b.dfy: wrapping it as `ghost predicate HasPred(adj, R, x) { exists u :: u in R && u < \|adj\| && x < \|adj[u]\| && adj[u][x] }` makes BackwardWalk (prepending by recursion on k) and a two-loop FindSource scan verify at 5M (7 verified). The card's NOTE must say so |
| Coin-ways recurrence needs positive coins to terminate (found by reviewer) | **no** | review/r6_ways.dfy: `Ways` with `decreases i, x` and no coin precondition gives 'decreases clause might not decrease' at the call Ways(coins, i, x - coins[i - 1]). With `requires forall t :: 0 <= t < \|coins\| ==> coins[t] > 0` (draft p8_coins.dfy) it verifies |
| In-place coin-change ways (two-generation invariant) | yes | draft p8_coins.dfy, re-run by reviewer at 5M (3 verified): `invariant forall y :: 0 <= y < x ==> T[y] == Ways(coins, i + 1, y)` and `invariant forall y :: x <= y < T.Length ==> T[y] == Ways(coins, i, y)`, body `if x > 0 && c <= x { T[x] := T[x] + T[x - c]; }` |
| BANNED: matcher can ban the keyword `new` | yes | tools/check.py banned_hits (line 296): word-boundary regex `(?<![\w'])name` on code outside spec regions |
| Existential elimination into a ghost out-parameter in a method | yes | draft p1_basics.dfy: `method Pick(...) returns (ghost p: seq<nat>) requires Reachable(g, s, t) { p :\| IsWalk(g, p) && p[0] == s && p[\|p\| - 1] == t; }` verifies |
| decreases * is impossible under frozen signatures (re-probed by reviewer) | yes | review/r5_star.dfy: `method Loop(n: nat) { var i := 0; while i != n decreases * { i := i + 1; } }` gives 'a possibly infinite loop is allowed only if the enclosing method is declared (with 'decreases *') to be possibly non-terminating', 1 resolution/type error |
| least predicate / least lemma (absorbed M44) | yes | draft p1_basics.dfy resolves `least predicate Ev(n: int) { n == 0 \|\| Ev(n - 2) }`; M44 passes in the repo (dafny/solutions/medium/M44_reachability.dfy) |
| Edit-script optimality: relational Edits over `datatype Op = Keep \| Sub(c: int) \| Ins(c: int) \| Del`, plus the lower-bound lemma | yes | draft p4_edit.dfy, re-run by reviewer at 5M (4 verified): `lemma {:induction false} LowerBound(ops, a, b) requires Edits(ops, a, b) ensures Cost(ops) >= ED(a, b)` proved by `match ops[0]` with one recursive call per case |
| Union-find ghost-root design: Valid, Find termination, Link | yes | draft p6_uf.dfy, re-run by reviewer at 5M (10 verified): the Valid clauses; Find with `decreases MaxRank(rank) - rank[r]`; Link with `root' := seq(\|root\|, i requires 0 <= i < \|root\| => if root[i] == ra then rb else root[i])` and the partition-join ensures. Trap in p5_misc.dfy: `decreases rank[root[x]] - rank[x]` gives 'result of operation might violate subset type constraint for nat' |
| Matrix chain: mutually recursive Cost/Best spec plus an interval-order solution | yes | draft p7_mcm.dfy, re-run by reviewer at 5M (4 verified): `Cost` with `decreases j - i, j - i` and `Best` with `decreases j - i, j - k0` (`decreases j - i, 0` fails termination). The solution has three nested loops, a downward min loop with `invariant v == Best(d, i, j, k)`, `{:trigger T[p, q]}` and `assert v == Cost(d, i, j)`, about 30 lines, as heavy as H10's main loop |
| Quick-find union with the partition-join spec (tier check) | yes | draft p17_qf.dfy, re-run by reviewer: UnionStub (empty body) fails, and Union with `var la, lb := id[a], id[b];` and one invariant verifies |
| Memo map threaded through recursion | yes | draft p18_memo.dfy, re-run by reviewer at 5M (5 verified): `returns (v: nat, memo': map<(nat, nat), nat>)` with `ensures MemoOK(blocked, memo') && v == Paths(blocked, i, j) && (i, j) in memo' && memo.Keys <= memo'.Keys` and `decreases i + j` |
| Subset sum with a semantic spec: exists over `seq<bool>` masks | yes | draft p15_subset.dfy, re-run by reviewer at 5M (6 verified): rows built with `seq(target + 1, s requires 0 <= s <= target => R[s] \|\| (c <= s && R[s - c]))`, plus a Step lemma using `:\|` and `(m + [b])[..i] == m` |
| Aggregate forall statement on array2 (easy warm-up) | yes | draft p20_borders.dfy: `forall i \| 0 <= i < T.Length0 { T[i, 0] := i; }` and the same for row 0 verify with the interior unchanged via old; the reviewer re-ran it, and the empty stub fails with 2 postcondition errors |
| Hard spec texts type-check (BFS, Dijkstra, topological sort with CycleIn) | yes | draft p19_hard_specs.dfy: `dafny resolve --allow-warnings` reports only the placeholder-assume warnings. The Floyd-Warshall spec in the same file is no longer used (problem dropped) |
| Rod cutting with a semantic optimality spec | **no** | draft p13_rod.dfy: 'Verification out of resource (RodCut)' at 5M and 10M with an array table. Dropped; it would also duplicate the critical-path medium (rod cutting is a longest path in the DAG 0..n) |
| Triggers on shifted array indices | **no** | draft p12_dp_med.dfy: `invariant forall y, k :: ... price[k - 1] + B[y - k] <= B[y]` gives 'Could not find a trigger for this quantifier' (warnings are errors). Cards for problems with shifted indices must show an explicit `{:trigger}` |

**Open questions for the topic pilot:**

- Floyd-Warshall was dropped. Its lessons are mostly covered elsewhere: in-place generations (coin_change_ways_in_place), table equals recurrence (H10), shortest-path witnesses (Dijkstra), and its in-place key lemma RowColFixed is automatic. Restore it as a 9th hard if the brief's mention of it is meant to be binding? The draft's probe of the spec text and of RowColFixed is in p19_hard_specs.dfy and p5_misc.dfy.
- Matrix chain moved from medium to hard, so the hard count is 8 against a target of about 7. Keep it, or drop it as too close to H10 (both are table-equals-recurrence)?
- The medium count is 11 against a target of about 12. No honest 12th medium was found that does not duplicate an existing lesson (bipartite parity, bounded-hop reachability and 0/1 knapsack downto all overlap). Is 11 acceptable?
- Topological sort's solution path uses a direct source scan and makes in-degree counting optional. Should the frozen spec instead require an in-degree array (a ghost-tied `indeg` output), at the cost of the time budget?
- M44 is integer-step reachability (an implicit graph), not a real graph problem. Keep it here as is (spec frozen), or move it to topic 01 (inductive definitions)?
- memoized_grid_paths cannot force the learner to consult the memo, and coin_change_ways_in_place cannot prevent a seq-copy two-row solution. Are card-level caveats plus hints enough?
- Pilot timing is needed for the upper-edge mediums: subset_sum_table, critical_path_dag, topological_order_check and shortest_path_certificate (15-20 min each). The cheapest fix for subset sum is to freeze Makes as a given predicate.
- Several problems overlap Verus 09 (BFS, union-find, edit distance, Dijkstra). Should they get shared [Rnn] tags, given that the Verus versions will need overflow bounds and Vec, so the frozen statements differ in representation?
- Dijkstra uses a complete digraph with nat weights. Is a later variant wanted with `datatype Ext = Fin(nat) | Inf` weights and missing edges?

<details><summary>Reviewer's changes to the draft</summary>

- critical_path_dag: kept as medium but corrected the feasibility claim. Reviewer probe r1_dag_plain.dfy verifies with plain witness invariants at 5M, and the opaque Wit bundling the draft required is unnecessary. The real trap is the extensionality step `w[..|w| - 1] == W[u]`, shown by r1b.dfy failing without it. Constructs and notes are updated.
- inductive_invariant_checker (medium) replaced by closed_set_traps_walks (easy). Its lemma is a one-line walk induction (probe r7_closed.dfy), and its method half duplicated nested-loop pair checks (M45). The 'safety by inductive invariant' framing also belongs to topic 11.
- long_walks_repeat split in two. At 15-20 min it bundled pigeonhole (four cardinality helper lemmas) with the walk-cutting induction. The new simple_walks_suffice medium (5-10 min) covers cutting a repeated segment; probe r8b.dfy shows the index-split proof the draft expected is not even needed. long_walks_repeat (12-18 min) keeps the pigeonhole, and its ensures now also says the repeated segment is a walk (automatic).
- matrix_chain_order retiered from medium (15-20 min) to hard (40-75 min) with three milestones. Its probed solution is as heavy as H10's main loop, which is itself a 40-75 min hard.
- floyd_warshall_in_place dropped (moved to open questions). Its lessons duplicate coin change (in-place generations), H10 (table equals recurrence) and Dijkstra (shortest-path witnesses), and its key lemma is automatic. This keeps the hard count near the target after matrix chain moved up.
- kahn_topological_sort reshaped and renamed topological_sort_with_cycle_certificate. The solution path is now a direct source scan with an optional in-degree array (removing the risky set-cardinality bookkeeping), and RepeatInR is replaced by a pigeonhole on n + 1 vertices below n (no |R| needed). Reviewer probe r9_kahn.dfy found a matching loop (out of resource) in the natural 'every remaining vertex has a remaining predecessor' hypothesis; r9b.dfy shows that a named HasPred predicate fixes it. That trap went into the notes, milestones and features_checked.
- coin_change_ways_in_place: the frozen Ways now carries `requires forall t :: 0 <= t < |coins| ==> coins[t] > 0`. Probe r6_ways.dfy shows termination fails without it, and the draft statement omitted it.
- walk_weight_snoc: fixed the typo `v < |W>` and recorded (r4_weight.dfy) that recursion alone fails, so the card must show the extensionality assert.
- dijkstra_dense: fixed the typo `s < |W>`. The loop is now 'while some vertex is unsettled, decreases n - |S|', matching the CardBelow milestone.
- topological_order_check: removed the claim that the method 'must build the inverse position array'. The spec cannot force it, so it is a hint and the notes say so.
- edit_distance_with_script: removed the garbled 'frozen-free' wording (ED is a milestone, not frozen), stated the empty-script case of Edits, and gave the far-end base cases of the backward table.
- union_find_forest: made explicit that Find modifies parent only and that root is a ghost parameter.
- shortest_path_certificate: Witness is stated as a lemma with an out-parameter, matching the probe.
- features_checked: re-verified SubCard (and added the one-line fix `assert B == A + (B - A);`), WeightSnoc, decreases *, and the draft probes for coins, quick-find, memo, subset sum, union-find, matrix chain, edit distance and borders at 5M. Added four new reviewer probes (critical path plain, closed-set easy, walk cutting, Kahn matching loop, Ways termination). Dropped the Floyd-Warshall-only items and the 'opaque bundling needed' claim.
- Teaching order: easy is adjacency matrix, closed set, weight snoc, borders. Medium runs graphs first (transpose, M44, certificate, simple walks, pigeonhole, topological check, critical path), then union-find and DP (quick-find, memo, coins, subset sum). Hard runs H08, BFS, union-find, H10, matrix chain, edit distance, Dijkstra, topological sort.
- Scope and modeling rules updated: Distinct added to the shared walk definitions; the weighted model is now seq-only, since the array2 Floyd-Warshall view is gone; a rule added that spec functions carry the requires their termination needs; and the 01 boundary (worklist termination, generic opaque/trigger work) is named.
- Absorbed problems checked against the repo files: M44 'Reachability', H08 'Maximum subarray' and H10 'Longest common subsequence' are all present with correct IDs, titles and unchanged specs.

</details>
