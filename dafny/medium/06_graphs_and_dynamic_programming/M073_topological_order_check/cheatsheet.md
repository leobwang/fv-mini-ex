# M073 · Topological order check: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
arrays and `new` (M020), sequences, slices `s[..k]`, membership `x in s`; an early `return` under
an `ok <==> P` postcondition (E008, M017); nested loops (M017, M068); assign such that `:|` and its
existence obligation (E026); the topic's graph model (adjacency lists and `ValidGraph`, stated in
M068) and walks with induction on a walk by dropping its last vertex (E092). **New here:** orders
of the vertices (permutations and topological orders), the inverse array of a permutation and its
invariant, turning "every value occurs" into an index with `assert v in s;`, `:|` inside a ghost
function (its `requires` pays the existence obligation), and strengthening a statement that is not
inductive. R3 and R4 recall the early return and the nested loop in this setting.

**The order model.** The graph is M068's: vertices `0 .. n - 1` with `n = |g|`, an edge `u -> v`
when `v in g[u]`. An **order** is a list `order` of vertices. `IsPermutation(order, n)` says it lists
every vertex exactly once, stated with all four parts so no counting argument is needed: length
`n`, every entry `< n`, `Distinct(order)` (no entry twice), and every `v < n` occurs (`v in order`).
The **position** of `v` is the index `k` with `order[k] == v`. `TopoOrder(g, order)`: for positions
`i <= j`, `order[i]` is not a target of `order[j]`. So every edge goes from an earlier position to a
strictly later one, and there are no self-loops (`i == j`). A **cycle** is a walk (`IsWalk`, E092)
with at least 2 vertices whose last vertex is its first.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M073` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on the path ending at that `return` (or at the closing `}`), the context does not give the `ensures`. Each `ensures` clause is reported once, at one failing return, even when several returns fail | at an early `return false`: the fact that names the counterexample (R2, R3); at the final return: an invariant (R3); in a lemma: the induction call or the stronger helper (R6) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a fact the body relies on (`Distinct` for R1), or the inner loop's invariant for an outer one (R4) |
| a precondition for this call could not be proved (+ related location: a `requires`) | a recursive call on an argument that breaks the lemma's `requires`, here the prefix of a 2-vertex walk | guard the call (`if \|p\| > 2`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter 'ok' … might be uninitialized at this return point | the stub's empty body never assigns `ok` | goes away once every path returns a value |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var k :\| P(k)` where the verifier cannot see that some `k` satisfies `P` | a `requires` that says one exists (`requires v in s`, R5) |
| a call to a ghost predicate is allowed only in specification contexts | compiled code used a ghost predicate (`ok := TopoOrder(g, order);`) | compute the answer with loops; the predicate stays in specs and invariants |

---

## Part 1 · `CheckTopo`

Statement: given a valid adjacency list `g` and a permutation `order` of its vertices, return
`ok == true` exactly when `TopoOrder(g, order)` holds. The plan the SKELETON follows: invert `order`
into an array `pos` (the position of every vertex), then check every edge `u -> v` for
`pos[u] < pos[v]`, returning `false` at the first edge that fails.

### The inverse array

**R1 · `slot[s[k]] := k` in a loop** changes the **context** one cell at a time. The invariant "slot
inverts the part scanned", `forall l :: 0 <= l < k ==> slot[s[l]] == l`, carries those writes to the
end. Writing cell `s[k]` keeps the cells `s[l]` of earlier `l` only if they are different cells:
`Unique(s)` in the context says so, and without it the invariant is not maintained. A fresh
`new nat[n]` holds arbitrary `nat`s, so the invariant is the only thing known about `slot`.
Placeholders: `s: seq<nat>` with `|s| == n` and every entry `< n` (`Below`), the array `slot`.

| Experiment | Verifier |
|---|---|
| off R1 `requires Unique(s)` | ✗ invariant maintained `invariant forall l :: 0 <= l < k ==> slot[s[l]] == l` |
| off R1 `invariant forall l :: 0 <= l < k ==> slot[s[l]] == l` | ✗ postcondition `ensures forall l :: 0 <= l < n ==> slot[s[l]] == l` |
| probe `assert forall l :: 0 <= l < k ==> s[l] != s[k];` | ✓ known |

**R2 · `assert v in s;`** changes the **context**. `v in s` means "some index `l` has `s[l] == v`".
The fact `Covers(s, n)` (every `v < n` occurs in `s`) is a `forall` the verifier uses only on a term
`v in s`, and asserting it makes the verifier use it at `v` and name such an `l`. With R1's inverse
facts, `slot[s[l]] == l`, that `l` is `slot[v]`, so `s[slot[v]] == v`: the inverse read the other
way. Placeholders: `s`, `slot` with R1's facts as `requires`, `Covers(s, n)`, a value `v < n`.

| Experiment | Verifier |
|---|---|
| probe `assert exists l :: 0 <= l < n && s[l] == v;` | ✗ unknown |
| off R2 `assert v in s;` | ✗ postcondition `slot[v] < n` · ✗ postcondition `s[slot[v]] == v` |

The probe sits before the assert: the index exists, but the verifier has not looked for it yet.

### The edge scan

**R3 · `return false` inside a loop, under `ensures ok <==> P`,** changes the **goal list**: every
`return` is checked against the postcondition where it stands. At the early return the goal is
"not `P`", a counterexample, which the verifier finds when it knows one (here `s[i]` itself, from
the guard). At the final `return true` the goal is `P`, from the invariant "the part scanned so far
passes" at the end of the loop. Placeholders: `s: seq<int>`, `P` = every element is positive.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: 0 <= k < i ==> s[k] > 0` | ✗ postcondition `ensures ok <==> forall k :: 0 <= k < \|s\| ==> s[k] > 0` |
| probe `assert !(forall k :: 0 <= k < \|s\| ==> s[k] > 0);` | ✓ known |

**R4 · a nested loop whose inner loop assigns nothing the outer facts mention** changes nothing
in the **context** about those facts. M068's inner loop assigned `h` and had to restate every
outer fact about it. Here the inner loop assigns only its counter (in the exercise, also the local `v`), so the outer
invariant, and facts about arrays no loop writes, are still known inside. The inner loop needs
only its own invariant, "row `u` up to `i` passes", which carries the outer invariant from `u` to
`u + 1`. Placeholders: a list of lists `L: seq<seq<int>>`, an array `c` with `c[0] == 5` that no
loop writes.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall j :: 0 <= j < i ==> L[u][j] > 0` | ✗ invariant maintained `invariant forall x, j :: 0 <= x < u && 0 <= j < \|L[x]\| ==> L[x][j] > 0` |
| probe `assert forall x, j :: 0 <= x < u && 0 <= j < \|L[x]\| ==> L[x][j] > 0;` | ✓ known |
| probe `assert c[0] == 5;` | ✓ known |

In the exercise, the edge loops write no array, so the inverse facts about `pos` from step 1 are
still known at every edge, and nothing is restated.

### Worked combination

**W1 · R1 + R2 + R3:** is `s` the identity (`s[k] == k` everywhere)? Answered through its inverse:
build `slot` (R1), then test `slot[v] == v` for every `v` (R3). At the early return the
counterexample is the position `k = slot[v]`, where `s[k] == v != k`; the verifier needs
`s[slot[v]] == v`, which R2's assert supplies. The final return needs no step: `slot[x] == x` for
every `x` and `slot[s[k]] == k` give `s[k] == k`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall l :: 0 <= l < k ==> slot[s[l]] == l` | ✗ postcondition `ensures ok <==> forall k :: 0 <= k < n ==> s[k] == k` |
| off W1 `invariant forall x :: 0 <= x < v ==> slot[x] == x` | ✗ postcondition `ensures ok <==> forall k :: 0 <= k < n ==> s[k] == k` |
| off W1 `assert v in s;` | ✗ postcondition `ensures ok <==> forall k :: 0 <= k < n ==> s[k] == k` |

The first and third rows fail at `return false`, the second at `return true`. The exercise has
the same shape with two values: at `return false` the counterexample to `TopoOrder` is the pair of
positions `(pos[v], pos[u])`, and it needs R2's assert for both `v` and `u`.

## Part 2 · `TopoNoCycle`

Statement: if `order` is a topological order of `g`, a walk with at least 2 vertices never ends
where it starts. The plan: the position in `order` is a **potential** that rises along every edge,
so it rises from the first vertex to the last, and equal vertices would have equal positions.

### Positions as a function

**R5 · a ghost function with `var k :| P(k); k`** (the guide's `Where(s, v)`: some `k` with
`s[k] == v`) changes the **context** wherever it is used. The verifier knows the result satisfies
`P`, and that equal arguments give equal results, but not *which* `k` it is. Its `requires v in s`
says such a `k` exists; without it the body is rejected ("cannot establish the existence of LHS
values"), and every use `Where(s, t)` must prove `t in s`. Placeholders: `s: seq<nat>`, values
`v w` that occur in `s`.

| Experiment | Verifier |
|---|---|
| probe `assert Where(s, v) < \|s\| && s[Where(s, v)] == v;` | ✓ known |
| probe `assert Where(s, v) < Where(s, w) ==> v != w;` | ✓ known |
| probe `assert s[0] == v ==> Where(s, v) == 0;` | ✗ unknown |

The last probe fails because `v` may occur twice in `s`; `:|` picks one of the indices, and the
verifier does not know which. In the exercise `order` has no entry twice, but that is never needed:
the second probe is the whole use.

### Strengthening the statement

**R6 · strengthening** changes the **goal**: when the `ensures` is not inductive, the recursive call
on the prefix gives a fact that does not reach the last element. "First != last" is such an
ensures: `p[0] != p[|p| - 2]` says nothing about `p[|p| - 1]` (the `R6_direct` probe). Prove a
stronger statement (here `p[0] < p[|p| - 1]`, which each step keeps) by induction on the prefix, as
in E092, then the weak one from it with one call; the call puts the stronger `ensures` into the context.
Placeholders: `p: seq<int>` with `StrictUp(p)` (each element below the next).

| Experiment | Verifier |
|---|---|
| off R6 `R6_rises(p);` | ✗ postcondition `ensures p[0] != p[\|p\| - 1]` |
| off R6 `if \|p\| > 2 { R6_rises(p[..\|p\| - 1]); }` | ✗ postcondition `ensures p[0] < p[\|p\| - 1]` |
| probe `lemma {:induction false} R6_direct(p: seq<int>) requires \|p\| >= 2 && StrictUp(p) ensures p[0] != p[\|p\| - 1] decreases \|p\| { if \|p\| > 2 { R6_direct(p[..\|p\| - 1]); } }` | ✗ postcondition `ensures p[0] != p[\|p\| - 1]` |

### Worked combination

**W2 · R5 + R6:** a list `p` whose positions in `s` rise from each element to the next (`Rising`)
never ends where it starts. The potential is `Where(s, ·)` (R5). "The position rises from `p[0]` to
the last element" is proved by R6's induction; the weak statement follows by one call, because
equal elements would have equal positions (R5's second probe). The last step of the chain is
known by itself (the probe).

| Experiment | Verifier |
|---|---|
| off W2 `W2_rises(s, p);` | ✗ postcondition `ensures p[0] != p[\|p\| - 1]` |
| off W2 `if \|p\| > 2 { W2_rises(s, p[..\|p\| - 1]); }` | ✗ postcondition `ensures Where(s, p[0]) < Where(s, p[\|p\| - 1])` |
| probe `assert Where(s, p[\|p\| - 2]) < Where(s, p[\|p\| - 1]);` | ✓ known |

In the exercise nothing says "positions rise" outright: each edge `u -> v` of the walk rises
because `TopoOrder` at the positions `(Pos(order, v), Pos(order, u))` rules out the other order. The
verifier draws that by itself, so the helper's body is the same one line as `W2_rises`.

## Traps

- **The spec does not force the inverse array.** A double loop over all pairs of positions
  `j` and `i <= j` that tests `order[i] in g[order[j]]` also verifies, with two invariants and no
  assert. It costs `n²` membership tests instead of one pass over the edges, and it skips the
  exercise: write `pos` and the edge scan.
- **`new nat[|g|]` is not zero.** Its entries are arbitrary `nat`s; everything known about `pos`
  comes from the step-1 invariant. Asserting `pos[v] < |g|` before R2's assert fails.
- **One error, two broken returns.** Without the step-1 invariant, both `return false` and
  `return true` fail, but Dafny reports the `ensures` once, at `return false`. Fix it there and
  look again.
- **`TopoOrder` is ghost.** `ok := TopoOrder(g, order);` is rejected before verification ("a call to
  a ghost predicate is allowed only in specification contexts").
- **`TopoNoCycle` by recursion on itself fails** (R6): the call on the prefix says
  `p[0] != p[|p| - 2]`, which does not reach the last vertex. Prove "the position rises" first.
- **`{:induction false}`** turns off Dafny's automatic induction on `TopoNoCycle`. It would not
  find this proof either (measured: without the attribute the empty body still fails), so the
  attribute only makes sure the induction you write is the one used.
- **`Pos` needs `requires v in order`.** Without it, `var k :| …` is rejected ("cannot establish the
  existence of LHS values that satisfy the such-that predicate"). Every vertex of a walk is `< n`,
  so `IsPermutation`'s last part gives `v in order` at each use.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the inverse of a permutation | `pos := new nat[n]; for k := 0 to n { pos[order[k]] := k; }` | R1 |
| its invariant | `invariant forall l :: 0 <= l < k ==> pos[order[l]] == l` (kept by `Distinct`) | R1 |
| the inverse the other way, at `v` | `assert v in order;` then `order[pos[v]] == v` is known | R2 |
| `ok <==> forall …` by scanning | invariant "scanned part passes"; `return false` at the first failure | R3 |
| inner loop that writes nothing the outer facts mention | no restating; only its own invariant (a lemma or method call in the body can still lose array facts) | R4 |
| loop over the edges | `for u := 0 to \|g\| { for i := 0 to \|g[u]\| { var v := g[u][i]; … } }` | R4 |
| pick a witness in a spec function | `ghost function Where(s: seq<nat>, v: nat): nat requires v in s { var k :\| 0 <= k < \|s\| && s[k] == v; k }` | R5 |
| equal arguments, equal results | `Where(s, a) < Where(s, b) ==> a != b` is known | R5 |
| an `ensures` the prefix call cannot reach | prove a stronger helper by induction, call it once | R6 |
| induction on a walk | `if \|p\| > 2 { Helper(…, p[..\|p\| - 1]); }`, `decreases \|p\|` | R6, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
