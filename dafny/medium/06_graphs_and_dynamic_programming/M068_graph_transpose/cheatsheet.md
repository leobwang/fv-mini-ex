# M068 · Transpose a graph: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences,
slices `s[..i]`, membership `x in s` and multisets `multiset(s)`; ghost predicates. **New here:**
the topic's graph model (adjacency lists and `ValidGraph`), building a list of lists with
`seq(n, _ => [])`, appending to one row with `s[k := s[k] + [x]]`, counts `multiset(s)[x]` over a
prefix with their two extensionality asserts, a bound invariant that keeps not-yet-seen values
out, and nested loops that restate the outer invariants.

**The graph model** (every graph problem in this topic uses it). The vertices are the naturals
`0 .. n - 1`, where `n = |g|`. `g: seq<seq<nat>>` is an **adjacency list**: `g[u]` lists the targets
of the edges leaving `u`, one entry per edge, so there is an edge `u -> v` exactly when `v in g[u]`.
A repeated entry is a parallel edge, and self-loops (`u in g[u]`) are allowed. `ValidGraph(g)` says
every listed target is a vertex (`g[u][i] < |g|`). `multiset(s)[x]` is the number of times `x`
occurs in the list `s` (0 when it is absent). The **transpose** `h` has the same vertices and every
edge reversed, parallel edges kept: `u` occurs in `h[v]` exactly as often as `v` occurs in `g[u]`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M068` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that supplies the missing fact, or (after a loop over a prefix) the assert `s[..\|s\|] == s` (R3) |
| Related location: this proposition could not be proved (pointing into `ValidGraph`) | the failing goal is `ValidGraph(h)`, and the part shown is the `forall` in its body | an invariant of every loop that assigns `h` that bounds the entries of its rows |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant, an extensionality assert for a count over `s[..i + 1]` (R3), or (in a nested loop) restate the outer facts in the inner loop (R4) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass (`i = 0`, or right after the outer loop's facts) | fix it at `i = 0`: a prefix `s[..0]` is empty, and a value counted from 0 must not be in the list yet (a bound) |
| index out of range | `s[k]` or `s[k := …]` with `k` not known to be below `\|s\|` | a length invariant (`\|h\| == \|g\|`) or a `requires` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Transpose`

Statement: given a valid adjacency list `g`, return a valid adjacency list `h` with `|h| == |g|`
in which, for all vertices `u, v < |g|`, `multiset(h[v])[u] == multiset(g[u])[v]`: `u` is listed in
`h[v]` as many times as `v` is listed in `g[u]`. The order inside a row is not specified.

### Building the result

**R1 · `b := seq(n, _ => [])`** changes the **context**: afterwards the verifier knows `|b| == n` and
`b[k] == []` for every `k < n`, so every value occurs 0 times in every row. `_` names an index the
body ignores. The type of `[]` comes from `b`'s declared type. Placeholders: `n: nat`,
`b: seq<seq<nat>>`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < n ==> b[k] == [];` | ✓ known |
| probe `assert forall k, x :: 0 <= k < n ==> multiset(b[k])[x] == 0;` | ✓ known |

**R2 · `b := a[k := a[k] + [x]];`** (append `x` to row `k`) adds the **goal** `0 <= k < |a|`, for the
read `a[k]` and for the update, and changes the **context**: `b` has `a`'s length, row `k` is `a[k]`
with `x` at its end, and every other row is unchanged. So the count of `x` in row `k` goes up by
one and every other count stays. A sequence is a value: `a[k] := …` is not allowed on it, so the
whole sequence is rebuilt with one row replaced. Placeholders: `a b: seq<seq<nat>>`, `k x: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires k < \|a\|` | ✗ index `b := a[k := a[k] + [x]];` |
| probe `assert multiset(b[k]) == multiset(a[k]) + multiset{x};` | ✓ known |
| probe `assert forall y :: y != x ==> multiset(b[k])[y] == multiset(a[k])[y];` | ✓ known |
| probe `assert forall j :: 0 <= j < \|a\| && j != k ==> b[j] == a[j];` | ✓ known |
| probe `assert \|b[k]\| == 1;` | ✗ unknown |

The last probe fails because row `k` may already hold entries: the update tells how counts
change, not what the row was. That is why the invariants of the exercise talk about counts.
The second and third probes are why the exercise's inner "rows `0 .. u - 1` are done" invariant
needs no assert: the body appends `u`, every `x < u` differs from `u`, so the count of `x` in the
updated row stays, and every other row is unchanged.

### The loops

**R3 · a count over a prefix, `invariant c == multiset(s[..i])[x]`**, changes the **goal list** like
any invariant: it must hold at `i = 0` (`s[..0]` is empty), be kept by one pass, and give the
postcondition at `i = |s|`. Unlike `x in s[..i]`, a count over a slice does not move by itself:
`multiset(u + v) == multiset(u) + multiset(v)` is known only on a written `u + v`. So the pass
needs the extensionality assert `s[..i + 1] == s[..i] + [s[i]]` (then the count grows by one exactly
when `s[i] == x`), and the end needs `s[..|s|] == s` (then the count over the full prefix is the
count over `s`). Placeholders: `s: seq<nat>`, `x: nat`, the counter `c: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant c == multiset(s[..i])[x]` | ✗ postcondition `ensures c == multiset(s)[x]` |
| probe `assert multiset(s[..i + 1])[x] == multiset(s[..i])[x] + (if s[i] == x then 1 else 0);` | ✗ unknown |
| off R3 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant c == multiset(s[..i])[x]` |
| probe `assert multiset(s[..\|s\|]) == multiset(s);` | ✗ unknown |
| off R3 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures c == multiset(s)[x]` |

The two probes sit before the asserts that make them true, so they fail there; moved just below
their assert, each verifies.

**R4 · a nested loop** changes the **context** of the inner loop: at the inner loop's head the
verifier forgets every fact about a variable the inner loop assigns, including the facts the
outer invariants gave. So the inner loop restates what it needs, here `|b| == n`, even though the
outer loop already has it. Without it the inner body cannot index `b`, and the outer invariant is
lost too. Placeholders: `m n: nat`, `b: seq<nat>`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant \|b\| == n` | ✗ invariant maintained `invariant \|b\| == n` · ✗ index `b := b[c := b[c] + 1];` |

### Worked combinations

**W1 · R1 + R2: buckets.** Row `k` of `b` lists the positions `j` with `a[j] == k`, each once. Start
with `n` empty rows (R1) and append position `i` to row `a[i]` (R2). Three invariants: the length,
which the update needs (`a[i] < |b|` comes from `AllBelow(a, n)` and `|b| == n`); a **bound**,
"every position filed so far is `< i`", which says `i` occurs nowhere yet, so after the append its
count is exactly 1; and "positions `0 .. i - 1` are filed", the postcondition restricted to `j < i`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant \|b\| == n` | ✗ invariant maintained `b[k][m] < i` · ✗ index `b[k][m] < i` · ✗ index `multiset(b[k])[j]` · ✗ index `b := b[a[i] := b[a[i]] + [i]];` |
| off W1 `invariant forall k, m :: 0 <= k < n && 0 <= m < \|b[k]\| ==> b[k][m] < i` | ✗ invariant maintained `multiset(b[k])[j] == if a[j] == k then 1 else 0` |
| off W1 `invariant forall j, k :: 0 <= j < i && 0 <= k < n ==> multiset(b[k])[j] == if a[j] == k then 1 else 0` | ✗ postcondition `ensures forall j, k :: 0 <= j < \|a\| && 0 <= k < n ==> multiset(b[k])[j] == if a[j] == k then 1 else 0` |
| probe `assert a[i] < \|b\|;` | ✓ known |

Without the bound the count invariant is "not maintained": nothing says position `i` was absent,
so its new count could be more than 1. W1 is one loop, because each position goes to exactly one
row. In the exercise each vertex `u` has a whole list `g[u]` of targets, so a second loop runs over
it (W2).

**W2 · R3 + R4: the edge list.** The pairs `(x, y)`, one for every entry `y` of `L[x]`, collected in
a flat list `e`. The outer invariants: a bound (every pair listed so far has its row `< u`) and
"rows `0 .. u - 1` are listed" (counts for `x < u`). The inner loop assigns `e`, so it restates both
(R4), with the bound relaxed to `<= u`, and adds "row `u` is listed up to `i`": a count over the
prefix `L[u][..i]` (R3, with R3's two asserts in the same places). At `i = |L[u]|` that count is
the outer count for `x = u`, so the outer invariant holds at `u + 1`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall m :: 0 <= m < \|e\| ==> e[m].0 < u` | ✗ invariant on entry `e[m].0 <= u` · ✗ invariant on entry `multiset(e)[(u, y)] == multiset(L[u][..i])[y]` |
| off W2 `invariant forall x, y :: 0 <= x < u ==> multiset(e)[(x, y)] == multiset(L[x])[y]` | ✗ postcondition `ensures forall x, y :: 0 <= x < \|L\| ==> multiset(e)[(x, y)] == multiset(L[x])[y]` · ✗ invariant on entry `0 <= x < u ==> multiset(e)[(x, y)]` |
| off W2 `invariant forall m :: 0 <= m < \|e\| ==> e[m].0 <= u` | ✗ invariant maintained `e[m].0 < u` |
| off W2 `invariant forall y :: multiset(e)[(u, y)] == multiset(L[u][..i])[y]` | ✗ invariant maintained `0 <= x < u ==> multiset(e)[(x, y)]` |

The outer bound is what makes the inner row-`u` count start at 0: without it, pairs with row `u`
might already be in `e`. The exercise combines the two: W1's rows built by appending (with the
length and the bound kept in both loops), and W2's two loops with the row-`u` prefix count.

## Traps

- **Membership is not enough.** `x in h[v]` says nothing about how often `x` occurs. A solution that
  appends every reversed edge twice, or skips a parallel edge already present, has the right
  members and the wrong counts; the spec compares counts, so it rejects both.
- **The count over a prefix needs two asserts** (R3): `g[u][..i + 1] == g[u][..i] + [v]` in the inner
  body, and `g[u][..|g[u]|] == g[u]` after the inner loop. Without the first, the row-`u` count is
  "not maintained"; without the second, the outer "rows done" count is "not maintained". For `in`
  neither is needed; for `multiset` both are.
- **The inner loop forgets `|h| == |g|`** (R4). It assigns `h`, so the outer invariants about `h`
  are not known inside it. Without restating the length: five errors. If every inner invariant
  ranges over `v < |g|`, all five are "index out of range": at `h[v]` in the body, on the two
  counts, and twice on the bound. If the inner bound ranges over `v < |h|` instead, the bound has
  no error and the two counts get "not maintained" besides their index error.
- **A bound in both loops.** The outer "every listed source is `< u`" gives `ValidGraph(h)` at the
  end and makes the row-`u` count start at 0. Inside, it is "`<= u`", because the inner loop lists
  `u` itself. Keeping "`< u`" inside fails: it is not maintained once `u` is appended.
- **The inner invariant's count uses the prefix `g[u][..i]`, not `g[u]`.** With `g[u]` it is false
  at `i = 0` ("could not be proved on entry").
- **`h[v] := h[v] + [u];` is rejected** before verification ("LHS of array assignment must
  denote an array element (found `seq<seq<nat>>`)"): `h` is a sequence, a value, not an array.
  Write `h := h[v := h[v] + [u]];` (R2).
- **The spec says what `h` is, not how it is built.** Any `h` with the right length, valid entries
  and counts meets it, for example one that fills each row `h[v]` by scanning all of `g` once per
  vertex. Write the two loops over the edges: that is the exercise.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| n empty rows | `h := seq(n, _ => []);` | R1 |
| append `x` to row `k` | `h := h[k := h[k] + [x]];` (needs `k < \|h\|`) | R2 |
| count of `x` in a list | `multiset(s)[x]` (a `nat`; `x in s` iff it is `> 0`) | R3 |
| "the part scanned so far" as a count | `invariant c == multiset(s[..i])[x]` | R3 |
| make a prefix count move by one pass | `assert s[..i + 1] == s[..i] + [s[i]];` before the update | R3 |
| prefix count at the end is the full count | `assert s[..\|s\|] == s;` after the loop | R3 |
| loop over the vertices, then over `u`'s targets | `for u := 0 to \|g\| { for i := 0 to \|g[u]\| { var v := g[u][i]; … } }` | R4 |
| inner loop that assigns `h` | restate `invariant \|h\| == \|g\|` and the other facts about `h` inside it | R4 |
| a value not yet seen is absent | bound invariant `forall k, m :: … ==> b[k][m] < i` (inner loop: `<= u`) | W1 |
| outer invariant: rows `0 .. u - 1` done | the count postcondition restricted to `x < u` | W1, W2 |
| inner invariant: row `u` done up to `i` | a count over the prefix `g[u][..i]` | W2 |
| an edge `u -> v`, and how many | `v in g[u]`, `multiset(g[u])[v]` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
