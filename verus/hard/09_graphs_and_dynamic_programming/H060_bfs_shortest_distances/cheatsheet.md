# H060 · BFS shortest distances: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; the M037 constructs (`Vec::new`/`push`, `for`
loops, loop isolation); `vec![x; n]` and `v.set(i, x)` (H058); the `deep_view` bridge assert
(E104, M112); walks, `reachable` and induction over a walk by `drop_last` (E105, E106).
**New here:** a ghost `Set` that counts what a loop has marked, `lemma_len_subset` with
`set_int_range`, a `while` loop over a `Vec` that the body grows, `choose` for a witness walk and
a new witness by extension, an "every marked item is in the queue" invariant kept across `push`,
a sorted pair invariant and its trigger.

**Breadth-first search (BFS).** Start from the source `s` with label `dist[s] = 0` and a queue
holding `s`. Repeatedly take the vertex `u` at the front of the queue and scan its row `g[u]`:
every target `v` that has no label yet gets `dist[v] = dist[u] + 1` and joins the back of the
queue. The labels along the queue never decrease, and at any moment they take at most two values
(`d` at the front, maybe `d + 1` further back). That is why the first label a vertex gets is the
length of a shortest walk. Here the queue is a `Vec` `q` with a cursor `head`: `q[head..]` waits,
`q[..head]` is done, and nothing is ever removed. `u64::MAX` is the label "infinity": no walk from
`s` reaches the vertex.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H060` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call or an `assert` that supplies the missing fact |
| postcondition not satisfied, on an `exists` clause | no witness term is in the context | assert the clause's trigger term at a concrete witness (R5) |
| postcondition not satisfied, in a recursive `proof fn` | the induction hypothesis or the last step's fact is missing | the named-index assert and the recursive call (R2) |
| decreases not satisfied at end of loop | the measure may not be smaller, or may be negative, after a pass | a bound that keeps it `>= 0`: an invariant (R3) or a counting lemma call (R1, W1) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values; an `exists` invariant needs its witness asserted before the loop |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant (R4, R7), or an assert in the body that names a witness (R5, R6) |
| precondition not satisfied | a call's `requires`, or an index bound such as `dist[v]`'s `v < dist.len()`, is not known there | the bridge assert, a restated fact, or a lemma call before the line |
| assertion failed, on the `exists` line of an `assert forall … by { }` | the block did not name a witness for that `exists` | assert the trigger term at the witness inside the block (R6) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; or name the trigger (`#![trigger q[a], q[b]]`, R7) |
| note: recommendation not met (pointing into vstd, e.g. `vec.rs` or `seq.rs`) | information, not an error: some `dist[i]` in a clause has an index Verus could not show in bounds; it comes with a real error, usually because `dist.len() == n` itself failed | fix the error next to it; the note goes away with it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(x)` of a plain parameter is just `x`. `18446744073709551615` is `u64::MAX`.

---

## Part 1 · `lemma_queue_fits`

Statement: a set `D` of integers whose members all lie in `0 .. n - 1` has at most `n` members.
In `bfs`, `D` holds the labelled vertices and has one member per queue entry, so this bounds the
queue: `q.len() <= n`.

### Counting the members of a set

**R1 · `lemma_len_subset(a, set_int_range(lo, hi))`** (imported with
`use vstd::set_lib::{set_int_range, lemma_len_subset};`) changes the **context**: a set whose
members all lie in `lo .. hi - 1` has at most `hi - lo` of them. `set_int_range(lo, hi)` is the set
`{lo, …, hi - 1}`; its members and its size `hi - lo` are known by default. "Every member of `a` is
in it" is automatic too, but Verus never compares set sizes by itself: the bound comes only from
the call. Placeholders: `seen: Set<int>`, the range `lo .. hi`.

| Experiment | Verifier |
|---|---|
| probe `assert(seen.subset_of(set_int_range(lo, hi)));` | ✓ known |
| off R1 `lemma_len_subset(seen, set_int_range(lo, hi));` | ✗ postcondition `seen.len() <= hi - lo` |

## Part 2 · `lemma_potential`

Statement: suppose `dist[s] == 0` and no edge raises a label by more than one: for every edge
`u -> w` with `dist[u]` finite, `dist[w]` is finite and `dist[w] <= dist[u] + 1`. Then every walk
`p` from `s` to `v` has at least `dist[v]` edges, and `dist[v]` is finite. (Each edge adds one to
the walk's length and at most one to the label, and the label starts at 0.)

### A lower bound by induction over a walk

**R2 · induction over a sequence by `drop_last`, with a named index** changes the **context**. Name
`i = c.len() - 2`, the index of the last step's start. `assert(succ(c[i], c[i + 1]));` puts the
term `succ(c[i], c[i + 1])` in the context: it fires `ladder`'s `forall` (which gives the fact) and
the step hypothesis (which gives `lab[c.last()] <= lab[c[i]] + 1`). The recursive call on
`c.drop_last()`, a ladder from `1` to `c[i]`, adds `lab[c[i]] <= c.len() - 2`. Both are needed:
`c.drop_last()` being a ladder is automatic, the last step is not. Placeholders: the step relation
`succ(a, b)` (`b == a + 1` or `b == 2 * a`), a ladder `c: Seq<int>` from `1` to `b`, labels
`lab: Seq<int>` with `lab[1] == 0`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(succ(c[i], c[i + 1]));` | ✗ postcondition `lab[b] <= c.len() - 1` |
| off R2 `r2_lower(lab, c.drop_last(), c[i]);` | ✗ postcondition `lab[b] <= c.len() - 1` |

In the exercise the step is `edge(g, p[i], p[i + 1])`, and the hypothesis is stated over `edge`, so
the same term fires both. Guard the call with `if p.len() > 1`: a one-vertex walk is `s` itself,
with label 0.

## Part 3 · `bfs`

Statement: return `dist` with `dist[s] == 0`; `dist[v] == u64::MAX` exactly when `v` is not
reachable from `s`; every finite `dist[v]` is the length of some walk from `s` to `v`; and every
walk from `s` to `v` has at least `dist[v]` edges. `wf` and `n <= 1_000_000` are given.

### A loop that grows what it scans

**R3 · `while c < w.len()` with `decreases cap - c`** changes the **goal list**. The body may push
onto `w`, so `w.len() - c` need not shrink. A fixed bound minus the cursor does, and Verus adds the
goal: at the end of every pass `cap - c` is smaller and still `>= 0`. That needs
`c < w.len() <= cap`, so the bound on `w` must be known in the body: an invariant here, a lemma call
at the top of each pass in the exercise (W1). Placeholders: `w: Vec<usize>`, the cursor `c`, the
bound `cap`.

| Experiment | Verifier |
|---|---|
| off R3 `w.len() <= cap,` | ✗ termination `while c < w.len()` · ✗ postcondition `w.len() <= cap` |
| probe `assert(c < cap);` | ✓ known |

### A ghost set that counts the marks

**R4 · `let ghost mut seen: Set<int>` and `proof { seen = seen.insert(x as int); }`** change the
**context**: `seen.insert(x).len()` is `seen.len() + 1` exactly when `x` was not in `seen`. The
invariant "`seen` holds exactly the marked values",
`forall|v: int| #[trigger] seen.contains(v) <==> (0 <= v < n && mark[v])`, is what says a value
marked just now was not in `seen` yet. With it, `seen.len() == cnt` survives `cnt = cnt + 1`.
Ghost code costs nothing at run time. Placeholders: marks `mark: Vec<bool>`, a count `cnt`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|v: int\| #[trigger] seen.contains(v) <==> (0 <= v < n && mark[v]),` | ✗ invariant maintained `seen.len() == cnt` |
| probe `assert(!seen.contains(x as int));` | ✓ known |

### Witness walks

**R5 · `let c = choose|c: T| P(c);`, then a new witness by extension** changes the **context**, then
the **goal**. When `exists|c| P(c)` is known, `choose` names one such `c`, and `P(c)` is known for
it. A new `exists` goal is proved only from a term that matches its trigger: assert the trigger
term at a concrete witness, here the old ladder with one more step,
`climbs(c.push(2 * a), 1, 2 * a)`. Verus then checks the body (`c.push(2 * a)` is a ladder: the old
steps plus `succ(a, 2 * a)`) by itself. At the start of the exercise the witness for `s` is the
one-vertex walk `seq![s as int]`. Placeholders: `climbs(c, a, b)` (a ladder from `a` to `b`), its
length `r + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|d: Seq<int>\| #[trigger] climbs(d, 1, 1) && d.len() == 1);` | ✗ unknown |
| probe `assert(climbs(c, 1, a));` | ✓ known |
| off R5 `assert(climbs(c.push(2 * a), 1, 2 * a));` | ✗ postcondition `exists\|c: Seq<int>\| #[trigger] climbs(c, 1, 2 * a) && c.len() == r + 2` |

The first probe fails even though `seq![1]` is a witness: nothing in the context mentions
`climbs(seq![1], …)`.

### Every marked item is in the queue

**R6 · `forall|v| … ==> exists|a: int| 0 <= a < q.len() && #[trigger] q[a] == v` across a push**
changes the **goal list**: after `q.push(x)` the `exists` needs a witness index again, for every
`v`. One `assert forall|w| … implies exists|a| … by { … }` does it. For `x` the witness is the new
last index, `assert(q[q.len() - 1] == w);`. For every other `w` it is the old index: take it with
`choose` from a ghost snapshot `let ghost q1 = q@;` made before the push (push leaves the old
entries unchanged), and assert `q[a] == w` so the trigger `q[a]` appears. Placeholders:
`q: &mut Vec<usize>`, marks `mark: &mut Vec<bool>`, the new item `x`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(q[q.len() - 1] == w);` | ✗ assertion `exists\|a: int\| 0 <= a < q.len() && #[trigger] q[a] == w by {` |
| off R6 `assert(q[a] == w);` | ✗ assertion `exists\|a: int\| 0 <= a < q.len() && #[trigger] q[a] == w by {` |

### A sorted queue

**R7 · a pair invariant `forall|a: int, b: int| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> q[a] <= q[b]`**
changes the **goal list**, together with the bound `forall|a: int| … ==> #[trigger] q[a] <= top`:
pushing a value that is at least every entry keeps the list sorted, and the bound is what says the
pushed value is. In the exercise the pushed label is `dist[u] + 1`, and the "near" invariant (every
label in the queue is at most `dist[q[head]] + 1`) plays the bound. `#![trigger q[a], q[b]]` fires
the pair on two reads of `q`. In this guide Verus picks that trigger by itself, silently. In the
exercise the terms are `dist[q[a] as int] <= dist[q[b] as int]`: without the annotation Verus picks
the same two reads `q[a]`, `q[b]` and still verifies, but prints a "low confidence" note on both
loops' "sorted" invariant; naming the trigger silences the note. Placeholders: `q: Vec<u64>`, its
running maximum `top`.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|a: int\| 0 <= a < q.len() ==> #[trigger] q[a] <= top,` | ✗ invariant maintained `forall\|a: int, b: int\| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> q[a] <= q[b]` |
| off R7 `forall\|a: int, b: int\| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> q[a] <= q[b],` | ✗ postcondition `forall\|a: int, b: int\| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> q[a] <= q[b]` · ✘ `q.view().index(a) <= q.view().index(b)` |

When the cursor moves from `head` to `head + 1`, "sorted" gives `dist[q[head]] <= dist[q[head + 1]]`,
so "near" carries over to the new front by itself.

### Worked combination

**W1 · R1 + R3 + R4:** discover the numbers below `n` that `1` reaches by `succ`, with marks and a
queue `q` with a cursor `head`. The loop pushes onto `q`, so it ends by counting: the ghost set
`seen` holds the marked numbers, one per queue entry (R4), and R1's call at the top of each pass
bounds it by `n`, so `head < q.len() <= n` keeps `decreases n - head` (R3) `>= 0`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|v: int\| #[trigger] seen.contains(v) <==> (0 <= v < n && mark[v]),` | ✗ precondition `r1_few(seen, 0, n as int)` · ✗ invariant maintained `seen.len() == q.len()` |
| off W1 `proof { r1_few(seen, 0, n as int); }` | ✗ termination `while head < q.len()` |

The exercise's outer loop is W1 with labels instead of marks. The labels add the invariants of
R6 (queue holds), R7 (sorted, near), R5 (witnesses), the "done" rows, and "queue entries"
(`dist[q[a]] <= a`, which with `q.len() <= n` keeps `dist[u] + 1` far from `u64::MAX`).

**W2 · W1 with an inner loop (loop isolation, twice):** the pass scans `u`'s two successors with
`for k in 0..2`. The inner loop changes `mark`, `q` and `seen`, and inside a loop only its own
invariants are known, so its list is W1's list copied, plus a fact about the pass's own local
`u` (`u < n`), which came from the outer invariant on `q` and is hidden too. Drop a copied line and
W1's invariant fails at the end of the outer body (the inner loop forgot it); drop `u < n` and
`u + 1` and `2 * u` may overflow. The function's `requires` (`2 <= n`) is not known inside either.

| Experiment | Verifier |
|---|---|
| off W2 `seen.len() == q.len(),` | ✗ invariant maintained `seen.len() == q.len(),` |
| off W2 `u < n,` | ✗ overflow `let w = if k == 0 { u + 1 } else { 2 * u };` · ✗ overflow `let w = if k == 0 { u + 1 } else { 2 * u };` |
| probe `assert(2 <= n);` | ✗ unknown |

In the exercise the inner loop over `g[u]` changes `dist`, `q` and `D`, so it copies all the outer
invariants, states "near" against `du1`, and adds the pass's facts: `head < q.len()`,
`q[head] == u`, `du1 == dist[u] + 1 <= n`, and "the row so far is done".

## Traps

- **An exec read does not fire `wf`.** After `let v = g[u][k];` write
  `assert(g.deep_view()[u as int][k as int] == v);`, or `dist[v]` fails its precondition.
- **`exists` invariants need a witness term, every time.** Before the loop: `seq![s as int]` and
  `q[0] == s`. After a discovery: the extended walk (R5) and both cases of "queue holds" (R6).
- **`decreases n - head` needs `q.len() <= n`**, which no invariant says directly: call
  `lemma_queue_fits` at the top of each pass (W1). The same call bounds `dist[u] + 1`.
- **`edge` casts `v as usize`.** A fact about `g[u][k]` reaches `edge(g, u, w)` only when Verus
  knows `w` fits a `usize`; in `bfs` it does (`w < n`), in a lemma over an arbitrary
  `Seq<Seq<usize>>` it does not. State `lemma_potential`'s hypothesis over `edge`, not over
  `g[u][k]`, and let `bfs` supply it.
- **The "done" invariant and its trigger.** Write it over the row read:
  `forall|a: int, x: int| 0 <= a < head && 0 <= x < g.deep_view()[q[a] as int].len() ==>
  dist[#[trigger] g.deep_view()[q[a] as int][x] as int] != u64::MAX && dist[g.deep_view()[q[a] as int][x] as int] <= dist[q[a] as int] + 1`.
  That trigger is also what Verus picks by itself (with a "low confidence" note), and the solution
  verifies with the trigger on the `dist[…]` term instead; a trigger on `q[a]` alone is rejected
  ("trigger does not cover variable x"). It fires at the end because `edge(g, u, w)` contains
  `g[u].contains(w)`, which Verus unfolds to "some `x` with `g[u][x] == w`": that names the term
  `g.deep_view()[u][x]`, and "queue holds" gives an `a` with `q[a] == u`, so the term matches.
- **`lemma_potential`'s hypothesis needs no proof of its own in `bfs`.** After the loop
  `head == q.len()`, every labelled `u` is some `q[a]` with `a < head` ("queue holds"), and "done"
  at `a` covers its row, so Verus proves the hypothesis at the call by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a set of numbers in `lo .. hi - 1` has at most `hi - lo` members | `lemma_len_subset(s, set_int_range(lo, hi));` | R1 |
| a lower bound over a walk, by induction | `let i: int = p.len() - 2; assert(edge(g, p[i], p[i + 1])); lemma(…, p.drop_last(), p[i]);` | R2 |
| a loop over a Vec the body grows | `while head < q.len() … decreases n - head` with `q.len() <= n` known in the body | R3 |
| count marks with a ghost set | `let ghost mut D: Set<int> = …; proof { D = D.insert(v as int); }`, invariant `D.contains(v) <==> marked(v)` | R4 |
| use a known `exists` | `let ghost p = choose\|p: Seq<int>\| P(p);` | R5 |
| prove an `exists` | `assert(P(witness));` with the trigger term at the witness | R5 |
| keep "every marked item is in q" across a push | `assert forall\|w\| … implies exists\|a\| … by { … }` naming the last index or the old one | R6 |
| a sorted queue | `forall\|a: int, b: int\| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> …` plus a bound on what is pushed | R7 |
| an inner loop inside a loop | copy the outer invariants into the inner `invariant`, plus facts about the pass's locals (`u < n`) | W2 |
| "every row scanned so far is done" | `forall\|a: int, x: int\| 0 <= a < head && 0 <= x < g.deep_view()[q[a] as int].len() ==> dist[#[trigger] g.deep_view()[q[a] as int][x] as int] …` | |
| the walk to a newly found `v` | `assert(walk_from_to(g.deep_view(), p.push(v as int), s as int, v as int));` | R5 |
| a fact about `g[u][k]` that `wf` covers | `assert(g.deep_view()[u as int][k as int] == v);` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
