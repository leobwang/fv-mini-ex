# M074 · Critical path in a task DAG: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `for` loops with invariants, sequences and slices,
ghost functions and predicates; induction on a sequence by dropping its last element, with
`{:induction false}` and `decreases |p|` (E093); forall statements. **New here:** the task-DAG
model (a boolean matrix in topological order), a DP that fills a table in task order, a ghost
table of witnesses, a maximum kept together with its witness, `{:trigger}` to stop two
invariants from feeding each other, proving a named `exists` by naming the witness, and a bound
over every chain by a lemma called in a forall statement.

**The task model.** There are `n` tasks `0 .. n - 1`. `M` is an `n`-by-`n` boolean matrix
(`SquareB(M)`: every row has `n` entries), and `M[u][v]` means task `u` must finish before task `v`
starts: an edge `u -> v`. The tasks are numbered in **topological order**: `M[u][v]` implies
`u < v`, so every edge goes forward and there is no cycle (the graph is a DAG, a directed acyclic
graph). `dur[u]` is task `u`'s duration. A **chain** is a nonempty sequence of tasks `p` with an
edge between each pair of neighbours (`IsChain(M, p)`, quantifier-based like the topic's `IsWalk`).
`Before(dur, p)` adds up the durations of every task of `p` except the last: the time the chain
needs before its last task may start. It peels off the last task, like M020's `Sum`. The
**earliest start** `es[v]` is the largest `Before` over the chains ending at `v`. The project
takes the largest `es[v] + dur[v]` over all `v`, and a **critical path** is a chain `p` ending
at such a `v` with `Before(dur, p) + dur[v]` equal to it. The exercise computes `es`, the table
behind both; the chain is its ghost witness `P[v]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M074` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, a forall statement that names the witness (R4), or a lemma call for every chain (R6) |
| possible violation of postcondition of forall statement | the body of a `forall v \| … ensures Q(v) { … }` does not prove `Q(v)` | in the body, name the term the needed fact is triggered by (`P[v]`, R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | an invariant of the inner loop that supplies the missing fact (the witness, or "best beats every predecessor seen") |
| a precondition for this call could not be proved | a `requires` of the called lemma is not known at the call | an invariant that gives it, or a guard such as `if \|p\| > 1` |
| Verification out of resource (located at the method's declaration line, not at a clause) | the verifier kept instantiating quantified facts until its budget ran out: usually two facts feeding each other (a matching loop) | `{:trigger}` on the invariants (R4), or remove an assert that brings in new terms |
| index out of range | `s[k]` with `k` not known to be below `\|s\|` | a length invariant (`\|P\| == v`) |

---

## Part 1 · `EarliestStart`

Statement: return `es` with `|es| == n` such that, for every task `v`, some chain ending at `v`
has `Before` equal to `es[v]` (`Achieved(M, dur, v, es[v])`), and every chain `p` has
`Before(dur, p) <= es[p[|p| - 1]]`. So `es[v]` is exactly the earliest start of `v`. The
algorithm: since every edge goes forward, compute `es[0], es[1], …` in order; `es[v]` is the best
`es[u] + dur[u]` over the tasks `u` with `M[u][v]` (all `< v`, so already final), or 0.

### Keeping witnesses

**R1 · a ghost table `ghost var K: seq<nat> := [];` grown by `K := K + [w];`** changes the
**context**: `(K + [w])[|K|] == w`, and every old entry is unchanged. So an invariant about the
entries written so far survives the append, and the new entry is exactly `w`. `ghost` means only
the verifier sees the table: specs, invariants and asserts may read it, compiled code may not. In
the exercise the table `P` holds, for every finished task `x`, a chain that achieves `es[x]`.
A loop keeps only what its invariants say: here only `|K| == i`, so the first probe fails. A
witness table therefore always comes with an invariant about its entries (W1, and step 3 of the
exercise). Placeholders: `a b: seq<int>`, the table `K` of positions.

| Experiment | Verifier |
|---|---|
| probe `assert forall j :: 0 <= j < \|K\| ==> K[j] == j;` | ✗ unknown |
| probe `assert (K + [i])[\|K\|] == i;` | ✓ known |
| probe `assert forall j :: 0 <= j < \|K\| ==> (K + [i])[j] == K[j];` | ✓ known |

**R2 · a maximum with a witness** changes the **goal list**: the loop keeps two invariants,
"the witness reaches `best`" and "`best` beats every candidate seen so far". Whenever `best`
changes, the witness changes with it, in the same branch. In the exercise the candidates are
`es[u] + dur[u]` for the predecessors `u` of `v`, and the witness is the chain `P[u] + [v]`.
Placeholders: `a: seq<int>` nonempty, `best: int`, the ghost witness position `k`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant k < \|a\| && a[k] == best` | ✗ postcondition `ensures k < \|a\| && a[k] == best` · ✗ postcondition `ensures k < \|a\| && a[k] == best` |
| off R2 `invariant forall j :: 0 <= j < i ==> a[j] <= best` | ✗ postcondition `ensures forall j :: 0 <= j < \|a\| ==> a[j] <= best` |

The first row has two errors on one clause: one for `k < |a|`, one for `a[k] == best`.

**R3 · a last-element recursive function on an append `s + [x]`** changes the **context** with no
step: the verifier knows `(s + [x])[..|s|] == s` by itself, so `Head(s + [x])` unfolds to `Head(s)`
plus the last element of `s`. Compare a slice of a slice (M020's R3): `Head(s[..k + 1])` unfolds
to `Head(s[..k + 1][..k])`, and without an extensionality assert the verifier does not know that
this is `Head(s[..k])` (the last probe fails). An append needs no such step. In the exercise,
`Before(dur, P[u] + [v])` is `Before(dur, P[u]) + dur[u]` with no assert. Placeholders:
`s: seq<int>`, `x: int`, `1 <= k < |s|`, `Head(s)` = the sum of all elements of `s` but the last.

| Experiment | Verifier |
|---|---|
| probe `assert Head(s + [x]) == Head(s) + s[\|s\| - 1];` | ✓ known |
| probe `assert (s + [x])[..\|s\|] == s;` | ✓ known |
| probe `assert Head(s[..k + 1]) == Head(s[..k]) + s[k - 1];` | ✗ unknown |

### The existence half

**R4 · `{:trigger P[y]}` on a witness table, and a line that names `P[y]`,** change the
**context**. A `forall` fact is used only at terms of the proof that match its **trigger**.
`forall y {:trigger P[y]} :: … P[y] … h[y] …` is used at `y` only where `P[y]` occurs. Without
the annotation Dafny picks the triggers itself: `{h[y]}` and `{P[y]}`. Then the fact fires at every
`h[t]` the proof mentions. In the exercise that is a **matching loop**: the witness fact fires at
every `es[x]`, it unfolds the chain `P[x]`, whose edges `M[…][…]` fire the edge invariant at new
`es` entries, and so on until the verifier runs out of resources. `{:trigger M[u][x]}` on the edge
invariant does the same on the other side: the edge fact is used only at edges the proof names.
The price: an `exists` such as `Got(E, y, h[y])` now needs a line that names the witness. The
statement `forall y | 0 <= y < |h| ensures Got(E, y, h[y]) { assert Linked(E, P[y]); }` does it
for every `y` at once. Placeholders: an edge set `E: set<(int, int)>`, values `h: seq<int>`, a
witness table `P: seq<seq<int>>`, `Linked(E, p)` (each neighbour pair is an edge), and
`Got(E, y, t)` = some Linked sequence ending at `y` has `Head` equal to `t`.

| Experiment | Verifier |
|---|---|
| probe `assert Got(E, y, h[y]);` | ✗ unknown |
| off R4 `assert Linked(E, P[y]);` | ✗ forall postcondition `ensures Got(E, y, h[y])` |
| probe `lemma R4_default(E: set<(int, int)>, h: seq<int>, P: seq<seq<int>>) requires \|P\| == \|h\| requires forall y :: 0 <= y < \|h\| ==> \|P[y]\| >= 1 && Linked(E, P[y]) && P[y][\|P[y]\| - 1] == y && Head(P[y]) == h[y] ensures forall y :: 0 <= y < \|h\| ==> Got(E, y, h[y]) { }` | ✓ known |

The probe is the first line of the forall body: `h[y]` is mentioned, but the trigger is `P[y]`, so
nothing about the witness is known yet. The last probe is the same lemma with Dafny's own
triggers: it needs no body at all, because the fact fires at `h[y]`. That convenience is exactly
what loops in the exercise, so the exercise takes the trigger and the one-line body.

### The upper-bound half

**R5 · a bound along a sequence by induction** (E093's shape) changes the **context**: the call on
the prefix `p[..|p| - 1]` gives the bound at the element before the last. One edge fact carries it
to the last element. Here each edge `(a, b)` has `a + a <= b`, so
`Head(p) = Head(prefix) + p[|p| - 2] <= p[|p| - 2] + p[|p| - 2] <= p[|p| - 1]`. In the exercise
each edge `u -> x` has `es[u] + dur[u] <= es[x]`, and
`Before(dur, p) = Before(dur, prefix) + dur[p[|p| - 2]] <= es[p[|p| - 2]] + dur[p[|p| - 2]] <= es[last]`.
The call needs the guard `if |p| > 1`: the prefix of a one-element sequence is empty.
Placeholders: `E`, `p: seq<int>` with `p[0] >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Head(p) == Head(p[..\|p\| - 1]) + p[\|p\| - 2];` | ✓ known |
| off R5 `R5_climb(E, p[..\|p\| - 1]);` | ✗ postcondition `ensures Head(p) <= p[\|p\| - 1]` |

**R6 · `forall p | R(p) { L(p); }`** (a forall statement whose body calls a lemma) changes the
**context**: `L`'s `ensures` becomes known for every `p` with `R(p)`, as one `forall` fact. That is
how a lemma about one chain proves the postcondition about all chains. Placeholders: `E`, the
lemma `R5_climb`.

| Experiment | Verifier |
|---|---|
| off R6 `R5_climb(E, p);` | ✗ forall postcondition `ensures Head(p) <= p[\|p\| - 1]` |

### Worked combinations

**W1 · R1 + R2 + R4: prefix maxima.** `m[i]` is the largest of `a[0], …, a[i]`, computed by an
inner scan, with a ghost table `K` of witness positions (`a[K[x]] == m[x]`). The outer invariants:
the lengths, the witness table (with `{:trigger K[x]}`, as in R4), and "every entry seen is at
most its maximum", a fact about pairs `k <= x`. The inner loop is R2: `best` and its witness `w`.
It assigns neither `m` nor `K`, so the outer facts about them hold inside it (the probe). Compare
M068's R4, where the inner loop assigned the outer variable and had to restate its facts. After the
loop, R4's forall statement names `K[i]`. `Seen(a, i, y)` = `y` is one of `a[0 .. i]`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall x {:trigger K[x]} :: 0 <= x < i ==> K[x] <= x && a[K[x]] == m[x]` | ✗ forall postcondition `ensures Seen(a, i, m[i])` · ✗ assertion `assert a[K[i]] == m[i];` · ✗ index `assert a[K[i]] == m[i];` |
| off W1 `invariant forall x, k :: 0 <= k <= x < i ==> a[k] <= m[x]` | ✗ postcondition `ensures forall i, k :: 0 <= k <= i < \|a\| ==> a[k] <= m[i]` |
| off W1 `invariant w <= i && a[w] == best` | ✗ invariant maintained `invariant forall x {:trigger K[x]} :: 0 <= x < i ==> K[x] <= x && a[K[x]] == m[x]` |
| off W1 `invariant forall j :: 0 <= j < k ==> a[j] <= best` | ✗ invariant maintained `invariant forall x, k :: 0 <= k <= x < i ==> a[k] <= m[x]` |
| probe `assert \|m\| == i && \|K\| == i;` | ✓ known |
| off W1 `assert a[K[i]] == m[i];` | ✗ forall postcondition `ensures Seen(a, i, m[i])` |

The exercise has the same shape with chains for positions: the outer table `P` of witness chains,
the inner maximum over the predecessors of `v` with its chain, the pair invariant "every edge into
a finished task is respected" in place of W1's "every entry seen is at most its maximum", and
the forall statement naming `P[v]` at the end. The upper bound (R5, R6) is the part W1 does not
need: in W1 the pair invariant already is the second postcondition.

## Traps

- **No extensionality assert after `p := P[u] + [v];`** (R3). `Before(dur, P[u] + [v])` unfolds by
  itself, unlike M020's slice of a slice. Writing `assert p[..|p| - 1] == P[u];` anyway is
  harmless with the two triggers, but it is not needed.
- **"Verification out of resource" points at the method's declaration, not at a clause.** Here it means the
  witness invariant and the edge invariant feed each other (R4). Put `{:trigger P[x]}` on the first
  and `{:trigger M[u][x]}` on the second. With neither, the finished solution runs out of
  resources. With only the edge trigger it verifies at the learner limit but needs about 6.5M
  resource units, over the 5M solution limit. With only the witness trigger, the finished solution
  verifies, but while the upper-bound lemma is still missing the error is "out of resource"
  instead of the postcondition.
- **The witness table needs its final step.** With `{:trigger P[x]}` the fact about `P[v]` is used
  only where `P[v]` is written, so `Achieved` for every `v` needs the forall statement of step 5
  with `assert IsChain(M, P[v]);`. Without the statement: "a postcondition could not be proved";
  with an empty body: "possible violation of postcondition of forall statement".
- **Start `best` at 0 with the chain `[v]`.** A task with no predecessor starts at time 0, and the
  one-task chain `[v]` has `Before` 0. Starting `p` empty breaks `IsChain` (a chain is nonempty).
- **State the lemma's edge requires over all `u, x < |M|`.** The loop's invariant at `v = |M|`
  speaks of `u < x < |M|`; together with the DAG `requires` (`M[u][x] ==> u < x`) the verifier turns
  it into the all-pairs form at the call. Without the edge invariant the call fails with "a
  precondition for this call could not be proved" on that requires.
- **The spec cannot force a single pass.** Any `es` with the two properties meets it, for example
  one computed by trying every chain. Write the DP in task order: that is the exercise.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a table of witnesses only the verifier sees | `ghost var P: seq<seq<nat>> := [];` … `P := P + [p];` | R1 |
| invariant: entry `x` of the table achieves `es[x]` | `forall x {:trigger P[x]} :: 0 <= x < v ==> IsChain(M, P[x]) && …` | R1, R4 |
| a maximum with its witness | `if cand > best { best := cand; p := …; }`, invariants "witness reaches best" and "best beats all seen" | R2 |
| extend a chain by one task | `P[u] + [v]`; `Before` of it unfolds with no assert | R3 |
| restrict where a `forall` fact is used | `forall x {:trigger P[x]} :: …` (only at terms `P[t]`) | R4 |
| prove a named `exists` for every `v` | `forall v \| 0 <= v < n ensures Q(v) { assert …P[v]…; }` | R4 |
| a bound along a chain | lemma with `{:induction false}`, `decreases \|p\|`, body `if \|p\| > 1 { L(…, p[..\|p\| - 1]); }` | R5 |
| a lemma for every chain | `forall p \| IsChain(M, p) { L(…, p); }` | R6 |
| facts about variables the inner loop does not assign | nothing: they hold inside it as the outer invariants say | W1 |
| tasks in topological order | `M[u][v] ==> u < v`: compute in index order, predecessors are done | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
