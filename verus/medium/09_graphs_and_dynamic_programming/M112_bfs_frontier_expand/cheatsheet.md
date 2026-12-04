# M112 · Expand one BFS frontier: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `usize`,
`Vec` and its view `v@`, `Vec::new`/`push`/`set`, `old(v)`/`final(v)` on a `&mut` parameter,
`spec fn`, `proof fn`. From earlier problems: the nested views `t[r]@`, `t[r][k]` and
`t.deep_view()` (E104, M109), loop isolation (M109 R2), a witness for an `exists` named by its
trigger term (E105), a loop inside a loop is isolated too (M110 R2), the bridge assert from an exec
read `g[u][k]` to `g.deep_view()` (M110 R3, M111 R4), and `assert forall … implies … by` with a
witness inside the block (M111 R5). R1, R2 and R5 below repeat these briefly, on this problem's
objects. **New here:** an `exists` in an invariant that grows by one inner loop's worth per outer
pass (an inner third disjunct, turned into the outer `exists` by R5); `no_duplicates` kept across
a push (R3); `broadcast use` of one vstd lemma (R4).

**The graph conventions of this topic** (every graph problem in `09` uses them): the vertices are
`0..n-1` with `n = g.len()`; `g[u]` lists `u`'s out-neighbours (repeats and self-loops allowed).
The spec looks at `g` through `g.deep_view()`, a `Seq<Seq<usize>>`. `wf(g.deep_view())` says every
entry of every row is a vertex, with trigger `g[u][k]`; `edge(g.deep_view(), u, v)` says `u` and `v`
are vertices and `v` occurs in row `u`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M112` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact |
| invariant not satisfied before loop | the invariant is false at the start, or nothing known there proves it | for an inner loop: the outer invariant it starts from (W1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for the next index | a step in the body (R2, R3, R4), or, for the outer loop, the step after the inner loop (R5) |
| precondition not satisfied, at `vis[v]`, `vis.set(v, true)` or `g[u][k]` | an index may be past the end | the bridge assert (R2), or `u < g.len()` in the inner invariant (R1) |
| assertion failed, on an `assert forall … implies … by` | the claim does not follow for an arbitrary vertex | the witness step inside the `by` block (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met, at `old(vis)[v]` | information, not an error: inside a loop `old(vis).len()` is not known, so the spec index is not known to be in range. Verus prints it only beside a real error | fix the real error; the note goes with it |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`,
`old(vis)`/`final(vis)` of a `&mut` parameter as `mut_ref_current(old(vis))`/`mut_ref_future(old(vis))`,
and a bounded `exists|j| 0 <= j < i && …` as `exists |j| let tmp%% = 0 in … tmp%% <= tmp%% && tmp%% < tmp%% && …`.

---

## Part 1 · `expand`

Statement: `vis` has one mark per vertex and `frontier` lists vertices. After the call, a vertex
`v` is marked exactly when it was marked before or some `frontier[j]` has an edge to `v`; nothing
else changes, and the length of `vis` stays `n`. The result `next` holds every vertex that this
call marked and that was unmarked before, each once. The vis clause (the second) is an `==`, so marking
every vertex fails; the `contains` clause is an `<==>` with `no_duplicates`, so returning extra vertices,
missing one, or listing one twice fails. A frontier vertex with no out-edges marks nothing, and a
vertex reached from two frontier vertices is listed once.

### Two loops

**R1 · an inner loop is isolated too** (the **context** of its body; review of M110 R2). The outer invariant is not
known inside the inner loop, and neither is a fact about a local computed in the outer body before
it: after `let r = rs[i];`, the inner body knows nothing about `r`. Restate what it needs,
`r < t.len()`, in the inner invariant. After the inner loop those facts are known again.
Placeholders: a table `t: &Vec<Vec<usize>>` and a list of row numbers `rs`, all `< t.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `r < t.len(),` | ✗ precondition `z = z \|\| t[r][k] == 0;` |
| probe `assert(r == rs[i as int]);` | ✗ unknown |
| probe `assert(r == rs[i as int] && r < t.len());` | ✓ known |

The first probe is inside the inner loop, the second after it. In the exercise the inner loop
restates `wf(g.deep_view())`, `vis.len() == g.len()`, the two `next` invariants, and `u < g.len()`.

### Reading a neighbour

**R2 · `assert(t.deep_view()[r as int][k as int] == a);`** after `let a = t[r][k];` changes the
**context** (review of M110 R3 and M111 R4). The exec read gives `a == t[r][k]` on the plain view, which fires nothing.
`below(t.deep_view(), m.len())` is a `forall` whose trigger is a `deep_view` entry, so the assert
that names that term makes `a < m.len()` known, and `m[a]` can be read. In the exercise the same
assert fires `wf` (so `vis[v]` is in range) and is the witness for the inner loop's third disjunct
at `x = k`. Placeholders: the table `t`, marks `m`, a row `r` and a position `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(t[r as int][k as int] == a);` | ✓ known |
| off R2 `assert(t.deep_view()[r as int][k as int] == a);` | ✗ precondition `m[a]` |

The probe verifies but does not help: it is the plain view, not the trigger term.

### A list without duplicates

**R3 · `assert(!w@.contains(a));` before `w.push(a)`** changes the **context**. `w@.push(a)` has no
duplicates when `w@` has none and `a` is not in `w@`. Here "`a` is not in `w@`" follows from a
`forall|x| #[trigger] w@.contains(x) ==> …`, which fires only on a term `w@.contains(..)`; the assert
names it at `a`. In the exercise the `forall` is the `next@.contains` invariant, and `vis[v]` being
false is what rules `v` out. Placeholders: `w: &mut Vec<u32>` whose entries are all `< 10`, and
`a >= 10`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(!w@.contains(a));` | ✗ postcondition `final(w)@.no_duplicates()` |

**R4 · `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;`** changes the **context**:
for every term `s.push(a).contains(x)` it adds `s.push(a).contains(x) <==> (a == x || s.contains(x))`.
Without it, after a push not even `w@.contains(a)` is known: `contains` is an `exists`, and nothing
names its witness. Inside a fn body the line holds from where it stands to the end of its block, so
the probes above it do not see it; at file level it holds everywhere, which is where the exercise
puts it. Placeholders: `w: &mut Vec<u32>`, a value `a`.

| Experiment | Verifier |
|---|---|
| probe `assert(w@.contains(a));` | ✗ unknown |
| probe `assert(forall\|x: u32\| old(w)@.contains(x) ==> w@.contains(x));` | ✗ unknown |
| off R4 `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` | ✗ postcondition `forall\|x: u32\| #[trigger] final(w)@.contains(x) <==> (x == a \|\| old(w)@.contains(x))` · ✘ `(mut_ref_future(old(w))).view().contains(x)` |

### Growing the frontier part

**R5 · `assert forall|a| P(a) implies Q(a) by { assert(T(a)); }`** changes the **context**: `Q(a)`
becomes known for every `a` with `P(a)`. M111 R5 used it to prove `contains`; here it grows an
`exists`. Here `Q(a)` is an `exists` over `j < i + 1` whose trigger
is `in_row(t, rs[j], a)`. The verifier never invents a witness (E105), and inside a `forall` there is
one witness per `a`: `T(a) = in_row(t, rs[i], a)` names the trigger term at `j = i`, inside the
`by` block, for an arbitrary `a`. In the exercise `T` is `edge(g.deep_view(), u as int, v)`, guarded
by `if g.deep_view()[u as int].contains(v as usize)` because the claim is an `==` that must also
hold for vertices not in row `u`. Placeholders: `t: Seq<Seq<usize>>`, row numbers `rs: Seq<int>`,
and `i` with `rs[i]` a row.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|j: int\| 0 <= j < i + 1 && #[trigger] in_row(t, rs[j], a));` | ✗ unknown |
| off R5 `assert(in_row(t, rs[i], a));` | ✗ assertion `assert forall\|a: int\| #[trigger] t[rs[i]].contains(a as usize) implies` |

### Worked combinations

**W1 · R1 + R2 + R5:** mark in `m` the **even** entries of every row of the table `t`; odd entries
are read and skipped. Outer invariant: `m[a]` is `old(m)[a]`, or `a` is even and in one of the rows
`0..i`. Inner invariant: the same, with a second way to be found, "`a` is one of the first `k`
entries of row `i`", plus `i < t.len()` (R1). Body: the bridge assert (R2), then `m.set(a, true)`
if `a` is even. After the inner loop the row part, now over the whole row, is turned into the term
`in_row(.., i, a)` (R5), which gives the outer invariant at `i + 1`. Unlike the exercise, W1 scans
every row (no list of rows to visit) and returns no list of new marks.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|a: int\| 0 <= a < m.len() ==> #[trigger] m[a] == (old(m)[a] \|\| (a % 2 == 0 && exists\|x: int\| 0 <= x < i && #[trigger] in_row(t.deep_view(), x, a))),` | ✗ invariant on entry `(exists\|y: int\| 0 <= y < k && #[trigger] t.deep_view()[i as int][y] == a)` · ✗ postcondition `forall\|a: int\| 0 <= a < old(m).len() ==> #[trigger] final(m)[a] == (old(m)[a]` |
| off W1 `i < t.len(),` | ✗ precondition `let a = t[i][k];` · ✗ assertion `assert(t.deep_view()[i as int][k as int] == a);` |
| off W1 `forall\|a: int\| 0 <= a < m.len() ==> #[trigger] m[a] == (old(m)[a] \|\| (a % 2 == 0 && ((exists\|x: int\| 0 <= x < i && #[trigger] in_row(t.deep_view(), x, a)) \|\| (exists\|y: int\| 0 <= y < k && #[trigger] t.deep_view()[i as int][y] == a)))),` | ✗ assertion `assert forall\|a: int\| 0 <= a < m.len() implies` |
| off W1 `assert(t.deep_view()[i as int][k as int] == a);` | ✗ precondition `m.set(a, true);` · ✗ invariant maintained `(exists\|y: int\| 0 <= y < k && #[trigger] t.deep_view()[i as int][y] == a)` |
| off W1 `assert(in_row(t.deep_view(), i as int, a));` | ✗ assertion `assert forall\|a: int\| 0 <= a < m.len() implies` |

Without the outer invariant the inner one is "not satisfied before loop": the inner loop starts
from what the outer invariant says.

**W2 · R3 + R4:** mark every value `a = v[i]` in `m`, and list in `w` the values this marks that
were unmarked before, each once. Invariants: marks are never removed; `w` has no duplicates; `w`
contains exactly the new marks so far. R4 stands at the top of the loop body, because a
`broadcast use` in a fn body does not reach into a later loop; R3 comes before the push.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|a: int\| 0 <= a < m.len() && old(m)[a] ==> #[trigger] m[a],` | ✗ invariant maintained `forall\|a: usize\| #[trigger] w@.contains(a) <==> (a < m.len() && m[a as int] && !old(m)[a as int])` |
| off W2 `w@.no_duplicates(),` | ✗ postcondition `w@.no_duplicates()` · ✘ `w.view().no_duplicates()` |
| off W2 `forall\|a: usize\| #[trigger] w@.contains(a) <==> (a < m.len() && m[a as int] && !old(m)[a as int]),` | ✗ assertion `assert(!w@.contains(a));` · ✗ postcondition `(a < old(m).len() && final(m)[a as int] && !old(m)[a as int])` |
| off W2 `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` | ✗ invariant maintained `forall\|a: usize\| #[trigger] w@.contains(a) <==> (a < m.len() && m[a as int] && !old(m)[a as int])` |
| off W2 `assert(!w@.contains(a));` | ✗ invariant maintained `w@.no_duplicates()` |

"Marks are never removed" is needed because the `contains` invariant mentions `!old(m)[a]`: an
unmarked `m[a]` must mean an unmarked `old(m)[a]`. In the exercise the vis invariant already says
that (`old(vis)[v]` is one of its disjuncts), so it needs no separate line.

The exercise combines the two: W1's loops, run over the frontier's rows instead of every row and
with no evenness test (every target is marked), and W2's `if !vis[v]` and `next` kept beside them,
in both loops.

## Traps

- **The inner loop forgets the outer one** (R1). Restate `wf(g.deep_view())`, `vis.len() == g.len()`,
  the two `next` invariants and `u < g.len()` in the inner invariant; the frontier bound is needed
  only by the outer loop.
- **The exec read `g[u][k]` fires nothing** (R2). Without the bridge assert, `vis[v]` and
  `vis.set(v, true)` have "precondition not satisfied".
- **The third disjunct's witness is the bridge term.** Write the row part with `g.deep_view()`, as
  `exists|x: int| 0 <= x < k && #[trigger] g.deep_view()[u as int][x] == v`, so the bridge assert of
  R2 is also its witness at `x = k`.
- **The outer `exists` does not grow by itself** (R5). After the inner loop the verifier knows "`v`
  is in row `u`" but not "`edge(.., frontier[j], v)` for some `j < i + 1`": name
  `edge(g.deep_view(), u as int, v)` for each such `v`, inside `assert forall … implies … by`.
- **`assert forall` takes `implies`, not `==>`**: with `==>` the left side is not known in the
  `by` block.
- **No duplicates needs "not yet in next"** (R3) as a named term, and the push needs the R4 line;
  without either, the `next` invariants are "not satisfied at end of loop body".
- **Do not reuse the loop variables** `i` and `k` as bound variables: write `j` for frontier
  positions and `x` for row positions, or `exists|k| 0 <= k < k` appears.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `u` (or the outer invariant) inside the inner loop | restate it in the inner invariant: `u < g.len(),` | R1 |
| `v = g[u][k]` known to be a vertex | `assert(g.deep_view()[u as int][k as int] == v);` | R2 |
| keep `w@.no_duplicates()` across `w.push(a)` | `assert(!w@.contains(a));` before the push | R3 |
| `s.push(a).contains(x) <==> a == x \|\| s.contains(x)` | `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` at file level | R4 |
| grow `exists\|j\| 0 <= j < i && T(j, v)` to `j < i + 1` for every `v` | `assert forall\|v\| … implies … by { if … { assert(T(i, v)); } }` | R5 |
| the inner loop's progress in the outer invariant | a third disjunct `exists\|x: int\| 0 <= x < k && #[trigger] … [x] == v` | W1 |
| "`next` is exactly the new marks" | `forall\|v: usize\| #[trigger] next@.contains(v) <==> (… && vis[v as int] && !old(vis)[v as int])` | W2 |
| marks only grow | `forall\|a: int\| … && old(m)[a] ==> #[trigger] m[a]` (in the exercise: part of the vis invariant) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
