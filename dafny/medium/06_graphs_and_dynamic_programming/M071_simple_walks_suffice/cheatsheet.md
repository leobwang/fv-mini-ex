# M071 · Simple walks suffice: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires` and `ensures`, sequences and slices `s[..k]`,
and induction with `{:induction false}` and `decreases`: a lemma body that calls the lemma on
something smaller (E030), here along a walk (E093). **New here:** lemmas with an out-parameter
(`returns (q)`) that build their result by recursion, strong induction (the recursive call is on
any strictly shorter sequence, not just one element shorter: R2 halves), naming the witnesses of a failed `forall`
with `:|`, and what the verifier knows about a cut `p[..a] + p[b..]` by itself.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M071` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and inside a predicate the part that failed) | at that return, what the verifier knows about the out-parameter does not give the `ensures`; in a recursive lemma this is usually a missing recursive call (the induction hypothesis) | assign the out-parameter the result of the recursive call (R2) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` whose `exists` is not known at that point | put the `:\|` where the failed `forall` is known: inside the branch of `if !P(p)` (R1) |
| a precondition for this call could not be proved (+ related location: the `requires`, and inside a predicate the conjunct that failed) | the argument of the recursive call is not known to satisfy the lemma's `requires`: for a cut walk, an edge or an endpoint is lost | cut between two equal elements, `p[..a] + p[b..]` with `p[a] == p[b]` (R3) |
| decreases clause might not decrease | the recursive call's argument is not shorter under the written `decreases \|p\|` (the call is on `p` itself, or on a cut that removes nothing) | call on a strictly shorter sequence: pick `a < b`, not `a <= b` |
| cannot prove termination; try supplying a decreases clause | no `decreases` is written, and Dafny's default measure does not see the argument as smaller | write `decreases \|p\|` (the exercise has it already) |
| out-parameter 'q', which is subject to definite-assignment rules, might be uninitialized at this return point | some path reaches the end without assigning `q` | assign `q` on every path, e.g. `q := p;` first (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Simple`

Statement: the graph model is E093's. `g: seq<seq<nat>>` is a directed graph given by adjacency
lists: its vertices are `0 .. |g| - 1`, and `g[u]` lists the successors of `u` (repeats and
self-loops allowed). **The walk model** (every walk problem in this topic uses it): a walk is a
`seq<nat>` of vertices. `IsWalk(g, p)` says it is nonempty, every vertex is below `|g|`, and each
vertex is a successor of the one before it (`p[i + 1] in g[p[i]]`), so it has `|p| - 1` edges.
`WalkFromTo(g, p, s, t)` adds that it starts at `s` (`p[0] == s`) and ends at `t`
(`p[|p| - 1] == t`). `Distinct(p)` says no vertex occurs twice (`p[i] != p[j]` for all `i < j`): a
**simple** walk, or path. Prove that every walk from `s` to `t` can be replaced by a simple walk
from `s` to `t` with no more vertices. `Simple` is a lemma with an **out-parameter** `q`, the walk
it constructs; a caller gets the `ensures` about the returned `q`. It carries `{:induction false}`
and `decreases |p|`, and the construction is the classic one: if `p` visits a vertex twice, at
positions `i < j`, cut out one of the two visits and everything between them (a detour from
that vertex back to itself) and repeat on the shorter walk. Which slices write that cut is R3's
question.

### Naming the witnesses of a failed `forall`

**R1 · `var a, b :| P(a, b);` after a failed `forall`** changes the **context**. In the branch
where `Rising(p)` is false, the verifier knows the negated `forall`, which is an `exists`: some
`a < b` with `p[a] >= p[b]`. `:|` (assign such that) first proves that `exists`, then names two
such positions; afterwards `P(a, b)` is known and nothing else about `a` and `b`. Before the test
the `exists` is not known, so the same line fails. Two names in one `:|` are fine when `P` is a
conjunction. In the exercise, `Distinct(p)` is the `forall` and its failure gives the two positions
of a repeated vertex. Placeholders: `Rising(p)` = every element is `<` every later one (all pairs
`a < b`), out-parameters `a b: nat`.

| Experiment | Verifier |
|---|---|
| probe `a, b :\| a < b < \|p\| && p[a] >= p[b];` | ✗ fails: cannot establish the existence of LHS values |
| probe `assert exists x, y :: 0 <= x < y < \|p\| && p[x] >= p[y];` | ✓ known |
| probe `assert p[a] >= p[b];` | ✓ known |
| probe `assert a == 0;` | ✗ unknown |

The first probe is the `:|` before the test `if Rising(p) { return 0, 0; }`: it fails with "cannot
establish the existence of LHS values". The second shows that the failed `forall` already is the
`exists`, with no step. The last shows that `:|` tells nothing about *which* pair it picked.

### Strong induction through an out-parameter

**R2 · `q := L(smaller);`** inside lemma `L` with an out-parameter `q` changes the **context**: it
is the induction hypothesis, so `L`'s `ensures` hold of the returned `q` at the smaller argument.
With `decreases |p|` the argument may be *any* strictly shorter sequence, not just one element
shorter: here the front half `p[..|p| / 2]`, which drops `|p| / 2` or more elements at once. That
is strong induction on the length. The base case is `q := p;` before the recursive branch, so `q`
is assigned on every path. Placeholders: the lemma `|p| >= 1 ==> q == [p[0]]`, which halves `p`
until one element is left.

| Experiment | Verifier |
|---|---|
| probe `assert \|p[..\|p\| / 2]\| < \|p\|;` | ✓ known |
| probe `q := R2_first(p);` | ✗ termination `q := R2_first(p);` |
| probe `q := R2_first(p[..\|p\| / 2 + 1]);` | ✗ termination `q := R2_first(p[..\|p\| / 2 + 1]);` |
| off R2 `q := R2_first(p[..\|p\| / 2]);` | ✗ postcondition `ensures q == [p[0]]` |
| probe `q := R2_first(p[..\|p\| - 1]);` | ✓ known |
| probe `assert q == [p[..\|p\| / 2][0]];` | ✓ known |

The termination errors read "decreases clause might not decrease". The third row calls on
`p[..|p| / 2 + 1]`, which is shorter for `|p| >= 3` but is `p` itself when `|p| == 2`: the argument
must be strictly shorter for *every* `p` that reaches the call. The one-element-shorter call
`p[..|p| - 1]` is accepted too; `decreases |p|` does not care by how much the length drops. Off R2,
`q` stays `p`, which is `[p[0]]` only when `|p| == 1`. The last probe shows what the call added:
the `ensures` at the half, whose first element is `p[0]`.

### What the verifier knows about a cut

**R3 · a cut `p[..a] + p[b..]`** (positions `a .. b - 1` removed) changes the **context** with no
step: the verifier knows its length `|p| - (b - a)`, that its first part is `p`'s prefix and its
tail `p`'s suffix from `b`. So a property defined by a `forall` over neighbours (`Linked`, the
exercise's `IsWalk`) holds for the cut by itself, provided the one new neighbour pair is fine:
`(p[a - 1], p[b])` is `p`'s pair `(p[a - 1], p[a])` when `p[a] == p[b]`. The first element is
`p[0]` (for `a == 0` it is `p[b] == p[a] == p[0]`) and the last is `p[|p| - 1]`. Cut one position
too far and the new pair `(p[a - 1], p[b + 1])` is not known to be an edge. Placeholders: an edge
set `E: set<(int, int)>`, `Linked(E, p)` = each neighbouring pair `(p[i], p[i + 1])` is in `E`,
positions `a < b < |p|`.

| Experiment | Verifier |
|---|---|
| off R3 `requires p[a] == p[b]` | ✗ postcondition `ensures Linked(E, p[..a] + p[b..])` |
| probe `assert \|p[..a] + p[b..]\| == \|p\| - (b - a);` | ✓ known |
| probe `assert (p[..a] + p[b..])[0] == p[0];` | ✓ known |
| probe `assert (p[..a] + p[b..])[\|p\| - (b - a) - 1] == p[\|p\| - 1];` | ✓ known |
| probe `assert b + 1 < \|p\| ==> Linked(E, p[..a] + p[b + 1..]);` | ✗ unknown |

The probes run with the step on. Off R3, the new pair is an arbitrary pair and `Linked` of the cut
fails.

### Worked combinations

**W1 · R1 + R2, with R3's endpoint fact:** every nonempty sequence can be thinned to a `Rising`
one with the same first element and no more elements. Start from `q := p` (R2's base case). If `p`
is not `Rising`, name a pair `a < b` out of order (R1), cut out the later element `p[b]` and call
the lemma on the shorter sequence (R2). The verifier knows the cut's first element by itself, as
in R3's probes (`b >= 1`, so the first element stays). There is no neighbour property to keep
here, so W1 does not use R3's main point, the condition on the one new neighbour pair. Placeholders: `Rising` as in R1,
the lemma `|p| >= 1 ==> |q| >= 1 && q[0] == p[0] && Rising(q) && |q| <= |p|`.

| Experiment | Verifier |
|---|---|
| probe `assert (p[..b] + p[b + 1..])[0] == p[0];` | ✓ known |
| off W1 `q := W1_thin(p[..b] + p[b + 1..]);` | ✗ postcondition `Rising(q)` |
| probe `q := W1_thin(p[..a] + p[a + 1..]);` | ✗ postcondition `q[0] == p[0]` |

The last probe cuts the *earlier* element `p[a]` instead: when `a == 0` that is the first element,
and `q[0] == p[0]` is lost. The exercise has the same shape, with `Distinct` for `Rising` and a
repeated vertex for a pair out of order. What it adds is R3's neighbour condition: the walk must
keep its edges, so the cut is not one element but a detour from the repeated vertex back to
itself, chosen so that the one new neighbour pair is an edge of `p`, and it must keep both
endpoints.

## Traps

- **`{:induction false}` on `Simple`.** It turns off Dafny's automatic induction, so the induction
  hypothesis exists only where you call the lemma. The recursive call is the proof.
- **Assign `q` on every path.** `q := p;` first, then overwrite it in the branch, as in the
  skeleton. An `if Distinct(p) { return p; }` base case also works in the exercise, but a path that
  ends without assigning `q` gives "out-parameter 'q' … might be uninitialized" besides the
  postcondition errors.
- **The `:|` goes inside the branch.** Before the test `!Distinct(p)` is not known, and the `:|`
  fails with "cannot establish the existence of LHS values that satisfy the such-that predicate".
- **`i < j`, not `i <= j`.** With `i == j` the pair is a vertex equal to itself, the cut removes
  nothing and is `p` again, and the call gives "decreases clause might not decrease".
- **Remove one visit, not both.** Keep exactly one of the two visits of the repeated vertex:
  then the one new neighbour pair is an edge of `p` (R3), and either visit may be the one kept.
  A cut that drops both visits gives four "a precondition for this call could not be proved", on
  `|p| >= 1`, the edges, `p[0] == s` and `p[|p| - 1] == t`.
- **No step for the cut.** The verifier re-proves `IsWalk` of the cut, its endpoints and its length
  by itself, because `IsWalk` is defined by `forall`s over positions (R3). A recursively defined
  walk predicate would need lemmas here.
- **`decreases |p|` is frozen.** It is what makes every strictly shorter walk an allowed
  argument, however many vertices the cut drops (R2). Without a written `decreases`, Dafny uses a
  default measure that is not the length: it can reject a call on a sequence that is provably
  shorter, with "cannot prove termination; try supplying a decreases clause". Do not rely on it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma that constructs something | `lemma L(p: T) returns (q: U) requires … ensures P(q)` | R2 |
| the base case of a construction | `q := p;` first, so every path assigns `q` | R2 |
| the induction hypothesis about a constructed result | `q := L(smaller);` (its `ensures` hold of `q`) | R2 |
| strong induction on a sequence | `decreases \|p\|`, then a call on any shorter sequence | R2 |
| a termination check for the call | the argument's length is below `\|p\|`: `\|p[..a] + p[b..]\| == \|p\| - (b - a)` | R2, R3 |
| name the counterexample of a failed `forall` | `if !P(p) { var a, b :\| 0 <= a < b < \|p\| && …; }` | R1 |
| the `exists` behind `!P(p)` | nothing: a negated `forall` is known as an `exists` | R1 |
| cut out positions `a .. b - 1` | `p[..a] + p[b..]` | R3 |
| a `forall`-defined property of the cut | nothing, if the one new neighbour pair is fine (`p[a] == p[b]`) | R3 |
| the cut's endpoints and length | nothing: known by themselves | R3 |
| shorten until a property holds | `q := p; if !P(p) { var … :\| …; q := L(cut); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
