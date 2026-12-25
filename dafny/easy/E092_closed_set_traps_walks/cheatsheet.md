# E092 · A closed set traps every walk: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires` and `ensures`, sequences and slices `s[..k]`, and
induction with `{:induction false}`: a lemma body that calls the lemma on something smaller (E030).
**New here:** induction on a sequence by dropping its LAST element (a recursive call on
`p[..|p| - 1]`, guarded by `if |p| > 1`), what the verifier knows about a prefix by itself, and how
it uses a closure fact (`forall a, b :: … a in S ==> b in S`) one step at a time.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E092` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on the path the error points to (here: the `if \|p\| > 1` branch), what the verifier knows does not give the `ensures`; in an induction this is usually a missing induction hypothesis | the recursive call on the prefix (R1) |
| a precondition for this call could not be proved (+ related location: the `requires`, and inside a predicate the conjunct that failed) | at the call, the verifier does not know the lemma's `requires` for those arguments | guard the call (`if \|p\| > 1`), so the prefix is nonempty (R1) |
| decreases clause might not decrease | a recursive call on something not smaller under the lemma's `decreases` | call the lemma on the prefix `p[..\|p\| - 1]`, not on `p` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ClosedTraps`

Statement: `g` is a directed graph given by adjacency lists: its vertices are `0 .. |g| - 1`, and
`g[u]` is the sequence of successors of `u` (repeats and self-loops allowed). `IsWalk(g, p)` says
that `p` is a walk: a nonempty sequence of vertices with `p[i + 1]` in `g[p[i]]` for each
neighbouring pair, so it has `|p| - 1` edges. `Closed(g, S)` says that every successor of a vertex
in the set `S` is in `S`. Prove that a walk that starts in a closed set ends in it:
`p[|p| - 1] in S`. `Closed` speaks about one edge at a time, so the proof is an induction along the
walk. The lemma carries `{:induction false}` and `decreases |p|`.

### Induction by dropping the last element

**R1 · `if |p| > 1 { L(p[..|p| - 1]); }`** changes the **context**: the call is the induction
hypothesis for the sequence one element shorter, so the lemma's `ensures` at the prefix becomes
known, at its last element `p[|p| - 2]`, the one just before the last. Two side conditions. The
prefix must satisfy the `requires`: for `|p| == 1` it is empty, so the call sits under
`if |p| > 1`, and the base case `|p| == 1` (first element = last element) needs no step. And the
prefix must be smaller under `decreases |p|`: `|p[..|p| - 1]| == |p| - 1`, known by itself (R2); a
call on `p` itself fails. `{:induction false}` makes sure the call is written by you; for this kind
of lemma Dafny's own induction does not find the proof anyway (the `R1_auto` probe, the same lemma
without the attribute and with an empty body). Placeholders: `Up(p)` = each element is `<=` the
next, the lemma `|p| >= 1 && Up(p) ==> p[0] <= p[|p| - 1]`.

| Experiment | Verifier |
|---|---|
| probe `R1_first_le_last(p[..\|p\| - 1]);` | ✗ precondition `requires \|p\| >= 1 && Up(p)` |
| probe `assert p[0] <= p[\|p\| - 2];` | ✗ unknown |
| probe `R1_first_le_last(p);` | ✗ termination `R1_first_le_last(p);` |
| off R1 `R1_first_le_last(p[..\|p\| - 1]);` | ✗ postcondition `ensures p[0] <= p[\|p\| - 1]` |
| probe `assert p[0] <= p[\|p\| - 2] <= p[\|p\| - 1];` | ✓ known |
| probe `lemma R1_auto(p: seq<int>) requires \|p\| >= 1 && Up(p) ensures p[0] <= p[\|p\| - 1] { }` | ✗ postcondition `ensures p[0] <= p[\|p\| - 1]` |

The first probe is the unguarded call, before the `if`: the prefix of a one-element sequence is
empty. The second, before the call, shows that the goal needs the induction hypothesis; the fifth,
after it, shows what the call added (and the verifier chains it with the last pair by itself).

### What the verifier knows about a prefix

**R2 · the slice `p[..|p| - 1]`** changes the **context** with no step: the verifier knows its
length is `|p| - 1` and that its element `k` is `p[k]` for every `k` below that. So a property
defined by a `forall` over positions (`Up`, the guide's `Linked`, the exercise's `IsWalk`) holds for
the prefix by itself, and the prefix's last element is `p[|p| - 2]`. That is why R1's call needs
nothing before it. (A property defined by recursion would need more; the exercise's `IsWalk` is a
`forall` on purpose.) Placeholders: `p` with `|p| >= 2` and `Up(p)`.

| Experiment | Verifier |
|---|---|
| probe `assert \|p[..\|p\| - 1]\| == \|p\| - 1;` | ✓ known |
| probe `assert Up(p[..\|p\| - 1]);` | ✓ known |
| probe `assert p[..\|p\| - 1][\|p\| - 2] == p[\|p\| - 2];` | ✓ known |

### Using a closure fact

**R3 · `forall a, b :: (a, b) in E && a in S ==> b in S`** in the **context** is used by the
verifier by itself: once it knows `a in S` and `(a, b) in E`, it knows `b in S`, and it chains a
fixed number of such steps. It cannot chain along a sequence of unknown length; that takes R1's
induction. The exercise's `Closed` is the same shape, with `v in g[u]` for the edge and the bound
`0 <= u < |g|` that makes `g[u]` well defined. Placeholders: an edge set `E: set<(int, int)>`,
`Shut(E, S)` = the forall above, edges `(a, b)` and `(b, c)` in `E` with `a in S`, and a sequence
`p` with `Linked(E, p)` (each neighbouring pair is an edge) and `p[0] in S`.

| Experiment | Verifier |
|---|---|
| probe `assert b in S;` | ✓ known |
| probe `assert c in S;` | ✓ known |
| probe `assert p[\|p\| - 1] in S;` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2 + R3:** a sequence that follows the edges of `E` and starts in a shut set stays in
it. Drop the last element (R1). The prefix still follows `E` and starts at `p[0]` (R2), so the call
gives `p[|p| - 2] in S`, and the last pair `(p[|p| - 2], p[|p| - 1])`, an edge by `Linked`, carries
it one step (R3). Placeholders: `E`, `S`, `Shut`, `Linked` as in R3, and the lemma
`Shut(E, S) && |p| >= 1 && Linked(E, p) && p[0] in S ==> p[|p| - 1] in S`.

| Experiment | Verifier |
|---|---|
| probe `assert p[\|p\| - 2] in S;` | ✗ unknown |
| off W1 `W1_stays(E, S, p[..\|p\| - 1]);` | ✗ postcondition `ensures p[\|p\| - 1] in S` |
| probe `assert (p[\|p\| - 2], p[\|p\| - 1]) in E;` | ✓ known |

The exercise is W1 on adjacency lists: the walk's edges are `p[i + 1] in g[p[i]]` instead of pairs
in `E`, and `IsWalk` also bounds every vertex below `|g|`.

## Traps

- **`{:induction false}` on `ClosedTraps`.** It turns off Dafny's automatic induction, so the
  induction hypothesis exists only where you call the lemma. Here Dafny's own induction would not
  find the proof either (R1's `R1_auto` probe): the attribute makes sure the recursive call is part
  of the exercise, whatever the verifier's heuristics do.
- **Guard the call.** `ClosedTraps(g, S, p[..|p| - 1])` outside `if |p| > 1` gives "a precondition
  for this call could not be proved", pointing at `|p| >= 1` inside `IsWalk`: a one-vertex walk has
  an empty prefix, and an empty sequence is not a walk.
- **Call on the prefix, not the whole walk.** `ClosedTraps(g, S, p)` gives "decreases clause might
  not decrease".
- **Dropping the first vertex works too.** `ClosedTraps(g, S, p[1..])` under the same guard also
  verifies: there the closure step comes first (`p[1] in S` from `p[0] in S` and the first edge),
  then the call. The guide drops the LAST vertex, because the induction hypothesis then lands
  next to the goal `p[|p| - 1]`.
- **One edge at a time.** The verifier chains `Closed` across a fixed number of edges by itself
  (R3), never across a walk of unknown length: that is what the induction is for.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction along a walk, dropping its last vertex | `if \|p\| > 1 { L(…, p[..\|p\| - 1]); }` | R1 |
| the base case (a one-vertex walk) | nothing: its first vertex is its last | R1 |
| a call that is smaller under `decreases \|p\|` | the prefix `p[..\|p\| - 1]` (not `p`) | R1 |
| the prefix is again a walk, from the same start | nothing: `forall`-defined predicates carry over to a slice by themselves | R2 |
| the prefix's last vertex | `p[..\|p\| - 1][\|p\| - 2] == p[\|p\| - 2]`, known by itself | R2 |
| one edge out of a closed set stays in it | nothing: the closure `forall` fires on `u in S` and the edge | R3 |
| a closed set along a whole walk | R1's induction, then R3 for the last edge | W1 |
| a lemma whose recursive calls must be written | `lemma {:induction false} L(...)` (frozen in the exercise) | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
