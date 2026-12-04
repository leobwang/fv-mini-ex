# H098 · Basic timestamp ordering: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, sequences and slices `s[..k]`, maps
(`k in m`, `m[k]`, `m[k := v]`), datatypes with destructors (`h[i].t`) and discriminators
(`op.Read?`), tuples `e.0`/`e.1`. M161 (the precedence graph) helps but is not required.
**New here:** a state replayed from a prefix by a last-element recursion, induction on the prefix
length, a test at every replayed prefix as a `requires`, a lemma call at a chosen prefix, a
`forall` statement over a per-pair lemma, goals about every member of a set comprehension, an
induction stated for a weaker shape than the goal (a walk, not a cycle), and a `forall` statement
with `ensures false` for a "there is no such thing" goal.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H098` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at `if n > 0 {` (related location: the bound's `ensures`) | the `n > 0` path does not get from the state after `h[..n - 1]` to the state after `h[..n]` | the call at `n - 1` (R2), the unfold step (R1), or for wts the `Accepted` requires (R3) |
| a postcondition could not be proved on this return path, at a lemma's `{` | the facts in the body do not give the `ensures` | the lemma call that supplies them (R4), or the set-level lemma at the end (W1) |
| possible violation of postcondition of forall statement | the body of a `forall i, j \| … ensures Q { … }` does not prove `Q` for an arbitrary pair (or, with `ensures false`, finds no contradiction) | the per-pair lemma call in the body (R5), or the helper call (R8) |
| a precondition for this call could not be proved (related location: `requires forall e :: e in E ==> e.0 < e.1`) | at the `RankedAcyclic` call, "every edge goes up" is not known | the `forall` statement before it (R5, R6) |
| upper bound below lower bound or above length of sequence | a slice `h[..n]` with `n <= \|h\|` not known; it comes with other errors in the same lemma (an assertion that might not hold, the postcondition) | keep `requires n <= \|h\|` in a bound lemma |

---

## Part 1 · `TOSerializable`

The domain. Basic timestamp ordering is a concurrency-control scheme without locks. Each
transaction gets a timestamp when it starts (here its id `t`), and the scheduler lets the
operations run only in an order that agrees with the timestamps: an operation arriving "too late"
(after a conflicting operation of a younger transaction) is rejected, and in a real system its
transaction aborts and restarts with a new timestamp. To decide, the scheduler remembers per key
the largest timestamp that read it (`rts`) and the timestamp of its last write (`wts`). A read by
`t` is too late if a younger transaction already wrote the key (`wts[k] > t`); a write is too late
if a younger one already read or wrote it. If every operation of a history passes, every
conflicting pair runs in timestamp order, so every precedence edge `(Ti, Tj)` has `Ti < Tj`, the
precedence graph (M161) has no cycle, and the history is conflict-serializable, equivalent to
running the transactions serially in timestamp order. The Thomas write rule (silently skip an
obsolete write instead of rejecting it) is a variant that this problem does not model.

Statement: given `Accepted(h)`, every operation was admitted by `Admits` in the state `Run(h[..n])`
replayed from the operations before it. Prove that each conflicting pair `i < j` has
`h[i].t < h[j].t`, and that `PrecEdges(h)` has no `Cycle`. The proof is a pair of facts about the
replayed state (what `rts` and `wts` say about the operations so far), each by induction on the
prefix length, then the test at `j` against those facts, then `RankedAcyclic` ("edges that all go
up make no cycle"), which you prove too, by an induction along the cycle.

### Replaying a prefix

**R1 · `assert s[..n][..n - 1] == s[..n - 1];`** changes the **context**. A replay such as `Play`
(guide) or `Run` (exercise) peels off the last element: `Play(s[..n])` is defined from
`Play(s[..n][..n - 1])`, the prefix of the prefix. The verifier knows the last element
`s[..n][n - 1]` by itself, but not that the prefix of the prefix is `s[..n - 1]`. The assert makes it
compare the two sequences element by element (extensionality); afterwards `Play(s[..n])` unfolds
to `Post(Play(s[..n - 1]), s[n - 1])`. This is the same step as M020's `Sum`, and unlike M161's set
comprehensions, which need none. Placeholders: `s: seq<(nat, nat)>` (player, score events),
`0 < n <= |s|`; in the exercise `h` and `Run(h[..n]) == Step(Run(h[..n - 1]), h[n - 1])`.

| Experiment | Verifier |
|---|---|
| probe `assert s[..n][n - 1] == s[n - 1];` | ✓ known |
| off R1 `assert s[..n][..n - 1] == s[..n - 1];` | ✗ postcondition `ensures Play(s[..n]) == Post(Play(s[..n - 1]), s[n - 1])` |

**R2 · the lemma's own call at `n - 1`** in a `{:induction false}` lemma changes the **context**:
it is the induction hypothesis, the lemma's `ensures` at the shorter prefix. A fact "every event
among the first `n` is covered by the board after `s[..n]`" follows from the same fact after
`s[..n - 1]`, one `Post`, and the R1 step. `best` takes the larger value, so the fact holds for
every `s`, with no other requires. The guide marks the lemma `{:induction false}` so the call is
necessary; in the exercise Dafny does not find this induction by itself either (measured: the
milestones fail without the call). Placeholders: `R2_best(s, n)` with `requires n <= |s|`; in
the exercise `RtsBound(h, n)`, since a Read also takes the larger value.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < n - 1 ==> s[i].0 in Play(s[..n - 1]).best;` | ✗ unknown |
| off R2 `R2_best(s, n - 1);` | ✗ postcondition `ensures forall i :: 0 <= i < n ==> s[i].0 in Play(s[..n]).best && Play(s[..n]).best[s[i].0] >= s[i].1` |

The probe sits before the call: the fact about the shorter prefix is exactly what the call adds.

**R3 · `requires AllFair(s)`** (a test at every replayed prefix) changes the **context**. `last` is
overwritten, not maxed, so "`last` is at least every earlier score" is false in general: one low
score after a high one breaks it. It holds only because every event passed `Fair` on the board it
met. With the requires, the verifier takes the test at `n - 1`, `Fair(Play(s[..n - 1]), s[n - 1])`,
out of `AllFair(s)` by itself, so the body is the same as R2's. Placeholders: `R3_last(s, n)`;
in the exercise `WtsBound(h, n)` with `Accepted(h)`, since a Write sets `wts[k] := t`.

| Experiment | Verifier |
|---|---|
| off R3 `requires AllFair(s)` | ✗ postcondition `ensures forall i :: 0 <= i < n ==> s[i].0 in Play(s[..n]).last && Play(s[..n]).last[s[i].0] >= s[i].1` |
| probe `assert Fair(Play(s[..n - 1]), s[n - 1]);` | ✓ known |

### One conflicting pair

**R4 · a lemma call at the prefix before `j`** (`R3_last(s, j);`) changes the **context**: it
describes `Play(s[..j])`, the board event `j` was tested on, so every earlier score of the player
is at most `last`. The test at `j` itself is known from `AllFair(s)` with no step (the probe), and
the two together order the pair. In the exercise this is `EdgeIncreasing`: both bounds at `j`;
`Admits(Run(h[..j]), h[j])` then settles the W-R, R-W and W-W cases with no case split written,
and `Conflict`'s `a.t != b.t` makes `<=` strict. A bound at `i` or `j + 1` describes the wrong
state and fails. Placeholders: `R4_order(s, i, j)` with `i < j < |s|` and the same player.

| Experiment | Verifier |
|---|---|
| probe `assert Fair(Play(s[..j]), s[j]);` | ✓ known |
| off R4 `R3_last(s, j);` | ✗ postcondition `ensures s[i].1 <= s[j].1` |

### All pairs, then the graph

**R5 · `forall i, j | R(i, j) ensures Q(i, j) { L(i, j); }`** changes the **context**: it proves
`Q` for an arbitrary pair with `R` (the body calls the per-pair lemma there), and afterwards
`forall i, j :: R(i, j) ==> Q(i, j)` is known. Without the statement a per-pair lemma gives
nothing about all pairs. Placeholders: `R5_all(s)`; in the exercise the first `ensures` of
`TOSerializable`, with `EdgeIncreasing` in the body.

| Experiment | Verifier |
|---|---|
| off R5 `R4_order(s, i, j);` | ✗ forall postcondition `forall i, j \| 0 <= i < j < \|s\| && s[i].0 == s[j].0 ensures s[i].1 <= s[j].1 {` |

**R6 · a goal about every member of a set comprehension** (`forall e :: e in Ups(s) ==> P(e)`)
changes the **goal**. Membership `e in Ups(s)` gives the positions `i, j` behind `e` by itself
(the probe), so the goal becomes `P((s[i].1, s[j].1))` at those positions. The one step is to put
the fact about all pairs in the context, here by calling the R5 lemma; after it nothing more is
needed: no `var i, j :| …` (it is allowed, and harmless) and no step per member. Placeholders:
`Ups(s)`, the score pairs (earlier, later) of one player; in the exercise `PrecEdges(h)` and "every
edge goes up", the requires of `RankedAcyclic`, after the `forall` statement of R5.

| Experiment | Verifier |
|---|---|
| probe `assert forall e :: e in Ups(s) ==> exists i, j :: 0 <= i < j < \|s\| && e == (s[i].1, s[j].1);` | ✓ known |
| off R6 `R5_all(s);` | ✗ postcondition `ensures forall e :: e in Ups(s) ==> e.0 <= e.1` |

### No cycle

**R7 · the lemma's own call on a shorter walk** changes the **context**, and it is available only
because the lemma is stated for walks, not for loops. A prefix `c[..|c| - 1]` of a walk is again a
walk, so the call there is the induction hypothesis. A prefix of a loop (a walk that ends where it
starts) is not a loop: the probe fails, since the shorter piece need not end at `c[0]`. So a lemma
stated for loops only cannot call itself; state the induction for the weaker shape, then apply it
to the loop. Placeholders: `R7_upwalk(E, c)` with `Walk(E, c)`, edges `e.0 <= e.1`, ensures
`c[0] <= c[|c| - 1]`, `{:induction false}` so the call is needed. In the exercise the edges go
strictly up and the goal is about a `Cycle`; your helper drops the closing `c[0] == c[|c| - 1]`
(for example "`c[0] < c[m]` for each position `1 <= m < |c|` of the cycle", by induction on `m`).
Dafny does not find that induction by itself (measured: an empty body fails).

| Experiment | Verifier |
|---|---|
| probe `assert Loop(E, c) ==> Loop(E, c[..\|c\| - 1]);` | ✗ unknown |
| off R7 `R7_upwalk(E, c[..\|c\| - 1]);` | ✗ postcondition `ensures c[0] <= c[\|c\| - 1]` |

**R8 · `forall c | P(c) ensures false { L(c); }`** changes the **context**. For a goal
`forall c :: !P(c)` ("there is no such `c`"), it names an arbitrary `c` with `P(c)` and proves a
contradiction there: the body calls the lemma that, for that `c`, contradicts `P`. Afterwards
`forall c :: !P(c)` is known. Without the statement there is no `c` to call the lemma with (the
probe: the per-walk fact is not known for all walks). Placeholders: `R8_noDrop(E)`, "no walk ends
below its start"; in the exercise `RankedAcyclic`, with `P` = `Cycle(E, c)` and your helper at the
last position.

| Experiment | Verifier |
|---|---|
| probe `assert forall c :: Walk(E, c) ==> c[0] <= c[\|c\| - 1];` | ✗ unknown |
| off R8 `R7_upwalk(E, c);` | ✗ forall postcondition `forall c \| Walk(E, c) && c[\|c\| - 1] < c[0] ensures false {` |

### Worked combination

**W1 · R4 + R5 + R6 + R7:** a walk along `Ups(s)` never goes down. The `forall` statement (R5)
gives the fact about all pairs; every member of `Ups(s)` then goes up with no step (R6), and that
is the requires of the set-level lemma `R7_upwalk`, whose conclusion needs its own induction, so
the call is needed. Placeholders: `W1_walk(s, c)` with `Walk(Ups(s), c)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i, j :: 0 <= i < j < \|s\| && s[i].0 == s[j].0 ==> s[i].1 <= s[j].1;` | ✗ unknown |
| off W1 `R4_order(s, i, j);` | ✗ forall postcondition `forall i, j \| 0 <= i < j < \|s\| && s[i].0 == s[j].0 ensures s[i].1 <= s[j].1 {` |
| probe `assert forall e :: e in Ups(s) ==> e.0 <= e.1;` | ✓ known |
| off W1 `R7_upwalk(Ups(s), c);` | ✗ postcondition `ensures c[0] <= c[\|c\| - 1]` |

The exercise is W1 with `EdgeIncreasing` for `R4_order`, `PrecEdges(h)` for `Ups(s)`, and the
`RankedAcyclic` (yours, by R7 and R8) for `R7_upwalk`.

## Traps

- **`WtsBound` needs `Accepted(h)`; `RtsBound` does not.** A Read takes the larger of `rts[k]` and
  `t`, so `rts` never goes down. A Write overwrites `wts[k] := t`, so a later write with a smaller
  `t` would lower it; only `Admits` rules that out. Without `Accepted(h)` in its requires,
  `WtsBound` fails with "a postcondition could not be proved on this return path".
- **`Run(h[..n])` does not unfold by itself.** It peels off the last operation, so the R1 step
  `assert h[..n][..n - 1] == h[..n - 1];` is needed in each bound. Without it the error is the
  same postcondition error, on the `if n > 0 {` line.
- **Dafny does not do the bound inductions by itself.** The milestones need the explicit call at
  `n - 1` (R2); an empty body or a body without it fails.
- **State the bounds at the state `h[j]` was tested in.** That is `Run(h[..j])`, so call the
  bounds at `j`: at `i` or `j + 1` they describe another state and `EdgeIncreasing` fails.
- **A cycle is not its own induction hypothesis.** A shorter piece of a cycle does not end where it
  starts, so a recursive call on it has no `Cycle` to satisfy. Prove the climb along the walk
  (each position, or each prefix as a walk) in a helper of your own after END SPEC, then use it
  once at the end of the cycle (R7, R8). Without the helper's call at the shorter piece: "a
  postcondition could not be proved on this return path"; without the helper call in
  `RankedAcyclic`: "possible violation of postcondition of forall statement".
- **No case split and no `:|` is needed.** `EdgeIncreasing` is two calls; the three conflict cases
  and the strictness follow by themselves. In `TOSerializable`, membership in `PrecEdges` names its
  positions by itself. If something fails, a lemma call is missing, not a `match`.
- **Keep `requires n <= |h|` in the bounds.** Without it the lemma shows several errors at once
  (measured on `RtsBound`: 7), among them "upper bound below lower bound or above length of
  sequence" at the slices, "assertion might not hold" at the R1 step and the postcondition error.
  They are one cause: put the requires back first.
- **Your own lemmas go after END SPEC.** `./check` accepts declarations outside the spec regions:
  change the milestones, delete them, or add helpers.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element replay at a prefix | `assert h[..n][..n - 1] == h[..n - 1];` | R1 |
| induction on the prefix length | `if n > 0 { L(h, n - 1); … }` | R2 |
| a fact true only because every step passed its test | `requires Accepted(h)`: the test at each `n` is then known | R3 |
| facts about the state operation `j` was tested in | call the bound lemmas at `j` | R4 |
| a fact for all pairs from a per-pair lemma | `forall i, j \| R(i, j) ensures Q(i, j) { L(i, j); }` | R5 |
| a fact about every member of a comprehension | nothing: membership names its positions; state the all-pairs fact first | R6 |
| induct when the goal's shape is not kept by a shorter piece | a helper for the weaker shape (a walk, each position), call it at the end | R7 |
| prove "there is no `c` with `P(c)`" | `forall c \| P(c) ensures false { L(c); }` | R8 |
| use a set-level lemma | establish its `forall e :: e in E ==> …` requires, then call it | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
