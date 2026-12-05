# M146 · RIP counts to infinity through a routing loop: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `ensures`, `while` loops with invariants, `assert`,
datatypes and record updates `s.(f := e)`, sequences, `ghost predicate`, `exists` and `forall`; a
trace of a ghost state machine written as literals, with one witness `assert` per step that takes a
parameter (E111). **New here:** a trace too long to write out, built by a `while` loop that appends
to it; the two invariants that carry a growing trace; a witness for a step with two parameters;
invariants that keep the steps enabled and relate two counters; a termination measure written
with `decreases` for a guard Dafny guesses none for.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M146` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: a part of `IsTrace`, `Loop12` or `AtInfinity`) | at the end, that part is not known: the trace, the loop at `t[2]`, or a distance at `INF` | the invariant that carries it (R3, W1), or the step assert it needs (R2) |
| this loop invariant could not be proved on entry (+ related location: the `forall` inside `IsTrace`) | the three hand-written states are not known to be a run: usually the `Update` that closes the loop has no witness | `assert Update(s1, s2, u, v);` at the right pair (R2) |
| this invariant could not be proved to be maintained by the loop (+ related location: the `forall` inside `IsTrace`) | one of the two states appended in a pass is not known to be a `Next` step from the one before it | assert each step at its own `(u, v)` (R2, W1) |
| assertion might not hold, at `assert Update(…);` (+ related location: `(s.nh[u] == v \|\| m < s.d[u])`) | the step is not enabled: the next hop is not known to be `v`, and the new distance is worse | an invariant that keeps the loop in place (R4) |
| assertion might not hold, at `assert Update(…);` (+ related location: `s' == s.(…)`) | your new state is not exactly the step's result | build it with the step's own record update (R2) |
| cannot prove termination; try supplying a decreases clause for the loop | the guard is not a comparison (here `A \|\| B`), so Dafny guesses no measure | `decreases e` with a measure that every pass shrinks (R5) |
| decreases expression might not decrease, at the `while` | the invariants do not say enough about how a pass moves the distances to show your measure shrinks | an invariant that relates `d[1]` to `d[2]` (W1) |
| decreases expression must be bounded below by 0 at end of loop iteration | the invariants do not bound the measure's variables | an invariant giving the bound (R5) |
| index out of range | `t[\|t\| - 1]` or `s.d[2]` with the length not known | the invariant that gives it (`IsTrace` gives `\|t\| >= 1`, `Loop12` gives `WF`) |

---

## Part 1 · `CountToInfinity`

Statement: **RIP** (Routing Information Protocol, RFC 2453) is a **distance-vector** protocol:
each node keeps a distance `d[u]` to the destination and a next hop `nh[u]`, and improves them from
its neighbours' distances (a Bellman-Ford step). Here the network is the line `0 - 1 - 2`, node `0`
is the destination, every link costs 1, and `INF = 16` means "unreachable". Two RIP rules make the
trouble: a node **always believes its next hop**, even when the news is worse, and there is **no
split horizon** (node 2 tells node 1 about a route that goes through node 1). The state machine has
no channel: `Update(u, v)` reads `v`'s distance directly, in one atomic step.

The run you must produce is the classic **count to infinity**:

| Step | `up01` | `d` | `nh` | |
|---|---|---|---|---|
| (Init) | true | `[0, 1, 2]` | `[0, 0, 1]` | converged |
| `LinkDown` | false | `[0, 16, 2]` | `[0, 0, 1]` | node 1 lost its route |
| `Update(1, 2)` | false | `[0, 3, 2]` | `[0, 2, 1]` | 1 takes 2's stale route: the loop 1 → 2 → 1 |
| `Update(2, 1)` | false | `[0, 3, 4]` | `[0, 2, 1]` | 2 believes its next hop 1 |
| `Update(1, 2)` | false | `[0, 5, 4]` | `[0, 2, 1]` | 1 believes its next hop 2 |
| … | | | | each pair of steps adds 2 |
| `Update(2, 1)` | false | `[0, 15, 16]` | `[0, 2, 1]` | 2 believes 1: 15 + 1 = 16, exactly INF |
| `Update(1, 2)` | false | `[0, 16, 16]` | `[0, 2, 1]` | 1 believes 2: `Min(16, 17)`, capped; the route is dropped |

From `t[2]` on, every pass of two steps raises both distances by 2, except that on the last pass
`d[1]` goes only from 15 to 16 (the cap; `d[2]` goes from 14 to 16 as usual): the loop takes 7
passes and the trace has 17 states. Writing them out is possible but long; the exercise is the loop.
`Min(INF, …)` is what stops it: without a finite infinity, the two nodes would count forever. That
is why RIP's infinity is as small as 16: the count costs one round of updates per step, so a small
INF bounds how long a loop lasts, at the price of limiting a RIP network to 15 hops.

### Growing a trace

**R1 · `t + [g']`** changes the **context**: the verifier knows by itself that `t + [g']` is one
longer, ends in `g'`, and agrees with `t` at every old index. So `GTrace(t)` plus one `GNext` step
from the last state `t[|t| - 1]` to `g'` give `GTrace(t + [g'])` with no step, and a state at a
fixed index (the exercise's `t[2]`) is unchanged by the append. Two new states need two steps.
Placeholders: the toy machine `G(locked, c)` with two counters, `GInit`, `Unlock`,
`Add(g, g', i, k)`, `GNext`, `GTrace`.

| Experiment | Verifier |
|---|---|
| probe `assert (t + [g'])[\|t\|] == g';` | ✓ known |
| probe `assert \|t\| >= 2 ==> (t + [g'])[1] == t[1];` | ✓ known |
| probe `assert GTrace(t + [g', g']);` | ✗ unknown |

### One step with two parameters

**R2 · `assert Add(g, g', i, k);`** changes the **context**. `GNext` hides
`exists i: Slot, k: int :: Add(g, g', i, k)`, and the verifier never picks a witness: it tries only
terms already in the proof. Asserting the step at the right pair proves the `exists`; one wrong
parameter makes the assert false. Build `g'` with the step's own update
(`g.(c := g.c[i := g.c[i] + k])`) and the `g' == …` part holds with no help. Placeholders:
`g = G(false, [0, 0])`, `g' = G(false, [0, 2])`.

| Experiment | Verifier |
|---|---|
| probe `assert GNext(g, g');` | ✗ unknown |
| probe `assert Add(g, g', 0, 2);` | ✗ unknown |
| off R2 `assert Add(g, g', 1, 2);` | ✗ postcondition `ensures GNext(G(false, [0, 0]), G(false, [0, 2]))` |

### The loop's invariants

**R3 · a loop that grows a trace** changes the **goal list**: after the loop the verifier knows only
the invariants and the negated guard. Two invariants carry the trace: `GTrace(t)` (what has been
built is a run) and `g == t[|t| - 1]` (the loop variable is its last state, so a step from `g`
extends it, R1). Each pass builds the next state, asserts its step (R2) and appends it.
Placeholders: a loop raising `c[0]` by 2 up to 6, target `Six(g)`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant GTrace(t)` | ✗ postcondition `ensures GTrace(t) && Six(t[\|t\| - 1])` · ✗ postcondition `ensures GTrace(t) && Six(t[\|t\| - 1])` · ✗ postcondition `ensures GTrace(t) && Six(t[\|t\| - 1])` · ✗ index `invariant g == t[\|t\| - 1]` |
| off R3 `invariant g == t[\|t\| - 1]` | ✗ postcondition `ensures GTrace(t) && Six(t[\|t\| - 1])` · ✗ postcondition `ensures GTrace(t) && Six(t[\|t\| - 1])` · ✗ invariant maintained `invariant GTrace(t)` |

Without `g == t[|t| - 1]` the step from `g` is a step from some state, not from the trace's last
one, so the appended trace is not known to be a run, and the end state is not known to be `g`.

**R4 · an invariant that keeps the step enabled** changes the **context** inside the loop. At the
top of a pass the verifier knows about `g` only the invariants and the guard. The step's assert
must prove its guard (here `!g.locked`) about `g`; a fact true of every state the loop builds must
therefore be an invariant. Placeholders: the R3 loop.

| Experiment | Verifier |
|---|---|
| off R4 `invariant !g.locked` | ✗ assertion `assert Add(g, g', 0, 2);` |
| probe `assert !g.locked;` | ✓ known |

In the exercise the steps are enabled only by the next hop (`s.nh[u] == v`): the new distance is
always worse, so `m < s.d[u]` never holds.

**R5 · `decreases e`** changes the **goal list**: every pass must make `e` smaller, and `e` must
stay `>= 0`. For a guard `x < hi` Dafny guesses `hi - x` by itself. For a guard that is not a
comparison (a predicate such as `!Six(g)`, or `A || B`) it guesses nothing and you write `e`. The
measure is proved from the invariants, so they must bound it and say how it moves. Placeholders:
the R3 loop with guard `!Six(g)`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant g.c[0] <= 6` | ✗ termination `decreases 6 - g.c[0]` |
| off R5 `decreases 6 - g.c[0]` | ✗ termination `while !Six(g)` |

Without the bound, the error is "decreases expression must be bounded below by 0 at end of loop
iteration": the measure is proved from the invariants, like everything else after a loop starts.

### Worked combinations

**W1 · R3 + R2 + R2 + R4:** two steps per pass. Each pass adds 1 to `c[0]`, then 1 to `c[1]`, until
both are 5. Name the middle state `m`, assert both steps, each at its own `(i, k)`, and append both
at once with `t + [m, g']`. The guard reads `c[0]` only, so `c[1]` at the end comes from an
invariant that **relates the two counters**: without it the loop proves `c[0] == 5` and nothing
about `c[1]`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant g.c[1] == g.c[0]` | ✗ postcondition `ensures GTrace(t) && Five(t[\|t\| - 1])` |
| off W1 `assert Add(g, m, 0, 1);` | ✗ invariant maintained `invariant GTrace(t) && g == t[\|t\| - 1]` |
| probe `assert GTrace(t + [m, g']);` | ✗ unknown |
| off W1 `assert Add(m, g', 1, 1);` | ✗ invariant maintained `invariant GTrace(t) && g == t[\|t\| - 1]` |

The probe sits before the second step's assert: the first witness alone extends the trace by `m`,
not by `g'`.

The exercise's loop is W1's shape on the routing table, with R5's measure. Its relating invariant
is yours to find: it must hold at `t[2]`, survive a pass, and account for the cap at `INF`. It is
also what shows your measure shrinking: a pass raises `d[2]` only through `d[1]`, so with nothing
said about `d[1]` the sum of the distances could just as well fall.

## Traps

- **The verifier never picks `(u, v)`.** Each `Update` in the trace needs its own
  `assert Update(s, s', u, v);`, the one before the loop included. LinkDown has no parameter and is
  checked on the literals with no help.
- **Build each new state from the step's update**, `s.(d := s.d[u := …], nh := s.nh[u := v])`.
  A hand-written literal with a wrong field gives "assertion might not hold" with related location
  the `s' == s.(…)` line.
- **The cap.** The last pass ends at `d = [0, 16, 16]`, not `[0, 17, 16]`: `Min(INF, 15 + 1)` and
  `Min(INF, 16 + 1)`. An invariant `s.d[1] == s.d[2] + 1` is true at the top of every pass but
  false after the last one: 2 errors, "this invariant could not be proved to be maintained by the
  loop" on it, and the postcondition with related location `s.d[1] == INF` in `AtInfinity`.
- **The domain lesson: "the next hop is always believed".** Delete `s.nh[u] == v ||` from `Update`
  on a scratch copy of a finished solution: the first step assert inside the loop fails ("assertion
  might not hold", related location `m < s.d[u]`). Without that rule node 2 would ignore worse news
  from node 1, and this count to infinity could not happen. The run is `(INF - 2) / 2` passes long
  after `t[2]`, so `INF` bounds how long the loop lasts: that is why RIP keeps it small. (Changing
  `INF` to 64 on a copy still verifies: the proof does not depend on the value, only the run's
  length does.)
- **The guard `s.d[1] < INF || s.d[2] < INF`** is not a comparison, so Dafny guesses no measure:
  without `decreases` you get "cannot prove termination; try supplying a decreases clause for the
  loop" (R5). The measure has to shrink on every pass while staying `>= 0`; both distances grow
  toward `INF`. With the guard `s.d[2] < INF` instead, Dafny guesses `INF - s.d[2]` and the same
  invariants verify the loop with no `decreases` line: a guessed measure, like yours, is proved from
  the invariants.
- **Try a checkpoint on a copy:** `tools/check-file <copy>` verifies any `.dfy` file as the learner
  check does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (a witness, an
  invariant), not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append a state to a trace | `t := t + [g'];` (old indices and `t[2]` unchanged) | R1 |
| a step with two parameters | `assert Add(g, g', 1, 2);`, at both parameters | R2 |
| the next state of a step | its own update: `g.(c := g.c[i := g.c[i] + k])` | R2 |
| carry a growing trace through a loop | `invariant GTrace(t)` and `invariant g == t[\|t\| - 1]` | R3 |
| keep the step enabled | an invariant stating its guard about `g` (`invariant !g.locked`) | R4 |
| a loop guard that is not a comparison | `decreases 6 - g.c[0]`, with an invariant bounding `g.c[0]` (`g.c[0] <= 6`) | R5 |
| two steps per pass | name the middle state `m`, two asserts, `t := t + [m, g'];` | W1 |
| a variable the guard does not read | an invariant relating it to one the guard reads (`g.c[1] == g.c[0]`) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
