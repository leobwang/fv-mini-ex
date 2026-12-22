# H137 · Round-robin with time quanta: wait bound in ticks: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices, maps and sets, `exists` and `forall`; a kernel protocol as a
ghost state machine (`Init`, named steps, `Next`, `IsTrace`) and the obligations of an inductive
invariant (M243, M244). **New here:** designing the inductive invariant yourself; a bound
weighted by position in a queue, and how it moves when the queue rotates (`q[1..] + [x]`); a
pigeonhole fact on a small domain, proved by naming concrete indices; map comprehensions and map
updates in a step; naming the witness of an `exists` step with a binding guard; and a trace
induction whose step needs its own lemma.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location (the `ensures`, or the conjunct of a predicate that could not be proved). Every
row is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H137` checks
that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the conjunct) | on the path ending at the marked line (the lemma's `{`, an `if`), what the verifier knows does not give that conjunct | the lemma call, or the invariant conjunct, that supplies it |
| a precondition for this call could not be proved (+ related locations: the `requires`, the conjunct) | the caller does not know the callee's `requires` there | an earlier call that gives it (the induction hypothesis in InvAt), or a conjunct of Inv |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Warning: Could not find a trigger for this quantifier | a `forall` statement (or quantifier) has nothing to instantiate it by; warnings fail the checker | give the `forall` statement a body that calls a lemma at the bound variable |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | a conjunct that fixes the map's keys |
| a call to a ghost function is allowed only in specification contexts | code calls a ghost predicate | these exist only for the verifier: use them in lemmas and asserts |

Dafny reports **at most 5 errors per lemma**. A count of exactly 5 in one lemma may hide more.

---

## Part 1 · `Inv`

**The domain.** Linux's SCHED_RR policy gives every task a time slice. On each timer tick
`task_tick_rt` takes one tick from the running task's slice; when it reaches 0, the slice is
refilled and, if another task is ready, the running task goes to the tail of the run queue and the
head runs. The model has one CPU, `NT = 3` tasks named 0, 1 and 2, and a quantum of `Q = 3` ticks.
A state `St` has `ready` (the run queue, head first), `cur` (the running task, or `IDLE = -1`),
`left` (ticks left in `cur`'s quantum), `blocked` (sleeping tasks) and the ghost map `waited`:
`waited[t]` counts the ticks `t` has spent in `ready` since it was last enqueued. Linux's
schedstats keep a similar number (`run_delay`), but never reset it; here it is reset to 0 at every
enqueue, and only the proof reads it. Every step is one atomic step under the run-queue lock.

Statement: write the inductive invariant. `Safety` (every ready task has waited at most
`(NT - 1) * Q = 6` ticks) is not inductive. The state with `cur == 0`, `ready == [1, 2]`, `left == 1`
and `waited[2] == 6` satisfies it, and one Tick makes `waited[2] == 7`. No run reaches that state:
task 2 sits behind task 1, which will get a full quantum before task 2 runs, so task 2 cannot
already have waited 6. Inv must say so, by charging every ready task **in advance** for the ticks
still to come before it runs. Around that bound, Inv needs the facts that make the steps keep
it: the task names, a partition of the tasks (nobody twice, nobody in two places), "idle only with
an empty queue", and `left <= Q`. The SKELETON lists the roles.

**R2 · dropping the head and appending, `b[1..] + [x]`** changes the **context**. The verifier
knows by itself that the result has `|b|` entries, that entry `i` is `b[i + 1]` for
`i < |b| - 1`, and that the last entry is `x` (the probes). So a bound weighted by position,
`v + 2 * i <= 10` at place `i`, survives the shift for everyone who moves up a place: each gains
2 of slack. The newcomer at the tail has no old place, so its bound at place `|b| - 1` must come
from somewhere else (the step). In the exercise this is Expire: everyone moves up, a fresh `Q`
replaces the quantum ahead of them, and the old `cur` lands at the tail. Placeholders:
`b: seq<int>`, `|b| > 0`, the weight 2 and the bound 10.

| Experiment | Verifier |
|---|---|
| off R2 `requires x + 2 * (\|b\| - 1) <= 10` | ✗ postcondition `ensures forall i :: 0 <= i < \|b\| ==> (b[1..] + [x])[i] + 2 * i <= 10` |
| probe `assert \|b[1..] + [x]\| == \|b\|;` | ✓ known |
| probe `assert (b[1..] + [x])[\|b\| - 1] == x;` | ✓ known |

**R3 · a map comprehension `map k | k in m :: e` and an update `m[k := v]`** change the
**context**. The comprehension has exactly `m`'s keys and the value `e` at each key; the update
has `m`'s keys plus `k`, `v` at `k`, and `m`'s values elsewhere. The verifier knows these facts
key by key with no step, which is why Tick (a comprehension over `waited`) and Expire and Wake
(updates `waited[t := 0]`) need nothing in InvStep. A comprehension needs a range such as
`k in m`; without one it is rejected as possibly infinite. Placeholders: a scoreboard
`pts: map<int, nat>`, a team `team: seq<int>`, a player `p in pts`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: k in up <==> k in pts;` | ✓ known |
| probe `assert p in team ==> up[p] == pts[p] + 1;` | ✓ known |
| probe `assert up[p] >= pts[p];` | ✓ known |
| probe `assert forall k :: k in reset <==> k in pts;` | ✓ known |
| probe `assert forall k :: k in up && k != p ==> reset[k] == up[k];` | ✓ known |

**R5 · an extra conjunct** changes the **context** of every step. "Place `i` holds ticket
`served + i`" alone is not kept by Take: the new ticket is `next`, and nothing says `next` is the
number that belongs at the end of the line. Adding `next == served + |line|` rules that out.
When such a conjunct is missing, the error points at the property the step **broke** (the
`ensures`, or in the exercise role 5), not at the fact that is missing: ask which step breaks it,
from which state your Inv still allows. In the exercise, roles 1 to 4 are such conjuncts for
role 5. Placeholders: the guide's deli counter `Deli(line, served, next)` with steps Take and
Serve.

| Experiment | Verifier |
|---|---|
| off R5 `requires d.next == d.served + \|d.line\|` | ✗ postcondition `ensures forall i :: 0 <= i < \|d'.line\| ==> d'.line[i] == d'.served + i` |
| probe `assert Take(d, d') ==> d'.line[\|d.line\|] == d.next;` | ✓ known |

## Part 2 · `Room`

Statement (a milestone): a duplicate-free queue `q` of task names in `0 .. NT - 1` that leaves
out the name `c` has at most `NT - 1` entries. With `cur` as `c`, it says the run queue behind a
running task has at most 2 entries; applied to `ready + [t]` with `t` a waking task, it says
`ready` had at most 1.

**R1 · `assert ks[0] != ks[1] && …;` at concrete indices** changes the **context**. A
distinctness fact is a `forall`, and the verifier instantiates a `forall` only at terms it already
has. The assert's job is to bring the terms `ks[0]`, `ks[1]` and `ks[2]` into play: at them,
`Lockers` gives three values in `0 .. 2` and `Distinct` makes them pairwise different, and the
verifier does the case analysis on the small range by itself. What the assert says matters
little (two of the differences, or even `0 <= ks[0] + ks[1] + ks[2]`, work as well); it must name
all three entries. The probe names only `ks[0]` and `ks[1]`: it is known, but in place of the
step it leaves the ensures unproved. Placeholders: the guide's lockers `0 .. 2`, a key list
`ks` with `Lockers(ks)`, `Distinct(ks)`, `|ks| == 3`, and a locker `v`.

| Experiment | Verifier |
|---|---|
| probe `assert ks[0] != ks[1];` | ✓ known |
| off R1 `assert ks[0] != ks[1] && ks[0] != ks[2] && ks[1] != ks[2];` | ✗ postcondition `ensures v in ks` |

## Part 3 · `InvStep`

Statement (a milestone): one Next step keeps Inv. With a good Inv, Tick and Block need nothing.
Room is needed exactly where a task joins the tail behind `cur`: Expire with a non-empty queue
(the old `cur`) and Wake on a busy CPU (the woken task).

**R4 · a binding guard `if x :| P(x) { … }`** changes the **context**. `Next` only says that
SOME task was woken (`exists t :: Wake(s, s', t)`). The guard tests whether such a value exists
and, inside, names it, with `P(x)` known, so you can pass it to a lemma: in the exercise,
`Room(s.ready + [t], s.cur)`. In the else branch no such value exists, so the other disjuncts
hold. The guide's desk lends the key of a free locker `x` (`Lend(ks, ks', x)`), and R1 at `x`
shows a fourth key is never lent; before the call, the bound is not known (the first probe).
Placeholders: the guide's desk steps `Lend` and `Back`, and its invariant `KInv`.

| Experiment | Verifier |
|---|---|
| probe `assert \|ks\| < 3;` | ✗ unknown |
| off R4 `if \|ks\| == 3 { R1_taken(ks, x); }` | ✗ postcondition `ensures KInv(ks')` |
| probe `assert Back(ks, ks');` | ✓ known |

## Part 4 · `InvAt`

Statement (a milestone): Inv holds at every index `k` of a trace.

**R6 · a recursive call at `k - 1`** changes the **context**: it is the induction hypothesis at
`t[k - 1]`. `DRun` (in the exercise `IsTrace`) links `t[k - 1]` to `t[k]` by one step. For the
deli, Dafny checks that step by itself, so the call is the only step; at `k == 0` the start state
gives the invariant with no step. Dafny does not do this induction on its own. Placeholders: a
deli run `t` and its invariant `DInv`.

| Experiment | Verifier |
|---|---|
| probe `assert DNext(t[k - 1], t[k]);` | ✓ known |
| off R6 `R6_trace(t, k - 1);` | ✗ postcondition `(forall i :: 0 <= i < \|d.line\| ==> d.line[i] == d.served + i)` · ✗ postcondition `d.next == d.served + \|d.line\|` |

### Worked combination

**W1 · R6 + R4:** `KInv` holds at every index of a desk run. Here one step does not keep `KInv`
by itself (R4 needed R1), so after the induction hypothesis comes the step lemma on the pair
`(t[k - 1], t[k])`. InvAt is this shape: InvStep is the step lemma. Without the call at `k - 1`,
each conjunct of the step lemma's `requires KInv(ks)` fails at its call.

| Experiment | Verifier |
|---|---|
| off W1 `W1_at(t, k - 1);` | ✗ precondition `forall i :: 0 <= i < \|ks\| ==> 0 <= ks[i] < 3` · ✗ precondition `forall i, j :: 0 <= i < j < \|ks\| ==> ks[i] != ks[j]` · ✗ precondition `Lockers(ks) && Distinct(ks) && \|ks\| <= 3` |
| off W1 `R4_step(t[k - 1], t[k]);` | ✗ postcondition `ensures KInv(t[k])` |

## Part 5 · `Safe`

Statement (the frozen goal): every state of every trace satisfies Safety.

**W2 · a `forall` statement over the trace:** `forall k | 0 <= k < |t| { W1_at(t, k); }`. Its body
is one lemma call, so it needs no `ensures`, and the per-index fact follows with no further step.
In the exercise, `Inv(tr[i])` gives `Safety(tr[i])` the same way: a task at position `i` has
waited at most `(NT - 1) * Q - left - i * Q`. With an empty body the statement concludes nothing,
and Dafny warns that it found no trigger.

| Experiment | Verifier |
|---|---|
| off W2 `W1_at(t, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> \|t[k]\| <= 3` |

## Traps

- **Charge the future, not the past.** A bound on `waited` alone is not kept: a task that just
  joined the tail has waited 0 but still waits for `cur`'s rest and for everyone ahead. The
  inductive bound adds those ticks to `waited`, weighted by the position `i`.
- **The newcomer needs room.** Expire puts the old `cur` at position `|ready| - 1` behind a fresh
  `Q`, and a Wake on a busy CPU puts `t` at position `|ready|` behind `cur`'s `left`. Both fit
  in `(NT - 1) * Q` only because the queue is short, which comes from the partition: three
  distinct names, one of them running. That is Room, and the reason for `left <= Q`.
- **Idle CPU, empty queue.** Block on a CPU with an empty queue leaves `left == 0`, and a Wake on
  the idle CPU sets `left := Q`. If tasks could wait while the CPU is idle, that Wake would raise
  their charge by `Q`. Without "idle only with an empty queue", InvStep fails in the Wake case.
- **Duplicates break the partition.** If a task could be in `ready` twice, a dispatch from the
  head (Block, Expire) would leave a copy queued, and "cur not in ready" fails. Room needs the duplicate-free fact
  too.
- **Room needs concrete index terms.** Dafny does not count distinct elements by itself, and it
  uses the distinctness `forall` only at terms it has. Assert something that names `q[0]`,
  `q[1]` and `q[2]` (R1); the three differences read best, but any assert naming all three
  works. One that names only two entries (`assert q[0] != q[1];`) is not enough.
- **Naming the woken task.** `Next` hides `t` behind `exists`. `else if t :| Wake(s, s', t) { … }`
  names it so that `Room(s.ready + [t], s.cur)` can be written (R4). (A one-line InvStep also
  verifies: `if s'.cur != IDLE { Room(s'.ready, s'.cur); }`, Room applied to the new state.
  Dafny proves Room's preconditions there from Inv(s) and the step.)
- **Map comprehensions need a range.** `map t | t in s.waited :: …` is finite; a comprehension
  with no range is rejected as possibly infinite (R3).
- **At most 5 errors per lemma.** Removing the induction hypothesis from InvAt fails every
  conjunct of Inv at the InvStep call, but Dafny reports only 5.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing conjunct, not a bug in the model.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bound weighted by position in a queue | `forall i :: 0 <= i < \|q\| ==> w(q[i]) + C * i <= B`, `C` a literal or `const` | R2 |
| what `q[1..] + [x]` holds | known by itself: length `\|q\|`, entry `i` is `q[i + 1]`, last is `x` | R2 |
| a map changed at every key / at one key | `map k \| k in m :: e` / `m[k := v]`; keys and values known with no step | R3 |
| use "all different" on a short queue (counting) | name every entry: `assert q[0] != q[1] && q[0] != q[2] && q[1] != q[2];` | R1 |
| a conjunct that a step needs | one line `&& (…)` per conjunct; the error names the conjunct a step broke | R5 |
| name the witness of an `exists` step | `if x :\| P(s, s', x) { L(x); } else { … }` | R4 |
| a fact at every index of a trace | at `k > 0`: the call at `k - 1`, then the step lemma on `(t[k - 1], t[k])` | R6, W1 |
| every state of a trace is safe | `forall k \| 0 <= k < \|t\| { At(t, k); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
