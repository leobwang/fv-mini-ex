# M243 · Per-CPU run queues: each task in exactly one queue: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_draw`, R2 `R2_cut_or_draw`, R3 `R3_at`, R4 `R4_every`; W1 is `W1_play`
and `W1_move`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences and slices `s[i..]`, `s[..k]`,
datatypes with update syntax `d.(f := v)`, ghost predicates, multisets `multiset{x}` with `+` and
`-`. **New here:** the multiset of a sequence and the split that lets the verifier compute it, a
binding guard `if x :| P(x)` that names the parameters of a step, one lemma per step, an
induction over the index of a trace, and a `forall` statement that turns a one-index lemma into
an every-index fact.

**Symbols.** Each CPU has its own **run queue** of runnable tasks; the task at the head is the one
running on that CPU. The **round-robin tick** moves the running task to the tail of its own queue.
**Load balancing** lets an idle or lightly loaded CPU (the thief) pull a waiting task from a busier
one (the victim). The property is that no task is lost or duplicated while tasks move.

| Name | Meaning |
|---|---|
| `St(qs, tasks)` | a state: `qs` the three run queues, `tasks` the set of live task IDs |
| `qs[c]` | CPU `c`'s run queue, a `seq<int>` of task IDs; `qs[c][0]` is the task running on `c` |
| `multiset(q)` | the multiset of the elements of the sequence `q`, each counted as often as it occurs |
| `All(qs)` | `multiset(qs[0]) + multiset(qs[1]) + multiset(qs[2])`: every queued ID, with repetition |
| `All(qs)[t]` | how many times `t` occurs in the three queues together (a multiset count is a `nat`) |
| `Safety(s)` | three queues, and `All(s.qs)[t]` is 1 for every `t` in `s.tasks` and 0 for every other `t` |
| `Init(s)` | three empty queues, no tasks |
| `Spawn(s, s', c, t)` | a new task `t` (not in `tasks`) is appended to queue `c` and added to `tasks` |
| `Rotate(s, s', c)` | queue `c`'s head moves to its tail |
| `Exit(s, s', c)` | queue `c`'s head leaves its queue and `tasks` |
| `Steal(s, s', th, v)` | the last task of queue `v` (which has at least 2) moves to the tail of queue `th`, `th != v` |
| `Next(s, s')` | some step, with some parameters, leads from `s` to `s'` |
| `IsTrace(tr)` | `tr[0]` satisfies `Init`, and `Next(tr[i], tr[i + 1])` for every two neighbours |

Each step is one atomic step under one big run-queue lock: no other step runs while it does.
That is a modelling choice, not what Linux does: the model makes detach and attach one Steal
step, while Linux's load balancer detaches under the source runqueue's lock, drops it, and only
then takes the destination's lock to attach; in between the task is marked migrating
(`TASK_ON_RQ_MIGRATING`) and sits in no queue. The subset is
`wake_up_new_task`, the tick's round-robin requeue, `do_exit`'s dequeue, and load balancing's
`detach_task`/`attach_task`. Not modelled: priorities or vruntime order, affinity masks, sleeping
tasks, and migrating the running task (Steal needs at least 2 tasks in the victim's queue and takes
the last one, so the head stays).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M243` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, then the part of the predicate that failed) | what the verifier knows at the end does not imply that `ensures` | the split of the queue the step cuts (R1), or the missing lemma call |
| a precondition for this call could not be proved | the caller does not know the lemma's `requires` at these arguments | the induction hypothesis (R3) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var x :\| P(x);` where `exists x :: P(x)` is not known | a branch for every other kind of step before it (R2) |
| Verification out of resource | the verifier gave up within its limit | move each case's proof into its own lemma (W1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `NextSafe`

Statement: if `Safety` holds before one step, it holds after it. `Next` hides the kind of step and
its parameters inside four `exists`, so the proof first names them, then shows each kind keeps
every task's count right. Spawn adds a count of 1 for a new task, Exit removes the count of the
task it removes from `tasks`, and Rotate and Steal only move a task, so `All` does not change.

### The multiset of a sequence

**R1 · `assert s == [s[0]] + s[1..];`** changes the **context**. The verifier knows
`multiset(u + v) == multiset(u) + multiset(v)` only for a `+` term it has seen: one written in
the proof, or in a definition it unfolds. A queue that grows by `q + [t]` is written that way in
the Spawn and Steal definitions, so its multiset is known with no step. A queue
that loses an element becomes a slice (`q[1..]`, `q[..|q| - 1]`), and the verifier cannot say
which elements the slice lost. The split writes the old sequence as a `+` of the two parts the
step separates; after it the multiset and count arithmetic is automatic. Cut where the step cuts:
after the head (`[s[0]] + s[1..]`) or before the last element (`s[..|s| - 1] + [s[|s| - 1]]`).
Placeholders: the card game `g: Game`, the move `Draw` (top card of the deck to the end of the
hand), and `Kept(g)`: deck and hand together hold exactly `g.cards`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(g'.hand) == multiset(g.hand) + multiset{g.deck[0]};` | ✓ known |
| probe `assert multiset(g.deck) == multiset{g.deck[0]} + multiset(g'.deck);` | ✗ unknown |
| off R1 `assert g.deck == [g.deck[0]] + g.deck[1..];` | ✗ postcondition `ensures Kept(g')` |

The two probes sit before the step: the hand's new multiset is known (a written `+`), the deck's
is not until the split.

### Naming a step's parameters

**R2 · `if k :| P(k) { A } else { B }`** (a binding guard) changes the **context**. A fact
`exists k :: P(k)` gives the verifier no name for `k`, so a proof step that mentions `k` (a split
at `k`, a lemma call with `k`) cannot be written. The guard tests whether some `k` has `P(k)`; in
`A` it names one, and in `B` the verifier knows no `k` has `P(k)`, so the remaining disjuncts
hold. Several names at once: `if i, j :| Q(i, j)`. When the `exists` is already known, the plain
`var k :| P(k);` names one; if it is not known, that line fails with "cannot establish the
existence of LHS values". Placeholders: `Cut(g, g', k)`, the first `k` cards of the deck go under
the rest; the precondition "a Draw or some Cut".

| Experiment | Verifier |
|---|---|
| off R2 `assert g.deck == g.deck[..k] + g.deck[k..];` | ✗ postcondition `ensures Kept(g')` |
| probe `assert Draw(g, g');` | ✓ known |
| off R2 `R1_draw(g, g');` | ✗ postcondition `ensures Kept(g')` |

The probe is in the `else` branch: no `k` gives a Cut there, so the precondition's other disjunct,
the Draw, is known.

### Worked combination

**W1 · R1 + R2:** every `Move` (a Draw, some Cut, or a Play) keeps `Kept`. One branch per kind of
move, the Cut's `k` named by a binding guard. Play removes the newest card of the hand, the last
one, and that card also leaves `cards`; its split is the other way round, all but the last card
plus the last card. Draw and Play each have their own lemma (`R1_draw`, `W1_play`), and the case
analysis only calls them, so each split's multiset facts stay inside its own lemma. The exercise
has four kinds of step, two of them with two parameters, and a queue on each side of Steal.

| Experiment | Verifier |
|---|---|
| off W1 `assert h == h[..\|h\| - 1] + [h[\|h\| - 1]];` | ✗ postcondition `ensures Kept(g')` |
| off W1 `R1_draw(g, g');` | ✗ postcondition `ensures Kept(g')` |
| off W1 `assert g.deck == g.deck[..k] + g.deck[k..];` | ✗ postcondition `ensures Kept(g')` |
| off W1 `W1_play(g, g');` | ✗ postcondition `ensures Kept(g')` |

## Part 2 · `Safe`

Statement: `Safety` holds at every state of every trace. A trace starts at `Init`, where `Safety`
holds with no step, and every later state is one `Next` step after the one before it, which
`NextSafe` covers. So `Safety` is itself an inductive invariant, and the proof is an induction
along the trace.

### Induction over a trace

**R3 · a lemma at one index, by induction on the index,** changes the **context**. To know a fact
at every state of `tr`, prove it at one index `i`: when `i > 0`, the recursive call at `i - 1` is
the induction hypothesis (the fact at `tr[i - 1]`), and the step lemma carries it along the step
from `tr[i - 1]` to `tr[i]`, which the trace predicate gives at that pair. At `i == 0` the trace
predicate gives it directly. `{:induction false}` keeps Dafny from trying its own induction, so
the recursive call is the only source of the hypothesis. Placeholders: `Draws(tr)`, a run of the
card game that starts `Kept` and has one `Draw` between neighbours.

| Experiment | Verifier |
|---|---|
| probe `assert Draw(tr[i - 1], tr[i]);` | ✓ known |
| off R3 `R3_at(tr, i - 1);` | ✗ precondition `requires Kept(g) && Draw(g, g')` |
| off R3 `R1_draw(tr[i - 1], tr[i]);` | ✗ postcondition `ensures Kept(tr[i])` |

The probe shows the trace predicate's `forall` already gives the step at the pair `(i - 1, i)`;
what is missing without the recursive call is `Kept(tr[i - 1])`, the step lemma's precondition.

### From one index to every index

**R4 · `forall i | R(i) { L(i); }`** (a `forall` statement) changes the **context**. It proves
`L`'s `ensures` for an arbitrary `i` with `R(i)`, then knows
`forall i :: R(i) ==> (L's ensures at i)`. That turns R3's one-index lemma into the every-index
fact that a trace theorem states. Placeholders: `Draws(tr)` and R3's lemma.

| Experiment | Verifier |
|---|---|
| off R4 `forall i \| 0 <= i < \|tr\| { R3_at(tr, i); }` | ✗ postcondition `ensures forall i :: 0 <= i < \|tr\| ==> Kept(tr[i])` |

## Traps

- **Split the queue the step cuts, at the point where it cuts it.** Without the split each of
  Rotate, Exit and Steal fails with "a postcondition could not be proved", pointing at the
  `forall t` part of `Safety` (R1). Steal cuts the victim's queue before its last task; the
  thief's queue grows by a written `+ [x]` and needs nothing.
- **No `All` equation, no case split on the CPU.** After the split, the verifier works out
  `All(s'.qs)` for a symbolic `c` (or `th`, `v`) by itself. `assert All(s'.qs) == All(s.qs);`
  without the split fails ("assertion might not hold"); with the split it is not needed.
- **Spawn needs no step,** but it needs its branch. If the chain skips it, the last branch's
  `var th, v :| Steal(s, s', th, v);` fails: Spawn is still possible there, so Steal's names
  need not exist ("cannot establish the existence of LHS values").
- **One lemma per step.** All three splits inline in `NextSafe`'s branches run out of resource
  ("Verification out of resource (NextSafe)"), while any one of them inline verifies. Give each
  step its own lemma, with `Safety(s)` and that step as its `requires` (W1).
- **The induction hypothesis is a call.** Without `SafeAt(tr, i - 1)` the call to `NextSafe` at
  `tr[i - 1]` fails its precondition, twice, once per conjunct of `Safety` (R3).
  `{:induction false}` on `SafeAt` is optional here: without it the solution still verifies, and
  without the recursive call it still fails. Dafny's own induction does not find this one.
- **A lemma at one index does not give `forall`.** `Safe` needs the `forall` statement (R4);
  calling `SafeAt` at one index proves only that index.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| multiset of a sequence after it loses its head | `assert s == [s[0]] + s[1..];` | R1 |
| multiset of a sequence after it loses its last element | `assert s == s[..\|s\| - 1] + [s[\|s\| - 1]];` | R1, W1 |
| multiset of a sequence after `s + [x]` | nothing: a written `+` splits by itself | R1 |
| name the parameters of one kind of step | `if k :\| P(g, g', k) { … }`; two names: `if i, j :\| Q(g, g', i, j) { … }` | R2 |
| the last kind of step, after the others are ruled out | `else { var k :\| P(g, g', k); … }` | R2 |
| keep each case's proof small | one lemma per kind of step, called from its branch | W1 |
| an invariant at one index of a trace | `lemma {:induction false} At(tr, i)`, body `if i > 0 { At(tr, i - 1); StepLemma(tr[i - 1], tr[i]); }` | R3 |
| an invariant at every index | `forall i \| 0 <= i < \|tr\| { At(tr, i); }` | R4 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
