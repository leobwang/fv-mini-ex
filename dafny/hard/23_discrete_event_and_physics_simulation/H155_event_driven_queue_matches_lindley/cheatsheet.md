# H155 · An event-driven single-server queue simulator agrees with Lindley's recursion: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate or lemma whose name
starts with **Rn** there, or the one named here (R1 is `Copied` with `R1_put` and `R1_pick`; R2 is
`Copied`'s first lines with `R2_bounds`; R3 is `Ahead` with `R3_takeX` and `R3_takeY`; R4 is
`R4_wins`; R5 `R5_left`; R6 `R6_path`; R7 `R7_all`; W1 `W1_game`). Toggle its step and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes with update syntax
`d.(f := v)`, sequences, ghost predicates, `if` in a lemma body; M276's induction by a recursive
lemma call and its recursion through the larger of two numbers. **New here:** an inductive
invariant that you design yourself, reading it off the errors; lines of an invariant that hold only
because the machine always takes the earlier of two events; an induction along the states of a
trace; a `forall` over neighbours that is used only when both neighbours are mentioned.

**Symbols.** One server handles jobs one at a time, first come first served, and each service takes
`S = 5` ticks. A **discrete-event** simulator does not tick through time: its clock jumps from one
event to the next.

| Name | Meaning |
|---|---|
| `a[k]` | the arrival time of job `k`, an integer tick; `Arrivals(a)`: none is negative, and they are in order (`<=`) |
| `Dep(a, k)` | Lindley's recursion: the departure time of job `k`, the later of `a[k]` and `Dep(a, k - 1)`, plus `S` |
| `Deps(a, n)` | the first `n` departure times, `[Dep(a, 0), …, Dep(a, n - 1)]` |
| `clock` | the time of the last event handled (0 at the start) |
| `arrived`, `done` | how many jobs have arrived, and how many have left |
| `busy`, `free` | whether a job is in service, and the tick at which that service ends |
| `log` | the departure times recorded so far |
| `Next(a, s, s')` | `s'` is `s` after one enabled event |
| `Trace(a, t)` | `t` lists the states of one run: `t[0] == Init()`, and each state comes from the one before it by `Next` |
| `Finished(a, s)` | all jobs have arrived, and the server is idle |

| Event | Enabled when | Next state |
|---|---|---|
| `Arrive` | a job is left to arrive, and the server is idle or `a[arrived] < free` | `clock := a[arrived]`; `arrived + 1`; if the server was idle, it starts this job: `busy`, `free := a[arrived] + S` |
| `Depart` | `busy`, and no job is left to arrive or `free <= a[arrived]` | `clock := free`; `done + 1`; `free` is logged; if another job waits, it starts: `free := free + S`; otherwise the server goes idle |

On a tie (`a[arrived] == free`) only `Depart` is enabled. A run on `a = [0, 2, 5, 20]`, where
`Deps(a, 4)` is `[5, 10, 15, 25]`:

| Event | `clock` | `arrived` | `done` | `busy` | `free` | `log` |
|---|---|---|---|---|---|---|
| (start) | 0 | 0 | 0 | false | 0 | `[]` |
| job 0 arrives, starts | 0 | 1 | 0 | true | 5 | `[]` |
| job 1 arrives, waits | 2 | 2 | 0 | true | 5 | `[]` |
| job 0 leaves (tie with job 2) | 5 | 2 | 1 | true | 10 | `[5]` |
| job 2 arrives, waits | 5 | 3 | 1 | true | 10 | `[5]` |
| job 1 leaves | 10 | 3 | 2 | true | 15 | `[5, 10]` |
| job 2 leaves, idle | 15 | 3 | 3 | false | 15 | `[5, 10, 15]` |
| job 3 arrives, starts | 20 | 4 | 3 | true | 25 | `[5, 10, 15]` |
| job 3 leaves, idle | 25 | 4 | 4 | false | 25 | `[5, 10, 15, 25]` |

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A step can be one line of a predicate: commenting it out removes that clause from every lemma that
uses the predicate. The clause in a row can be the line of a related location, such as the part of a
predicate that failed. Error kinds are the messages under *Reading the verifier output*. Every row
is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H155` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a new line in the invariant (R1), a lemma call, an assert (R5) |
| Related location: this proposition could not be proved | points into a predicate, at the line that does not hold after the event | that line **broke**; ask which field the event reads, and which line says what the field means (R1) |
| function precondition could not be proved | a function is applied where its `requires` is not known, for example `Dep(a, n)` without `n < \|a\|` | a bound in a line above, or a guard in front (R2) |
| index out of range | the same for `a[n]` | the same (R2) |
| a precondition for this call could not be proved (+ related locations) | a lemma is called where its `requires` is not known; the last location says which part | the call that supplies `Inv` (R6), or the assert that supplies the event's guard (R5) |
| possible violation of postcondition of forall statement | the body of a `forall k \| … ensures Q(k) { … }` does not prove `Q(k)` | the lemma call at `k` (R7) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Inv`

Statement: `Inv(a, s)` is not in the spec. You design it, so that the start state satisfies it, both
events keep it, and it implies `Safe`. An invariant with these three properties is called
**inductive**.

The method is a loop. Write the lines you have, look at which milestone fails, and read its related
location. Then find a state that satisfies your lines but breaks after the event. Such a state is
never reached by a real run, so some fact about real runs rules it out: that fact is the next line.

### A line that says what a field means

**R1 · a conjunct of an invariant** changes the **context** (a lemma about a move may use it before
the move) and the **goal list** (it must prove it after the move). In the guide, a copier holds a
number in its hand and then writes it down. The claim "what is written is right" cannot be kept by
the write alone, because it says nothing about the hand. Without the hand's line, the error is
reported at the claim: that is the line that breaks, not the line that is missing. To find the
missing one, ask what the move reads, and say what that field means. The new line has to be kept
too: here the claim gives it, when the next number is picked up. Placeholders: `x: seq<int>`,
`c: Copier`; `High(x, k)` is the largest of `x[0], …, x[k]`, and `Highs(x, m)` lists the first `m`
of these maxima.

| Experiment | Verifier |
|---|---|
| off R1 `&& (c.held ==> c.hand == High(x, \|c.out\|))` | ✗ postcondition `&& c.out == Highs(x, \|c.out\|)` |
| probe `assert Put(c).out[\|c.out\|] == c.hand;` | ✓ known |
| probe `assert Put(c).out[\|c.out\|] == High(x, \|c.out\|);` | ✓ known |

### Bounds first

**R2 · the order of the conjuncts** changes the **context** inside the predicate. Each line may use
the lines above it and the guard in front of it, and nothing else. `High(x, |c.out|)` requires
`|c.out| < |x|`. That follows from the two counter lines, and only while something is held: the
second probe fails, because at the end everything has been written. So the lines about counters go
first. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `&& c.seen <= \|x\|` | ✗ precondition `&& c.out == Highs(x, \|c.out\|)` · ✗ precondition `&& (c.held ==> c.hand == High(x, \|c.out\|))` |
| off R2 `&& c.seen == \|c.out\| + (if c.held then 1 else 0)` | ✗ precondition `&& c.out == Highs(x, \|c.out\|)` · ✗ precondition `&& (c.held ==> c.hand == High(x, \|c.out\|))` · ✗ postcondition `&& (c.held ==> c.hand == High(x, \|c.out\|))` |
| probe `assert c.held ==> \|c.out\| < \|x\|;` | ✓ known |
| probe `assert \|c.out\| < \|x\|;` | ✗ unknown |

### What "take the smaller one" keeps

**R3 · the guard of a move that takes the smaller one** changes the **context** of that move's
lemma. The guide has two ascending piles of cards, and each move takes the smaller of the two top
cards. The invariant says that no top card is below the last card taken. After a move from `x`, it
holds for `y`'s top card by the guard, and for `x`'s next card because the pile ascends. In return,
the invariant gives that `last` never goes down. The lines have a guard, because an empty pile has
no top card. The last probe is true in every game and still unknown: a lemma about one move knows
only what its `requires` say, and no line of `Ahead` says this. Placeholders: `x y: seq<int>`
ascending, `m: Piles`.

| Experiment | Verifier |
|---|---|
| off R3 `&& (m.i < \|x\| ==> m.last <= x[m.i])` | ✗ postcondition `ensures m.last <= TakeX(x, m).last` |
| off R3 `&& (m.j < \|y\| ==> m.last <= y[m.j])` | ✗ postcondition `ensures m.last <= TakeY(y, m).last` |
| off R3 `requires CanX(x, y, m)` | ✗ precondition `ensures Ahead(x, y, TakeX(x, m))` · ✗ postcondition `&& (m.j < \|y\| ==> m.last <= y[m.j])` · ✗ postcondition `ensures m.last <= TakeX(x, m).last` |
| probe `assert m.j < \|y\| ==> x[m.i] < y[m.j];` | ✓ known |
| probe `assert m.j < \|y\| ==> m.last < y[m.j];` | ✓ known |
| probe `assert m.i > 0 ==> x[m.i - 1] <= m.last;` | ✗ unknown |

### Which of the two is larger

**R4 · a chain of `<=` through the latest element** changes the **context**. `Larger(u, v)`, like
`Max` in the exercise, is one of its two arguments, and `u <= v` decides which. When `u` is some
element of an ascending sequence, a bound on the latest element covers it: `x[p] <= x[q]` comes from
`Asc`, the rest from the two `requires`. Both are needed. Placeholders: `p <= q < |x|`, `b v: int`.

| Experiment | Verifier |
|---|---|
| off R4 `requires x[q] <= b` | ✗ postcondition `ensures Larger(x[p], v) == v` |
| off R4 `requires b <= v` | ✗ postcondition `ensures Larger(x[p], v) == v` |
| probe `assert x[p] <= b;` | ✓ known |
| probe `assert x[p] < v;` | ✗ unknown |

In the exercise the clock plays the part of `b`: the invariant places it among the times that the
next event compares.

## Part 2 · `SimMatchesLindley`

Statement: in every state `t[k]` of every run `t`, `Safe(a, t[k])`; and for `i <= k`, the clock in
`t[i]` is at most the clock in `t[k]`. The milestones about one event come first. `InvAt` carries
them along the run, and `SimMatchesLindley` collects the results.

### One event of the run

**R5 · `assert Hop(p[k - 1], p[k]);`** changes the **context**. `Path` holds a `forall` over
neighbours, `Hop(p[i], p[i + 1])`, and the verifier uses it only for an `i` such that both `p[i]`
and `p[i + 1]` are mentioned. A goal about `p[k - 1]` alone mentions one of them, so the hop that
left it is not looked at (the probe). The assert mentions both, and then everything the hop says is
known, its guard too. Placeholders: `p: seq<int>` with `Path(p)`, `1 <= k < |p|`.

| Experiment | Verifier |
|---|---|
| probe `assert p[k - 1] < 20;` | ✗ unknown |
| off R5 `assert Hop(p[k - 1], p[k]);` | ✗ postcondition `ensures p[k - 1] < 20` |

### Induction along the run

**R6 · a recursive lemma call at the previous index** changes the **context**: both `ensures` hold at
`k - 1`. One step then gives them at `k`. The comparison with every earlier entry goes through
`p[k - 1]`, so no second induction is needed. Dafny's automatic induction does not make this call by
itself here. Placeholders: `p: seq<int>` with `Path(p)`, `k: nat` with `k < |p|`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_path(p, k - 1);` | ✗ postcondition `ensures p[k] >= 6` · ✗ postcondition `ensures forall i :: 0 <= i <= k ==> p[i] <= p[k]` |
| probe `assert p[k - 1] >= 6;` | ✓ known |
| probe `assert forall i :: 0 <= i < k ==> p[i] <= p[k - 1];` | ✓ known |

### From one index to all

**R7 · a `forall` statement with a lemma call** changes the **context**. The body proves the fact for
one arbitrary `k`, and afterwards it is known for every `k`. A single call at the last index gives
the comparison with the last entry only. Placeholders: `p: seq<int>` with `Path(p)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i, k :: 0 <= i <= k < \|p\| ==> p[i] <= p[k];` | ✗ unknown |
| off R7 `R6_path(p, k);` | ✗ forall postcondition `ensures forall i :: 0 <= i <= k ==> p[i] <= p[k]` |

### Worked combination

**W1 · R3 + R5 + R6:** `Ahead` holds in every state of a game, and `last` never goes down.

- **Induction by index** (R6): the call at `k - 1` gives `Ahead` for `g[k - 1]`.
- **The move** from `g[k - 1]` to `g[k]` (R5): before the assert, the verifier does not even know
  that one of the two moves was possible (the first probe).
- **Split** on the first move's guard. Where it fails, the other guard holds (the second probe).
- **One move's lemma** on each side (R3). The verifier could redo these two proofs by itself, so
  the calls have no `◀`. They keep the errors in the lemma they belong to. The assert serves the
  second call, which needs its guard. Without the split and the two calls, the lemma verifies
  without the assert too: the recursive call and the goal mention both states.

| Experiment | Verifier |
|---|---|
| off W1 `W1_game(x, y, g, k - 1);` | ✗ precondition `R3_takeX(x, y, g[k - 1]);` · ✗ postcondition `ensures forall i :: 0 <= i <= k ==> g[i].last <= g[k].last` · ✗ precondition `R3_takeY(x, y, g[k - 1]);` · ✗ precondition `R3_takeY(x, y, g[k - 1]);` |
| probe `assert CanX(x, y, g[k - 1]) \|\| CanY(x, y, g[k - 1]);` | ✗ unknown |
| off W1 `assert Move(x, y, g[k - 1], g[k]);` | ✗ precondition `R3_takeY(x, y, g[k - 1]);` |
| probe `assert CanY(x, y, g[k - 1]);` | ✓ known |

The first row has four errors. The call `R3_takeY` is reported twice, once for each line of `Ahead`
(the last related location tells them apart).

## Traps

- **`Safe` is not inductive.** It says nothing about `free`, and `Depart` logs `free`. A state with
  the right log and a wrong `free` is `Safe`, and one event later it is not (R1).
- **The error names the line that broke.** Taking one line out of `Inv` mostly gives an error at
  another line. Look for what the event needed, not at the line it points to (R1).
- **One line about arrivals is not enough.** The latest arrival and the next one are two different
  times, and `Arrive` and `Depart` do not need the same one (R3, R4).
- **Guard before you index.** A line that uses `a[n]` needs `n < |a|`, and a line about the model needs
  `Dep`'s argument in range, from a line above or from a guard in front. Without that: "function precondition could not be
  proved" or "index out of range", inside `Inv` itself (R2).
- **`free` means nothing while the server is idle.** It keeps an old value then, and 0 in the start
  state, so a line that says what it means cannot hold in every state without a guard.
- **`InitInv` verifies in the stub.** With `Inv` still `true`, any lemma that ensures `Inv` does. It
  is not done until `Inv` is.
- **A `forall` over neighbours needs both neighbours.** `Trace` is known in `InvAt`, and still the
  verifier does not see that some event was enabled in `t[k - 1]`, which the milestone calls need.
  Assert `Next` for the two states (R5).
- **`Arrivals` is needed.** On `a = [10, 0]` job 1 arrives before job 0, and the clock would go from
  10 back to 0. That is why every milestone about an event requires it.
- **A tie is not a special case.** If the arrival went first on a tie, the same `Inv` would work. The
  spec fixes one order so that the simulator has no choice.
- **Nothing says that a run finishes.** `Safe` speaks about finished states only if there are any.
  Every unfinished state has an enabled event, but that a run gets to the end is not claimed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| start an invariant | the safety claim, then one line per field that an event reads | R1 |
| what a field means, in some states only | `&& (s.flag ==> s.field == F(x, s.n))` | R1 |
| a line that indexes or calls `F` | the bounds in the lines above it, or a guard in front | R2 |
| the next item is not below the last one taken | `&& (m.i < \|x\| ==> m.last <= x[m.i])`; kept by the guards and by the order of `x` | R3 |
| decide `Max(u, v)` | a chain `u <= … <= v` through the latest element | R4 |
| one step of a run | `assert Next(a, t[k - 1], t[k]);` | R5 |
| an invariant along a run | `if k == 0 { … } else { L(a, t, k - 1); … }` | R6 |
| which event was it | `if CanFirst(…) { … } else { … }`, after the assert of R5 | W1 |
| a claim about every state | `forall k \| 0 <= k < \|t\| ensures … { L(a, t, k); }` | R7 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
