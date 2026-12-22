# M275 · Causal handlers keep the simulation clock monotone: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_twice`, R2 `R2_transport`, R3 `R3_total`, R4 `R4_pile`, R5 `R5_witness`,
W1 `Fresh`, `W1_step`, `W1_run` and `W1_visit_once`, W2 `W2_repeat`). Toggle its step and watch
the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, sequences and
slices `s[1..]`, `forall … ensures … { }` statements, multisets as "the elements, order ignored".
**New here:** a parameter that is itself a function (`h: Event -> seq<Event>`: from an event to a
sequence of events) and a predicate on it, moving a bound to a rearranged sequence by multiset
membership, induction on a step count (`decreases fuel`), finding an invariant that links two halves
of a state, and a lambda (a function without a name, `x => e`) as the witness of an `exists`.

**Symbols.** A **discrete-event simulation** keeps a queue of pending events sorted by time and
jumps from one event to the next. The **clock** is the time of the event being handled. Handling
an event may schedule more events; a handler is **causal** when none of them lies in the past.

| Name | Meaning |
|---|---|
| `Event(time, id)` | something that happens at the integer tick `time`; `id` tells ties apart |
| `Sorted(q)` | the events of `q` are in order of `time`, ties allowed |
| `Insert(q, e)` | `q` with `e` put behind every event with time `<= e.time` (stable: ties are first-in first-out) |
| `InsertAll(q, xs)` | insert the events `xs` one after the other |
| `h: Event -> seq<Event>` | the handler: the follow-up events that handling an event schedules, with absolute times |
| `Causal(h)` | every event in `h(e)` has time `>= e.time` |
| `Sim(queue, log)` | the state: the pending events, and the times of the events handled so far |
| `Step(s, h)` | one pass of the loop: pop the head `e`, append `e.time` to the log, insert `h(e)` |
| `Run(s, h, fuel)` | the state after `fuel` steps; on an empty queue a step changes nothing |
| `NonDecreasing(log)` | the clock never went back |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M275` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | a lemma call that supplies the fact (R3, R4), or a witness (R5) |
| a precondition for this call could not be proved (+ related location: the conjunct) | the invariant is not known for the state the call is about; the last related location says which conjunct | a fact about the step (R2, W1), or a missing conjunct in the invariant (W1) |
| cannot prove termination; try supplying a decreases clause | the recursive call does not make the default measure smaller | `decreases fuel` (R3) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | the membership assert (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `log[1]` where the verifier does not know that the log has two entries | assert the state after the first step (W2) |

---

## Part 1 · `Monotone`

Statement: start from a sorted queue `q` and an empty log, with a causal handler. After `fuel`
steps, for any `fuel`, the log is non-decreasing and the queue is still sorted.

The induction is on `fuel`, and the statement as given is not inductive: after one step the log is
no longer empty. The work is to find what is true of **every** state on the way, prove that a step
keeps it, and start the run in it.

### A parameter that is a function

**R1 · a predicate on a function-typed parameter** changes the **context**. The type `int -> int`
is "a function from `int` to `int`"; `f(x)` applies it. About an arbitrary `f` the verifier knows
nothing except that equal arguments give equal results. `Grows(f)` is a `forall` over all arguments,
and the verifier uses it at every application `f(t)` that occurs in the proof. In the exercise,
`Causal(h)` works the same way: it is used at each `x in h(e)` that occurs. Placeholders:
`f: int -> int`, `x: int`; `Grows(f)` says `f(x) >= x` for all `x`.

| Experiment | Verifier |
|---|---|
| off R1 `requires Grows(f)` | ✗ postcondition `ensures f(f(x)) >= x` |
| probe `assert f(7) >= 7;` | ✓ known |
| probe `assert f(7) >= 8;` | ✗ unknown |

### Moving a bound to a rearranged sequence

**R2 · `assert t[k] in multiset(t);`** changes the **context**. When `t` holds the elements of `u`
and `v` in some other order, a fact about every element of `u` and `v` holds for every element of
`t`. The verifier does not see that by itself, not even for `t[0]`. The assert puts "`t[k]` is a
member" into the proof; the multiset equation turns it into "a member of `u` or of `v`", and the
fact about that sequence applies. Write it inside a `forall` statement, so it is proved for every
`k`. Placeholders: `t u v: seq<int>` with `multiset(t) == multiset(u) + multiset(v)`, `lo: int` a
lower bound for the elements of `u` and `v`.

| Experiment | Verifier |
|---|---|
| probe `assert \|t\| > 0 ==> lo <= t[0];` | ✗ unknown |
| off R2 `assert t[k] in multiset(t);` | ✗ forall postcondition `forall k \| 0 <= k < \|t\| ensures lo <= t[k] {` |

### Induction on the number of steps

**R3 · `decreases fuel` and the recursive call** change the **goal list** and the **context**. A
recursive call must make the lemma's measure smaller. The default measure is the parameters in
order, so the state comes first, and the state after a step is not a part of the state before it.
With `decreases fuel` the only question is `fuel - 1 < fuel`. The call then adds the lemma's
`ensures` for the rest of the run, the induction hypothesis. (`R3_total` carries
`{:induction false}`, which turns off Dafny's automatic induction; without the attribute Dafny
makes this call by itself.) Placeholders: `p: Pay` with fields `hand` and `pile`, `fuel: nat`;
`PayStep` moves one coin from the hand to the pile, `PayRun` does it `fuel` times.

| Experiment | Verifier |
|---|---|
| off R3 `decreases fuel` | ✗ termination `if fuel > 0 { R3_total(PayStep(p), fuel - 1); }` |
| off R3 `if fuel > 0 { R3_total(PayStep(p), fuel - 1); }` | ✗ postcondition `ensures PayRun(p, fuel).hand + PayRun(p, fuel).pile == p.hand + p.pile` |

### Generalize, then call

**R4 · a general lemma, then a call of it at the start state** changes the **context**. `R4_pile`
is about runs that start with an empty pile. One step later the pile holds a coin (the first
probe), so the same statement for a shorter run is about the wrong run. A lemma about every state
can follow the run; its call at the start state adds exactly the fact that `R4_pile` needs. In the
exercise, look for the part of `Monotone`'s start state that the first step changes. Placeholders:
`n: nat` coins, `fuel: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert n > 0 && fuel > 0 ==> PayRun(Pay(n, 0), fuel) == PayRun(Pay(n - 1, 1), fuel - 1);` | ✓ known |
| probe `assert PayRun(Pay(n, 0), fuel).pile <= n;` | ✗ unknown |
| off R4 `R3_total(Pay(n, 0), fuel);` | ✗ postcondition `ensures PayRun(Pay(n, 0), fuel).pile <= n` |

### Worked combination

**W1 · R2 + R3 + R4:** visiting a work list never visits a number twice. `Work(todo, done)` holds
the numbers still to visit and those visited; `Visit` takes the first number of `todo`, appends it
to `done` and deletes its other copies from `todo`. The claim is `NoDup(done)` after any number of
visits that start with `done == []`.

- **The invariant `Fresh`.** `NoDup(done)` alone is not kept by a step: the step appends
  `todo[0]`, and nothing says that number is new. The second conjunct links the two halves of the
  state: no visited number is still to do. Without it the step lemma fails, and the last related
  location is `NoDup`.
- **One step keeps it** (`W1_step`). What `Without` leaves is known as a multiset equation
  (`WithoutOK`), so the link reaches the new `todo` by membership (R2).
- **Every run keeps it** (`W1_run`): induction on `fuel` (R3). The step lemma supplies the
  recursive call's `requires`.
- **The start state has it** (`W1_visit_once`): `done` is empty, so the link holds trivially, and
  one call finishes (R4).

| Experiment | Verifier |
|---|---|
| off W1 `&& (forall i :: 0 <= i < \|w.done\| ==> w.done[i] !in w.todo)` | ✗ postcondition `NoDup(w.done)` |
| off W1 `WithoutOK(w.todo[1..], w.todo[0]);` | ✗ forall postcondition `forall x \| x in t ensures x != w.todo[0] && x in w.todo {` · ✗ forall postcondition `forall x \| x in t ensures x != w.todo[0] && x in w.todo {` |
| off W1 `assert x in multiset(t);` | ✗ forall postcondition `forall x \| x in t ensures x != w.todo[0] && x in w.todo {` · ✗ forall postcondition `forall x \| x in t ensures x != w.todo[0] && x in w.todo {` |
| off W1 `W1_step(w);` | ✗ precondition `W1_run(Visit(w), fuel - 1);` |
| off W1 `W1_run(Visit(w), fuel - 1);` | ✗ postcondition `NoDup(w.done)` · ✗ postcondition `&& (forall i :: 0 <= i < \|w.done\| ==> w.done[i] !in w.todo)` |
| probe `assert Fresh(Work(s, []));` | ✓ known |
| off W1 `W1_run(Work(s, []), fuel);` | ✗ postcondition `ensures NoDup(VisitRun(Work(s, []), fuel).done)` |

The two errors on the `forall` line are its two conjuncts, one each. The exercise has the same
plan with another relation between the two halves of the state.

## Part 2 · `AcausalBreaks`

Statement: some sorted queue and some handler give, within 2 steps, a log that is not
non-decreasing. By `Monotone` that handler cannot be causal, so the hypothesis `Causal(h)` is
needed.

**R5 · a lambda as a witness** changes the **context**. A **lambda** is a function without a name:
`(y: int) => y - 1` maps `y` to `y - 1`. The verifier never invents a witness, least
of all a function. Name one, `var f := (y: int) => y - 1;`, and assert a fact that contains the
body of the `exists` at it. That puts the term `Iter(f, 0, 2)` into the proof, and the `exists`
follows. Applying the lambda is no step: `f(0) == -1` is known. Placeholders: `Iter(f, x, n)` is
`f` applied `n` times to `x`.

| Experiment | Verifier |
|---|---|
| probe `assert f(0) == -1;` | ✓ known |
| off R5 `assert Iter(f, 0, 2) == -2;` | ✗ postcondition `ensures exists f: int -> int, x: int :: Iter(f, x, 2) < x` |

**W2 · R5 on a run:** `Explore` pushes a number's neighbours `next(x)` onto `todo` unless they are
already there, but never looks at `done`, so it can visit a number twice. The witness is the start
list `[7]` and a function that makes every number its own neighbour. It needs two facts. The state
after one step, written out: the verifier does not unfold two steps, each with a recursive `Push`
inside, by itself. And the two equal entries of `done`: to refute a `forall` over `i, j`, the
verifier needs terms with those two indexes, and `assert !NoDup(d);` mentions none.

| Experiment | Verifier |
|---|---|
| off W2 `assert Explore(Work(s, []), next) == Work([7, 8], [7]);` | ✗ index `assert d[0] == d[1];` · ✗ assertion `assert d[0] == d[1];` · ✗ postcondition `ensures exists s: seq<int>, next: int -> seq<int> ::` |
| probe `assert !NoDup(d);` | ✗ unknown |
| off W2 `assert d[0] == d[1];` | ✗ postcondition `ensures exists s: seq<int>, next: int -> seq<int> ::` |

## Traps

- **`Monotone` is not inductive.** Calling it on the next queue with `fuel - 1` is about a run whose
  log starts empty again. Both postconditions still fail, and so does the call's termination check.
  Until you also call `InsertAllOK`, the call's precondition fails as well (R4).
- **The two conclusions are not an invariant.** With only "queue sorted, log non-decreasing" the
  recursive call's precondition fails at `NonDecreasing`: the step appends a time that nothing
  compares with the log (W1).
- **Quantify over the log's indexes, not its members.** An invariant about every `t in s.log` can be
  just as true, but the recursive call's precondition then fails at `NonDecreasing`:
  `NonDecreasing` speaks about `log[i]`, and the verifier does not connect that with `t in s.log`.
- **Give a quantified event its type.** Dafny must know the type of `x` before it reads the first
  `x.time`. `forall x :: x.time < 0 ==> x !in multiset(q)` is rejected before verification: "type of
  the receiver is not fully determined at this program point". `forall x: Event :: …` always works.
- **Step on an empty queue.** `s.queue[0]` needs `s.queue != []`. Without that case distinction:
  "index out of range".
- **Asserting the whole log is not enough.** After `assert log == [5, 4];` the `exists` still
  fails: `NonDecreasing` is refuted only at two indexes, so assert `log[0] > log[1]` (W2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property of a function-typed parameter | `requires P(f)`, with `P` a `forall` over its arguments | R1 |
| a bound for every element of a rearranged sequence | `forall k \| 0 <= k < \|t\| ensures lo <= t[k] { assert t[k] in multiset(t); }` | R2 |
| induction on the number of steps | `decreases fuel`, and the call at `(Step(s, …), fuel - 1)` under `if fuel > 0` | R3 |
| a statement about the start state only | prove a general lemma of your own, then call it at the start state | R4 |
| an invariant for a state with two halves | the conclusions, plus a conjunct that links the halves | W1 |
| a witness that is a function | `var f := (y: int) => …;` and an assert that mentions the goal's term at `f` | R5 |
| two unfolded steps on concrete values | assert the state after the first step, written out | W2 |
| refute a `forall i, j` predicate | assert the violation at two concrete indexes | W2 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
