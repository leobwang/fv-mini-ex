# M241 · Round-robin bounded waiting: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_twice`, R2 `R2_keep`, R3 `R3_grow`, R4 `R4_acc` and `R4_fast`, W1
`W1_floor` and `W1_back`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences and slices `s[..k]`. **New here:** a function that folds a trace of events from its
last event, a lemma statement that must be well-formed (indexes guarded by a `requires` or an
earlier `ensures`), induction on the last event (automatic, or by hand under
`{:induction false}`), and generalizing a statement that is not inductive into a helper lemma of
your own, then calling it.

**Symbols.** A round-robin scheduler gives the CPU to the ready tasks in turn. Its **run queue**
is the list of ready tasks; the task at the head is running. When its **time slice** (the CPU
time it may use in one go) ends, it goes to the tail; when it **blocks** (waits for I/O, a lock,
a timer), it leaves the queue; a task that is created or woken joins at the tail. **Bounded
waiting** means a ready task gets the CPU within a bounded number of turns, here exactly as many
head steps as there are tasks in front of it.

| Name | Meaning |
|---|---|
| `q: seq<int>` | the run queue, as task IDs; `q[0]` is the running task |
| `Dispatch` | the running task's slice ends: it moves from the head to the tail |
| `Block` | the running task blocks: it leaves the queue |
| `Arrive(t)` | task `t` becomes ready (created or woken): it joins at the tail |
| `Apply1(q, op)` | the queue after one event; `Dispatch` and `Block` do nothing on an empty queue |
| `Run(q, ops)` | the queue after the events `ops`, in order; it peels off the **last** event |
| `HeadSteps(ops)` | how many events of `ops` are `Dispatch` or `Block`; it also peels off the last event |
| `BoundedWait` | the task at position `i` of `q` runs after exactly `i` head steps, whatever arrives in between |

The subset is Linux `SCHED_RR` at one priority level: the kernel requeues a task at the tail
when its slice expires, dequeues it when it blocks, and enqueues it at the tail when it wakes
up. No priorities, no `sched_yield`, no slice lengths: the wait in ticks, with a quantum, is the
round-robin hard problem. The property is safety, a count of events, not "eventually".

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M241` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | a lemma call that supplies the fact (R3, R4), or a more general helper lemma (R4) |
| index out of range (pointing into a `requires` or `ensures`) | the statement itself is not well-formed: an index is not known to be in range there | a `requires` bound (R1), or a length `ensures` written above (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved | a lemma was called where its `requires` is not known | call it under an `if` that gives the `requires`, or at other arguments |

---

## Part 1 · `BoundedWait`

Statement: if `0 <= i < |q|` and the events `ops` contain exactly `i` head steps, the queue after
`ops` is nonempty and its head is `q[i]`, the task that started at position `i`. Arrivals may come
at any point and in any number; they join behind `q[i]` and never overtake it.

The work is in a lemma you write yourself. `BoundedWait` speaks about the head only, and its
induction hypothesis (the statement for `ops[..|ops| - 1]`) is about a run with one head step
fewer, where `q[i]` is not at the head yet. The general statement says where `q[i]` is after any
run with at most `i` head steps. Dafny proves it by automatic induction, and `BoundedWait` is one
call of it.

### A statement that makes sense

**R1 · a `requires` that makes the statement's indexes legal** changes the **goal list**. Before
proving a lemma, Dafny checks that its statement is well-formed: every index in a `requires` or
`ensures` must be in range, given the `requires` (and the `ensures` above it). Without the bound,
the statement itself is rejected with "index out of range", and it is false besides. In the
exercise, every index in your lemma's statement needs such a bound, the position you work out
included. Placeholders: `s: seq<int>`, `j: int`.

| Experiment | Verifier |
|---|---|
| off R1 `requires 0 <= j < \|s\|` | ✗ index `ensures (s + s)[j + \|s\|] == s[j]` · ✗ postcondition `ensures (s + s)[j + \|s\|] == s[j]` |
| probe `assert (s + s)[j] == s[j];` | ✓ known |

The off row has two index errors on the one line, one for each index.

**R2 · two `ensures`, the first guarding the second** changes the **goal list**. Dafny checks the
`ensures` clauses in order, each with the ones above it known. So when an index is into a
function's result, whose length no `requires` gives, write the length fact as its own `ensures`
first. It is proved too, and automatic induction then has it for the shorter trace as well.
Placeholders: `s: seq<int>`, `ks: seq<Key>` with no `Erase`, `j` an index of `s`; `Text(s, ks)` is
the editor text after the keys `ks`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures j < \|Text(s, ks)\|` | ✗ index `ensures Text(s, ks)[j] == s[j]` · ✗ postcondition `ensures Text(s, ks)[j] == s[j]` |

### Induction on the last event

**R3 · induction on the last element** changes the **context**. A function that peels off the
last element (`Text` here, `Run` and `HeadSteps` in the exercise) unfolds one level by itself:
the probe. What is missing is the lemma's own statement for the shorter log `ks[..|ks| - 1]`, the
induction hypothesis, and that is a fact only after a call. Dafny makes that call by itself
(**automatic induction**), which is why `R2_keep` has an empty body. `R3_grow` switches it off
with `{:induction false}`, so the call is the step. Your lemma in the exercise needs no step:
automatic induction proves it. Placeholders: `s: seq<int>`, `ks: seq<Key>` with no `Erase`.

| Experiment | Verifier |
|---|---|
| probe `assert \|ks\| > 0 ==> \|Text(s, ks)\| == \|Text(s, ks[..\|ks\| - 1])\| + 1;` | ✓ known |
| off R3 `if \|ks\| > 0 { R3_grow(s, ks[..\|ks\| - 1]); }` | ✗ postcondition `ensures \|Text(s, ks)\| == \|s\| + \|ks\|` |

### Generalize, then call

**R4 · a general lemma, then a call of it** changes the **context**. Some true statements are not
inductive: the statement for the shorter input is about the wrong thing. `Fast(s, 0)` goes on as
`Fast(s[1..], s[0])` (the probe), a sum that does not start from 0, and `R4_fast` at `s[1..]`
says nothing about it. The fix is a more general lemma, here for every accumulator `acc`: its
induction hypothesis covers exactly the run the step produces, so its empty body verifies by
automatic induction. A call `R4_acc(s, 0);` then adds `R4_acc`'s `ensures` at those arguments to
the context, which is `R4_fast`'s `ensures`. In the exercise, look for the constant in
`BoundedWait`'s statement that the shorter run gets wrong. Placeholders: `s: seq<int>`; `Sum(s)` is the sum of `s`, and
`Fast(s, acc)` the same sum computed with an accumulator.

| Experiment | Verifier |
|---|---|
| probe `assert \|s\| > 0 ==> Fast(s, 0) == Fast(s[1..], s[0]);` | ✓ known |
| off R4 `R4_acc(s, 0);` | ✗ postcondition `ensures Fast(s, 0) == Sum(s)` |

### Worked combination

**W1 · R3 + R4:** a lift whose moves balance (as many `Up` as `Down`) is back at its floor. That
statement is not inductive: the shorter log of a balanced log is not balanced (the probe is
unknown, and in fact false), so the statement for it never applies. The general fact, the floor
after **any** log, `f + Ups(ms) - Downs(ms)`, is inductive. `W1_floor` proves it under
`{:induction false}` with its induction call (R3), and `W1_back` is one call of it (R4). Unlike
the exercise nothing is indexed, so the general lemma needs no bound and no length clause, and
it replaces a balance condition rather than a position.

| Experiment | Verifier |
|---|---|
| off W1 `if \|ms\| > 0 { W1_floor(f, ms[..\|ms\| - 1]); }` | ✗ postcondition `ensures Floor(f, ms) == f + Ups(ms) - Downs(ms)` |
| probe `assert \|ms\| > 0 ==> Ups(ms[..\|ms\| - 1]) == Downs(ms[..\|ms\| - 1]);` | ✗ unknown |
| off W1 `W1_floor(f, ms);` | ✗ postcondition `ensures Floor(f, ms) == f` |

## Traps

- **`BoundedWait` is not inductive.** Its empty body fails, and calling it on
  `ops[..|ops| - 1]` with `i - 1` (under `if |ops| > 0 && !ops[|ops| - 1].Arrive?`) fails the same
  way: that call is about `q[i - 1]` at the head, and says nothing about where `q[i]` is (R4).
- **The position needs a bound.** A helper with only `requires 0 <= i < |q|` gets "index out of
  range" at its position's index: nothing in its `requires` keeps that position `>= 0` (R1).
- **Length first.** A helper whose only `ensures` indexes into `Run(q, ops)` gets "index out of
  range" there: write the length fact as the `ensures` above it (R2). Without it, `BoundedWait`'s
  `|Run(q, ops)| > 0` fails as well.
- **`{:induction false}` on your helper** turns off the automatic induction call, and an empty
  body then fails at each `ensures`. Leave the attribute off, or write the call on
  `ops[..|ops| - 1]` yourself, under `if |ops| > 0` (R3).
- **No assert about `Apply1` is needed.** `(r[1..] + [r[0]])[k - 1] == r[k]` and
  `r[1..][k - 1] == r[k]` for `1 <= k < |r|` are known without a step, and Dafny unfolds `Run`
  and `HeadSteps` one level by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an index in a lemma's statement | a `requires` that bounds it | R1 |
| an index into a function's result in an `ensures` | `ensures k < \|F(x)\|` on the line above | R2 |
| the statement for the shorter trace | automatic (empty body); under `{:induction false}`: `if \|ops\| > 0 { L(.., ops[..\|ops\| - 1], ..); }` | R3 |
| a statement whose shorter case is about something else | prove a general lemma of your own, then call it | R4, W1 |
| use a lemma's `ensures` at given arguments | `L(x, y);` | R4 |
| facts about `s[1..] + [s[0]]`, `s[1..]`, `s + [x]` at an index | nothing: known by themselves | |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
