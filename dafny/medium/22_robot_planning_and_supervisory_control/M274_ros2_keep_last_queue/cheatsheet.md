# M274 · ROS 2 KEEP_LAST(depth) subscription queue: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, datatypes and
`match`, sequences, slices `s[1..]` and `x in s`. From M268: a system as a step function plus a
fold `Run` that peels off the last event, and induction on the events by a recursive call on the
prefix. **New here:** an inductive invariant `Inv` given in the spec, proved in three
obligations (one step, every run, the safety corollary); sequence extensionality on
concatenations cut in different places; facts written with `in` versus facts written with
indices, and the assert that joins them; an index map for a sequence with one element removed;
a membership-subset assert; and a quantified fact about `u + w` turned into one about `u`.

**The domain in one paragraph.** In ROS 2 every subscription has a quality-of-service (QoS)
profile. Its history policy KEEP_LAST(depth), written `rclcpp::KeepLast(depth)` in C++, keeps
at most depth messages waiting for the callback; when a new message arrives at a full queue, the
oldest waiting message is overwritten. That is what a robot controller wants from a command or
sensor topic: if it falls behind, it skips stale messages and acts on the newest. KEEP_ALL, the
other policy, keeps everything (up to resource limits). The safety claim here is what KEEP_LAST
does not break: the subscriber still sees messages in publish order and never one twice, however
many were dropped. The model is a named subset: one publisher, one subscription, messages
identified by their publish sequence numbers 0, 1, 2, …, events Pub and Take interleaved
arbitrarily, and the only loss is the overwrite. Which message the overwrite removes is fixed
by the frozen `Step` (the oldest), not stated as a separate property: in-order, at-most-once
delivery would hold just as well if a drop removed some other queued message, since removing
any element from a strictly increasing sequence leaves it strictly increasing. What the proved
statements say about KEEP_LAST itself is the depth bound `|q| <= d` in `Inv`. Not modelled: reliability (BEST_EFFORT network
loss), durability (TRANSIENT_LOCAL replay to late joiners), deadline and lifespan, several
publishers, and the DDS writer-side history. No definition here is word for word from an earlier
problem; the dynamics follow the topic's shape fixed by M268: a frozen step function
`Step(d, s, e)` and a fold `Run(d, evs)` that peels off the last event.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M274` checks that. To try a change to the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`), at the lemma's opening `{` | the body gives nothing that implies that `ensures` | the assert or lemma call that supplies it |
| the same error at a `case …=>` or at `if c {` | that path (that case, the path through the `if`, or with the error on the `if` keyword itself, the path that skips it) ends without the `ensures` | the step for that path |
| + related location: this proposition could not be proved (pointing into `Inv`'s or `Incr`'s body) | the `ensures` is a named predicate, and this is the part that failed. Each failing conjunct of `Inv` is its own error | the step for that conjunct |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a lemma call, its `requires` is not known; for an induction, often the recursive call that would supply it is missing | the call or assert that gives the `requires` |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `StepInv`

Statement: if `Inv(d, s)` holds, then `Inv(d, Step(d, s, e))` holds for both events. `Inv` has
three conjuncts: `|s.q| <= d` (the depth bound), `Incr(s.out + s.q)` (delivered, then queued, is
strictly increasing) and `forall x :: x in s.out + s.q ==> x < s.next` (every number is below the
next one to publish). The depth bound follows from `Step` by itself. The other two need a step
in each case: Take moves `q[0]` from the queue to the end of `out`; Pub appends `next`, and when
the queue is then over `d` drops `q[0]`, the element right after `out` in `out + q`.

### Same sequence, cut in another place

**R1 · `assert (u + [w[0]]) + w[1..] == u + w;`** changes the **context**. Moving the front of
`w` to the end of `u` gives the same sequence, cut in another place. The verifier knows the two
lengths agree (probe), but not that the sequences are equal, so `Desc` of the new shape is
unknown. The assert makes it compare them element by element (extensionality). Afterwards they
are one sequence, and every fact about `u + w` is a fact about the other. This is Take's case
in the exercise, with `out` for `u` and `q` for `w`. Placeholders: `u w: seq<int>`, `|w| > 0`,
`Desc(s)` (s strictly decreasing, the guide's stand-in for `Incr`).

| Experiment | Verifier |
|---|---|
| probe `assert \|(u + [w[0]]) + w[1..]\| == \|u + w\|;` | ✓ known |
| off R1 `assert (u + [w[0]]) + w[1..] == u + w;` | ✗ postcondition `ensures Desc((u + [w[0]]) + w[1..])` |

### Appending a new largest (or smallest) element

**R2 · `assert forall i :: 0 <= i < |s| ==> s[i] in s;`** changes the **context**. Two kinds of
fact meet here: the order (`Desc`, `Incr`) is written with indices, and the bound ("every x in s
is above v") with `in`. The verifier does not turn one into the other by itself: the probe, the
bound at every index, is unknown. The assert mentions `s[i] in s` for every index, which fires
the `in` bound at each `s[i]`. Then appending `v` at the end keeps the order. In the exercise,
`Inv`'s bound conjunct is the `in` fact, and `next` is the value appended. Placeholders:
`s: seq<int>`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < \|s\| ==> s[i] > v;` | ✗ unknown |
| off R2 `assert forall i :: 0 <= i < \|s\| ==> s[i] in s;` | ✗ postcondition `ensures Desc(s + [v])` |

### Dropping one element: order

**R3 · an index-mapping assert** changes the **context**. Removing `c` from `a + [c] + b` shifts
every element of `b` one place left: position `i` of `a + b` is position `i` of `a + [c] + b`
when `i < |a|`, and position `i + 1` otherwise. The verifier knows the length of `a + b` (probe)
but not this map. One `forall` assert, in index form, states it; afterwards every pair of
`a + b` is a pair of the longer sequence, and the order carries over. KEEP_LAST's drop is this
move, with the oldest queued message `q[0]` as the element removed right after `out`.
Placeholders: `a b: seq<int>`, `c: int`.

| Experiment | Verifier |
|---|---|
| probe `assert \|a + b\| == \|a + [c] + b\| - 1;` | ✓ known |
| off R3 `assert forall i :: 0 <= i < \|a\| + \|b\| ==> (a + b)[i] == (a + [c] + b)[if i < \|a\| then i else i + 1];` | ✗ postcondition `ensures Desc(a + b)` |

### Dropping one element: a bound

**R4 · `assert forall x :: x in a + b ==> x in a + [c] + b;`** changes the **context**: every
element of the shorter sequence is in the longer one. Then a bound on every element of the
longer sequence (written with `in`) carries over to the shorter one. The verifier does not find
this subset fact by itself. In the exercise it is the bound conjunct of `Inv` after a drop.
Placeholders: as R3, and a bound `lo: int`.

| Experiment | Verifier |
|---|---|
| off R4 `assert forall x :: x in a + b ==> x in a + [c] + b;` | ✗ postcondition `ensures forall x :: x in a + b ==> x > lo` |

### Worked combination: one step of an unbounded line

**W1 · R1 + R2:** the guide's ticket line hands out numbers counting *down* and never turns
anyone away. `Good(l)` says served-then-waiting is `Desc` and every ticket is above `low`.
`W1_step` proves one event keeps `Good`: `match ev`, then for Join an R1-style assert that
rewrites `served + (wait + [low])` as `(served + wait) + [low]` and a call of R2's lemma; for
Serve, R1's assert.

| Experiment | Verifier |
|---|---|
| off W1 `assert l.served + (l.wait + [l.low]) == (l.served + l.wait) + [l.low];` | ✗ postcondition `ensures Good(Act(l, ev))` · ✗ postcondition `ensures Good(Act(l, ev))` |
| off W1 `R2_append(l.served + l.wait, l.low);` | ✗ postcondition `ensures Good(Act(l, ev))` |
| off W1 `assert (l.served + [l.wait[0]]) + l.wait[1..] == l.served + l.wait;` | ✗ postcondition `ensures Good(Act(l, ev))` · ✗ postcondition `ensures Good(Act(l, ev))` |

The errors point at `case Join =>` or at `if |l.wait| > 0 {`, one per failing conjunct of `Good`.
StepInv is W1 with `Incr` for `Desc` and `<` for `>`, plus the drop: when the queue is over `d`,
`q[0]` leaves (R3 for `Incr`, R4 for the bound). Write the R3 map as a helper lemma about
`a + b` and `a + b[1..]`, the shape `Step` produces, with `b[0]` in the role of `c`.

## Part 2 · `RunInv`

Statement: `Inv(d, Run(d, evs))` for every event sequence. `{:induction false}` turns off
Dafny's automatic induction on it, so the induction hypothesis is known only where the body
calls `RunInv` on the shorter sequence.

### Induction on the events

**R5 · a recursive call on the prefix, `R5_low(evs[..|evs| - 1]);`** changes the **context**:
the lemma's own `ensures` for the events without the last one becomes known (the induction
hypothesis). `Hist(evs)` (like `Run(d, evs)`) peels off the last event, so it unfolds one event
by itself, and the hypothesis about the state before it gives the state after it. The probe, the
hypothesis before the call, is unknown. Placeholders: `evs: seq<Ev>`, `Hist(evs).low`.

| Experiment | Verifier |
|---|---|
| probe `assert Hist(evs[..\|evs\| - 1]).low <= 0;` | ✗ unknown |
| off R5 `R5_low(evs[..\|evs\| - 1]);` | ✗ postcondition `ensures Hist(evs).low <= 0` |

The one error points at `if |evs| > 0 {`. `low` steps down by itself (`Act` unfolds), so R5
needs only the recursive call. An invariant like `Good` or `Inv` is not kept by one event without
proof steps, so the induction also calls the one-step lemma (W2).

## Part 3 · `InOrderOnce`

Statement: `Incr(Run(d, evs).out)`: the numbers the subscriber took are strictly increasing, so
they come in publish order and none twice. `Inv` gives `Incr(out + q)`; what is left is the step
from a sequence to its front part.

### The front part of an ordered sequence

**R6 · `assert forall i :: 0 <= i < |u| ==> (u + w)[i] == u[i];`** changes the **context**.
`Desc(u + w)` is a fact about the elements of `u + w`, and the verifier uses it only at terms
`(u + w)[i]` that occur in the proof. Written with those terms, the order of two elements is known
(first probe); written with `u[0]` and `u[1]` it is not (second probe). The assert puts
`(u + w)[i] == u[i]` in for every index of `u`. Placeholders: `u w: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|u\| >= 2 ==> (u + w)[0] > (u + w)[1];` | ✓ known |
| probe `assert \|u\| >= 2 ==> u[0] > u[1];` | ✗ unknown |
| off R6 `assert forall i :: 0 <= i < \|u\| ==> (u + w)[i] == u[i];` | ✗ postcondition `ensures Desc(u)` |

### Worked combination: every run, then the corollary

**W2 · R5 + W1 + R6:** `W2_good` proves `Good(Hist(evs))` by R5's induction plus a call of
`W1_step` on the line before the last event. `W2_served` calls `W2_good(evs)`, then R6's lemma
on `served` and `wait`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_good(evs[..\|evs\| - 1]);` | ✗ precondition `requires Good(l)` · ✗ precondition `requires Good(l)` |
| off W2 `W1_step(Hist(evs[..\|evs\| - 1]), evs[\|evs\| - 1]);` | ✗ postcondition `ensures Good(Hist(evs))` · ✗ postcondition `ensures Good(Hist(evs))` |
| probe `assert Desc(Hist(evs).served);` | ✗ unknown |
| off W2 `W2_good(evs);` | ✗ precondition `requires Desc(u + w)` |
| off W2 `R6_front(Hist(evs).served, Hist(evs).wait);` | ✗ postcondition `ensures Desc(Hist(evs).served)` |

Without the recursive call the error moves to the `W1_step` call: its `requires Good(l)` is
not known, once per conjunct. RunInv is `W2_good` with StepInv; InOrderOnce is `W2_served` with
R6's assert written inline on `s.out` and `s.q`.

## Traps

- **`in` facts and index facts do not meet by themselves** (R2). `Inv`'s bound is written with
  `in`; `Incr` with indices. `assert forall i :: 0 <= i < |s| ==> (s + [v])[i] == s[i];` alone
  does not prove the append: the bound is never applied at `s[i]`. The `s[i] in s` assert does.
- **Write the membership subset over the whole concatenation** (R4).
  `assert forall x :: x in s.out + q[1..] ==> x in s.out + q;` works. The shorter
  `assert forall x :: x in q[1..] ==> x in q;` does not: the verifier still has to split the
  concatenation and does not.
- **Peel the end that `Run` peels.** The recursive call is on `evs[..|evs| - 1]`. A call on
  `evs[1..]` says nothing about `Run(d, evs)`.
- **`{:induction false}` on RunInv.** It turns off Dafny's automatic induction, so the
  recursive call is the visible induction step (R5). Helpers you write keep automatic induction
  unless you mark them.
- **Index form, not slices,** in the R3 and R6 asserts: `forall i :: 0 <= i < … ==> (…)[i] == …`.
  Written that way they talk about the same terms `s[i]` as the body of `Incr`, so the
  verifier can match them against it.
- **KEEP_LAST versus an unbounded queue.** W1 is the unbounded case: nothing is ever dropped,
  and R1 and R2 suffice. The drop of the oldest message, `q[0]`, is the only new move (R3, R4).
  `InOrderOnce` does not by itself show that the drop takes the oldest message; that is in
  `Step`.
- **Depth 0.** ROS 2 requires depth >= 1. The spec takes `d: nat`, and the proofs work for
  `d = 0` too (Pub then drops the message at once).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here that is usually a missing assert or lemma call for one path.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the same sequence cut in another place | `assert (u + [w[0]]) + w[1..] == u + w;` | R1 |
| append a value above everything (an `in` bound) to an ordered sequence | `assert forall i :: 0 <= i < \|s\| ==> s[i] in s;` in a helper lemma | R2 |
| rewrite `u + (w + [v])` | `assert u + (w + [v]) == (u + w) + [v];` | W1 |
| order after removing one element | `assert forall i :: 0 <= i < \|a\| + \|b\| ==> (a + b)[i] == (a + [c] + b)[if i < \|a\| then i else i + 1];` | R3 |
| a bound after removing elements | `assert forall x :: x in shorter ==> x in longer;` over the whole concatenations | R4 |
| induction on events for a fold that peels off the last one | `if \|evs\| > 0 { L(evs[..\|evs\| - 1]); Step lemma on Run(…prefix…) and the last event; }` | R5, W2 |
| order of a front part | `assert forall i :: 0 <= i < \|u\| ==> (u + w)[i] == u[i];` | R6 |
| case split on an event | `match e case Pub => … case Take => …` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
