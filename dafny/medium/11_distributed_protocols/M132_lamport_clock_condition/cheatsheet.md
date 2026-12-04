# M132 · Lamport clocks respect happens-before: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences, sets, `exists` and `forall`; a protocol as a ghost state machine with an
inductive invariant (M127); a `least predicate` and a `least lemma` that calls itself on the
premise of a rule (E072). **New here:** a ghost history (the event log) that the protocol's steps
append to; a least predicate whose rule premise sits under an `exists` (named with `:|`); moving a
fact about the history between a prefix and the longer log; and a `forall` statement with an
`ensures` that proves an invariant's `forall` conjunct case by case.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M132` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related locations `ensures HB(log, a, b)` and the chain-rule line of `HB`) | the path ends without a derivation of `HB(log, a, b)`; in a least lemma, usually a missing recursive call | call the lemma on the rule's premise (R2) |
| the same, reported at the `if` line | the path through the `if` branch ends without the `ensures` | the missing call inside that branch |
| a postcondition could not be proved (related locations `ensures Inv(s')`, the `ClockCondition` line of `Inv` and the `forall` line of `ClockCondition`) | the clock condition for `s'.log` has no proof | a `forall` statement over the pairs of `s'.log` (R3) |
| possible violation of postcondition of forall statement (at `0 <= a`, `a < b` or the `ts` comparison of its `ensures`) | for some case of the body, the `forall` statement's `ensures` is not proved | the `HBPast` call of that case |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists: the chain rule's middle point before the edge rule is ruled out | put the `:\|` inside `if !Edge(…) { … }` (R1) |
| a precondition for this call could not be proved (related location `requires HB(log', a, b)`) | the recursive call's argument has no derivation the verifier knows, often the call at `(…, a, b)` itself | call at the middle point you named, `(…, a, c)` |
| a precondition for this call could not be proved (related location `requires b < \|log\|`) | `HBPast` called at a pair whose end is not known to be old, often after a `:\|` that failed | the `:\|` inside the branch where the edge rule is ruled out |
| Verification out of resource (InvStep) | the solver gave up without an answer: in `InvStep`, usually a whole case of the `forall` body is missing (the new event), the `forall` statement has no `ensures`, or a call is at the wrong pair | compare the body with the SKELETON's three steps |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | the `forall` statement has more than one statement in its body and no `ensures` | add the `ensures` (R3) |

---

## Part 1 · `HBPast`

Statement: the state is `clock` (one `nat` per node, `WF` says three), `net` (every `Msg(ts,
sendEv)` ever sent) and `log`, a **ghost history**: each step appends one `Event(node, ts,
recvOf)`. A ghost history lets a property talk about the past (which event caused which) without
changing the protocol: `Send` reads `|s.log|` only to fill the ghost field `sendEv`, and `Receive`
copies `m.sendEv` into the log, but `clock` and `ts` never depend on the log. `Edge(log, a, b)` is
one step of happens-before: `a` before `b` in the log, and the same node, or `b` received `a`'s
message. `HB` closes `Edge` under chains, with two rules: an edge, or `HB(log, a, c)` for
**some** `c` followed by an edge from `c` to `b`. `log <= log'` says `log` is a prefix of `log'`:
`|log| <= |log'|` and the two agree below `|log|` (known with no step). `HBPast`: a happens-before
fact in the longer `log'` whose end `b` is an old index was already a fact of `log`. Every link of
its chain ends at or before `b`, so it uses only old events. It is a `least lemma` with
`{:induction false}`, so the induction on the derivation of `HB` is yours to write.

**R1 · `if !Base { var z :| Premise(z); … }`** changes the **context**. From a least predicate
the verifier knows only that one of its rules fired. Ruling out the first rule leaves the second.
Its premise is an `exists`, and `:|` names the middle point, with the premise known for it. Before
the split the same `:|` fails, because the first rule might be the one that fired. Placeholders:
the guide's `Chain(x, y)` (`y == x + 2`, or `Chain(x, z)` for some `z` with `y == z + 3`); the
lemma returns the middle point, `ensures y == x + 2 || (Chain(x, z) && y == z + 3)`, and `z`
starts at `0` only so that the file resolves with the step commented out.

| Experiment | Verifier |
|---|---|
| probe `var z0 :\| Chain(x, z0) && y == z0 + 3;` | ✗ unknown |
| probe `assert Chain(x, z) && y == z + 3;` | ✗ unknown |
| off R1 `z :\| Chain(x, z) && y == z + 3;` | ✗ postcondition `ensures y == x + 2 \|\| (Chain(x, z) && y == z + 3)` |

The first probe sits before the `if` and fails with "cannot establish the existence of LHS
values". The second sits in the branch before the `:|`, where `z` is still `0`.

**R2 · a recursive call at the named premise** in a `least lemma {:induction false}` changes the
**context**. It is the induction hypothesis for the shorter derivation (`Chain(x, z)` was derived
before `Chain(x, y)`), so the lemma's `ensures` at `(x, z)` becomes known. No `decreases` clause
is needed. `{:induction false}` turns off Dafny's own induction: without it the same statement
verifies with an empty body (`R2_auto` in the guide). Placeholders: `Chain`, `ensures x < y`.

| Experiment | Verifier |
|---|---|
| probe `assert x < z;` | ✗ unknown |
| off R2 `R2_up(x, z);` | ✗ postcondition `ensures x < y` |

The probe sits before the call: the fact about the middle point is exactly what the call adds.

### Worked combination

**W1 · R1 + R2 across a prefix.** `Path(h, i, j)` is a chain of one or more `Link`s (positions
`i < j`, at most two apart), and `h <= h'`. W1 goes the other way from `HBPast`: a path of the
short `h` is a path of the longer `h'`. The first rule is a single link, which `h'` has too.
Otherwise name the middle position `k` (R1); the call at `(h, h', i, k)` gives `Path(h', i, k)`
(R2), and the last link, also a link of `h'`, finishes the chain rule.

| Experiment | Verifier |
|---|---|
| probe `assert Path(h', i, k);` | ✗ unknown |
| off W1 `W1_grow(h, h', i, k);` | ✗ postcondition `ensures Path(h', i, j)` |

Without the call the error is reported at the `if` line, with the chain-rule line of `Path` as a
related location. `HBPast` gives the same error, at its `if` line, when its call is missing.

## Part 2 · `InvStep`

Statement: `Inv(s)` has four conjuncts: `WF`, every logged event's `ts` is at most its node's
current clock, every message names a logged event and carries that event's `ts`, and
`ClockCondition(s.log)`. `InvStep` proves that one step keeps all four. The first three follow
from the step with no help. The fourth is a `forall` over every pair of `s'.log`, and every step
appends exactly one event to the log, so a pair ends either at an old event (`HBPast`, then
`Inv(s)`) or at the new one. For the new one, the last edge `c → b` raises `ts` by the protocol's
own rules, which the verifier checks with no step: on one node, `log[c].ts <= clock[i] <
clock[i] + 1 <= Max(clock[i], m.ts) + 1`; for a receive, `c` is `m.sendEv`, so `log[c].ts ==
m.ts < Max(clock[i], m.ts) + 1`. That is why a Lamport clock takes the `Max` before adding 1.
`InitInv` and `InvSafe` are already proved (the empty log has no `HB` pair; `Safety` is part of
`Inv`).

**R3 · `forall x, y | R(x, y) ensures Q(x, y) { … }`** changes the **context**. The body proves
`Q(x, y)` for an arbitrary `x, y` in the range, and afterwards `forall x, y :: R(x, y) ==> Q(x,
y)` is known. When the body is one lemma call, Dafny takes that lemma's `ensures` as `Q`; when it
is anything more (an `if`, a `:|`), the statement's own `ensures` says what it proves. Without
that `ensures` Dafny warns ("the conclusion of the body of this forall statement will not be known
outside the forall statement") and concludes nothing. Placeholders: `Chain`, `ensures forall x,
y :: Chain(x, y) ==> x + 2 <= y`; the body splits on the rule that fired and calls `R2_up` at the
middle point.

| Experiment | Verifier |
|---|---|
| probe `assert forall x, y :: Chain(x, y) ==> x + 2 <= y;` | ✗ unknown |
| off R3 `ensures x + 2 <= y` | ✗ postcondition `ensures forall x, y :: Chain(x, y) ==> x + 2 <= y` |

The `off R3` experiment also prints the warning above, at the `forall` line.

### Worked combination

**W2 · R3 on W1: a case split inside the `forall` statement.** The pairs of `h + [v]` that are an
old path, or a link into the new last position `|h|`, are paths of `h + [v]`. The body splits on
the kind of pair: an old path needs W1 (with `h + [v]` for `h'`); a link into the new position is
a path by the first rule, with nothing to write. `InvStep` splits the same way on old and new, but
in the other direction (`HBPast`) and with one more case for a chain into the new event.

| Experiment | Verifier |
|---|---|
| probe `assert Path(h + [v], i, j);` | ✗ unknown |
| off W2 `W1_grow(h, h + [v], i, j);` | ✗ forall postcondition `ensures Path(h + [v], i, j)` |

The probe sits in the old-path branch before the call. A missing case of a `forall` statement's
body is reported on the statement's own `ensures` ("possible violation of postcondition of forall
statement"), not on the lemma's.

## Traps

- **`{:induction false}` is why the empty `HBPast` fails, and a helper without it skips the
  exercise.** Dafny proves `HBPast`'s statement by an induction of its own: a helper with the same
  `requires`/`ensures` and no attribute verifies with an empty body, whether it is a `least
  lemma` (induction on the derivation, `R2_auto` in the guide) or a plain `lemma` (induction on the
  `int` argument `b`). The same holds one level up: a helper that states the clock condition for
  one pair of `s'.log`, under `Inv(s) && Next(s, s')`, verifies with an empty body by induction on
  `b`, and one `forall` statement calling it then closes `InvStep`. All of that is correct Dafny,
  and the checker accepts it, but it lets Dafny find the induction for you. Write the split and
  the calls yourself.
- **Name the middle event inside the branch.** `var c :| HB(log', a, c) && Edge(log', c, b);`
  before the `if` (or in a plain `else`) fails with "cannot establish the existence of LHS
  values": the edge rule may be the one that fired, and then there is no such `c`.
- **Call the lemma on the premise, not on the goal.** `HBPast(log, log', a, b)` inside its own body
  gives "a precondition for this call could not be proved" twice, at `requires HB(log', a, b)`: the
  verifier knows no shorter derivation of `HB(log', a, b)`. Call it at `(…, a, c)`.
- **Out of resource is not an error message you can read.** In `InvStep`, leaving out the whole
  new-event case, leaving out the `forall` statement's `ensures`, or calling `HBPast` at `(a, b)`
  for the new event `b` each make the solver give up ("Verification out of resource (InvStep)")
  instead of pointing at a line. Check the body against the SKELETON's three steps.
- **The clock condition has no converse.** `log[a].ts < log[b].ts` does not imply `HB(log, a, b)`:
  two nodes that never exchange messages still get ordered timestamps. Lamport clocks order events
  consistently with happens-before; they do not detect it (vector clocks do).
- **Do not change `InitInv`, `InvSafe` or `Inv`.** They are frozen and already proved; the work is
  the two lemmas after them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. In a least lemma the usual missing fact is the induction hypothesis.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the rule that fired | `if !<first rule> { … }` around the second rule's case | R1 |
| name a rule's premise under an `exists` | `var c :\| P(a, c) && Q(c, b);` inside that branch | R1 |
| induction on a least predicate's derivation | `least lemma {:induction false} L(…)` calling `L` on the premise | R2 |
| move an `HB` fact between a prefix and the longer log | `L(log, log', a, c);` at the `c` you named | R2, W1 |
| an invariant's `forall` conjunct, case by case | `forall a, b \| R(a, b) ensures Q(a, b) { if … { … } else { … } }` | R3, W2 |
| a pair of the new log: old end, or the new event | `if b < \|s.log\| { … } else if !Edge(…) { var c :\| …; … }` | R3, W2 |
| why the last edge into the new event rises | same node: `log[c].ts <= clock[i]`; receive: `log[c].ts == m.ts`; then `Max(clock[i], m.ts) + 1` | Part 2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
