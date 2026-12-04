# M137 · Quorum reads see completed writes: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences, sets and maps, `exists` and `forall`, `:|`. From M127, E110 and M136: a
protocol as a ghost state machine (`Init`, named steps, `Next`) over a set network, the three
obligations of an inductive invariant (`InitInv`, `InvStep`, `InvSafe`), two majorities of three
sharing a node, and splitting off only the one step of `Next` that needs help (`if exists … {
var … :| …; … }` with no `else`; R3 recalls it). **New here:** ghost history (a recorded quorum
per completed write, and a read floor snapshot that makes real-time order explicit), a map lookup
under its guard, a lemma call whose out-parameter connects two quantified facts, and choosing
which recorded quorum to intersect with: the one fixed when the read started, not the newest.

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
related location, such as the `if` line of the branch whose path failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M137` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations "this proposition could not be proved" at the `&& Safety(s)` line of `Inv` and at the `forall` line of `Safety`) | the new result `(r, v)` of a `ReadDone` step is not known to be safe | the quorum-intersection call (R2, W1); in `InvStep`, the `ReadDoneStep` call (R3) |
| the same, reported at an `if` line | that branch's path ends without the `ensures` | the missing call in that branch |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | put the lookup under `if k in m { … }` (R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a step's parameters where the context does not say they exist, such as before the split on `Next` | split first: `if exists x :: StepA(…) { var x :\| StepA(…); … }` (R3) |

---

## Part 1 · `ReadDoneStep`

Statement: the replicated register is a ghost state machine with six kinds of step (the GOAL
lists them). Besides the real state (`wver`, `rep`, `net`) it keeps **ghost history** that only
the proof reads: `wq[k]`, the majority that acked write `k` when it completed; `maxDone`, the
highest completed write; `floor[r]`, the value of `maxDone` when read `r` started; and `results`.
`floor` is real-time order made explicit: "read `r` started after write `k` completed" becomes
`k <= floor[r]`, so Safety only has to say `v >= floor[r]`. `Inv` is frozen, one commented
conjunct per line. `ReadDoneStep` asks: from `Inv(s)` and one `ReadDone(s, s', r, q, v)` step,
prove `Inv(s')`. Only `results` changes, so the new pair `(r, v)` is the one fact to show, and
`v >= floor[r]` is a quorum argument: the floor's write quorum and the read quorum `q` share a
replica `n`; `n` acked the write, so its replies to read `r` carry at least `floor[r]` (the reply
conjunct of `Inv`); and `n`'s reply is at most `v` (`RepliedBy`).

**R1 · `if k in m { … m[k] … }`** changes the **context**: inside the branch `k in m` is known.
A map lookup `m[k]` is allowed only where the verifier knows `k in m`; anywhere else Dafny rejects
it with "element might not be in domain" (the probe). The case `k !in m`, after the `if`, needs
its own reason. In the exercise that case is a floor of `0`, where `v >= floor[r]` holds for any
`nat` `v`. Placeholders: `m: map<int, set<Day>>`, a key `k`, and an out-parameter `w` with
`ensures k in m ==> w == m[k]`.

| Experiment | Verifier |
|---|---|
| probe `w := m[k];` | ✗ unknown |
| off R1 `w := m[k];` | ✗ postcondition `ensures k in m ==> w == m[k]` |

The probe sits before the `if`: it fails with "element might not be in domain".

**R2 · `var d := CommonDay(w1, w2);`** (a lemma with an out-parameter) changes the **context**:
afterwards `d in w1 && d in w2` is known. The verifier never invents a member of both sets. With
`d` named, every fact of the form `forall x :: x in w1 ==> …` fires at `d`, so the facts about
`w1` and about `w2` meet there. Placeholders: `Day` (0 .. 6), `Most(w)` (more than half the
week), the given `CommonDay(w1, w2)` (two `Most` sets share a day), temperatures
`temp: seq<int>`; every day in `w1` is at least `lo`, every day in `w2` at most `hi`.

| Experiment | Verifier |
|---|---|
| probe `assert lo <= hi;` | ✗ unknown |
| off R2 `var d := CommonDay(w1, w2);` | ✗ postcondition `ensures lo <= hi` |
| probe `assert lo <= temp[d] <= hi;` | ✓ known |

The first probe is the empty body's situation: both `forall` facts are known, but neither has
a term to fire on.

### Worked combination

**W1 · R1 + R2:** `rec[t]` records, for some thresholds `t`, a `Most` week whose days all reached
`t`; `w` is a `Most` week whose days are all at most `hi`. Then every recorded threshold `k` is
at most `hi`. The lookup `rec[k]` goes under `if k in rec` (R1); there, the day the two weeks
share (R2) is both `>= k` and `<= hi`. This is the shape of `ReadDoneStep`, where the facts
about the shared replica go through one more `exists` (`RepliedBy`) that the verifier unpacks by
itself.

| Experiment | Verifier |
|---|---|
| probe `var d0 := CommonDay(w, rec[k]);` | ✗ unknown |
| off W1 `var d := CommonDay(w, rec[k]);` | ✗ postcondition `ensures k in rec ==> k <= hi` |

The probe is the call without its `if`: "element might not be in domain".

## Part 2 · `InvStep`

Statement: from `Inv(s)` and any `Next` step, prove `Inv(s')`. An empty body fails only on the
`ReadDone` steps: the verifier proves the other five kinds of step by itself (each changes the
state in a way every conjunct of `Inv` already covers). So one branch is enough.

**R3 · `if exists v: int :: Push(a, a', v) { var v: int :| Push(a, a', v); PushKeeps(a, a', v); }`**
(a recap of M127 and M136) changes the **goal list**: the `Push` steps become a goal of their own with the step's parameter
named, and a lemma call there adds its `ensures` (`Good(a')`). The steps that need no help
(`Clear`) need no branch: no `else`. A `:|` for the parameter before the `if` fails, because
`Step` is only a disjunction there. Placeholders: a running total `Acc(xs, total)`,
`Good(a)` (`total == Sum(xs)`), the steps `Push(a, a', v)` and `Clear(a, a')`, and the given
`PushKeeps(a, a', v)` (a `Push` keeps `Good`; the verifier does not see that alone).

| Experiment | Verifier |
|---|---|
| probe `var v0: int :\| Push(a, a', v0);` | ✗ unknown |
| probe `assert Good(a');` | ✗ unknown |
| off R3 `PushKeeps(a, a', v);` | ✗ postcondition `if exists v: int :: Push(a, a', v) {` |

The first probe gives "cannot establish the existence of LHS values that satisfy the such-that
predicate". Without the call, the error is reported at the `if` line: the path through the
branch ends without `Good(a')`. In the exercise the branch is `ReadDone` with its three
parameters, and the call is `ReadDoneStep`.

## Traps

- **Empty bodies fail, though five of six steps are automatic.** Every error points at the
  `&& Safety(s)` line of `Inv`: the only thing the verifier cannot do alone is the new result of
  a `ReadDone` step.
- **Every `s.wq[k]` needs `k in s.wq` known.** A lookup in the ghost map outside a guard gives
  "element might not be in domain" at that line, even inside a lemma call's arguments. The guard
  can be `k in s.wq` itself, or any test from which a conjunct of `Inv` gives it.
- **Not every pair of majorities helps.** Two majorities always share a replica, but only the
  right pair says something about this read. The quorum of the current `maxDone`
  (`s.wq[s.maxDone]`) gives the empty-body error at the `if` line: a later write may have
  completed after the read's replicas replied, and `Inv` says nothing about those replies. Two
  copies of one quorum fail the same way.
- **Split before `:|`.** A `:|` that names the step's parameters as the first line of `InvStep`
  gives "cannot establish the existence of LHS values that satisfy the such-that predicate". Put
  it inside the `if exists` over that step (R3). Here an untyped `var … :|` also verifies: the
  types come from the step predicate.
- **One branch is enough.** Splitting `Next` into all six steps also verifies, but five branches
  stay empty.
- **Do not change `InitInv` or `InvSafe`.** They are frozen and already proved (`InvSafe` is the
  last conjunct of `Inv`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the usual missing fact is a replica in both quorums.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| look up `m[k]` safely | under `if k in m { … }`; the `k !in m` case needs its own reason | R1 |
| a member of two majorities | `var n := QuorumsIntersect(q1, q2);` | R2 |
| make two `forall x :: x in A ==> …` facts meet | name an `x` in both sets (a lemma's out-parameter); they fire at it | R2, W1 |
| a fact about the past (a write completed before a read began) | look it up in the ghost history recorded at that time, not in the newest state | W1 |
| prove `Inv && Next ==> Inv'` when one step needs help | `if exists x: T :: StepA(s, s', x) { var x: T :\| StepA(s, s', x); StepALemma(s, s', x); }`, no `else` | R3 |
| name a step's parameters | `:\|` only inside the branch whose condition is that step's `exists` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
