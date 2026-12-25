# H076 · No false termination detection: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and nested sequence update `c[i := c[i][j := v]]`, `forall` statements.
From M127: a protocol as a ghost state machine (`Init`, named steps, `Next`), the three
obligations `InitInv`, `InvStep`, `InvSafe`, and splitting `Next` with
`if exists … { var … :| …; }`. From E107: a behavior (`IsBehavior`) and induction on an index of
it. **New here:** designing an inductive invariant yourself, a conservation invariant written as
a sum of explicit terms, a ghost rank that rules out cycles (the minimal-element argument),
instantiating a `forall` fact at a term, and one helper lemma per kind of step.

**Symbols.** Nodes are `0, 1, 2`; node `0` is the root. `active[i]`: node `i` is working.
`deficit[i]` (an `int`): work messages `i` sent that are not yet acknowledged. `parent[i]`: `-1`
when `i` is disengaged, otherwise the node whose work engaged `i`. A node is **engaged** when it
is the root or has a parent. `work[i][j]`, `ack[i][j]` (`nat`): work and ack messages in flight
from `i` to `j`. `rank[i]`, `nextRank` (ghost): the attach order; an attaching node gets
`nextRank`, which then grows by 1. `terminated`: the root has announced termination.
`WF(s)`: every per-node sequence has length 3 and every `parent[i]` is `-1` or a node.
`Safety(s)`: `terminated` implies every node is passive and every `work[i][j]` is `0`.

**The channel.** This problem counts messages instead of using the topic's set network. A send
adds 1 to a counter, a receive subtracts 1, so no message is lost or duplicated, and order does
not matter. Dijkstra-Scholten needs that. With the set network, an ack could be received twice,
so a node could reach deficit 0 while its own work is still in flight, detach, and let the root
announce too early.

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
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H076` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: one conjunct of your `Inv`) | in a step lemma: the step does not keep that conjunct from what `Inv` says before it | `Inv` lacks a fact the step relies on: find it and add a conjunct (W1). The conjunct named is the one that broke, not the one that is missing |
| the same at `RootAloneWhenIdle` (related location: its `ensures`) | the verifier did not rule out an engaged non-root when the root is idle | the no-cycle conjunct (d) (R1), and the accounting (b) at nodes `1` and `2` in the proof (R2) |
| the same at `InvSafe`, related location a length conjunct of `WF` | `Inv` does not include `WF` (the stub's `true`) | `WF(s)` as the first conjunct |
| Verification out of resource (InvStep) | all six kinds of step in one proof are too much for the solver | one helper lemma per kind of step, called in each branch |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not give its `ensures` for every value | put in the term a known `forall` needs (R2) |
| a precondition for this call could not be proved (+ related location: a conjunct of `Inv`) | at a call of `InvStep`, `Inv` of the earlier state is not known yet | the induction hypothesis first (`InvAt(b, k - 1)`) |
| index out of range / function precondition could not be proved, inside `Inv` | a conjunct indexes a sequence before `WF(s)` is known | put `WF(s)` first: `&&` is checked left to right |

---

## Part 1 · `Inv`

Statement: `Inv(s)` is the inductive invariant: it holds in `Init`, every `Next` step keeps it,
and it implies `Safety`. It is a hole (`true`) outside the spec, and its design is the problem.
Its roles, (a) to (f), are in the comment above it; the formulas are yours. Find each one by
asking, step by step, what the step needs that the conjuncts so far do not give. `Detach` and
`Announce` trust "deficit 0", so `Inv` must say exactly what a deficit equals in the current
state: a sum in which each part is written with one explicit summand per node (the shape of the
guide's `Col(g, b) == g[0][b] + g[1][b] + g[2][b]`, not a recursive sum), so that a step changes
one summand by one. And the parent pointers must form a tree hanging from the root, or two
non-roots could keep each other engaged while the root is idle.

### Ranks rule out cycles

**R1 · a ghost stamp that decreases along every pointer** changes the **context**. Following
pointers, the stamp goes down at each step, so the pointers cannot go round in a circle. With
three people the verifier does the minimal-element case analysis by itself: the member with the
least stamp can only point at the founder. In the exercise, the ranks are the stamps and the
parent pointers are the pointers; `RootAloneWhenIdle` is that argument. Placeholders: the guide's
`Club(sponsor, stamp, next)`, `In(c, x)` (`x` is the founder `0` or has a sponsor), and the
requires "sponsors are members" and "the founder sponsors nobody".

| Experiment | Verifier |
|---|---|
| off R1 `requires forall x: Who :: c.sponsor[x] != -1 ==> c.stamp[c.sponsor[x]] < c.stamp[x]` | ✗ postcondition `ensures forall x: Who :: x != 0 ==> c.sponsor[x] == -1` |
| probe `assert !(c.sponsor[1] == 2 && c.sponsor[2] == 1);` | ✓ known |

Without the stamps, `1` and `2` could sponsor each other. The probe is that cycle, ruled out.

## Part 2 · `InitInv`

Statement: `Init(s) ==> Inv(s)`. With the right `Inv` the body is empty: every count and deficit
is `0`, no node has a parent, only the root is engaged, every rank is `0` and `nextRank` is `1`. With
the stub's `true` it already verifies, so passing it says nothing until `Inv` is written.

## Part 3 · `InvStep`

Statement: from `Inv(s)` and `Next(s, s')`, prove `Inv(s')`. Split `Next` into its six kinds of
step as in M127 (`if exists i: Node, j: Node :: SendWork(s, s', i, j) { var i: Node, j: Node :|
SendWork(s, s', i, j); … } else if …`). In each branch, call a helper lemma for that kind of step,
with `requires Inv(s) && SendWork(s, s', i, j)` and `ensures Inv(s')`. All six cases in one proof
run out of resources; each helper is small. With the right `Inv`, most helpers need one assert
or none (the `Announce` one is Part 5's). A helper that fails names the conjunct of `Inv` the
step could not keep (W1).
`RecvWork` has two cases (attach, or ack at once): one helper per case keeps each well below the
limit. The attach helper keeps (d) only because the attaching node `i` has no children yet, and
that comes from (b) at `i`: `i` is disengaged, so its deficit is `0`, so every term of its sum is
`0`. `assert s.deficit[i] == 0;` puts that term in (R2). With the solution's `Inv` the empty body
happens to verify (on seeds 0 to 15); with (c) written `s.deficit[i] != 0 ==> Engaged(s, i)`, or
with (e) about every node, the empty body fails at (d) and the assert fixes it. The ack-at-once
helper still depends on the solver seed (see Traps): with an empty body it
verifies on the default seed and runs out of resource at seed 3. It turns one of `j`'s work
messages into an ack back to `j`, so an assert over `s` and `s'` that the message terms of `j`'s
accounting still add up to the same value puts those terms in (R2) and makes it robust.

### Instantiating a `forall` fact at a term

**R2 · `assert tot[b] <= 0;`** changes the **context**. A known `forall` (here the requires
`tot[b] == Col(g, b)`) is used only at terms already in the proof: the verifier does not try every
`b`. The goal `g[a][b] == 0` mentions no `tot[_]` and no `Col(_, _)`, so the `forall` is never
used. Asserting any fact that mentions `tot[b]` puts that term in, the `forall` fires at `b`, and
`Col(g, b) <= 0` with `nat` entries gives every entry of column `b`. Inside a `forall` statement
the assert runs once for each `a` and `b`. In the exercise, `Announce` must leave every
`work[i][j]` at `0`: the accounting conjunct is the known `forall`, and `deficit[i]` is the term.
Placeholders: a 3 x 3 table `g: seq<seq<nat>>`, `Col(g, b) == g[0][b] + g[1][b] + g[2][b]`,
`tot: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert g[a][b] == 0;` | ✗ unknown |
| off R2 `assert tot[b] <= 0;` | ✗ forall postcondition `ensures g[a][b] == 0` |

The probe sits before the step: there the goal is still out of reach.

### Worked combination

**W1 · R1 on a machine, one lemma per kind of step.** The club has two steps. `Join(p, q)`: a
non-member `p` joins with member `q` as sponsor and gets stamp `next`. `Leave(p)`: a member whom
nobody names as sponsor leaves. `ClubInv` keeps R1's facts, with one lemma per step. The stamp
order alone is not inductive: `Join` gives `p` the stamp `next`, and `q`'s stamp must be below
it. The last conjunct of `ClubInv`, "every member's stamp is below `next`", says so. Comment it
out: the `Join` lemma fails, and the related location is the conjunct `Join` could no longer keep
(the stamp order), not the missing one. That is how a failing step lemma reads in the exercise:
ask what the named conjunct needs from the state before the step.

| Experiment | Verifier |
|---|---|
| off W1 `&& (forall x: Who :: In(c, x) ==> c.stamp[x] < c.next)` | ✗ postcondition `&& (forall x: Who :: c.sponsor[x] != -1 ==> c.stamp[c.sponsor[x]] < c.stamp[x])` |
| probe `assert c.stamp[q] < c'.stamp[p];` | ✓ known |

The `Leave` lemma is unaffected: leaving never needs `next`. In the exercise, the attach case of
`RecvWork` is `Join`, and the rank conjunct needs the same kind of support.

## Part 4 · `InvSafe`

Statement: `Inv(s) ==> Safety(s)`. Empty body once `Inv` contains `WF` and, for a terminated
state, Safety's two facts. The stub's `true` fails here five times, with related locations the
length conjuncts of `WF` for `parent`, `deficit`, `rank`, `work` and `ack` (the one for `active`
is not reported separately).

## Part 5 · `RootAloneWhenIdle`

Statement: if the root is passive with deficit `0`, no non-root has a parent. This is R1 on the
parent pointers: an engaged non-root of least rank would have the root as its parent. Why can
the root then not have deficit `0`? Your (b) must say. Dafny does the case analysis by itself.
With the solution's `Inv` the empty body verifies on the default solver seed, but at seed 2 (and
on 7 of seeds 0 to 15) it fails with a postcondition error at its `ensures`. To make it robust,
use (b) at nodes `1` and `2`: `assert s.deficit[1] >= 0 && s.deficit[2] >= 0;` puts those terms
in (R2). Its `requires` lists `WF(s)` separately so that it is well-formed even with the stub's
`Inv`.

The `Announce` helper does not need this lemma: for 3 nodes Dafny finds the argument there too.
Call it anyway. Then a missing (d) is reported once, at `RootAloneWhenIdle`'s `ensures`. Without
the call it also fails the `Announce` helper twice, at places that look unrelated (a conjunct of
(f) and the assert in the `forall` body).

## Part 6 · `InvAt`

Statement: `Inv` holds at every index `k` of a behavior. Induction on `k` as in E107: `k == 0`
by `InitInv(b[0])`; otherwise `InvAt(b, k - 1)`, then `InvStep(b[k - 1], b[k])`.

## Part 7 · `NoFalseTermination`

Statement: every state of every behavior is safe. A `forall` statement over `k` with
`ensures Safety(b[k])`, whose body calls `InvAt(b, k)` and `InvSafe(b[k])`, as in E107.

## Traps

- **Empty milestones pass with the stub.** With `Inv` still `true`, `InitInv`, `InvStep` and
  `InvAt` verify: any lemma about `true` does. They are not done until `Inv` is.
- **One lemma for six steps runs out of resources.** `InvStep` with an empty body, or with every
  case inline, gives "Verification out of resource (InvStep)". Call a helper lemma per step.
- **`RecvWork` is two steps in one.** Its two cases in one helper cost about 5M resource units:
  that passes the learner check (10M) but is the first proof to run out when `Inv` grows. One
  helper per case costs about a quarter of that.
- **The failing conjunct is not the missing one.** A step lemma reports the conjunct it could
  not keep. Without (e), the attach case fails at (d) (W1).
- **Write each sum with explicit terms.** A sum like `c[i][0] + c[i][1] + c[i][2]` is what lets
  the verifier see that a step at a symbolic `j` changes exactly one term. Then a fact about one
  entry needs the sum at that index in the proof (R2): in the `Announce` case, put
  `deficit[i]` in for each `i` (a `forall` statement over `i` and `j` with
  `assert s.deficit[i] == 0;`; a single `assert forall i: Node :: s.deficit[i] == 0;` also
  verifies here). Without it the `Announce` helper fails at the conjunct
  `forall i: Node, j: Node :: s.work[i][j] == 0` of `Inv`.
- **A proof can pass on one solver seed only.** `./check` uses the default seed. To test
  another seed, run the pinned binary by hand:
  `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 --boogie -randomSeed:3
  --boogie -randomizeVcIterations:1 <path to problem.dfy>`. With the solution's `Inv`, an empty
  ack-at-once helper runs out of resource at seed 3 and an empty `RootAloneWhenIdle` fails at
  seed 2. An assert that mentions the terms the proof needs (R2) fixes both, on all of seeds 0
  to 15.
- **`WF(s)` first in `Inv`.** Without it, every index in the body is out of range: "index out
  of range" and "function precondition could not be proved" in `Inv`, and `InvSafe` fails at
  `WF`.
- **`deficit` is an `int`.** `RecvAck` subtracts with no guard. The accounting conjunct shows it
  never goes below `0`: a sum of counts.
- **(b) needs a third term.** Work sent and acks in flight are not all a deficit counts: the
  attach case uses up one of `j`'s work messages and sends no ack until `i` detaches. Without a
  term for `i`'s children (the nodes `x` with `parent[x] == i`), four errors: the attach helper
  at (b) and at (d), the `Detach` helper at (b), and `RootAloneWhenIdle` at its `ensures`.
- **The attach case fails at (d): the attaching node may have children.** Whether the empty
  attach helper verifies depends on how (b), (c) and (e) are worded. If it fails at (d), the
  missing fact is "no node has `i` as its parent yet", which is (b) at `i`: put
  `assert s.deficit[i] == 0;` in it (R2). `Detach` leaves `rank[i]` as it was, so an (e) about
  every node, not only engaged ones, is still inductive; it is one of the wordings that need
  this assert.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Here the usual missing fact is a conjunct of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant you design | `ghost predicate Inv(s: State) { && WF(s) && (forall i: Node :: …) && … }`, one role per line | W1 |
| what a counter counts | `s.c[i] == P(s, i) + Q(s, i) + …`, each part written out per node, like the guide's `Col(g, b) == g[0][b] + g[1][b] + g[2][b]` | R2 |
| no cycles in a pointer structure | a ghost stamp that drops along every pointer, like the guide's `c.sponsor[x] != -1 ==> c.stamp[c.sponsor[x]] < c.stamp[x]` | R1 |
| a newcomer's stamp stays above its sponsor's | a bound on the members' stamps by the next stamp, like `ClubInv`'s last conjunct | W1 |
| keep each proof small | one helper lemma per kind of step, `requires Inv(s) && Step(s, s', …) ensures Inv(s')` | W1 |
| one goal per kind of step | `if exists i: Node, j: Node :: StepA(s, s', i, j) { var i: Node, j: Node :\| …; StepALemma(…); } else if …` | M127 |
| use a known `forall` at index `i` | mention its term: `assert s.deficit[i] == 0;` (inside a `forall` statement over `i`) | R2 |
| a proof that passes on one solver seed only | an assert that mentions the terms it needs; test with `--boogie -randomSeed:n --boogie -randomizeVcIterations:1` | R2 |
| read a failing step lemma | its related location is the conjunct the step could not keep | W1 |
| `Inv` at every index of a behavior | `InvAt(b, k)`: induction on `k` with `InitInv` and `InvStep` | E107 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
