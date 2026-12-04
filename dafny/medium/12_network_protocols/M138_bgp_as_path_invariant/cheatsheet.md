# M138 · AS-path loop detection keeps BGP routes simple: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sets, sequences, `forall`/`exists`. **New here:** a protocol as a state machine
(`Init`, one predicate per action, `Next`, `Safety`), the three obligations of an inductive
invariant, a set network, and strengthening an invariant with a fact about every message in flight.

**The domain in one paragraph.** BGP (RFC 4271) is the routing protocol between autonomous systems
(ASes): networks run independently, each with an AS number. An AS learns a route to a destination
from a neighbour's advertisement, which carries the AS_PATH: the ASes the route passes through,
nearest first. Before re-advertising, an AS puts its own number in front. RFC 4271 §9.1.2 says an AS
must ignore an advertisement whose AS_PATH already contains its own number: that would be a loop.
The exercise keeps only this rule, plus "prefer a shorter path", on a fixed 4-AS topology.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M138` checks that. To try a change to the
exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows does not give that `ensures` | in this exercise: a stronger `Inv` (the lemma bodies are frozen) |
| related location: this proposition could not be proved, pointing **inside** a predicate | Dafny unfolded the predicate in the `ensures` and names the conjunct that failed | read that conjunct: it is the fact your `Inv` does not supply |
| two errors on the same lemma | one per conjunct that failed (here `WF` and the `forall` of `Safety`) | each needs its own fact |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

For a predicate such as `Inv`, the error is reported at the **lemma** that uses it (`InvSafe`,
`InvNext`), not at `Inv` itself: the predicate is fine as a definition, it is just too weak.

---

## Part 1 · `Inv`

Statement: write the body of `ghost predicate Inv(s: State)`. Three frozen lemmas with empty bodies
must then verify: `InvInit` (`Init(s) ==> Inv(s)`), `InvNext` (`Inv(s)` and one `Next` step
`==> Inv(s')`) and `InvSafe` (`Inv(s) ==> Safety(s)`). Together they say `Safety` holds in every
reachable state: it holds at the start, and no step can break it. The placeholder `true` passes the
first two and fails `InvSafe`.

### The inductive invariant

**R1 · an inductive invariant `J`** changes the **goal list**: "Safety in every reachable state"
becomes three lemmas, each checked on its own. `J` holds initially (`R1_init`), one step keeps `J`
(`R1_step`), and `J` implies Safety (`R1_safe`). The step lemma knows `J(b)` and the step, and
nothing else about how `b` was reached (the failing probe), so `J` must state every fact a step
relies on. Safety is always one conjunct, or the third lemma fails. Placeholders: the guide's `Box`
machine (`x`, `net`), `Even(b)` as Safety.

| Experiment | Verifier |
|---|---|
| off R1 `&& Even(b)` | ✗ postcondition `ensures J(b')` · ✗ postcondition `ensures Even(b)` |
| probe `assert forall n :: n in b.net ==> n.v % 2 == 0;` | ✓ known |
| probe `assert BoxInit(b);` | ✗ unknown |

Without `Even(b)`, `R1_safe` fails (no Safety) and so does `R1_step`: `Post` sends `Note(b.x)`, and
the notes conjunct needs that note to be even. The first probe is in `R1_init`: a `forall` over an
empty set holds with no step, so a network conjunct costs nothing at `Init`.

### A fact about every message in flight

**R2 · `forall n :: n in b.net ==> P(n)`** changes the **context** of a receive step: the received
`n` is in `b.net`, so `P(n)` is known. Without it, `n` is an arbitrary note. A set network never
forgets a message, so this fact must hold for every message ever sent: each send must prove `P` of
the message it adds, from what the sender knows (here: `Even(b)` gives `P(Note(b.x))`).
Placeholders: `Take(b, b', n)`, `P(n) = n.v % 2 == 0`.

| Experiment | Verifier |
|---|---|
| off R2 `requires forall k :: k in b.net ==> k.v % 2 == 0` | ✗ postcondition `ensures Even(b')` |
| probe `assert n.v % 2 == 0;` | ✓ known |

The probe is known only because of the step: with the step off, the `ensures` fails for exactly
that reason.

### Loop detection keeps a sequence free of repeats

**R3 · `x !in t`** changes the **context** for a prepend: `Distinct([x] + t)` follows from
`Distinct(t)` and `x !in t` with no step, because Dafny knows `([x] + t)[0] == x` and
`([x] + t)[i + 1] == t[i]` by itself. Without `x !in t` it is false (`x == t[0]` repeats).
Placeholders: `x: int`, `t: seq<int>`, `Distinct(t)`: no element occurs twice.

| Experiment | Verifier |
|---|---|
| off R3 `requires x !in t` | ✗ postcondition `ensures Distinct([x] + t)` |
| probe `assert ([x] + t)[0] == x;` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** a relay over a set network. `Send` sends the node's trail; `Hop(k, t)`
receives any trail `t` ever sent and, when `k !in t` (the guard), keeps `[k] + t`. Safety: the trail
is `Distinct`. `Distinct(r.trail)` alone is not inductive: `Hop` copies a trail from the network.
`RelayInv` adds the network conjunct (R2), `Send` keeps it by Safety, and `Hop` keeps Safety by R3
with the guard as `x !in t`.

| Experiment | Verifier |
|---|---|
| off W1 `&& k !in t` | ✗ postcondition `ensures RelayInv(r')` |
| off W1 `&& (forall t :: t in r.sent ==> Distinct(t))` | ✗ postcondition `ensures RelayInv(r')` |

The exercise has the same two parts with more to say about each path: a `ValidPath` also starts at
its AS, ends at the origin, and follows links. The network conjunct must say which AS each path
starts at.

## Traps

- **`Inv := Safety` looks right and is not inductive.** It passes `InvInit` and `InvSafe` and fails
  `InvNext` at the `Recv` step: "a postcondition could not be proved on this return path", related
  location the `forall` line of `Safety`. `m` is any advertisement in `net`, and Safety speaks only
  of `best`.
- **The network conjunct must name the sender.** `forall m :: m in s.net ==> m.path != [] &&
  ValidPath(m.path[0], m.path)` gives the same single `InvNext` error: `Recv` checks
  `Adj(u, m.from)`, and nothing then links `m.from` to the first AS of `m.path`.
- **The loop-detection guard is load-bearing.** On a copy of the solution, delete the line
  `&& u !in m.path` from `Recv` and run `tools/check-file <copy>`: `InvNext` fails (one
  postcondition error). Without it, `u` can receive a path through itself and `[u] + m.path`
  repeats `u`. This is RFC 4271's reason for the rule. Deleting `&& Adj(u, m.from)` (a route over a
  missing link) or `&& s.best[u] != []` from `Announce` (an empty advertisement) breaks `InvNext`
  the same way.
- **The lemma bodies are frozen and empty.** You cannot add `assert`s or helper-lemma calls to
  `InvNext`: everything a step needs must follow from `Inv` by Dafny's own reasoning. Any inductive
  invariant that does is accepted; the shortest is two conjuncts.
- **`Inv` without `Safety`.** Keeping only `WF(s)` and the network conjunct fails `InvSafe` and also
  `InvNext`: `Announce` sends `best[u]`, and only Safety says that path is valid.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here, with what your `Inv` states.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| Safety in every reachable state | `Inv` with three lemmas: `Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safety` | R1 |
| Inv implies Safety | make `Safety(s)` a conjunct of `Inv` | R1 |
| a receive step needs a fact about the message | `&& (forall m :: m in s.net ==> P(m))` in `Inv` | R2 |
| a send keeps that conjunct | `P` of the sent message follows from the sender's state (Safety) | R2, W1 |
| prepending keeps a sequence repeat-free | `x !in t` (the guard) and `Distinct(t)` give `Distinct([x] + t)` | R3 |
| which conjunct failed | the "this proposition could not be proved" related location | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
