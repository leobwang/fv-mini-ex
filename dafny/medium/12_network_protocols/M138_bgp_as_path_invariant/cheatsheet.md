# M138 · AS-path loop detection keeps BGP routes simple: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive predicates, `if`, datatypes and
datatype update `d.(f := v)`, sets, sequences and slices `s[1..]`, `forall`/`exists`. **New here:**
a protocol as a state machine (`Init`, one predicate per action, `Next`, `Safety`) over a set
network, the three obligations of an inductive invariant, induction along a sequence by a recursive
lemma call, a `decreases` clause for a lemma, `{:induction false}`, and the `forall` statement.

**The domain in one paragraph.** BGP (RFC 4271) is the routing protocol between autonomous systems
(ASes): networks run independently, each with an AS number. An AS learns a route to a destination
from a neighbour's advertisement, which carries the AS_PATH: the ASes the route passes through,
nearest first. Before re-advertising, an AS puts its own number in front. RFC 4271 §9.1.2 says a
route whose AS_PATH contains an AS loop should be excluded from route selection; in practice an AS
drops an advertisement whose AS_PATH already contains its own number. That check is local: each AS
looks only at the path it receives. The exercise proves that these local checks make every chosen
path simple (no AS twice), on a fixed 4-AS topology, for any order of announcements and receives
and any route preference.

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M138` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call or step that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** a predicate | Dafny unfolded the predicate in the `ensures` and names the conjunct that failed | read that conjunct: it is the fact still missing |
| several postcondition errors on one lemma | one per conjunct that failed (for `ValidPath`: the end, `NoRepeat`, adjacency) | often one step (an induction call) supplies them all |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller in the default measure | a `decreases` clause with a measure that does shrink (R2) |
| decreases expression at index 0 must be bounded below by 0 | the measure's first component is an `int` that could go negative | the same `decreases` clause |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `InvSafe`

Statement: from `Inv(s)` prove `Safety(s)`: every chosen path `best[u]` is a `ValidPath(u, ·)`.
`Inv` is frozen, and `InvInit` and `InvNext` are already proved, so with `InvSafe` the three
obligations of an inductive invariant are complete: `Inv` holds initially, every step keeps it, and
it implies `Safety`, so `Safety` holds in every reachable state. `Inv` says each chosen path is a
`Route`: it was checked one hop at a time, as the protocol builds it. `ValidPath` speaks of the
whole path at once (`NoRepeat` compares every pair of positions). Getting from one to the other is
an induction along the path, done in a helper lemma, and then used at every AS.

### Induction along a sequence

**R1 · a recursive lemma call `R1_falls(p[1..]);`** changes the **context**: the lemma's own
`ensures` at the rest of the sequence, `Falls(p[1..])`, becomes known. That is the induction
hypothesis. With it and the step's own check (`p[0] > p[1]`), Dafny gets `Falls(p)` by itself.
`{:induction false}` on the lemma stops Dafny from finding the hypothesis on its own (automatic
induction), so the call is visibly the step. Placeholders: `p: seq<int>`; `Down(p)` checks one step
at a time (`p[0] > p[1]` and `Down(p[1..])`), `Falls(p)` says every element is above every later
one.

| Experiment | Verifier |
|---|---|
| probe `assert Falls(p[1..]);` | ✗ unknown |
| off R1 `R1_falls(p[1..]);` | ✗ postcondition `ensures Falls(p)` |

The probe sits just before the call: unfolding `Down(p)` gives `Down(p[1..])`, but not
`Falls(p[1..])`. Only the call does.

**R2 · `decreases |p|`** changes the **goal list**: every recursive call must make the measure
smaller, and this replaces the default measure. With no `decreases`, a lemma's measure is its
parameters in order: for `R2_call(x, p)` that is `(x, p)`, and `x` comes first. The call
`R2_call(p[1], p[1..])` passes `p[1]` for `x`, which need not be smaller (and, as an `int`, need not
stay at or above 0: the second error). `decreases |p|` says the sequence gets shorter, which it does.
The same measure decides which hypotheses automatic induction may assume (`R2_auto`, no
`{:induction false}` and an empty body): only those at smaller arguments. With the default
`(y, q)` it has none for `(q[1], q[1..])`. Placeholders: `x y: int`, `p q: seq<int>`; `Hops(x, p)`:
`p` starts at `x`, ends at 0, and moves by 1 each step.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|p\|` | ✗ termination `R2_call(p[1], p[1..]);` · ✗ termination `R2_call(p[1], p[1..]);` |
| off R2 `decreases \|q\|` | ✗ postcondition `ensures q[\|q\| - 1] == 0` |

In the exercise the first parameter is an `AS`, which lies in `0..3`, so only the first error
("cannot prove termination") appears.

### Using a lemma at every element

**R3 · `forall k | R(k) { L(k); }`** changes the **context**: it calls the lemma `L` at every `k`
with `R(k)`, all at once, and afterwards `forall k :: R(k) ==> (L's ensures at k)` is known. A
single call `L(k)` would need one particular `k`; a `forall` goal needs them all. Placeholders:
`t: seq<seq<int>>`, `R(k)` = `0 <= k < |t|`, `L` = `R1_falls`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < \|t\| ==> Falls(t[k]);` | ✗ unknown |
| off R3 `forall k \| 0 <= k < \|t\| { R1_falls(t[k]); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> Falls(t[k])` |

### Worked combination

**W1 · R1 + R2 + R3:** climbs. `Climb(x, p)` is built one step at a time: `[10]` at the top, or `x`
in front of a climb from `p[1]` with `x < p[1]`. `Rising(x, p)` is the global description: it
starts at `x`, ends at 10, and every element is below every later one. `W1_climb` proves
`Climb ==> Rising` by induction (R1) with the measure `|p|` (R2); `W1_team` uses it for every
member of a team at once (R3).

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|p\|` | ✗ termination `W1_climb(p[1], p[1..]);` · ✗ termination `W1_climb(p[1], p[1..]);` |
| off W1 `W1_climb(p[1], p[1..]);` | ✗ postcondition `&& p[\|p\| - 1] == 10` · ✗ postcondition `ensures Rising(x, p)` |
| off W1 `forall k \| 0 <= k < \|t.path\| { W1_climb(t.start[k], t.path[k]); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|t.path\| ==> Rising(t.start[k], t.path[k])` |

Without the recursive call, two conjuncts of `Rising` fail: the end and the order. Both are facts
about the whole path; the start `p[0] == x` comes from one unfolding of `Climb` and needs no
induction. The exercise is the same shape: a `Route` gives a `ValidPath`, and its no-repeat part
comes from each hop's check that the new AS is not in the rest of the path.

## Traps

- **The loop-detection guard is load-bearing.** Without `&& u !in m.path` in `Recv`, this trace
  reaches a loop: AS 0 announces `[0]`; AS 1 receives it and chooses `[1, 0]`, then announces it;
  AS 3 receives that and chooses `[3, 1, 0]`, then announces it; AS 1 receives that from its
  neighbour 3 and chooses `[1, 3, 1, 0]`, which repeats AS 1. So `Safety` is false, and on a copy of
  your finished solution without the guard `tools/check-file <copy>` reports `InvNext` failing
  (one postcondition error, related location the `Route` conjunct of `Inv` for `best`). This is
  RFC 4271's reason for the rule. Deleting `&& Adj(u, m.from)` from `Recv` (a route over a missing
  link) or `&& s.best[u] != []` from `Announce` (an empty advertisement) breaks `InvNext` the same
  way, each a real bug in the model.
- **The rule protects the origin too.** Every path in the network ends at AS 0, so AS 0 rejects every
  advertisement and keeps `[0]`. No separate rule for the origin is needed.
- **`decreases` on the helper.** The recursive call passes `p[1]` for `u`, so the default measure
  `(u, p)` fails ("cannot prove termination; try supplying a decreases clause" at the call). Write
  `decreases |p|` (R2).
- **Automatic induction can hide the step.** Without `{:induction false}`, once the measure is
  `|p|`, Dafny may find the recursive call itself and verify the helper with an empty body (as
  `R2_auto` does). That proof is fine, but it hides the induction. With `{:induction false}` the
  call is needed, and deleting it gives three postcondition errors, one per whole-path conjunct of
  `ValidPath`.
- **One call is not enough in `InvSafe`.** `Safety` speaks of every `u`, and a lemma call speaks of
  one. Use the `forall` statement (R3); calling the helper at a single `u` leaves the other ASes
  unproved.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: look for the missing fact (usually an induction call or a lemma use), not a bug in the
  statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a whole path from hop-by-hop checks | helper `lemma {:induction false} L(u, p) requires Route(u, p) ensures Valid(u, p)` | R1 |
| the induction step along a sequence | `if \|p\| > 1 { L(p[1], p[1..]); }` | R1 |
| termination when the first parameter does not shrink | `decreases \|p\|` | R2 |
| a lemma at every element | `forall u: T \| R(u) { L(u, f(u)); }` | R3 |
| Safety in every reachable state | `Inv` with `Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safety` | |
| which conjunct failed | the "this proposition could not be proved" related location | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
