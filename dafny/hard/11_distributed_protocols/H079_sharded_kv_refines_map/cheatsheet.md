# H079 · Sharded KV store refines a map: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R4 is the
predicate `DeskInv` and the lemma `R4_issue`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M127 (an inductive invariant and its obligations, witnesses for an `exists` goal,
naming a known `exists` with `:|`, splitting `Next` into its steps), M129 (refinement through an
abstraction function, a `:|` inside a function body, pinning lemmas), E108 (Inv at every state of
a behavior, by induction on the index), and Dafny basics: lemmas, datatypes, sequences, sets and
maps (`m[k := v]`, `m - {k}`). **New here:** an invariant you design yourself, found conjunct by
conjunct from the errors of the step lemmas; a **total** abstraction whose `:|` is guarded by
`if exists`, pinned by mentioning the witness; a **frame lemma** that compares the `:|` picks of
two states; and equality of two **map comprehensions**, proved key by key with a `forall`
statement.

**Words.** A **shard** is the part of the key space one host owns. A key's **owner** is the
host that has it in its map, or the **live** message that carries it (in `net`, not yet
received: `m.seqno >= recvd[m.dst][m.src]`). A **sequence number** (seqno) numbers the messages
of one directed pair `(src, dst)`; `sent[src][dst]` is the next seqno `src` hands out to `dst`,
`recvd[dst][src]` the next one `dst` accepts from `src`. Accepting only the next seqno gives
exactly-once, in-order delivery per pair over a network that loses, duplicates and reorders. A
**refinement** maps each concrete state through `Abs` to a spec state; every concrete step must
be a spec step with the same **label**, and an `Internal` step must leave `Abs` unchanged (a
**stutter**).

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H079` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at a conjunct of `Inv`) | the step (or `Init`) does not keep that conjunct | add the conjunct that the missing fact comes from, or fix the one that is false at `Init` (R4) |
| a postcondition could not be proved, with related location `ensures ValueOf(s, k) == s.hosts[h][k]` (a pinning lemma) | the verifier did not resolve the `:\|` in `ValueOf` | mention the witness (`assert At(s, h, k);`, R1) and make sure `Inv` has one owner per key |
| a postcondition could not be proved, with related location `ensures ValueOf(s', k) == ValueOf(s, k)` (the frame lemma, empty body) | its `requires` do not reach `ValueOf`'s `At(…)` terms: written with `At`'s body `k in s.hosts[h]`, they are never applied | write the host `requires` with `At` (and the message one with `Live`), the predicates `ValueOf`'s `exists` and `:\|` use (R2, `R2_unfolded`); also `Inv` at both states |
| possible violation of postcondition of forall statement | the body of the `forall` did not prove its `ensures` at some key | the pinning or frame lemma call for that case (R1, R2) |
| a precondition for this call could not be proved (related location a `requires` of your frame lemma) | at that key the two states do not have the same owners as far as the verifier can see | a missing `Inv` conjunct (usually one of the seqno facts), or the wrong case |
| index out of range (in a `requires` or in `Inv`) | `s.hosts[h]` or a counter is read where `WF(s)` is not known | `WF(s)` as the first conjunct of `Inv`, and in a `requires` before the index |
| element might not be in domain (at `s'.hosts[h][k]`, in a `requires`) | a map is read at a key the verifier does not know is in it: a guard `At(s, h, k)` says `k` is in `s.hosts[h]`, not in `s'.hosts[h]`, and an earlier `requires` is not applied for that | put both in the guard: `At(s, h, k) ==> At(s', h, k) && s'.hosts[h][k] == s.hosts[h][k]` |
| Verification out of resource | one proof does too much: often a missing per-key `forall`, a missing `InvStep` call, or all four steps of `InvStep` in one proof | a `forall` over the keys (R3), `Inv(s')` first, one lemma per step in `InvStep` |

---

## Part 1 · `Inv`, with the milestones `InitInv` and `InvStep`

Statement: three hosts each own a map from keys to values. `Delegate` moves a key into the
network as a `Shard` message, numbered with its pair's send counter; `Receive` accepts only the
next number of its pair, so a duplicate (an old number) is never accepted twice. `Inv` is yours.
The stub `true` makes `InitInv` and `InvStep` verify at once, and leaves `ValueOf`'s `:|`
unpinned. Design it from the errors: `InitInv` reports a conjunct that is false at `Init`,
`InvStep`'s step lemmas a conjunct that a step does not keep. With the right `Inv` both
milestones verify with (almost) empty bodies: the work is `Inv`.

**R4 · a conjunct that keeps another one inductive** changes the **goal list** of every step
lemma: the step must keep that conjunct too, and in return every step may assume it. In the
guide, distinct ticket numbers alone are not kept by `Issue`: nothing says `next` was not handed
out already. The bound "every issued number is less than `next`" makes the new number fresh.
Comment the bound out and the error points, with "this proposition could not be proved", at the
conjunct that is no longer kept. In the exercise, the same shape appears twice: a seqno bound
makes a new `Shard` differ from every old message, and the counter comparison keeps a new
`Shard` live. Placeholders: `Desk(issued, next)`, `Issue`, `DeskInv`.

| Experiment | Verifier |
|---|---|
| off R4 `&& (forall k :: 0 <= k < \|d.issued\| ==> d.issued[k] < d.next)` | ✗ postcondition `&& (forall k, k' :: 0 <= k < k' < \|d.issued\| ==> d.issued[k] != d.issued[k'])` |

In the exercise, write `Inv` one conjunct per line with a comment naming its role, as the
frozen invariants of M127 and M129 do: then each error names one line. Split `InvStep` as in
M127 and give `Delegate` and `Receive` their own lemmas: one proof for all four steps uses
nearly the whole resource limit (9.93M of 10M with the solution's `Inv`, so it may run out with
yours), and runs out at the solution limit.

## Part 2 · `ValueAtHost` (milestone)

Statement: from `Inv(s)` and `k in s.hosts[h]`, `ValueOf(s, k)` is `s.hosts[h][k]`. `ValueOf`
is total: it asks `exists h :: At(s, h, k)` and then picks such an `h` with `:|`. This lemma pins
that pick, as `AbsHolder` did in M129.

**R1 · `assert On(r, i, t);` before a function with `if exists i :: On(r, i, t) then var i :|
…`** changes the **context**. The verifier never invents a witness: it tries only terms already
in the proof. The `requires` mentions `t in r.pegs[i]`, not `On(r, i, t)`, so the `exists`
in the function's guard stays open. Mentioning `On` at the peg you have answers it; then the
`:|` picks some peg `i'` with `On(r, i', t)`, and `OnePeg` (at most one peg per tag) makes
`i' == i`. Without such a uniqueness fact the pick is a peg the tag hangs on, but not
necessarily yours. Placeholders: `Room(pegs)`, `On`, `OnePeg`, `PegOf` (like `ValueOf`).

| Experiment | Verifier |
|---|---|
| probe `assert PegOf(r, t) == i;` | ✗ unknown |
| off R1 `assert On(r, i, t);` | ✗ postcondition `ensures PegOf(r, t) == i` |
| probe `assert On(r, PegOf(r, t), t);` | ✓ known |
| probe `assert i == PegOf(r, t);` | ✗ unknown |

The last two probes are in `R1_anyPeg`, which has no `OnePeg`: the verifier knows the pick is
a peg tag `t` hangs on, but not which one.

## Part 3 · `StepRefines` (milestone)

Statement: from `Inv(s)` and `Next(s, s', l)`, `SpecNext(Abs(s), Abs(s'), l)`: a `Put` changes
`Abs` at one key, a `Get` reads the value `Abs` has, and `Delegate` and `Receive` leave `Abs`
unchanged. `Abs` is a map comprehension over `Keys`, so each equation `Abs(s') == …` is four
`ValueOf` equations, and each `ValueOf` is a `:|` pick in a different state.

**R2 · a frame lemma call `Same(r, r', t);`** changes the **context**: `PegOf(r', t) ==
PegOf(r, t)`. The two picks are made in two different states, and the verifier does not compare
them by itself. The frame lemma's `requires` list what pins both picks to one owner: uniqueness
in both states, and the same pegs hold `t` in both. The call makes the verifier prove those facts
here, for this `t`, and then gives the equation. Its own body is empty. In the exercise, write
`ValueFrame(s, s', k)` the same way: `Inv` at both states, the same hosts have `k` with the same
values, the same live messages carry `k`. Placeholders: `Same`, a room `r'` with tag 5 hung on
peg 0, `t != 5`.

**Phrasing.** Write the frame lemma's `requires` with the predicates the function's `exists`
and `:|` use: `Same` says `On(r', i, t) <==> On(r, i, t)`. In `R2_unfolded` the same fact is
written with `On`'s body, `i < |r'.pegs| && t in r'.pegs[i]`, and the empty body no longer proves
the equation: the verifier never applies that quantifier to `PegOf`'s `On(…)` terms. Restating
it with `On` (the step) fixes it. In the exercise: `At(s', h, k) <==> At(s, h, k)`, not
`k in s'.hosts[h] <==> k in s.hosts[h]` (with both host clauses unfolded, `ValueFrame`'s empty
body fails at its `ensures`). The value clause reads `s'.hosts[h][k]`, so its guard needs both
states: `At(s, h, k) ==> At(s', h, k) && s'.hosts[h][k] == s.hosts[h][k]`; with `At(s, h, k)`
alone the `requires` itself fails with "element might not be in domain".

| Experiment | Verifier |
|---|---|
| probe `assert PegOf(r', t) == PegOf(r, t);` | ✗ unknown |
| off R2 `Same(r, r', t);` | ✗ postcondition `ensures PegOf(r', t) == PegOf(r, t)` |
| off R2 `assert forall i: nat :: On(r', i, t) <==> On(r, i, t);` | ✗ postcondition `ensures PegOf(r', t) == PegOf(r, t)` |

**R3 · `forall t | t in Tags ensures F(t) { L(t); }`** changes the **context**: `F(t)` for
every `t` in `Tags`, each proved by a lemma call at that `t`. Two map comprehensions over the
same domain are equal when their values agree at every key, and once the `forall` is known the
verifier concludes the map equation by itself. Without the `forall` it has the equation and no
lemma at any key. Use `forall k: Key ensures …` in the exercise (every `Key` is in `Keys`), with
the right-hand map's value at `k` in the `ensures`: `Abs(s)[l.key := l.val][k]` for `Put`.
Placeholders: `Chart` (like `Abs`), the same `r'`.

| Experiment | Verifier |
|---|---|
| off R3 `forall t \| t in Tags ensures PegOf(r', t) == PegOf(r, t) { Same(r, r', t); }` | ✗ postcondition `ensures Chart(r') == Chart(r)` |

### Worked combination

**W1 · R1 + R2 + R3:** moving coat `c` from peg `i` to peg `j` changes the chart at `c` only:
`Chart(r') == Chart(r)[c := j]`. A `forall` over the tags (R3) with two cases: the moved tag,
pinned at its new peg by `R1_pin` (R1 as a lemma), and every other tag, which keeps its peg
(R2).

| Experiment | Verifier |
|---|---|
| off W1 `R1_pin(r', j, c);` | ✗ forall postcondition `forall t \| t in Tags ensures PegOf(r', t) == Chart(r)[c := j][t] {` |
| off W1 `Same(r, r', t);` | ✗ forall postcondition `forall t \| t in Tags ensures PegOf(r', t) == Chart(r)[c := j][t] {` |

The `Put` case of `StepRefines` is W1 with `ValueAtHost` for `R1_pin` and `ValueFrame` for
`Same`. In the `Delegate` case the moved key is pinned in `s` (before the step, a host has it);
in the `Receive` and `Put` cases, in `s'`. Its other owner, the live message, the verifier
resolves from `Inv` without a step. `Get` is one `ValueAtHost` call, at `s`. With the whole
solution in place, the `Delegate` call alone can be deleted and everything still verifies: the
step names `s.hosts[h][k]`, and that term is sometimes enough. It is not stable. Without the call,
removing `StepRefines`' `InvStep` call fails the `Delegate` forall instead of running out of
resource, and removing `Receive`'s `ValueAtHost` call fails the `Delegate` forall too. Keep the
call: it makes the case independent of the rest of the lemma.

## Part 4 · `Refinement`

Statement: along a behavior (`IsBehavior(b, ls)`), `Abs(b[0])` satisfies `SpecInit` and every
step `i` is `SpecNext(Abs(b[i]), Abs(b[i + 1]), ls[i])`. `Inv` appears nowhere in the frozen
statement, so any `Inv` you choose is sound: it must be carried along the behavior first. That
is E108's `InvAt` (induction on `i`), then a `forall` statement over the steps with `InvAt` and
`StepRefines` in its body. `SpecInit(Abs(b[0]))` needs no step: `Init`'s host maps are literals.
No new entry.

## Traps

- **Every conjunct is needed.** With the solution's lemmas, leaving out any one of the seven
  conjuncts (`WF` and the three seqno and three ownership facts) makes some lemma fail. The
  ownership facts make each `:|` in `ValueOf` a single choice; the seqno facts keep them true
  across `Delegate` and `Receive`.
- **`WF(s)` first, and before any index.** `Inv`'s other conjuncts and the milestones'
  `requires` read `s.hosts[h]` and the counters. With `Inv` = `true` nothing says such an index
  is in range: that is why `ValueAtHost` has `WF(s)` in its `requires`, before `s.hosts[h]`.
- **One lemma per step in `InvStep`.** A single proof for all four steps uses nearly all of the
  resource limit (9.93M of 10M with the solution's `Inv`): with an `Inv` ordered or phrased
  differently it may run out. `Put` and `Get` need nothing there.
  `StepRefines` can keep its four cases inline, but needs `Inv(s')` first: without the
  `InvStep` call it runs out of resources.
- **A missing `forall` shows up as "Verification out of resource"**, not as an error: the
  `Put` case without its `forall` statement runs out. A missing pinning or frame call inside the
  `forall` gives "possible violation of postcondition of forall statement" instead.
- **Type the `:|` variables** (`var h: Node, k: Key, dst: Node :| …`), and split `Next` with
  `if exists … { var … :| …; }` before naming a step's parameters (M127).
- **`ValueOf`'s `:|` is a choice, not "the" owner.** Even with `Inv`, `ValueOf(s', k) ==
  ValueOf(s, k)` is not automatic: the picks are made in two states. Call the frame lemma.
- **Frame lemma `requires` in `ValueOf`'s own words.** `At(s', h, k) <==> At(s, h, k)`, not
  `k in s'.hosts[h] <==> k in s.hosts[h]`: the unfolded form is true but never reaches
  `ValueOf`'s `At(…)` terms, and the empty body fails. Guard a map read at `s'` with `At` at
  `s'` too, or the `requires` fails with "element might not be in domain".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof
  with what it knows: here usually a missing witness term, a missing frame call or a missing
  conjunct of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing conjunct of `Inv` | read the related location of the step lemma's error | R4 |
| a new message is fresh | a bound: every seqno is below its pair's send counter | R4 |
| one owner per key | uniqueness conjuncts: host/host, live message/host, live/live | R1 |
| pin a `:\|` pick in `ValueOf` | `assert At(s, h, k);` (the witness term), with uniqueness in `Inv` | R1 |
| the same pick in two states | a frame lemma: same owners and values in its `requires`, empty body | R2 |
| frame lemma `requires` the verifier uses | written with `At`/`Live` (the predicates in `ValueOf`), not their bodies | R2 |
| read `s'.hosts[h][k]` in a `requires` | guard `At(s, h, k) ==> At(s', h, k) && s'.hosts[h][k] == …` | |
| two map comprehensions are equal | `forall k: Key ensures F(s', k) == G(k) { … }` | R3 |
| a step changes `Abs` at one key | `forall` over the keys: pin the moved key, frame the others | W1 |
| `Inv` along a behavior | `InvAt(b, ls, i)` by induction on `i` (E108) | |
| stay inside the resource limit | one lemma per step in `InvStep`; `InvStep` before `StepRefines`' cases | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
