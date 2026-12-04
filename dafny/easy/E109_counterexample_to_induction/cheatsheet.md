# E109 · Safety is not inductive: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `ensures`, `assert`, datatypes, sequences, `ghost predicate`,
`exists` and `forall`. **New here:** a protocol as a ghost state machine (State, Init, named steps,
Next) over a set network, the counterexample to induction (CTI), datatype literals as witnesses,
proving an `exists` goal by asserting it at concrete terms, and refuting a `forall` by mentioning
the entries that break it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E109` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma, the `exists` (or `!P`) in the `ensures` is not known: no witness was asserted | assert the `ensures`' body at your concrete values (R1) |
| assertion might not hold (+ related location: `exists x :: …` inside `Next` or `Step`) | the step relation hides an `exists` over its parameters, and no step with concrete parameters was asserted | `assert Accept(s, s', m);` with the right message (R1) |
| assertion might not hold, at `!Safety(s')` | the verifier did not find the two entries that break the `forall` | assert those entries (R2) |
| assertion might not hold, at `assert Accept(s, s', m);` (+ related location: a line of `Accept`, such as `WF(s)` or `s' == s.(…)`) | that conjunct of the step is false at your values: a sequence without 3 entries, an epoch not above `epoch[m.dst]`, or an `s'` that is not exactly the step's result | fix the values the related location names |

---

## Part 1 · `SafetyNotInductive`

Statement: the protocol is a **ghost state machine**. A `State` is a datatype: `held[i]` (node `i`
holds the lock), `epoch[i]` (the highest epoch node `i` has accepted) and `net: set<Msg>`, every
message ever sent. The **channel model** is the set: sending is `net + {m}`, receiving needs
`m in net` and never removes, so a message may be received never (loss), twice (duplication) or
in any order (reordering). `WF(s)` says each sequence has one entry per node (`N = 3`, and
`Node` is the subset type `0 <= i < 3`). `Init` gives the lock to node 0 with epoch 1 and an empty
network. Each step is a named `ghost predicate` with explicit parameters: `Release(s, s', i, j)`
(holder `i` lets go and sends `Grant(j, epoch[i] + 1)`) and `Accept(s, s', m)` (if
`m.epoch > epoch[m.dst]`, node `m.dst` takes the lock and records `m.epoch`). `Next(s, s')` is
"some step with some parameters leads from `s` to `s'`": an `exists` per step, joined by `||`.

A property `P` is **inductive** when `P(s) && Next(s, s') ==> P(s')` for **every** `s`, reachable
or not. `Safety` ("at most one holder") holds in every reachable state, yet it is not inductive. A
**counterexample to induction** (CTI) is a pair `s, s'` with `Safety(s)`, `Next(s, s')` and
`!Safety(s')`; the lemma asks for one. `s` need not be reachable from `Init`: finding a CTI is
how you learn which fact the invariant is missing. The epoch lock's medium problem then writes the
strengthened invariant.

### Naming a step: the witness for an `exists`

**R1 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it tries only terms already in the proof. Asserting `P` at a concrete
`t` proves `P(t)`, and the `exists` follows from it. Two goals in this problem are such an
`exists`: `Next(s, s')` (some step with some parameters) and the lemma's `ensures` itself (some
pair of states). The witness must fit exactly, and a datatype literal is compared field by field
(sequences element by element) with no step, so a literal `s'` equals the update a step
predicate writes with `s.(f := v)`. Placeholders: the guide's `Pool(next, used)`, `Grab(p, p', x)`
(hand out an id `x >= next`, move the counter to `x + 1`) and `Step(p, p') = exists x :: Grab(p, p', x)`.

| Experiment | Verifier |
|---|---|
| probe `assert Step(p, p');` | ✗ unknown |
| probe `assert Grab(p, p', 4);` | ✗ unknown |
| probe `assert p' == p.(next := 6, used := p.used + [5]);` | ✓ known |
| off R1 `assert Grab(p, p', 5);` | ✗ postcondition `ensures Step(Pool(0, [5]), Pool(6, [5, 5]))` |

The first probe is the point: `p` and `p'` are concrete, and still `Step(p, p')` is not known until
the step with `x = 5` is asserted. With `x = 4` the counter would be 5, not 6.

### Breaking a `forall`

**R2 · `assert t[a] == t[b];` (mentioning the terms that break a `forall`)** changes the
**context**. The negation of `forall i, j :: … ==> p.used[i] != p.used[j]` is an `exists` over the
pair `(i, j)`: a goal with a witness again. The verifier tries only index terms already in the
proof, so it does not find the pair `(0, 1)` by itself, even when the sequence is a literal.
Asserting the offending entries puts `p.used[0]` and `p.used[1]` into the proof, and the `forall`
fails there. In the exercise the `forall` is `Safety`'s, and the offending entries are the two
holders in `s'`. Placeholders: `Distinct(p)` (no id handed out twice), `p := Pool(6, [5, 5])`.

| Experiment | Verifier |
|---|---|
| probe `assert !Distinct(p);` | ✗ unknown |
| off R2 `assert p.used[0] == p.used[1];` | ✗ postcondition `ensures !Distinct(Pool(6, [5, 5]))` |

### Worked combination

**W1 · R1 + R2 + R1:** `Distinct` is not inductive for the allocator. The CTI is `p = Pool(0, [5])`
(counter 0, id 5 already used) and `p' = Pool(6, [5, 5])` (`Grab` hands out 5 again). No run from
`Init` reaches `p`, since every reachable pool has all used ids below `next`; `Distinct` alone does
not say so. Name the step (R1), show the repeated id (R2), then assert the whole `ensures` body at
`p, p'` (R1 again, for the outer `exists`).

| Experiment | Verifier |
|---|---|
| probe `assert Distinct(p);` | ✓ known |
| probe `assert Init(p);` | ✗ unknown |
| off W1 `assert Grab(p, p', 5);` | ✗ assertion `Step(p, p')` · ✗ assertion `!Distinct(p')` |
| off W1 `assert p'.used[0] == p'.used[1];` | ✗ assertion `!Distinct(p')` |
| off W1 `assert Distinct(p) && Step(p, p') && !Distinct(p');` | ✗ postcondition `ensures exists p, p' :: Distinct(p) && Step(p, p') && !Distinct(p')` |

The probes say that `p` is safe but not initial: a CTI state need not be reachable. Without the
`Grab` step, the last assert fails at `Step(p, p')` and also at `!Distinct(p')`: report the first
error first, since one missing fact can show up in several places. The exercise is W1 with the
lock server: a stray `Grant` in `s` plays the stale id, and `Accept` plays `Grab`.

## Traps

- **The witness need not be reachable.** A CTI shows that `Safety` is too weak to be proved by
  induction, not that the protocol is broken. Do not look for a real run: put into `s` whatever
  `Safety` allows.
- **`Release` cannot break `Safety`.** It only takes the lock away. The second holder comes from an
  `Accept`, so `net` in `s` must hold a `Grant` to a node other than the holder, with an epoch
  above that node's `epoch` entry.
- **The verifier never picks the witness.** Concrete `var s := State(…)` and `var s' := …` are not
  enough: assert the step with its parameters (R1), the two holders (R2), and the whole `ensures`
  body at `s, s'` (R1). Missing the first gives two errors on the last assert; fix it first.
- **Every sequence needs 3 entries.** `Safety` and every step include `WF`. With a 2-entry `held`,
  `assert Accept(s, s', m);` fails, and the related location is `WF`.
- **`s'` must be exactly the step's result.** `Accept` changes `held` and `epoch` at `m.dst` and
  keeps `net`. A literal `s'` that also drops the message from `net` is not an `Accept` step:
  `assert Accept(s, s', m);` fails, with the related location `s' == s.(…)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a concrete state | `var s := State([…], […], {…});`, one entry per node in each sequence | R1 |
| a step with its parameters | `ghost predicate Accept(s: State, s': State, m: Msg) { … && s' == s.(f := v) }` | R1 |
| Next: some step, some parameters | `(exists i: Node, j: Node :: Release(s, s', i, j)) \|\| (exists m: Msg :: Accept(s, s', m))` | R1 |
| prove `Next(s, s')` | `assert Accept(s, s', m);` at the concrete message | R1 |
| prove `exists x :: P(x)` | `assert P(t);` at a concrete `t` | R1 |
| prove `!(forall i, j :: …)` | assert the entries that break it: `assert t[a] && t[b];` at the two offending indices | R2 |
| a CTI | `exists s, s' :: Safety(s) && Next(s, s') && !Safety(s')` | W1 |
| inductive | `P(s) && Next(s, s') ==> P(s')` for every `s`, reachable or not | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
