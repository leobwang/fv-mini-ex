# M209 · QP state machine: no send without RTR then RTS: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and `match`, tuples (`p.0`,
`p.1`), sequences and slices `s[..k]`, `exists` and `forall`. **New here:** a state machine as a
fold over a trace, induction on prefix length with `{:induction false}`, naming an existential
witness with `:|`, supplying a witness with `assert`, and sequence extensionality on a prefix of a
prefix.

**The domain in one paragraph.** An RDMA queue pair (QP) is the send/receive endpoint of an InfiniBand
connection. The application moves it through states with `ibv_modify_qp`: RESET, INIT (set up),
RTR (ready to receive: the remote QP number and starting packet sequence number are known), RTS
(ready to send). ERR is entered on a fatal error. A send work request may be posted only in RTS; a
receive buffer may be posted in INIT, RTR or RTS, so that the peer's first SEND never finds an empty
receive queue. (Real verbs also accept posts in ERR and complete them with a flush error; the
exercise does not model that.) The exercise models only RC transport, these five states and these seven ModifyQP
edges: RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET, any->ERR.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M209` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and inside `Inv` the `exists` line) | on this path the verifier has no witness for that `exists` | name the old witness (R3) and assert the predicate at `n` (R4), or assert it at the new witness |
| Related location: this proposition could not be proved | points into the body of a predicate (`OpenSince`, `Connected`, `NoTeardown`) at the conjunct that does not hold | the fact that conjunct needs: usually the R1 step, or the induction hypothesis |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (R1, R2) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var j :\| P(j);` where `exists j :: P(j)` is not known. Dafny may append "Note, no trigger was found for the such-that predicate, which may be the reason the proof failed": with `RtrLive(trace, j, n - 1)` that note comes from the `n - 1` and can be ignored; the `exists` is simply not known | the call that gives it: the induction hypothesis (R2), or the matching clause of `Inv`; not a trigger |
| Warning: Could not find a trigger for this quantifier | an `exists`/`forall` whose only term mentioning the bound variable contains arithmetic, such as `P(t, k, n + 1)` | pass `n + 1` as its own parameter (R3), or state the fact at `n` and call it with `n - 1` |

---

## Part 1 · `InvHolds`

Statement: `Inv(trace, n)` holds for every prefix length `0 <= n <= |trace|`. `Inv` is given and
frozen. It has two clauses about the state `Run(trace[..n])` after the first `n` verbs. If it is
RTR, some earlier verb `j` was an accepted `Modify(Rtr)` that no accepted `Modify(Reset)` or
`Modify(Err)` has followed (`RtrLive`). If it is RTS, there are `j < m < n` with an accepted
`Modify(Rtr)` at `j`, an accepted `Modify(Rts)` at `m`, and no teardown after `j` (`Connected`).
`InvHolds` carries `{:induction false}`: the induction is yours to write.

### Unfolding the fold

**R1 · `assert t[..n][..n - 1] == t[..n - 1];`** changes the **context**. `Run` (like the guide's
`DRun`) peels off the last verb, so `Run(trace[..n])` is defined from
`Run(trace[..n][..|trace[..n]| - 1])`, which is `Run(trace[..n][..n - 1])` once the verifier
uses `|trace[..n]| == n`. The verifier does not see by itself that this prefix of a prefix is
`trace[..n - 1]`. The assert
makes it compare the two sequences element by element (extensionality). After it,
`Run(trace[..n])` unfolds to `Step(Run(trace[..n - 1]), trace[n - 1]).0`. The last element
`t[..n][n - 1] == t[n - 1]` is known without the step. Placeholders: `t: seq<Cmd>`, `0 < n <= |t|`.

| Experiment | Verifier |
|---|---|
| probe `assert t[..n][n - 1] == t[n - 1];` | ✓ known |
| off R1 `assert t[..n][..n - 1] == t[..n - 1];` | ✗ postcondition `ensures DRun(t[..n]) == DStep(DRun(t[..n - 1]), t[n - 1])` |

### Induction on the prefix length

**R2 · `{:induction false}` and the recursive call `L(t, n - 1);`** change the **context**. With
`{:induction false}` Dafny assumes nothing about smaller `n` by itself. The call is the induction
hypothesis: `L`'s `ensures` at `n - 1` becomes known. The call must meet `L`'s `requires` at
`n - 1` (so it goes inside `if n > 0`), and `n - 1 < n` gives termination with no `decreases`.
Placeholders: `t: seq<Cmd>`, `0 <= n <= |t|`, no `Push` among the first `n` commands.

| Experiment | Verifier |
|---|---|
| probe `assert DRun(t[..n - 1]) != Open;` | ✗ unknown |
| off R2 `R2_no_push_no_open(t, n - 1);` | ✗ postcondition `ensures DRun(t[..n]) != Open` |

The probe sits before the call: nothing is known about the shorter prefix until the call.

### Existential witnesses

**R3 · `k :| P(k);`** changes the **context**. From a known `exists k :: P(k)` it picks one such
`k` and names it. Afterwards `P(k)` is known, and nothing else about `k`. You need the name to say
anything about that witness at the new length. In the guide `k` is declared first (as `0`) only so
the file still resolves with the step off. In your proof write `var j :| RtrLive(trace, j, n - 1);`
or, for two witnesses at once, `var j, m :| …;`. Placeholders: `t`, `n < |t|`, `n1 == n + 1`, and
`t[n] != Pull`.

| Experiment | Verifier |
|---|---|
| off R3 `k :\| OpenSince(t, k, n);` | ✗ assertion `assert OpenSince(t, k, n1);` |
| probe `assert Opened(t, k);` | ✓ known |

**R4 · `assert P(w);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness. It tries only terms already in the proof, and `P(w)` for your `w` is not
one of them until you write it. Asserting the predicate at a concrete `w` puts the term in, and the
`exists` follows. The assert also proves `P(w)`. For a predicate with a `forall` inside (`OpenSince`,
`NoTeardown`), that includes the new position `n - 1`, which the verifier checks from what it knows
about the last step. Placeholders: `t`, `n < |t|`, `n1 == n + 1`, `t[n] == Push` on a shut door.

| Experiment | Verifier |
|---|---|
| probe `assert Opened(t, n);` | ✓ known |
| off R4 `assert OpenSince(t, n, n1);` | ✗ postcondition `ensures exists k :: OpenSince(t, k, n1)` |

### Worked combination

**W1 · R2 + R1 + R3 + R4:** "an open door was opened by some `Push` with no `Pull` since". The
induction on `n` (R2, here unmarked), then unfold `DRun` one command (R1), then split on the door
before the last command. Was it already open? Name the old witness (R3) and assert it at `n`. Was it
not? Then the last command opened the door, and it is the witness (R4). `InvHolds` has the same
shape twice, once per clause of `Inv`. Its RTS clause has one more case: the last verb moved RTR to
RTS, so the `j` comes from the *RTR* clause of the hypothesis and `n - 1` is `m`.

| Experiment | Verifier |
|---|---|
| off W1 `assert t[..n][..n - 1] == t[..n - 1];` | ✗ assertion `assert OpenSince(t, n - 1, n);` |
| off W1 `assert OpenSince(t, k, n);` | ✗ postcondition `ensures DRun(t[..n]) == Open ==> exists k :: OpenSince(t, k, n)` |
| probe `assert t[n - 1] == Push;` | ✓ known |
| off W1 `assert OpenSince(t, n - 1, n);` | ✗ postcondition `ensures DRun(t[..n]) == Open ==> exists k :: OpenSince(t, k, n)` |

Without the R1 step, the "already open" branch still verifies here (the hypothesis's witness extends
by itself), but the "just opened" branch does not: `Opened(t, n - 1)` needs `DRun(t[..n - 1])`
linked to `DRun(t[..n])`.

## Part 2 · `SendNeedsConnect`

Statement: if verb `i` is a `PostSend` and it was accepted, there are `j < m < i` with
`Connected(trace, j, m, i)`. `Accepted(trace, i)` is `Step(Run(trace[..i]), trace[i]).1`, and for a
`PostSend` that is `Run(trace[..i]) == Rts`. The verifier unfolds it by itself. So the RTS clause of
`Inv` at `i` is exactly the postcondition.

**W2 · using an inductive lemma at one position:** call it there, and its `ensures` becomes known
at that position. In the guide, a `Pull` that changed the door met an open door, so W1's implication
at `n` gives the witness.

| Experiment | Verifier |
|---|---|
| probe `assert DRun(t[..n]) == Open;` | ✓ known |
| off W2 `W1_open_since(t, n);` | ✗ postcondition `ensures exists k :: OpenSince(t, k, n)` |

## Traps

- **`{:induction false}` on `InvHolds`.** Dafny would otherwise try an induction of its own, which
  here does not help and hides where the hypothesis comes from. With the attribute, the only
  induction hypothesis is your call `InvHolds(trace, n - 1);` (R2).
- **RTS -> RTS is not a fresh connect.** A `Modify(Rts)` in RTS is accepted and changes nothing. In
  the "RTS now, RTS before" case keep the old `j` and `m`. Do not take `n - 1` as the new `m`: verb
  `n - 1` may just as well be a `PostSend`, a `PostRecv` or a rejected `Modify`, none of which is an
  accepted `Modify(Rts)`.
- **The witness `j` of the RTS case comes from the RTR clause.** When the last verb moved RTR to
  RTS, the hypothesis's RTS clause says nothing (the QP was not in RTS). Name `j` from the RTR
  clause instead.
- **`:|` needs the `exists` first.** Without the recursive call, `var j :| RtrLive(trace, j, n - 1);`
  fails with "cannot establish the existence of LHS values that satisfy the such-that predicate".
  The message goes on "Note, no trigger was found for the such-that predicate". Do not chase the
  trigger: add the call that makes the `exists` known (R2). With the call in place the same `:|`
  line verifies, `n - 1` and all.
- **No arithmetic inside an `exists`/`forall` you state yourself.** A helper of your own with
  `ensures exists j :: RtrLive(trace, j, n + 1)` gives "Could not find a trigger for this
  quantifier", a warning, and warnings fail the checker. State it at `n` and call it at `n - 1`,
  or pass `n + 1` as a parameter (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element fold on `trace[..n]` | `assert trace[..n][..n - 1] == trace[..n - 1];` | R1 |
| induction on a prefix length | `if n > 0 { L(trace, n - 1); … }` in a `{:induction false}` lemma | R2 |
| name the witness of a known `exists` | `var j :\| P(j);` (two at once: `var j, m :\| P(j, m);`) | R3 |
| prove an `exists` goal | `assert P(w);` at the witness `w` | R4 |
| case split on the state before the last verb | `if Run(trace[..n - 1]) == Rtr { … } else { … }` | W1 |
| use an inductive lemma at one position | `L(trace, i);` | W2 |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
