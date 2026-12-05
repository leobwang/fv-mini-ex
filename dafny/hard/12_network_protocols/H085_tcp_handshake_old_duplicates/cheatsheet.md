# H085 · Handshake rejects old duplicate SYNs: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1, R2 and R3
are each a predicate and the lemma after it). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sets, `exists` and `forall`; a protocol as a ghost state machine (`Init`, one
predicate per step, `Next` as their disjunction, `IsTrace`) over a SetNetwork (E111, M138); the
three obligations of an inductive invariant (M138). **New here:** designing the inductive invariant
yourself, by strengthening it at each counterexample to induction; freshness bounds (every number
on the wire is at most a counter that only grows); a conjunct that holds only in some modes; and the
induction over the states of a trace.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H085` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `InvNext` (+ related location "this proposition could not be proved" at one conjunct of `Inv`) | some step, from a state your `Inv` allows, breaks that conjunct. The state may be one no run reaches: a counterexample to induction | find the step and the bad old state; add a conjunct that rules the state out (R1) |
| the same error, with three related locations inside one conjunct | Dafny splits a conclusion `A && B && C` and reports each part it could not prove | one missing fact usually explains all three |
| the same error in `InvSafe` (+ related location at a conjunct of `Safety`) | `Inv` is too weak to give that safety fact | a conjunct that implies it |
| Warning: Could not find a trigger for this quantifier | the `forall` has no term the verifier can match (here: arithmetic inside a constructor, `SynAck(y, s.c.iss + 1)`). The checker treats warnings as errors, and the quantifier is never used | quantify over the message: `forall m :: m in s.net && m.SynAck? && m.ack == … ==> …` |
| a precondition for this call could not be proved (+ related location at a conjunct of `Inv`) | a lemma that requires `Inv` is called where `Inv` is not known, such as `InvNext` before the induction hypothesis | call the lemma that gives it first (R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary index | a lemma call in the body (R5) |
| five errors, and more after fixing them | Dafny lists at most five errors per lemma | fix those, re-run, read the next ones |

---

## Part 1 · `Inv`

Statement: a state has the client `c`, the server `sv` (each a `Host(st, iss, irs)`: connection
state, its own initial sequence number ISN, and the peer's ISN as received) and `net`, the set of
every segment ever sent. `Inv` is yours: its body is `true` in the stub. `Safety` (the two ends
agree on one connection) holds on every run but is not inductive, so `Inv` is `Safety`'s two facts
plus the facts that make them inductive. With a good `Inv`, the milestones `InvInit`, `InvNext` and
`InvSafe` need no body: all the work is finding the conjuncts.

The protocol story behind them (RFC 9293 §3.5). An old duplicate `Syn(x)` from an abandoned
attempt reaches the server, which answers `SynAck(y, x + 1)`. The client, now trying with a newer
ISN, sees an acknowledgment that is not `c.iss + 1` and answers `Rst(x + 1)`. The server, which
expects exactly `irs + 1 = x + 1`, goes back to `Listen`. The server's own ISN may repeat, so
nothing on the server's side tells an old attempt from the current one: the client's ISN clock
does. Your conjuncts say why an RST can never hit the attempt the client accepts.

**R1 · a strengthening conjunct** changes the **context** and the **goal** of the step lemma. The
lemma may assume the conjunct of the old state (context), and must prove it again of the new state
(goal). A property that holds on every run can still fail the step lemma: from a state the
invariant allows but no run reaches, one step breaks it. That state is a counterexample to
induction, and the error's related location names the conjunct that broke. The fix is a fact about
the old state that rules the bad state out, written as a new conjunct. It must itself be kept by
every step, and may need a conjunct of its own: a chain. Placeholders: the guide's counters
`Tri(x, y, z)`, with steps `Grow` (z + 1), `PassZ` (y := z) and `PassY` (x := y); the wanted
property is `x >= 0`.

| Experiment | Verifier |
|---|---|
| off R1 `&& t.y >= 0` | ✗ postcondition `ensures TriInv(t')` · ✗ postcondition `ensures TriInv(r[k])` |
| off R1 `&& t.z >= 0` | ✗ postcondition `ensures TriInv(t')` · ✗ postcondition `ensures TriInv(r[k])` |
| probe `assert PassY(Tri(0, -1, 0), Tri(-1, -1, 0));` | ✓ known |

Each error's related location is the conjunct one link up the chain: without `y >= 0` it is
`x >= 0`, without `z >= 0` it is `y >= 0`. The second error is in `W1_at`, which relies on the same
invariant. The probe is the counterexample to induction: `Tri(0, -1, 0)` satisfies `x >= 0`, and
`PassY` breaks it. In the exercise, start from `Safety`'s two facts: `InvNext` then fails four times
(three related locations inside the first fact, one at the second), and each fix leads to the next.

**R2 · a freshness bound** changes the **context**: "every number in the set is at most the
counter" makes every number above the counter different from all of them, so a fresh number cannot
be mistaken for an old one, and nothing old equals `counter + 1`. The counter only grows and each
new number becomes the counter, so the bound is kept. Placeholders: the raffle drum
`Drum(top, used)`, where `Draw(n)` needs `n > top` and sets `top := n`.

| Experiment | Verifier |
|---|---|
| off R2 `&& (forall k :: k in d.used ==> k <= d.top)` | ✗ postcondition `ensures n !in d.used` |
| probe `assert n > d.top;` | ✓ known |

The verifier knows `n > d.top` (the probe) but nothing about `d.used` without the bound. In the
exercise the counter is the client's ISN, which `Connect` only raises, and the numbers on the wire
are SYN numbers, SynAck acknowledgments (one above a SYN number) and RST numbers (copied from a
SynAck's acknowledgment).

**R3 · a mode guard `mode ==> fact`** changes the **goal**: the fact must be proved only in that
mode. When a step that runs only outside the mode breaks the fact, state the fact under the guard.
Leaving the mode is then free, and entering it must re-establish the fact, which usually needs a
weaker unguarded fact. Placeholders: the padlock `Lock(gen, armed, keys)`; `Arm(n)` (only while
disarmed, `n > gen`), `Disarm`, and `Slip`, which only while disarmed adds a key for `gen + 1`.

| Experiment | Verifier |
|---|---|
| off R3 `&& (forall k :: k in l.keys ==> k <= l.gen + 1)` | ✗ postcondition `forall k :: k in l.keys ==> k <= l.gen)` |
| off R3 `l.armed ==>` | ✗ postcondition `forall k :: k in l.keys ==> k <= l.gen)` |
| probe `assert Slip(Lock(3, false, {}), Lock(3, false, {4}));` | ✓ known |

Both errors land on the guarded fact, for different steps. Without the guard, `Slip` breaks it (the
probe: a key `4` above `gen = 3`). Without the weaker bound, `Arm` cannot re-establish it, since the
keys of a disarmed lock are unconstrained. In the exercise the mode is the client's state: a
`Closed` client answers any SynAck with an RST (`CliClosedRst`), including the one that answers its
own last SYN, so two of your conjuncts hold only while the client is not `Closed`.

## Part 2 · `TraceSafe`

Statement: for every trace `t` (`IsTrace(t)`: `Init` at `t[0]`, `Next` between neighbours), every
state is safe. `TraceSafe` is `{:induction false}`, so Dafny tries no induction of its own. The
milestone `InvAt` proves `Inv` at every index by induction, and `TraceSafe` turns that into
`Safety` at every index.

**R4 · a recursive lemma call on an index** changes the **context**: `R4_at(b, k - 1)` is the
induction hypothesis, the fact at `k - 1`, from which one more link (a `requires` at `k - 1`) gives
the fact at `k`. With `{:induction false}` the call is the whole proof. Placeholders: `b: seq<int>`
with `b[0] >= 0` and each element at most the next.

| Experiment | Verifier |
|---|---|
| probe `assert b[k - 1] <= b[k];` | ✓ known |
| off R4 `R4_at(b, k - 1);` | ✗ postcondition `ensures b[k] >= 0` |

The probe is the link from `k - 1` to `k`: known from the `requires`. What is missing without the
call is the fact at `k - 1` itself.

**R5 · `forall k | 0 <= k < |b| ensures F(k) { … }`** changes the **context**: its body proves
`F(k)` for an arbitrary `k` in range, and afterwards `forall k :: 0 <= k < |b| ==> F(k)` is known.
Placeholders: as R4.

| Experiment | Verifier |
|---|---|
| off R5 `R4_at(b, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|b\| ensures b[k] >= 0 {` |

### Worked combination

**W1 · R1 + R4 + R5:** every state of a run of the counters has `x >= 0`. `W1_at` is R4 over the
states of a run (`TriRun`): the induction hypothesis gives `TriInv(r[k - 1])`, and `TriRun` links
`r[k - 1]` to `r[k]` by `TriNext`. `W1_run` is R5.

| Experiment | Verifier |
|---|---|
| off W1 `W1_at(r, k - 1);` | ✗ postcondition `&& t.x >= 0` · ✗ postcondition `&& t.y >= 0` · ✗ postcondition `&& t.z >= 0` |
| probe `R1_strengthen(r[k - 1], r[k]);` | ✓ known |
| off W1 `W1_at(r, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|r\| ensures r[k].x >= 0 {` |

The call of the step lemma (the probe) verifies, but the file verifies without it too. That is
not because Dafny looks into `R1_strengthen`'s body: a call only ever adds the lemma's `ensures`.
Without the call, the verifier proves `TriInv(r[k])` from `TriInv(r[k - 1])` and
`TriNext(r[k - 1], r[k])` on its own, the same automatic proof that lets `R1_strengthen` verify
with an empty body. The same holds in the exercise with the solution's `Inv`: removing the
`InvNext` call from `InvAt`, or the `InvSafe` call from `TraceSafe`, changes nothing. Keep the
calls anyway: with an `Inv` whose step lemma needs a proof, the verifier cannot redo that proof on
its own, and the call is what brings the fact in.

## Traps

- **The protocol needs every one of its guards.** In a scratch copy of the solution, each of these
  breaks `InvNext` with errors at the conjuncts named (by their role number in the `Inv`
  SKELETON), and no invariant can repair it, because the protocol is then unsafe:
  - `CliAccept` without `m.ack == s.c.iss + 1`: the client accepts an answer to an old SYN; three
    errors inside role 1.
  - `SrvRst` without `m.sn == s.sv.irs + 1`: an RST left over from an earlier attempt resets the
    server even after the client has accepted the current connection, leaving the client
    Established and the server in `Listen`; two errors, at role 1 and role 6.
  - `CliReject` without `m.ack != s.c.iss + 1`: the client resets its own current attempt; one
    error, at role 5.
  - `Connect` without `x > s.c.iss`: a reused ISN makes old answers look current; four errors, at
    roles 3, 4, 5 and 6.
- **No arithmetic inside a constructor in a quantifier.** `forall y :: SynAck(y, s.c.iss + 1) in
  s.net ==> …` gets "Warning: Could not find a trigger for this quantifier", which the checker
  treats as an error, and the quantifier is never used (four more errors in `InvNext`). Quantify
  over the message and test its fields: `forall m :: m in s.net && m.SynAck? && m.ack == s.c.iss + 1 ==> …`.
- **`s.sv.st != Listen` is not "SynRcvd or Established".** Client and server share the type
  `TcpState`, so a server state that is not `Listen` could be `Closed` or `SynSent` as far as the
  verifier knows. Written that way in role 6, `InvNext` fails once, related location role 1.
  Say `s.sv.st in {SynRcvd, Established}`.
- **Strengthen, do not weaken.** When `InvNext` fails at a conjunct, the fix is almost never to
  drop it: `InvSafe` needs `Safety`'s facts. Add the fact about the old state that the failing step
  needs (R1).
- **`TraceSafe` is `{:induction false}`.** Without it Dafny would try an induction of its own; with
  it, the induction is yours (R4). The milestone `InvAt` carries it.
- **`seq` is a keyword**, so the sequence-number field is `sn`. `net` only grows: no step removes
  a segment, so an old duplicate can be received at any later time, any number of times.
- **The server's ISN may repeat on purpose.** Real servers pick ISNs from a clock, but the spec
  lets `y` be anything, so the proof cannot lean on server freshness: the RST rules carry it.
- **Five errors at a time.** Dafny reports at most five errors per lemma. After fixing them, the
  next ones appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. In `InvNext` the missing fact is usually a conjunct of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property that holds on every run but fails the step lemma | find the step and the old state that break it; add a conjunct that rules the state out | R1 |
| read which conjunct broke | the related location of the step lemma's error | R1 |
| check a counterexample to induction | `assert PassY(Tri(0, -1, 0), Tri(-1, -1, 0));` | R1 |
| new numbers differ from all old ones | `forall k :: k in d.used ==> k <= d.top`, with the counter only growing | R2 |
| a fact about every message of one kind | `forall m :: m in net && m.K? && (test on m's fields) ==> …`, never arithmetic inside a constructor | Traps |
| a fact that one step breaks outside some mode | `(l.armed ==> forall k :: k in l.keys ==> k <= l.gen)`, plus a weaker unguarded bound | R3 |
| the fact at index `k` from the fact at `k - 1` | `if k > 0 { R4_at(b, k - 1); }` in a `{:induction false}` lemma | R4 |
| a lemma's fact at every index | `forall k \| 0 <= k < \|b\| ensures b[k] >= 0 { R4_at(b, k); }` | R5 |
| an invariant at every state of a run | `W1_at(r, k)`: `if k > 0 { W1_at(r, k - 1); }`, plus the step lemma when it needs a proof | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
