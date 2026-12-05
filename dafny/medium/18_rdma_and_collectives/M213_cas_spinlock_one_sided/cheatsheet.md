# M213 · Spinlock from one-sided CAS: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, `match`, datatype update
`d.(f := v)`, sequences, `exists` and `forall`. **New here:** a protocol as a state machine
(`State`, `Init`, `Step`, `NextStep`, `Next`) with a given inductive invariant, naming the step
of a `Next` with `:|`, a field shared by every constructor, `forall` statements, and triggers:
mentioning an old instance of a `forall` fact, at the same index and at the acting client.

**The domain in one paragraph.** With one-sided RDMA a client changes a server's memory without
running code on the server: the server's NIC (the responder) executes each request. A spinlock
is one 8-byte word, 0 when free. To take it, client `c` posts a CMP_SWAP (compare 0, swap
`c + 1`); the NIC executes it atomically and sends back the word's original value, so the
client has the lock exactly when that value is 0. To release it, the holder posts an RDMA WRITE
of 0 and does not wait for it to complete. So the release can still be queued on the client's
QP (queue pair: the client's connection to the server and its request queue) when the same
client posts its next CMP_SWAP; RC (Reliable Connection) transport executes a QP's requests in
post order, so the WRITE goes first. The proof does not need that ordering for safety, though: while the WRITE
is queued the word still says `c + 1`, so no CMP_SWAP from anyone can succeed. That is the
**ownership token**: exactly one place says "`c` owns the lock" (`c` is Holding, `c`'s
successful CAS response is on its way back, or `c`'s release WRITE is still queued), and the
word says the same. The exercise models RC transport only, with every QP connected and in RTS
(ready to send) for the whole run (the QP states RESET, INIT, RTR, RTS, ERR and the seven
ModifyQP state-change edges of M209 are not exercised). Requests are not lost or duplicated (RC retransmission and duplicate
detection hide both, see M211) and execute in order inside a QP; QPs interleave arbitrarily.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M213` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and inside `Inv` or `Safe` the `forall` line) | the verifier did not prove that `forall` of the new state (or of `Safe`) | a `forall` statement for it (R1) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary client | mention the old facts it needs: at the same client (R2), and at the acting client (R4) |
| Related location: this proposition could not be proved | points into a predicate's body (`ClientOk`'s cases, `Owns`), at the part that does not hold | the mention of that predicate's old instance |
| result of operation might violate subset type constraint for 'Client' | an arithmetic result is computed in the subset type `Client` (`0 <= c < 3`), and `c + 1` may be 3. It happens with `var c := st.c;` followed by `c + 1` | write `st.c + 1`, or declare `var c: int := st.c;` |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement without `ensures` whose body is not a single lemma call: nothing is concluded (warnings fail the checker) | add `ensures` |

---

## Part 1 · `InvSafe`

Statement: from `Inv(s)`, at most one client is Holding: `Safe(s)` is `WF(s)` and
`forall c, d :: s.pc[c] == Holding && s.pc[d] == Holding ==> c == d`. `WF(s)` is a conjunct of
`Inv`. The rest is the token clause of `Inv`, `forall c :: Owns(s, c) <==> s.word == c + 1`, at
both clients: a Holding client owns the lock, so the word is `c + 1` and `d + 1` at once.

### Proving a forall

**R1 · `forall x | R(x) ensures Q(x) { … }`** changes the **goal**. To prove
`forall x :: R(x) ==> Q(x)`, the body proves `Q(x)` for an arbitrary `x` that satisfies the range
`R(x)` (after `|`); afterwards the whole `forall` is known. The body can add facts about that one
`x` (in the guide, R2's mention). Without the statement there is no `x` to name, and so nothing to
mention. Placeholders: the room `r` with `RInv(r)`, a move `Enter(x)` to `r'`, people `q`.

| Experiment | Verifier |
|---|---|
| probe `assert x != 0 ==> !Inside(r', 0);` | ✗ unknown |
| off R1 `forall q: Person \| q != x ensures !Inside(r', q) { assert Inside(r, q) <==> r.board == q + 1; }` | ✗ postcondition `ensures forall q: Person :: q != x ==> !Inside(r', q)` |

The probe sits before the statement: not even one instance of the goal is known yet.

### Firing a forall fact

**R2 · mentioning a term (`assert Inside(r, q) <==> r.board == q + 1;`)** changes the
**context**. A `forall` fact in the context (here the clause of `RInv(r)`; in the exercise the
two clauses of `Inv(s)`) has a **trigger**, a term pattern Dafny picks from its body: here
`Inside(r, _)`. The fact is used only at terms already in the proof that match it. A goal about
the new room mentions only `Inside(r', q)`; a goal about `s.pc` mentions no `Owns` at all. Any
assert that contains the old term `Inside(r, q)` puts it in, and the fact fires at `q`. Asserting
the old instance itself is the clearest way. Placeholders: as R1, with one person `q != x`.

| Experiment | Verifier |
|---|---|
| probe `assert !Inside(r, q);` | ✓ known |
| off R2 `assert Inside(r, q) <==> r.board == q + 1;` | ✗ postcondition `ensures !Inside(r', q)` |

The probe passes for the same reason: it contains `Inside(r, q)`, so it is a mention too, and it
would do as the step.

### Worked combination

**W1 · R1 + R2 over two people:** "at most one person is inside", stated with `r.at[p] == In`
rather than `Inside`. A `forall` statement over `p` and `q`, and in its body a mention of
`Inside` at both. That is `InvSafe`'s shape, with `s.pc[c] == Holding` for `r.at[p] == In` and
`Owns` for `Inside`.

| Experiment | Verifier |
|---|---|
| probe `assert r.board == p + 1;` | ✗ unknown |
| off W1 `assert Inside(r, p) && Inside(r, q);` | ✗ forall postcondition `ensures p == q` |

## Part 2 · `InvStep`

Statement: from `Inv(s)` and `Next(s, s')`, `Inv(s')`. `Next(s, s')` is
`exists st :: NextStep(s, s', st)`. `Inv(s')` is `WF(s')`, which the verifier gets by itself
from any step, and two `forall`s over clients: `ClientOk(s', d)` and the token clause at `s'`.
The verifier unfolds `NextStep`'s `match` and `ClientOk`'s `match` by itself; what it lacks is
the old instances of `Inv(s)`'s two `forall`s.

### Naming the step

**R3 · `var m :| RNextStep(r, r', m);`** changes the **context**. `RNext(r, r')` only says some
move leads from `r` to `r'`. The such-that statement picks one and names it; afterwards
`RNextStep(r, r', m)` is known, so its `match` unfolds at that `m`. Every `Move` constructor has
the field `p`, so `m.p` needs no case split and no guard (`m.Enter?`). In the guide `m` is
declared first (as `Enter(0)`) only so the file still resolves with the step off. In your proof
write `var st :| NextStep(s, s', st);`; `st.c` is then the acting client. Placeholders: rooms
`r`, `r'` with `RNext(r, r')`.

| Experiment | Verifier |
|---|---|
| off R3 `m :\| RNextStep(r, r', m);` | ✗ assertion `assert r'.at[m.p] != r.at[m.p];` |
| probe `assert 0 <= m.p < P;` | ✓ known |

### The acting client's instance

**R4 · mentioning the instance at the actor (`assert Inside(r, x) <==> r.board == x + 1;`)**
changes the **context**. `Leave(x)` resets the board. Whether another person `q` was inside
depends on what the board said before, and that is in the old instance at `x` (`x` was inside, so
the board was `x + 1`), not in the instance at `q`. A step that changes a shared field (the
board, the lock word) needs the actor's old instance as well as the one at `q`. In the exercise
the shared field is the word: `Exec` of a `WriteZero` sets it to 0, and only the old token clause
at `st.c` says it was `st.c + 1` before, so no one else owned the lock. Placeholders: `Leave(x)`
from `r` to `r'`, a person `q != x`.

| Experiment | Verifier |
|---|---|
| probe `assert r.board == x + 1;` | ✗ unknown |
| off R4 `assert Inside(r, x) <==> r.board == x + 1;` | ✗ postcondition `ensures !Inside(r', q)` |

The probe sits before the step and after the mention at `q`: the instance at `q` alone does not
give the old board.

### Worked combination

**W2 · R3 + R4 + R1 + R2:** every move keeps `RInv`. Name the move (R3), mention the actor's old
instance (R4), then one `forall` statement over `q` for the `forall` of `RInv(r')` (R1), whose
body mentions the old instance at `q` (R2). No case split on the move. `InvStep` has the same
shape, with two differences: the `forall` statement's `ensures` is the conjunction of both
clauses of `Inv` at `s'` and `d`, and its body mentions both old instances at `d`.

| Experiment | Verifier |
|---|---|
| off W2 `assert Inside(r, m.p) <==> r.board == m.p + 1;` | ✗ forall postcondition `ensures Inside(r', q) <==> r'.board == q + 1` |
| off W2 `assert Inside(r, q) <==> r.board == q + 1;` | ✗ forall postcondition `ensures Inside(r', q) <==> r'.board == q + 1` |

## Traps

- **`Safe` is not the invariant; it follows from it.** A Holding client could, from a state that
  satisfies only `Safe`, meet a second client whose successful CAS response is still in flight.
  The token clause rules that out, which is why `Inv` is given and `InvSafe` is a lemma.
- **The goal and the old facts talk about different states.** Every clause of `Inv(s')` is about
  `s'`; the facts you have are about `s`. Nothing connects them until you mention the old
  instance at the same client (R2). That is the whole body of the `forall` statement.
- **The actor's instance is easy to forget.** Without it only `Exec` fails (it is the only step
  that changes the word), and the error is a single "possible violation of postcondition of
  forall statement" at the `Owns` part of the `ensures`, which does not say which step broke.
- **`var c := st.c;` then `c + 1`** gives "result of operation might violate subset type
  constraint for 'Client'": `c` is a `Client`, and `c + 1` is computed as one (2 + 1 is not a
  `Client`). Write `st.c + 1`, or `var c: int := st.c;`.
- **Naming the step scales; listing the clients does not.** With `N == 3` you may skip the
  `:|` and mention the token clause at 0, 1 and 2 instead: it verifies, but only because the
  instance is small.
- **No case split needed.** A `match st` with the same `forall` statement in each of the four
  cases verifies too (and then only the `Exec` case needs the actor's mention), but the verifier
  unfolds `NextStep` by itself, so one `forall` statement covers all four steps.
- **The release is a plain WRITE.** The model lets the holder post the WRITE and move on, so it
  can be Trying again with `[WriteZero, Cas]` queued. Its CAS then fails if it runs while the
  WRITE has not (it would see its own `c + 1`); RC's order makes the WRITE run first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a `forall` goal | `forall x \| R(x) ensures Q(x) { … }` | R1 |
| fire a `forall` fact at `x` | `assert P(s, x) <==> …;` (any assert containing the old term `P(s, x)`) | R2 |
| name the step of a `Next` | `var st :\| NextStep(s, s', st);` | R3 |
| the acting party, with no case split | `st.c` (a field every constructor has) | R3 |
| a step that changes a shared field | mention the old instance at `st.c` too | R4 |
| keep a two-clause per-client invariant | one `forall d ensures A(s', d) && B(s', d) { assert A(s, d); assert B(s, d); }` | W2 |
| "at most one" from a token clause `forall x :: Tok(s, x) <==> s.f == x + 1` | `forall x, y \| … ensures x == y { assert Tok(s, x) && Tok(s, y); }` | W1 |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
