# M215 · Fence: SEND after READ sees the read data: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, `match` and update syntax
`d.(f := v)`, sequences, maps, `exists` and `forall`.
**New here:** a protocol as a state machine with per-request progress counters (`tx`, `done`),
a given inductive invariant for the frozen triple (`Init ==> Inv` is proved; you prove
`Inv && Next ==> Inv'` and `Inv ==> Safe`), induction on the upper end of an index range under
`{:induction false}`, naming the step label with `:|` and helping only one kind of step, a
forall statement, and a run written out as the witness of an `exists`.

**The domain in one paragraph.** On an InfiniBand RC (reliable connected) queue pair the
requester's NIC transmits the work requests (WRs) of its send queue strictly in post order, and
the responder executes them in that order. An RDMA READ is different from a WRITE or a SEND: the
data comes back in a response, and lands in the requester's local memory some time after the
READ was transmitted. A SEND gathers its payload from local memory when it is transmitted. So
"post a READ into buffer `b`, then a SEND of `b`" can transmit the SEND before the READ's data
has landed, and send the old contents of `b`; RC's request ordering does not prevent it. The
fence flag (`IBV_SEND_FENCE`) on a WR tells the NIC to hold it back until every earlier READ
(and atomic) has completed. The exercise models one QP staying in RTS (so the QP state machine
of M209 is not part of it: states RESET, INIT, RTR, RTS, ERR; the seven ModifyQP edges; PostSend
only in RTS, PostRecv in INIT, RTR or RTS), RDMA READ and SEND only, READ responses landing in
post order (`Complete` takes `sq[done]`), and no loss or duplication (RC retransmission hides
both). Not modeled: atomics, posts in ERR being flushed, memory windows, zero-length requests,
completion errors.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M215` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the part of a predicate that fails) | at that point the context does not imply the `ensures`; the last related location is the conjunct that is not known | a lemma call (the induction hypothesis, the stability lemma) or an `assert` that supplies the missing fact |
| a precondition for this call could not be proved (+ related location: the `requires`, then `NoReadInto`'s `forall`) | a lemma is called where its `requires` is not known | call it only in the case where it holds: test the step label |
| index out of range | an index such as `c.sq[s.tx]` is not known to be in bounds | do the access only in a case whose guard gives the bound (a Transmit step has `s.tx < \|c.sq\|`) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary bound variable | a lemma call at that variable inside the body |
| assertion might not hold (+ related location: `exists st :: NextStep(…)` or the `forall` of `IsTrace`) | a link `Next(…)` of the run is not known: the verifier never invents the step label | assert `NextStep(c, s, s', Label)` for that link first |

---

## Part 1 · `LastReadStable`

Statement: if no Read into local word `a` lies among `sq[lo..hi-1]` (`NoReadInto(sq, a, lo, hi)`),
then the last Read into `a` before `hi` is the last Read into `a` before `lo`:
`LastRead(sq, hi, a) == LastRead(sq, lo, a)`. `LastRead` recurses on the index: it looks at
position `i - 1`, then falls back to `LastRead(sq, i - 1, a)`. The lemma carries
`{:induction false}`, so Dafny does not prove it alone: you write the induction.

### Induction on the end of a range

**R1 · `{:induction false}` plus the recursive call `L(xs, lo, hi - 1);`** changes the
**context** (`L` is the lemma itself, here `R1_stable`). The call is the induction hypothesis:
`L`'s `ensures` for the shorter range `lo .. hi - 1`. The verifier unfolds `LastNeg(xs, hi)` one
level by itself (position `hi - 1` is not negative, so it falls back to `LastNeg(xs, hi - 1)`);
the call links that to `LastNeg(xs, lo)`. Without `{:induction false}` Dafny would assume the
hypothesis for you, and the lemma would verify with an empty body. Placeholders: the tape
`xs: seq<int>`, `LastNeg(xs, i)` (the last negative position before `i`, or `-1`),
`NonNeg(xs, lo, hi)` (no negative number in `lo .. hi - 1`), `lo hi: int`.

| Experiment | Verifier |
|---|---|
| probe `assert LastNeg(xs, hi) == LastNeg(xs, hi - 1);` | ✓ known |
| probe `assert LastNeg(xs, hi - 1) == LastNeg(xs, lo);` | ✗ unknown |
| off R1 `R1_stable(xs, lo, hi - 1);` | ✗ postcondition `ensures LastNeg(xs, hi) == LastNeg(xs, lo)` |

The two probes split the goal: the first link (one unfolding) is free, the second is the
induction hypothesis, which only the recursive call supplies.

## Part 2 · `InvStep`

Statement: `Inv(c, s)` and one `Next` step from `s` to `s'` give `Inv(c, s')`. `Inv` is given:
`lmem` holds `Val(c, done, a)` for every word `a` (the value of the last completed Read into `a`,
or the initial value), and every fenced payload `sent[i]` equals `Val(c, i, laddr)` at its own
index `i`. Most steps keep it with no help. The fenced SEND transmit does not: its payload is
`lmem[laddr]`, which `Inv` gives as `Val` at `done`, while `Inv'` needs `Val` at `tx`.

### Naming the step

**R2 · `st :| GNextStep(xs, g, g', st);`** changes the **context**. `Next` is an `exists` over
step labels. Naming the label lets the proof branch on *which* step was taken (`match st`, or
`if st == Label`) and use that step's guard and parameters (here `to`) in code, such as a lemma
call. In the guide `st` is declared first (as `Walk`) only so that the file still resolves with
the step commented out; usually you write `var st :| GNextStep(xs, g, g', st);`. Placeholders:
the reader state `GState(pos, mark)`, steps `Walk` (pass one number) and `Skip(to)` (jump to `to`
over nonnegative numbers).

| Experiment | Verifier |
|---|---|
| off R2 `st :\| GNextStep(xs, g, g', st);` | ✗ postcondition `ensures g'.pos == g.pos + 1 \|\| LastNeg(xs, g'.pos) == LastNeg(xs, g.pos)` |
| probe `assert NonNeg(xs, g.pos, to);` | ✓ known |

With the step off, `st` stays `Walk` whatever step was really taken, and the `Walk` case cannot
prove the `ensures`. The probe shows that inside `case Skip(to)` the Skip guard is known.

### Worked combination

**W1 · R2 + R1:** `GInv` (the mark is `LastNeg` at `pos`) is kept by every step. Name the step
(R2). A `Walk` keeps `GInv` with no help, since `LastNeg(xs, pos + 1)` unfolds one level by
itself. A `Skip` moves `pos` over nonnegative numbers only, so R1's lemma on `pos .. to` says
`LastNeg` did not change. The call is made only when `st.Skip?`: in the other case its
`requires` does not hold.

| Experiment | Verifier |
|---|---|
| off W1 `R1_stable(xs, g.pos, st.to);` | ✗ postcondition `ensures GInv(xs, g')` |

The exercise has the same shape: the fenced SEND transmit is the `Skip`. Its guard (no READ in
`done .. tx - 1`) gives `LastReadStable`'s `requires` (`NoReadInto`) on that range, for any word.

## Part 3 · `InvSafe`

Statement: `Inv(c, s)` gives `Safe(c, s)`: for every fenced SEND `i` in `sent` and every Read `j`
into the same word with no Read into that word in `j + 1 .. i - 1`, the payload is
`rmem[sq[j].raddr]`, the data READ `j` brought.

### Proving a forall one element at a time

**R3 · a forall statement `forall i | P(i) ensures Q(i) { L(i); }`** changes the **goal list**:
it proves `forall i :: P(i) ==> Q(i)` by proving `Q(i)` for one arbitrary `i` with `P(i)`
known. In its body you may call a lemma at that `i`, which an `ensures forall` alone never does.
Placeholders: the tape `xs`, the range `0 <= i <= |xs| && NonNeg(xs, 0, i)`.

| Experiment | Verifier |
|---|---|
| off R3 `R1_stable(xs, 0, i);` | ✗ forall postcondition `ensures LastNeg(xs, i) == -1` |

### Worked combination

**W2 · R3 + R1:** from `GInv` to "the mark is the last negative": for every negative position
`j` with no negative in `j + 1 .. pos - 1`, `mark == j`. One forall statement over `j`. In its
body `LastNeg(xs, j + 1) == j` holds by one unfolding, and R1 on `j + 1 .. pos` carries it up to
`pos`.

| Experiment | Verifier |
|---|---|
| probe `assert LastNeg(xs, j + 1) == j;` | ✓ known |
| off W2 `R1_stable(xs, j + 1, g.pos);` | ✗ forall postcondition `ensures g.mark == j` |

In the exercise the forall is over two variables (`forall i, j | … ensures …`), its range is
`Safe`'s left side of `==>`, and `Inv`'s sent clause turns `Val(c, i, laddr)` into the payload.

## Part 4 · `UnfencedSendsStale`

Statement: on the 2-WR queue `Unfenced()` (`Read(0, 0)`, then `Send(0, false)`; remote memory
`[7]`, initial local memory `[0]`) some run from `Init` ends with SEND 1 carrying `0`, the stale
initial value, instead of the read data `7`. Without the fence, `Transmit` may send the SEND
before the READ completes.

### A run as the witness

**R4 · `assert GNextStep(xs, g0, g1, Walk);`** changes the **context**. A run is a witness for an
`exists t :: GIsTrace(xs, t) && …` goal: write its states down, then prove each link
`GNext(xs, g0, g1)`. `GNext` is an `exists` over step labels, and the verifier never invents the
label: asserting `GNextStep` at the label that was taken supplies it. Then asserting `GIsTrace`
at the concrete list puts the term in for the outer `exists`. Placeholders: the tape `[3, -1]`,
states `g0 = GState(0, -1)`, `g1 = GState(1, -1)`, `g2 = GState(2, 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert GNext(xs, g0, g1);` | ✗ unknown |
| off R4 `assert GNextStep(xs, g0, g1, Walk);` | ✗ assertion `assert GIsTrace(xs, [g0, g1, g2]);` |
| off R4 `assert GNextStep(xs, g1, g2, Walk);` | ✗ assertion `assert GIsTrace(xs, [g0, g1, g2]);` |
| off R4 `assert GIsTrace(xs, [g0, g1, g2]);` | ✗ postcondition `ensures exists t: seq<GState> :: GIsTrace([3, -1], t) && t[\|t\| - 1].mark == 1` |

The probe is the point: `GNext` for two concrete states is not known until the label is named.

## Traps

- **`{:induction false}` on `LastReadStable`.** Without it Dafny proves the lemma by itself
  (automatic induction on `hi`), so the stub would already pass. With it, the induction
  hypothesis is the recursive call on `lo .. hi - 1`, which you write.
- **Call `LastReadStable` only for the fenced SEND transmit.** Its `requires` is "no Read into
  the word in `done .. tx - 1`", which only the fence guard gives. Called in every case: "a
  precondition for this call could not be proved" and "index out of range" at `c.sq[s.tx]`
  (a Complete step may have `tx == |sq|`).
- **Test the label, not the state.** `if s.tx < |c.sq| && c.sq[s.tx].Send? && c.sq[s.tx].fence`
  is also true for a Complete step taken while a fenced SEND waits at `tx`, and there the fence
  guard was never checked: the precondition error stays. `if st == Transmit && …` is the test.
- **Fence is about the requester's memory.** RC executes requests in order at the responder,
  but that orders nothing about when a READ's data lands at the requester relative to a later
  SEND gathering its payload. The model's `Complete` (READ data landing, in post order) is that
  missing order; the fence guard ties `Transmit` to it.
- **`Next` is an `exists` over labels.** In the witness, `assert Next(c, s0, s1);` fails ("assertion
  might not hold", related location `exists st :: NextStep(c, s, s', st)`). Assert `NextStep` at
  `Transmit` for each link.
- **Write the states in full.** `State(lmem, tx, done, sent)` in that field order; the witness run
  has two `Transmit` steps and no `Complete`, so `lmem` stays `[0]`, `done` stays `0`, and the
  last state's `sent` is `map[1 := 0]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the end of a range (under `{:induction false}`) | `if lo < hi { L(sq, a, lo, hi - 1); }` | R1 |
| name the step that `Next` says exists | `var st :\| NextStep(c, s, s', st);` | R2 |
| help only one kind of step | `if st == Transmit && c.sq[s.tx].Send? && … { L(…); }` | R2, W1 |
| a `forall` that needs a lemma per element | `forall i, j \| range ensures goal { L(…); }` | R3, W2 |
| `LastRead` one past a Read at `j` | nothing: `LastRead(sq, j + 1, a) == j` unfolds by itself | W2 |
| prove `Next(s0, s1)` for given states | `assert NextStep(c, s0, s1, Transmit);` | R4 |
| a run as the witness of `exists t :: IsTrace(c, t) && …` | `var s1 := State(…);` … then `assert IsTrace(c, [s0, s1, s2]);` | R4 |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
