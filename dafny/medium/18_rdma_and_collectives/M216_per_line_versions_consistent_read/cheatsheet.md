# M216 · Consistent one-sided READ with per-line versions: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, `match` and update syntax
`d.(f := v)`, sequences, `exists` and `forall`.
**New here:** a protocol as a state machine with step labels (`Step`, `NextStep`, `Next`), an
append-only ghost history, writing an inductive invariant yourself for the frozen triple
(`Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safe`, all with empty bodies), guarding an
index inside a predicate, and a trace that witnesses a bad run.

**The domain in one paragraph.** A one-sided RDMA READ lets a client copy bytes out of a remote
machine's memory without that machine's CPU taking part: the remote NIC (the responder) reads
the memory by DMA and sends the bytes back. The CPU that owns the object may be overwriting it
at the same time, and the NIC does not read the object's words in address order. FaRM (a
distributed store built on RDMA) found that a version number in a header and a copy in a footer
cannot detect a torn read for that reason, and put a version into every 64-byte cache line
instead, relying on each line being read and written as a unit. The exercise models InfiniBand
(IB) RC (Reliable Connection) transport only, with the queue pair (QP, a connection's pair of
send and receive queues) already in RTS, ready to send. QP states: RESET, INIT, RTR (ready to
receive), RTS, ERR; SQD/SQE (send-queue drain and send-queue error) are omitted. The seven edges
of ModifyQP (the call that changes a QP's state) are RESET->INIT, INIT->INIT, INIT->RTR,
RTR->RTS, RTS->RTS, any->RESET, any->ERR. PostSend (queueing a send-side request such as a READ)
is legal only in RTS, PostRecv (queueing a receive buffer) in INIT, RTR or RTS. None of this is
in the model: there is one READ inside one memory region, and no channel model (RC retries a
lost READ below this level). Memory windows, zero-length requests and
posts in ERR being flushed are not modeled. `hist` is ghost: the real system has no list of past
versions, it is there so that the theorem can say "equals some object the writer wrote". Its
newest entry may still be in progress: `Begin` appends it before any line is written.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M216` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the part of a predicate that fails) | at that point the context does not imply the `ensures`; the last related location is the part that is not known. In a frozen lemma with an empty body (`InvStep`, `InvSafe`) it points at your `Inv` line that is not kept, or at the part of `Safe` that does not follow | a stronger `Inv`: the conjunct that supplies the missing fact |
| index out of range | an index inside your `Inv` (`s.hist[…]`, `s.mem[j]`, `s.snap[j]`) is not known to be in bounds from what stands to its left | a guard first: an earlier conjunct, or an earlier part of the same conjunct |
| assertion might not hold (+ related location inside a step predicate) | the asserted step does not lead from the first state to the second; the related location is the part that differs | write the second state as that step really leaves it |

---

## Part 1 · `Inv`

Statement: write the body of the ghost predicate `Inv(s)`. The frozen lemmas `InitInv`
(`Init(s) ==> Inv(s)`), `InvStep` (`Inv(s) && Next(s, s') ==> Inv(s')`) and `InvSafe`
(`Inv(s) ==> Safe(s)`) have empty bodies, so your `Inv` alone must make all three verify.
`Safe` itself is not inductive. Two things decide whether `Inv` works: every index in it must be
guarded by what stands to its left (R1), and the fact `Safe` needs about the sampled lines must
come with the same fact about the memory lines they are copied from (R2).

### Guards before indices

**R1 · a guard before an index, inside a predicate body** changes the **goal list**. Every index
in a predicate body must be in range, and the verifier checks that where the index is written,
using only what stands to its left: earlier conjuncts, and the left side of `==>`. A stored
number that names an entry (`picks[k]` names a row; a line's `ver` names a hist entry) must be
shown in range before it is used as an index, and the entry must be shown long enough before it
is indexed again. Placeholders: `rows: seq<seq<int>>`, `picks: seq<nat>`.

| Experiment | Verifier |
|---|---|
| off R1 `&& picks[k] < \|rows\|` | ✗ index `&& \|rows[picks[k]]\| > 0` |
| off R1 `&& \|rows[picks[k]]\| > 0` | ✗ index `&& rows[picks[k]][0] > 0` |

In the exercise the same two guards appear: `ver < |s.hist|` before `s.hist[ver]`, and "every
hist entry has `L` values" before `s.hist[ver][j]`. The shapes `|s.mem| == L` and `|s.snap| == L`
come first, before any `s.mem[j]` or `s.snap[j]`.

### Strengthening the invariant

**R2 · strengthening an invariant** changes the **goal list** of the step lemma. A fact that is
true in every reachable state can still fail to be inductive: the step lemma assumes it of an
arbitrary state, not a reachable one. If a step copies a value from somewhere (`copy := src`),
the invariant must say the same thing about the source, or the copy can carry anything. With an
empty step lemma the error points at the conjunct that is not kept. Placeholders: the guide's
machine `GState(src, copy)` with steps `Bump(amt)` (even `amt`) and `Copy`.

| Experiment | Verifier |
|---|---|
| off R2 `&& s.src % 2 == 0` | ✗ postcondition `ensures R2_Inv(s')` |
| probe `assert s'.src % 2 == 0;` | ✓ known |

In the exercise, `Sample(j)` copies `s.mem[j]` into `s.snap[j]`. The clause about sampled lines
is what `InvSafe` needs; the clause about memory lines is what keeps it true across a `Sample`.
`Write(j)` keeps the memory clause because it writes the newest version together with that
version's value, and `Begin` keeps both because `hist` only grows: an old index still names the
same entry.

### Worked combination

**W1 · R1 + R2:** a notice board. `eds` is an append-only ghost list of edition texts, `posted`
is `Note(ed, text)`, `Publish(x)` appends and posts, and `Snap` appends the posted note to
`photos`. The invariant wanted is "every photo shows the text of the edition it names". `Snap`
keeps it only if the posted note is right too (R2), and `b.eds[b.posted.ed]` needs its guard
first (R1). The three lemmas `W1_init`, `W1_step` and `W1_use` have empty bodies, exactly like
`InitInv`, `InvStep` and `InvSafe`.

| Experiment | Verifier |
|---|---|
| off W1 `&& b.posted.ed < \|b.eds\|` | ✗ index `b.eds[b.posted.ed]` · ✗ postcondition `ensures BInv(b')` |
| off W1 `&& b.posted.text == b.eds[b.posted.ed]` | ✗ postcondition `ensures BInv(b')` |

The exercise is W1 with lines instead of notes: four lines at fixed positions instead of one
posted note, a version per line instead of an edition number, and a `Snapshot` of `L` sampled
lines instead of a list of photos.

## Part 2 · `TornRead`

Statement: return a trace `t` of the header/footer model (`HFIsTrace(t)`) whose last state is
`Torn`: the READ accepted (all four words sampled, header equal to footer) and its two data words
equal no entry of `hist`. This is the counterexample to the header/footer design, and the reason
the exercise uses per-line versions.

### Supplying a step label

**R3 · `assert NextStep(s, s', label);`** changes the **context**. `Next(s, s')` is
`exists st :: NextStep(s, s', st)`, and the verifier never invents a witness: it only tries
terms already in the proof. Asserting `NextStep` at a concrete label puts the term in, and
`Next(s, s')` follows. Every step of a hand-written trace needs one, including a step whose label
has no parameter. Placeholders: the guide's machine `GState(src, copy)`, a three-state run.

| Experiment | Verifier |
|---|---|
| off R3 `assert GNextStep(s0, s1, Bump(4));` | ✗ postcondition `GNext(t[k], t[k + 1])` |
| off R3 `assert GNextStep(s1, s2, Copy);` | ✗ postcondition `GNext(t[k], t[k + 1])` |
| probe `assert GNext(s0, s2);` | ✗ unknown |
| probe `assert [s1.copy, s2.copy] != [4, 4];` | ✓ known |

The first probe: two steps are not one, so `s0` to `s2` is no `GNext` step. The second: on
sequence literals of number literals, `!=` needs no step, which is why `Torn`'s
`[…] != s.hist[v]` for both entries of a literal `hist` verifies by itself.

### Worked combination

**W2 · R3 on the board:** a run whose two photos show different texts. Each state is a datatype
literal, each step gets its `BNextStep` assert, and the trace is a sequence literal.

| Experiment | Verifier |
|---|---|
| off W2 `assert BNextStep(b0, b1, Snap);` | ✗ postcondition `BNext(t[k], t[k + 1])` |
| off W2 `assert BNextStep(b1, b2, Publish(5));` | ✗ postcondition `BNext(t[k], t[k + 1])` |
| off W2 `assert BNextStep(b2, b3, Snap);` | ✗ postcondition `BNext(t[k], t[k + 1])` |
| probe `assert BNextStep(b1, b2, Publish(6));` | ✗ unknown |

The probe is a label that does not match the second state (`b2` posts 5, not 6): the assert
itself fails, with the related location in the `Publish` case. In the exercise that is the error
you see when a state literal is not what its step leaves.

## Traps

- **`Safe` is the goal, not the invariant.** `Inv := Safe(s)` or "every sampled line is right"
  alone fails in `InvStep`: a `Sample` copies a memory line, and nothing says that line is right.
- **Guard order inside `Inv`.** `s.hist[s.mem[j].ver][j]` needs `s.mem[j].ver < |s.hist|` to its
  left and "every hist entry has `L` values" in an earlier conjunct; the shapes of `mem` and
  `snap` come before any `s.mem[j]` or `s.snap[j]`. Swapping the two halves of a conjunct gives
  "index out of range".
- **The three lemmas are frozen with empty bodies.** You cannot add a step to `InvStep`; if it
  fails, the error's last related location is the line of your `Inv` that a step breaks. Fix
  `Inv`. You may add your own helper predicates outside the spec regions and use them in `Inv`.
- **`Write` may run more than once on a line**, and `Begin` waits until every line carries the
  newest version. Do not try to track which lines were written: the version stored in each line
  already says which entry it belongs to. Your `Inv` does not need `Begin`'s guard either (the
  solution still verifies with it deleted): the invariant is about each line on its own, and
  appending to `hist` changes no entry an old version names.
- **Which order tears the header/footer READ.** The writer writes the footer first and the header
  last. A READ that samples the footer before the writer starts and the header before `HFEnd`
  (while the writer is still mid-update) sees equal numbers, whatever the data words say. Sampling
  the header after `HFEnd` sees the new number against the old footer: rejected, not torn. Sampling the header first and the footer last
  (address order) would be safe.
- **Every trace step needs its own `assert …NextStep(…)`**, even a step with a parameterless
  label. Without one, the error is a postcondition at the `forall` of `HFIsTrace`, with no hint
  which step is missing: comment the asserts in one by one.
- **`HFInit` fixes the header and footer at 0 and the data words to `hist[0]`**, whose two values
  you choose. `HFBegin` needs header == footer, so it is enabled in the first state. Pick a
  `hist[0]` and a `HFBegin` object that differ in both data words, or the torn mix may equal one
  of them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (here usually a missing
  `Inv` conjunct or a missing step assert).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| index a hist entry named by a stored version | `ver < \|s.hist\| && … s.hist[ver] …` (guard to the left) | R1 |
| index inside that entry | an earlier conjunct `forall v :: 0 <= v < \|s.hist\| ==> \|s.hist[v]\| == L` | R1 |
| a fact about every sampled line | `forall j :: 0 <= j < L && s.snap[j].Some? ==> … s.snap[j].val …` | R1 |
| make a copied value's invariant inductive | add the same fact about the source it is copied from | R2, W1 |
| find the line of `Inv` that a step breaks | the last related location of the `InvStep` postcondition error | R2 |
| one step of a hand-written trace | `assert NextStep(s0, s1, Label(args));` | R3, W2 |
| a hand-written trace | `var s0 := …; var s1 := …;` literals, one assert per step, `t := [s0, s1, …];` | W2 |
| check a state literal against its step | the assert fails at that step, related location the `s' == …` line | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
