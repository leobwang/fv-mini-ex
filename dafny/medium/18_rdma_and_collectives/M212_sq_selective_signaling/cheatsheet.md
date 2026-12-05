# M212 · Send-queue completions with selective signaling: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, datatypes,
sequences and slices `s[..k]`. **New here:** a running maximum over a fold that peels off the
last element, a filter fold over a number bound, a bound invariant that gives a fact about the
last element, a nested loop whose inner invariants start from the outer ones, and sequence
extensionality at the end of a loop (`s[..|s|]` versus `s`).

**The domain in one paragraph.** An RDMA application posts send work requests (WRs) to the send
queue (SQ) of a queue pair (QP) and learns that they finished from completion queue entries
(CQEs). With selective signaling (the QP is created with `sq_sig_all = 0`, meaning "do not
signal every send WR"), only WRs posted with the flag `IBV_SEND_SIGNALED` produce a CQE; the
others complete silently. On RC (Reliable Connection) transport the responder executes requests in
order and acknowledges them with coalesced ACKs: one ACK covers every request up to the packet
sequence number it carries. In the exercise each WR is one packet, so an ACK is a cumulative
count `a`: "WRs `0 .. a-1` have executed". The requester may see ACKs dropped, duplicated or out
of order, so it keeps the largest count seen and generates the
CQEs for the signaled WRs below it, in post order. The application frees SQ slots when it reaps
CQEs: a CQE for WR `j` tells it that every WR up to `j` is done. Unsignaled WRs after the last
CQE stay occupied, which is why a QP whose last WRs are unsignaled can run out of SQ slots. The
exercise models only RC transport, with the QP in RTS (Ready To Send). The topic's named
subset: QP states RESET, INIT (initialized), RTR (Ready To Receive), RTS, ERR (error), with
SQD/SQE (send queue drained / send queue error) omitted; edges of ModifyQP (the verb that changes
the state) RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET, any->ERR;
PostSend (post a send WR) legal only in RTS, PostRecv (post a receive buffer) in INIT, RTR or
RTS. Not modeled: state changes, posts in ERR being flushed, error completions,
memory windows, zero-length requests.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M212` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the fact through the loop, or the R5 step after it |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the R1 step first in the body, or (for an outer invariant) the matching inner invariant |
| this loop invariant could not be proved on entry | the invariant is false, or not known, before the first pass. On an inner loop: the outer invariants do not give it at `j = count` | the outer invariant it starts from (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| lower bound must not exceed upper bound | `for j := lo to hi` where `lo <= hi` is not known | run the loop only when `hi > lo` (a stale ACK skips it) |
| out-parameter 'cq', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning `cq` (the empty stub) | assign every out-parameter |
| a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword) | code calls `SignaledIds` or `MaxAck` | compute the value in code; keep the ghost function in invariants. The suggestion in parentheses is closed here: the spec is frozen, and a compiled copy is caught by `BANNED: function` |
| banned for this problem: function | your code (outside the spec regions) declares a `function` | compute the value in a loop, or in a method; lemmas are allowed |

---

## Part 1 · `Complete`

Statement: given the posted WRs `sq` and the ACK counts `acks` in arrival order (each at most
`|sq|`), return `cq`, exactly the ids `j < MaxAck(acks)` of signaled WRs in increasing order
(`SignaledIds(sq, MaxAck(acks))`), and `freed`, which is 0 when `cq` is empty and otherwise one
past the last id in `cq`. The third `ensures` says `freed <= MaxAck(acks)`: the application never
frees a slot whose WR has not been acknowledged. `MaxAck` and `SignaledIds` are ghost: the code
keeps its own `count` and builds `cq` by appending.

### Unfolding the running maximum

**R1 · `assert xs[..k + 1][..k] == xs[..k];`** changes the **context**. `MaxAck` (like the guide's
`Peak`) peels off the last element, so `Peak(xs[..k + 1])` is defined from
`Peak(xs[..k + 1][..k])`. The verifier does not see by itself that this prefix of a prefix is
`xs[..k]`. The assert makes it compare the two sequences element by element (extensionality).
After it, `Peak(xs[..k + 1])` unfolds to `Max2(Peak(xs[..k]), xs[k])`. The last element
`xs[..k + 1][k] == xs[k]` is known without the step. Placeholders: `xs: seq<nat>`, `k < |xs|`.

| Experiment | Verifier |
|---|---|
| probe `assert xs[..k + 1][k] == xs[k];` | ✓ known |
| off R1 `assert xs[..k + 1][..k] == xs[..k];` | ✗ postcondition `ensures Peak(xs[..k + 1]) == Max2(Peak(xs[..k]), xs[k])` |

**R2 · a running maximum, `invariant m == Peak(xs[..i])`,** changes the **goal list**. The loop
must keep it on both paths of `if xs[i] > m { m := xs[i]; }`. A reading above `m` replaces it. A
reading that is not above `m`, such as a stale ACK, changes nothing, and the invariant still holds
because the maximum of `m` and a smaller value is `m`. The R1 step goes first in the body, so that
`Peak(xs[..i + 1])` unfolds. Placeholders: `xs`, `n <= |xs|`, the maximum `m`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant m == Peak(xs[..i])` | ✗ postcondition `ensures m == Peak(xs[..n])` |
| probe `assert Peak(xs[..i + 1]) == Max2(m, xs[i]);` | ✗ unknown |
| probe `assert Peak(xs[..i + 1]) == m;` | ✓ known |

The first probe sits before the R1 step: the unfolding is not known yet. The second sits in the
`else` branch, after the step: a value that is not a new maximum leaves the maximum as it was.

### Collecting the signaled ids

**R3 · a fold over a number bound, `invariant out == Starred(ps, j)`,** changes the **goal list**.
`Starred` (like `SignaledIds`) is defined from its value at `n - 1`, and its argument is a number,
not a slice. So `Starred(ps, j + 1)` unfolds to `Starred(ps, j)` plus page `j` by itself: no
extensionality step. Appending `j` when page `j` is starred keeps the invariant. What the fold
does not say is that its numbers are below `j`: the probe after the loop fails. Placeholders:
`ps: seq<Page>`, `n <= |ps|`, the list `out`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant out == Starred(ps, j)` | ✗ postcondition `ensures out == Starred(ps, n)` |
| probe `assert Starred(ps, j + 1) == Starred(ps, j) + (if ps[j].starred then [j] else []);` | ✓ known |
| probe `assert \|out\| > 0 ==> out[\|out\| - 1] < n;` | ✗ unknown |

**R4 · a bound invariant, `invariant forall k :: 0 <= k < |out| ==> out[k] < j`,** changes the
**goal list**. It holds at `j = 0`, when `out` is empty, and appending `j` keeps it at `j + 1`.
After the loop it gives the fact about the last element that R3's fold leaves open:
`out[|out| - 1] < n`. In the exercise that is `freed <= MaxAck(acks)`. Placeholders: `ps`,
`n <= |ps|`, the list `out`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: 0 <= k < \|out\| ==> out[k] < j` | ✗ postcondition `ensures \|out\| > 0 ==> out[\|out\| - 1] < n` |
| probe `assert forall k :: 0 <= k < \|out\| ==> out[k] < j + 1;` | ✓ known |

### After the outer loop

**R5 · `assert xs[..|xs|] == xs;`** changes the **context**. After a loop over all of `xs`, the
invariant is about `Peak(xs[..|xs|])`. To the verifier that is a different term from `Peak(xs)`,
until the assert compares the two sequences element by element. Then the two applications are
known equal. In the exercise the term is `MaxAck(acks[..|acks|])`. Placeholders: `xs: seq<nat>`.

| Experiment | Verifier |
|---|---|
| off R5 `assert xs[..\|xs\|] == xs;` | ✗ postcondition `ensures Peak(xs[..\|xs\|]) == Peak(xs)` |

### Worked combinations

**W1 · R2 + R1 + R5:** the peak of all the readings. A running maximum (R2), the R1 step first in
the body, and after the loop the R5 step that turns `xs[..|xs|]` into `xs`. This is the shape of
the exercise's outer loop, without the CQEs.

| Experiment | Verifier |
|---|---|
| off W1 `invariant m == Peak(xs[..i])` | ✗ postcondition `ensures m == Peak(xs)` |
| off W1 `assert xs[..i + 1][..i] == xs[..i];` | ✗ invariant maintained `invariant m == Peak(xs[..i])` |
| probe `assert m == Peak(xs[..\|xs\|]);` | ✓ known |
| probe `assert m == Peak(xs);` | ✗ unknown |
| off W1 `assert xs[..\|xs\|] == xs;` | ✗ postcondition `ensures m == Peak(xs)` |

The two probes after the loop are the point of the R5 step: the invariant at `i = |xs|` is known,
but `xs[..|xs|]` and `xs` are different text to the verifier until the step.

**W2 · R3 + R4, starting in the middle:** extend a list that holds the starred pages below `lo`
to the starred pages below `hi`. Both invariants hold on entry only because the `requires` give
them at `j = lo`. This is the exercise's inner loop: there, the loop runs from `count` to `a`, and
the role of W2's `requires` is played by the outer invariants, which are known when the inner
loop starts. The inner loop does not assign `count`, so those facts survive into it.

| Experiment | Verifier |
|---|---|
| off W2 `requires out0 == Starred(ps, lo)` | ✗ invariant on entry `invariant out == Starred(ps, j)` |
| off W2 `invariant out == Starred(ps, j)` | ✗ postcondition `ensures out == Starred(ps, hi)` |
| off W2 `invariant forall k :: 0 <= k < \|out\| ==> out[k] < j` | ✗ postcondition `ensures \|out\| > 0 ==> out[\|out\| - 1] < hi` |

The exercise puts W2 inside W1: a new maximum `a > count` extends `cq` from `count` to `a`.

## Traps

- **A stale ACK must not move `count` back.** Without the test `if a > count`, the inner
  `for j := count to a` fails with "lower bound must not exceed upper bound", and setting
  `count := a` for a smaller `a` would break `count == MaxAck(acks[..i])`. Dropped, duplicated and
  reordered ACKs all reduce to this one case: an ACK that is not larger changes nothing.
- **`SignaledIds` and `MaxAck` are ghost, and `function` is banned.** `cq := SignaledIds(sq,
  MaxAck(acks));` is rejected before verification ("a call to a ghost function is allowed only in
  specification contexts (consider declaring the function without the 'ghost' keyword)"). Pasting
  the two definitions back in as compiled functions under new names, plus lemmas that they agree
  (Dafny proves those with empty bodies), would skip the whole exercise, so the problem bans the
  word `function` outside its spec regions: `./check` reports "banned for this problem:
  function". The code keeps `count` and appends to `cq`; the ghost functions belong in the
  invariants.
- **`cq == SignaledIds(sq, count)` does not give `freed <= MaxAck(acks)`.** Nothing in the
  definition says the ids are below the bound (R3's failing probe). Either carry the bound
  invariant in both loops (R4), or write a helper lemma
  `ensures forall k :: 0 <= k < |SignaledIds(sq, a)| ==> SignaledIds(sq, a)[k] < a` and call it
  after the loop. Measured: Dafny proves that lemma with an empty body, by its own induction.
- **An inner loop needs the outer invariants on entry.** Leave out the outer
  `cq == SignaledIds(sq, count)` and the inner `cq == SignaledIds(sq, j)` fails "on entry" at
  `j = count`. Leave out an inner invariant and the matching outer one is "not maintained": after
  the inner loop the verifier knows only what the inner invariants say about `cq`.
- **Two loops are fine too.** Computing the maximum in code first and then one loop from 0 to it
  also verifies with the same invariants, plus `count <= |sq|` on the first loop so that `sq[j]`
  is in range in the second. The spec says what the requester must output, not how often it
  scans.
- **`MaxAck(acks[..|acks|])` is not `MaxAck(acks)`** to the verifier until the R5 step.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element fold on `s[..i + 1]` | `assert s[..i + 1][..i] == s[..i];`, first in the loop body | R1 |
| a running maximum that ignores stale values | `if x > m { m := x; }` with `invariant m == F(s[..i])` | R2 |
| a filter fold over a number bound | `invariant out == G(t, j)`; it unfolds at `j + 1` by itself | R3 |
| "every element so far is below the bound" | `invariant forall k :: 0 <= k < \|out\| ==> out[k] < j` | R4 |
| the fold over `s[..\|s\|]` as the fold over `s` | `assert s[..\|s\|] == s;` after the loop | R5 |
| the bound on "one past the last element" (0 for none) | the R4 invariant gives `(if \|cq\| == 0 then 0 else cq[\|cq\| - 1] + 1) <= count` | R4 |
| an inner loop that continues a list | `for j := lo to hi` with the outer invariants at `j` in place of `lo` | W2 |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
