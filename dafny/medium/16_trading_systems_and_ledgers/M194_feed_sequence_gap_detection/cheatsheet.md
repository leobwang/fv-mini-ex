# M194 · Feed handler with gap detection: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with invariants,
datatypes and `match`, sequences and slices `s[..k]`, maps (`m[k := v]`, `k in m`, `m - {k}`).
**New here:** a `ghost` parameter that the code never reads, a fold over a prefix and how it
unfolds, a refinement invariant (concrete state == spec function of what was processed), a scan
loop that stops at the first gap, and a high-water counter whose range comes from the input's
precondition.

**The feed model** (the conventions of this topic). Prices are integer ticks (`int`; a tick is the
minimum price increment), quantities integer lots (`nat`; a lot is the exchange's fixed trading unit of shares); there are
no floats. A market-data feed is the exchange's log of book changes, each with a **sequence
number** `seqNo` (log entry `j` has seqNo `j + 1`). The subset here is `Add`/`Modify`/`Delete`
order messages in the style of ITCH (Nasdaq's market-data feed format) only: no executions, no
snapshots, no retransmission. The book is a `map<nat, Entry>` from order id to price and
quantity; `Replay(log)` is the book after the whole log (frozen: it applies `Apply` to the last
entry after replaying the rest). The handler receives `rx: seq<Msg>`, the messages in arrival
order, each `Msg(seqNo, op)` a copy of the log entry with that seqNo. The network between
exchange and handler is one of this topic's four frozen channel models, worded the same in every
problem: FIFO; at-least-once (duplicates, no loss, no reorder of first copies); reorder +
duplicate with no loss (`forall r :: r in rx <==> r in L`, in problems where the received
messages and the log `L` have the same element type; not here, where `log` holds `Op`s and `rx`
holds `Msg`s); or loss + duplicate + reorder. This problem uses **loss + duplicate + reorder**.
Messages are never corrupted: every received message is a faithful copy of its log entry
(`rx[k].op == log[rx[k].seqNo - 1]`). Here that is `Faithful(log, rx)`, which also states the
range that makes the index legal, `1 <= rx[k].seqNo <= |log|`; that range is what keeps `next`
at most `|log| + 1`. A **gap** is a seqNo above the one the handler expects: the messages in
between are missing so far. They may be lost, or only delayed by reordering and still to come later
in `rx`. This handler does not buffer, so it stops at the first gap; a real handler would now
buffer, or ask for a retransmission or a snapshot (that is the hard problem
`feed_recovery_reorder_buffer`). `MaxSeqNo(s)` is the highest seqNo in `s` (0 if `s` is empty);
like `Replay` it peels off the last element.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M194` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant after one pass | a step in the body (R2), or a stronger invariant |
| index out of range | `s[k]` with `k` not known to be in `0 .. \|s\| - 1`, often inside an invariant or an `ensures` | a bound invariant (R4) or a `requires` (R1) |
| upper bound below lower bound or above length of sequence | a slice `s[..k]` with `k` not known to satisfy `0 <= k <= \|s\|` | the counter's range invariant (R5), first |
| ghost variables such as log are allowed only in specification contexts | compiled code reads the ghost parameter | read the received copy `rx[used].op` instead (R1) |
| a call to a ghost function is allowed only in specification contexts | compiled code calls `Replay` | keep `Replay` in the invariant; the code calls `Apply` |

---

## Part 1 · `Handle`

Statement: read the received messages `rx` front to back, keeping the book and `next`, the seqNo
the handler expects. A message with `seqNo == next` is applied (`Apply`) and `next` advances; one
with `seqNo < next` is a duplicate and is dropped; the first one with `seqNo > next` is a gap, and
the handler stops there without consuming it. Return the book, `next`, `used` (how many messages
were consumed) and `gap` (`used < |rx|`). The ensures pin this down: the book is exactly the replay
of the first `next - 1` log entries; `next` is one past the highest seqNo consumed,
`MaxSeqNo(rx[..used]) + 1`; every consumed `rx[k]` had seqNo at most `MaxSeqNo(rx[..k]) + 1` when it
arrived (it was the expected message or a duplicate); and a stop is a real gap. Together these fix
`used`, `next` and `gap` for every `rx`: a handler that applies nothing fails as soon as `rx[0]` has
seqNo 1 (by the gap clause), a handler that always reports a gap fails too, and a handler that
looks ahead (applies a message from beyond the first gap, or keeps scanning past it) fails the
`next` or the "consumed in order" clause. On `rx = [Msg(2, o2), Msg(1, o1)]` the only accepted
answer is `used = 0`, `gap = true`, `next = 1`, although nothing was lost.

### The ghost log

**R1 · a `ghost` parameter tied to code by a precondition** changes the **context**. The code
cannot read `g` (it is erased when the program runs); `requires`, `ensures`, invariants and
`assert`s may. The only thing the code knows about `g` is what a precondition says, here "the slip
is a faithful copy of ledger line `sl.no`", together with its range `1 <= sl.no <= |g|`. In the
exercise that is `Faithful(log, rx)`: a `forall` over every received message, which the verifier
instantiates at `rx[used]` as soon as that term appears, with no step. Placeholders: the ghost
ledger `g: seq<Cmd>`, a slip `sl: Slip`.

| Experiment | Verifier |
|---|---|
| off R1 `requires 1 <= sl.no <= \|g\| && sl.c == g[sl.no - 1]` | ✗ index `ensures c == g[sl.no - 1]` · ✗ postcondition `ensures c == g[sl.no - 1]` |

### Replaying a prefix of the log

**R2 · `assert cs[..k + 1][..k] == cs[..k];`** changes the **context**. `Play` (in the exercise,
`Replay`) peels off the last element, so unfolding `Play(cs[..k + 1])` needs "`cs[..k + 1]` without
its last element is `cs[..k]`". The verifier does not see that by itself. The assert makes it
compare the two sequences element by element (extensionality); afterwards `Play(cs[..k + 1])`
unfolds to `Do(Play(cs[..k]), cs[k])`. Placeholders: `cs: seq<Cmd>`, `k < |cs|`.

| Experiment | Verifier |
|---|---|
| off R2 `assert cs[..k + 1][..k] == cs[..k];` | ✗ postcondition `ensures Play(cs[..k + 1]) == Do(Play(cs[..k]), cs[k])` |

**R3 · a refinement invariant `m == Play(cs[..i])`** changes the **goal list** of the loop. The
code keeps a concrete state `m`; the invariant says it is exactly the spec function of the part
already processed. It holds at `i = 0` with no step (`Play` of the empty prefix is `map[]`), and one
pass keeps it once `Play(cs[..i + 1])` unfolds (the R2 step, first in the body): the same command
applied to equal states gives equal states, so no map is ever compared key by key. Placeholders:
`cs: seq<Cmd>`, `n <= |cs|`, the state `m`.

| Experiment | Verifier |
|---|---|
| probe `assert m == Play(cs[..0]);` | ✓ known |
| off R3 `invariant m == Play(cs[..i])` | ✗ postcondition `ensures m == Play(cs[..n])` |
| off R3 `assert cs[..i + 1][..i] == cs[..i];` | ✗ invariant maintained `invariant m == Play(cs[..i])` |

In the exercise the prefix is indexed by `next`, not by the loop index: `book == Replay(log[..next - 1])`,
and the R2 step is `assert log[..next][..next - 1] == log[..next - 1];`, written only in the branch
that applies a message.

### Stopping at the first gap

**R4 · a scan loop** `while i < |s| && C(s[i])` changes the **goal list**: the invariants replace
the loop. `&&` short-circuits, so the guard reads `s[i]` only when `i < |s|`, and the loop stops at
the first element that fails `C`, or at the end. Two invariants carry what it learned: the bound
`i <= |s|`, and "every element passed satisfies `C`". Write the bound first: Dafny checks that
each invariant is well formed using only the invariants above it. After the loop the negated guard
adds: `i == |s|`, or `s[i]` fails `C`. Placeholders: `s: seq<nat>`, `C(x)` = `x != 0` (stop at the
first void ticket).

| Experiment | Verifier |
|---|---|
| off R4 `invariant i <= \|s\|` | ✗ postcondition `ensures i <= \|s\|` · ✗ index `invariant forall k :: 0 <= k < i ==> s[k] != 0` |
| off R4 `invariant forall k :: 0 <= k < i ==> s[k] != 0` | ✗ postcondition `ensures forall k :: 0 <= k < i ==> s[k] != 0` |
| probe `assert i < \|s\| ==> s[i] == 0;` | ✓ known |

In the exercise the guide's `s[i] != 0` becomes `rx[used].seqNo <= next`: duplicates (`<`) and
the next message (`==`) stay inside the loop, and only a gap (`>`) stops it. The "every element
passed" invariant must not mention `next`, which keeps growing: it is the guard's fact with `next`
replaced by what it was at step `k`, `rx[k].seqNo <= MaxSeqNo(rx[..k]) + 1` (the R5 invariant gives
that replacement). Written as `rx[k].seqNo <= next` it is true and maintained, but too weak: the
postcondition error on the `forall` ensures. Without the `used` bound the exercise gives four
errors, not the guide's two: the postcondition on `ensures used <= |rx|`, "upper bound below lower
bound or above length of sequence" at `rx[..used]` and at `rx[..k]`, and `index out of range` at
`rx[k]`.

### The expected sequence number

**R5 · a high-water mark kept equal to a spec function**, `c == Top(s[..i])` plus its own range
`c <= top`, changes the **goal list**. `Top` is a fold that peels off the last element, like `Play`,
so the equality is a refinement invariant (R3) and its unfolding step is the R2 step on `s`, first
in the body. The range is a separate invariant: `c == Top(s[..i])` does not say `c <= top` (that
would take an induction over `Top`). It is kept because the precondition bounds every element and
`c` only ever becomes an element. Placeholders: tickets `s: seq<nat>`, `n <= |s|`, `top` with
every `s[k] <= top`, `Top(s)` the highest ticket in `s` (0 if none).

| Experiment | Verifier |
|---|---|
| off R5 `invariant c <= top` | ✗ postcondition `ensures c <= top` |
| off R5 `invariant c == Top(s[..i])` | ✗ postcondition `ensures c == Top(s[..n])` |
| probe `assert Top(s[..i + 1]) >= c;` | ✗ unknown |
| off R5 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant c == Top(s[..i])` |

In the exercise `next` is the counter, one past the high-water mark: `next == MaxSeqNo(rx[..used]) + 1`,
with the unfolding step `assert rx[..used + 1][..used] == rx[..used];` first in every pass (before
`used` advances); without it that invariant is "not maintained". Its range is
`1 <= next <= |log| + 1`, kept because `Faithful` bounds every seqNo by `|log|` and `next` only grows
to a seqNo plus one. There the range is needed twice: for the `ensures`, and to take the slice
`log[..next - 1]` in the book invariant. Dropping `next <= |log| + 1` gives two errors: the
postcondition on `ensures 1 <= next <= |log| + 1`, and "upper bound below lower bound or above
length of sequence" at `log[..next - 1]`.

### Worked combinations

**W1 · R2 + R3 + R4:** play the locker commands until the first bad one (a `Free` of a locker
nobody rents) and return the state before it. A scan whose guard reads the state, the refinement
invariant, and the unfolding step in the body. The bound `i <= |cs|` is R4's and stays unmarked.

| Experiment | Verifier |
|---|---|
| off W1 `invariant m == Play(cs[..i])` | ✗ postcondition `ensures m == Play(cs[..i])` |
| off W1 `assert cs[..i + 1][..i] == cs[..i];` | ✗ invariant maintained `invariant m == Play(cs[..i])` |

**W2 · R1 + R3:** the slips arrive in order, one per ledger line, and the ledger `g` is ghost. The
code plays the slips' commands; the refinement invariant is stated against the ghost ledger, and
the precondition is the only link between the two. Without it the invariant is not maintained:
the code's `xs[i].c` is not known to be the ledger's `g[i]`.

| Experiment | Verifier |
|---|---|
| off W2 `requires forall k :: 0 <= k < \|xs\| ==> xs[k].no == k + 1 && xs[k].c == g[k]` | ✗ invariant maintained `invariant m == Play(g[..i])` |
| off W2 `invariant m == Play(g[..i])` | ✗ postcondition `ensures m == Play(g[..\|xs\|])` |
| off W2 `assert g[..i + 1][..i] == g[..i];` | ✗ invariant maintained `invariant m == Play(g[..i])` |

The exercise combines them: W2 on a channel that loses, duplicates and reorders. The log index is
no longer the loop index, so a second counter `next` (R5) tracks it, and the loop stops at the
first gap (R4, as in W1). That makes two refinement invariants (`book` against the log prefix,
`next` against the `rx` prefix) and two R2 steps, one per prefix.

## Traps

- **The log is ghost.** `book := Apply(book, log[next - 1]);` is rejected before verification
  ("ghost variables such as log are allowed only in specification contexts"), and so is
  `book := Replay(log[..0]);` ("a call to a ghost function is allowed only in specification
  contexts"). The code sees only `rx`; apply `rx[used].op`, which `Faithful` says is the log's entry.
- **A duplicate is not a gap.** The guard `rx[used].seqNo == next` stops at the first duplicate:
  `rx = [Msg(1, op), Msg(1, op)]` stops at the second copy, and `ensures gap ==> rx[used].seqNo >
  next` fails. Duplicates must stay inside the loop and be passed over.
- **A gap must stop the loop.** A guard that lets `seqNo == next + 1` in (`<= next + 1`) passes a
  message it cannot apply: `rx = [Msg(2, op)]` is consumed with `next` still 1 while
  `MaxSeqNo(rx[..1]) + 1` is 3, and the `MaxSeqNo` invariant is "not maintained".
- **Do not write the "passed" invariant with `next`.** `forall k :: 0 <= k < used ==>
  rx[k].seqNo <= next` holds and is maintained, but it does not give the ensures with
  `MaxSeqNo(rx[..k]) + 1`: "a postcondition could not be proved on this return path" on the
  `forall` ensures.
- **The gap message is not consumed.** `used` points at it, so `rx[used]` in the last ensures is
  the message that showed the gap, and `rx[..used]` is exactly what was consumed.
- **Two R2 steps, each before its slice grows.** The step on `log` goes in the applying branch,
  where `next` is about to grow; the step on `rx` goes in every pass, before `used` advances
  (anywhere before `used := used + 1` works). With either missing, its invariant (book or
  `MaxSeqNo`) is "not maintained", although it is true.
- **Both bounds, first.** `used <= |rx|` and `1 <= next <= |log| + 1` go above the invariants that
  index `rx` or slice `log`; each invariant's well-formedness is checked using only those above it.
  `1 <= next` alone is not enough: `log[..next - 1]` needs the upper bound.
- **`break` works too.** `while used < |rx|` with `if rx[used].seqNo > next { break; }` first in
  the body verifies with the same invariants and `gap := used < |rx|;` after the loop: the
  invariants are not checked at a `break`, and the state there gives the gap clause.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a parameter only the proof may read | `ghost log: seq<Op>`; code reads the faithful copies instead | R1 |
| unfold a last-element fold one step | `assert s[..k + 1][..k] == s[..k];`, before the state changes | R2 |
| "the state is the spec of what was processed" | `invariant m == Play(cs[..i])` (exercise: indexed by `next - 1`) | R3 |
| first position failing a test | `while i < \|s\| && C(s[i]) invariant i <= \|s\| invariant forall k :: 0 <= k < i ==> C(s[k])` | R4 |
| after the scan | `i == \|s\| \|\| !C(s[i])` from the negated guard | R4 |
| a high-water counter | `invariant c <= top` and `invariant c == Top(s[..i])`, R2 step on `s` | R5 |
| "every element passed" when the guard reads a growing counter | restate the guard with the spec function at `k`: `rx[k].seqNo <= MaxSeqNo(rx[..k]) + 1` | R4, R5 |
| in order, duplicate, gap | `seqNo == next` apply, `seqNo < next` drop, `seqNo > next` stop | Part 1 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
