# M210 · RC responder: in order, exactly once, one NAK per gap: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, `forall` and `exists`, datatypes and discriminators (`r.NakSeq?`).
**New here:** an invariant that tracks a ghost fold of the input prefix, extensionality on a prefix
of a prefix and on `s[..|s|]`, a flag tied to the history by `in`, a bound invariant that makes a
flag reset sound, a pairwise-distinct invariant, carrying an `exists` through an append, and
`{:isolate_assertions}`.

**The domain in one paragraph.** On an InfiniBand RC (reliable connected) queue pair (QP: a send
queue plus a receive queue at each end of an RDMA, remote direct memory access, connection), the
requester numbers its request packets with consecutive PSNs (packet sequence numbers), and the
responder keeps the ePSN, the PSN it expects next. A packet with PSN = ePSN is executed (here its
payload is delivered to the application) and ePSN grows by one. A packet with PSN < ePSN is a
duplicate, typically a retransmission after a lost ACK (acknowledgement): it is not executed
again, but it is acknowledged again, with the coalesced ACK of everything received, ePSN − 1. A
packet with PSN > ePSN means some packet was lost: the responder sends one NAK (negative
acknowledgement) "sequence error" carrying the ePSN, so the requester resends from there, and then
drops further out-of-order packets silently until the missing one arrives. Real responders keep a
flag for "NAK already sent" and clear it when the expected packet arrives (Linux rxe, the software
RDMA driver, calls it `sent_psn_nak`). The exercise models only RC transport. QP states are RESET,
INIT (initialized), RTR (ready to receive), RTS (ready to send) and ERR (error); SQD (send queue
drained) and SQE (send queue error) are omitted. ModifyQP, the verb that changes the state, has
the edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR. PostSend
(queue a send request) is legal in RTS, PostRecv (queue a receive buffer) in INIT, RTR or RTS, and
this responder is in RTR or RTS throughout. Requests are one-packet SENDs or RDMA WRITEs. Not
modeled: READ and atomics (M211 covers duplicate atomics), posts in ERR (flushed), memory windows,
zero-length requests, RNR (receiver not ready) NAKs, ACK coalescing (a real responder ACKs only
packets that set the AckReq bit, so many accepted packets get no ACK of their own; here every
accepted or duplicate packet gets an `Ack`), and 24-bit PSN wrap-around (E130).

**The channel.** `pkts` is the arrival order at the responder. The fabric may drop a packet (its
PSN never shows up; a corrupted packet fails its ICRC check, the invariant cyclic redundancy check
that covers the fields no switch rewrites, and counts as dropped), duplicate it
(it shows up again), or reorder packets. A retransmission is one more copy. The only assumption is
the `requires`: every packet carries a PSN the requester has used, with that PSN's payload.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M210` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the matching invariant (R3), or the R2 step after the loop |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R1), or another invariant it depends on (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter 'replies', which is subject to definite-assignment rules, might be uninitialized at this return point | some path returns without assigning `replies` (the empty stub does) | assign it (`replies := [];`) before the loop |
| a call to a ghost function is allowed only in specification contexts | code calls `EPsn`, `KindAt` or `ClassifyInt` | keep the ePSN in a variable `e`; the ghost functions belong in invariants |
| Verification out of resource (Responder) | the solver gave up on one goal within its budget. Here it usually means an invariant is missing, not that the proof is too big | compare your invariants with the SKELETON's steps 2–4 |

With `{:isolate_assertions}` every goal is checked on its own, so Dafny reports every failing goal,
not only the first five.

---

## Part 1 · `Responder`

Statement: `delivered` is `sent[..EPsn(pkts)]`: the payloads of PSNs `0 .. EPsn(pkts) - 1`, in
order, each once. `replies` has one entry per packet. With `e = EPsn(pkts[..i])`, the ePSN that
packet `i` met, and `KindAt(pkts, i)` comparing its PSN with `e`: a `Duplicate` gets `Ack(e - 1)`,
an `Expected` packet gets `Ack(e)`, and an `Ahead` packet gets `NakSeq(e)` or `Silent`. The last
two `ensures` decide which: every `Ahead` packet has a `NakSeq(e)` at or before it (coverage), and
no two `NakSeq` replies carry the same ePSN (one NAK per gap). Together they force a NAK exactly at
the first out-of-order packet of each gap. `EPsn`, `KindAt` and `ClassifyInt` are ghost: the code
keeps the ePSN in a variable. The method carries `{:isolate_assertions}` (see Traps).

### Tracking the ePSN

**R1 · `assert t[..k + 1][..k] == t[..k];`** changes the **context**. `EPsn` (like the guide's
`GLevel`) peels off the last element, so `EPsn(pkts[..i + 1])` is defined from
`EPsn(pkts[..i + 1][..i])`. The verifier does not see by itself that this prefix of a prefix is
`pkts[..i]`. The assert makes it compare the two sequences element by element (extensionality).
After it, `EPsn(pkts[..i + 1])` unfolds to a statement about `EPsn(pkts[..i])` and `pkts[i]`, which
is what keeps `e == EPsn(pkts[..i])`. The last element `t[..k + 1][k] == t[k]` is known without
the step. Placeholders: `t: seq<int>`, `0 <= k < |t|`.

| Experiment | Verifier |
|---|---|
| probe `assert t[..k + 1][k] == t[k];` | ✓ known |
| off R1 `assert t[..k + 1][..k] == t[..k];` | ✗ postcondition `ensures GLevel(t[..k + 1]) == if t[k] == GLevel(t[..k]) then GLevel(t[..k]) + 1 else GLevel(t[..k])` |

**R2 · `assert t[..|t|] == t;`** changes the **context**. After the loop, the invariants hold at
`i = |pkts|`, so they speak of `EPsn(pkts[..|pkts|])` and `KindAt` on that prefix. The ensures speak
of `EPsn(pkts)`. The verifier knows the lengths agree, but the two are different terms to it until
this extensionality step. Placeholders: `t: seq<int>`, `lv: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert \|t[..\|t\|]\| == \|t\|;` | ✓ known |
| off R2 `assert t[..\|t\|] == t;` | ✗ postcondition `ensures lv == GLevel(t)` |

### One reply per packet

**R3 · `invariant forall j :: 0 <= j < i ==> P(j, s[j])` on a sequence that grows by append**
changes the **goal list**. At `i = |t|` the invariant is the postcondition, and one pass of the
body must keep it. Appending keeps every old element (`(s + [x])[j] == s[j]` for `j < |s|` is
known), so only the new entry `j = i` needs checking. It is usually the postcondition with the
bound replaced by `i`. Add `|s| == i` so that `s[j]` is in range. In the exercise, four of the
reply `ensures` become invariants this way, with `j` for `i` and `i` for `|pkts|`. Placeholders:
`t: seq<int>`, `big: seq<bool>`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall j :: 0 <= j < i ==> (big[j] <==> t[j] > 10)` | ✗ postcondition `ensures forall j :: 0 <= j < \|t\| ==> (big[j] <==> t[j] > 10)` |
| probe `assert big[i] == (t[i] > 10);` | ✓ known |

### The NAK flag

**R4 · `invariant flag <==> x in log`** changes the **goal list**. A boolean caches "x is already
in the log", so the code tests the flag instead of searching. The invariant survives an append with
no help, because `x in s + [y]` is known to mean `x in s || x == y`. The exercise's SKELETON gives
its flag invariant (step 4); what makes it hold is R5. Placeholders:
`calls: seq<bool>`, a fixed floor `f: nat`, `log: seq<nat>`, `rang: bool`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant rang <==> f in log` | ✗ postcondition `ensures rang <==> f in log` |

**R5 · a bound invariant `forall k :: 0 <= k < |log| ==> log[k] <= f`** changes the **context**.
When the key moves up (`f := f + 1`, in the exercise `e := e + 1`), the R4 flag must become false,
which is right only if the new key is not in the log. The bound says every logged value is at most
the old key, so the new one is not there. Without it, R4's invariant is not maintained.
Placeholders: `ups: seq<bool>` (true: go up a floor; false: a call), `log`, `f`, `rang`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall k :: 0 <= k < \|log\| ==> log[k] <= f` | ✗ invariant maintained `invariant rang <==> f in log` |
| probe `assert f + 1 !in log;` | ✓ known |

### One NAK per gap

**R6 · `x !in s` keeps a pairwise-distinct fact** (it changes the **context**). If the elements of
`s` are pairwise different and `x` is not among them, so are the elements of `s + [x]`: the
verifier checks the new pairs `(j, |s|)` from `x !in s` and the old pairs from `s`. In the
exercise, the distinctness is over `.epsn` of the `NakSeq` entries. A `NakSeq(e)` is appended only
when `nakSent` is false, so by R4 `NakSeq(e) !in replies`. Placeholders: `s: seq<nat>`, `x: nat`.

| Experiment | Verifier |
|---|---|
| off R6 `requires x !in s` | ✗ postcondition `ensures forall j, k :: 0 <= j < k < \|s + [x]\| ==> (s + [x])[j] != (s + [x])[k]` |

**R7 · carrying an `exists` through an append** changes the **context**. The coverage invariant
has the shape `forall j :: … ==> exists k :: 0 <= k <= j && s[k] == …`. For the old `s` each `j` has
some witness `k`. After `s := s + [x]` the verifier needs a term "new `s` at `k`", and it tries only
terms already in the proof as witnesses. Two asserts supply them. A snapshot `ghost var s0 := s;`
before the append, then `assert forall k :: 0 <= k < i ==> s[k] == s0[k];` maps every old witness to
the new sequence. `assert s[i] == x;` offers the new entry as a witness for the new `j`. In the
exercise this step is optional: with all the other invariants present the verifier finds the
witnesses by itself, and R7 matters only while one of them is still missing (see Traps).
Placeholders: `t: seq<int>`, `marks: seq<int>`, `m0` the snapshot.

| Experiment | Verifier |
|---|---|
| probe `assert forall j :: 0 <= j < i && t[j] > 0 ==> exists k :: 0 <= k <= j && marks[k] == t[j];` | ✗ unknown |
| off R7 `assert forall k :: 0 <= k < i ==> marks[k] == m0[k];` | ✗ invariant maintained `invariant forall j :: 0 <= j < i && t[j] > 0 ==> exists k :: 0 <= k <= j && marks[k] == t[j]` |
| off R7 `assert marks[i] == m;` | ✗ invariant maintained `invariant forall j :: 0 <= j < i && t[j] > 0 ==> exists k :: 0 <= k <= j && marks[k] == t[j]` |

The probe sits right after the append, before the two asserts: the invariant for the new `marks`
is not known yet.

### Worked combinations

**W1 · R1 + R2 + R3:** play the game with a counter `lv` and record, for each token, whether it
raised the level. Invariants: `lv` is the level of the prefix (R1 keeps it) and every recorded entry
is right (R3). After the loop, R2 turns `GLevel(t[..|t|])` into `GLevel(t)`. The exercise's
bookkeeping is the same, with `e` for `lv`, `EPsn` for `GLevel` and the reply rules for the record.

| Experiment | Verifier |
|---|---|
| off W1 `invariant lv == GLevel(t[..i])` | ✗ postcondition `ensures lv == GLevel(t)` · ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> (ups[j] <==> t[j] == GLevel(t[..j]))` |
| off W1 `invariant forall j :: 0 <= j < i ==> (ups[j] <==> t[j] == GLevel(t[..j]))` | ✗ postcondition `ensures forall j :: 0 <= j < \|t\| ==> (ups[j] <==> t[j] == GLevel(t[..j]))` |
| off W1 `assert t[..i + 1][..i] == t[..i];` | ✗ invariant maintained `invariant lv == GLevel(t[..i])` |
| probe `assert lv == GLevel(t);` | ✗ unknown |
| off W1 `assert t[..\|t\|] == t;` | ✗ postcondition `ensures lv == GLevel(t)` |

**W2 · R4 + R5 + R6:** the lift rings its bell at the first call on each floor. The four invariants
are the bound (R5), the flag (R4), distinctness (R6: an entry is appended only when the flag says it
is not in the log yet), and "after a call the current floor is logged". The exercise's NAK proof
has the same parts: a bound, a flag, distinctness, and a fact about what has been logged.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: 0 <= k < \|log\| ==> log[k] <= f` | ✗ invariant maintained `invariant rang <==> f in log` |
| off W2 `invariant rang <==> f in log` | ✗ invariant maintained `invariant forall j, k :: 0 <= j < k < \|log\| ==> log[j] != log[k]` · ✗ invariant maintained `invariant i > 0 && !cmds[i - 1] ==> f in log` |
| off W2 `invariant forall j, k :: 0 <= j < k < \|log\| ==> log[j] != log[k]` | ✗ postcondition `ensures forall j, k :: 0 <= j < k < \|log\| ==> log[j] != log[k]` |
| off W2 `invariant i > 0 && !cmds[i - 1] ==> f in log` | ✗ postcondition `ensures \|cmds\| > 0 && !cmds[\|cmds\| - 1] ==> f in log` |
| probe `assert f !in log;` | ✓ known |

## Traps

- **`{:isolate_assertions}` is part of the frozen signature.** It makes Dafny prove each invariant
  and postcondition in a separate query. Without it, the eleven invariants and four cases of this
  loop make one large query whose cost depends on the solver's random seed: on the reference
  solution it ranges from about 1.4 to 3.4 million resource units over ten seeds, close to the 5
  million that solutions are checked at, and a few extra asserts (R7's two, for example) push some
  seeds past it. Each isolated query stays under 0.7 million. The attribute proves nothing extra
  and assumes nothing. A side effect: every failing goal is reported, not just the first five.
- **The ghost functions are ghost.** `delivered := sent[..EPsn(pkts)];` is rejected before
  verification ("a call to a ghost function is allowed only in specification contexts"). So is any
  use of `EPsn`/`KindAt` to steer the code. Keep `e` and `nakSent` in variables.
- **Clearing `nakSent` needs the bound (R5).** When `e` grows, a NAK for the new `e` must not be
  in `replies` already. Without "every NAK in replies is for an ePSN at most `e`", the verifier
  cannot see that, and the flag's invariant is reported "not maintained".
- **A coverage error can be a side effect.** With every step-3 invariant present, the verifier
  proves the coverage invariant (the one with `exists`) with no help. While some step-3 invariant
  is still missing, coverage may be reported "not maintained" as well: add the missing invariant
  first. R7's two asserts make coverage independent of the others if you want to see the real
  error alone; they are not needed in the finished proof.
- **Ack values.** A duplicate gets `Ack(e - 1)`, not `Ack(p.psn)`: the responder re-acknowledges
  everything received so far (the coalesced ACK). An accepted packet gets `Ack(e)` with the OLD
  `e`, which is its own PSN: write the reply before `e := e + 1`.
- **A late NAK is wrong.** Sending the NAK at the second out-of-order packet of a gap, or at the
  last one, still sends one NAK per gap, but the coverage clause (`k <= i`) fails at the first one.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| keep a variable equal to a last-element fold of the prefix | `invariant acc == F(s[..i])` | R1 |
| unfold a last-element recursive function one step | `assert s[..k + 1][..k] == s[..k];`, first in the loop body | R1 |
| turn the invariant at `i = \|s\|` into a fact about `s` | `assert s[..\|s\|] == s;` after the loop | R2 |
| "every entry so far is right" | `invariant \|out\| == i` and `invariant forall j :: 0 <= j < i ==> P(j, out[j])` | R3 |
| a flag for "x already in the log" | `invariant flag <==> x in log` | R4 |
| make the flag reset sound when the key grows | `invariant forall k :: 0 <= k < \|log\| ==> log[k] <= key` | R5 |
| pairwise-distinct after an append | append only when `x !in s` (the flag says so) | R6 |
| keep an `exists`-invariant through `s := s + [x]` when the verifier does not | `ghost var s0 := s;` … `assert forall k :: 0 <= k < i ==> s[k] == s0[k]; assert s[i] == x;` | R7 |
| compute a value in cases, append it once | `var v: T; if … { v := …; } else if … { v := …; } else { v := …; } s := s + [v];` | |
| prove each goal in its own query | `method {:isolate_assertions} M(..)` (given here) | Traps |
| try a step on the exercise | a copy of `problem.dfy`, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
