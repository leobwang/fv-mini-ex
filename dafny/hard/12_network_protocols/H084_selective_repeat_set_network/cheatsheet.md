# H084 · Selective repeat: in-order delivery and a bounded buffer: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** a protocol as a state machine over a set network (`Init`, one predicate per action,
`Next`, `Safety`) and the three obligations of an inductive invariant (M138), and Dafny basics:
lemmas, datatypes and datatype update `d.(f := v)`, sets, maps, sequences and slices, recursive
functions, `forall`/`exists`. **New here:** designing the invariant yourself, a recursive function
on a map inside an action (proved by an induction that follows the function), naming the
witness of an `exists` with a binding `if`, the size of a subset (an induction on a set), and an
invariant carried along a whole trace.

**The domain in one paragraph.** Selective repeat (SR; Kurose and Ross, *Computer Networking*,
§3.4.4) is a sliding-window protocol for reliable delivery over a network that loses, copies and
reorders packets. The sender may have up to W packets outstanding: its window is
`sb, …, sb + W - 1`, where `sb` (the send base) is the oldest packet it has not seen acknowledged.
It retransmits any packet in its window at will (a timeout, modeled as "always allowed"). Unlike
Go-Back-N, the receiver keeps packets that arrive out of order, up to W of them, and acknowledges
each packet number on its own. When the packet it is waiting for (`rb`) arrives, it delivers that
packet and every buffered packet right after it, in one go (`DeliverRun`). The safety claims are:
the application sees the stream in order with nothing wrong in it (`out <= input`), the buffer
never needs more than W slots, and the sender never slides past what the receiver has delivered
(`sb <= rb`). Numbers here are unbounded; real SR sends `k mod N` and needs `W <= N/2`, which this
problem does not model.

**Symbols.**

| Name | Meaning |
|---|---|
| `W` | the window size, 4 |
| `input` | the application stream (a constant field of the state); packet `k` carries `input[k]` |
| `Data(sn, v)`, `Ack(sn)` | a data packet with number `sn` and payload `v`; an acknowledgement of number `sn` (`seq` is a keyword, hence `sn`) |
| `net` | the set of every message ever sent (SetNetwork: a receive needs `m in net` and never removes it) |
| `sb`, `acked` | the sender's window base, and the numbers it has seen acknowledged |
| `Rcv(rb, buf, out)` | the receiver: `rb` the next number it expects, `buf` a map from number to payload for packets held out of order, `out` what it has delivered |
| `DeliverRun(r)` | while `rb` is in `buf`: append `buf[rb]` to `out`, remove `rb` from `buf`, add 1 to `rb` |
| `m.Data?`, `m.Ack?` | which kind of message `m` is |
| `m[k := v]`, `m - {k}`, `m.Keys` | a map with key `k` set to `v`; the map without key `k`; the set of keys |
| `out <= input` | `out` is a prefix of `input` |
| `IsTrace(t)` | `t` is a run: `t[0]` satisfies `Init`, and `Next` holds between consecutive states |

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H084` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call or step that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** `Inv` or `Safety` | Dafny unfolded the predicate and names the conjunct that failed | in `InvNext`: an action broke that conjunct, so `Inv` needs a fact that keeps it (often about messages in flight) |
| a precondition for this call could not be proved (+ related location: a `requires`) | at the call, the verifier does not know the callee's `requires` | the conjunct of `Inv` (or the earlier call) that gives it |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller in the default measure | a `decreases` clause with a measure that shrinks (R3) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not give its `ensures` | the call inside the body that gives it (R7) |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement with several calls and no `ensures` | add `ensures Q(k)` to the `forall` statement (the checker rejects warnings) |
| Warning: Could not find a trigger for this quantifier | a quantifier Dafny cannot instantiate, such as a binding `if` over `t[k - 1]` | name the terms first (`var g := t[k - 1];`), or add the missing `ensures` |
| upper bound below lower bound or above length of sequence | a slice `input[..rb]` with `rb` not known to be at most `\|input\|` | state the bound earlier (a conjunct before the slice) |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |
| *N* verified, 5 errors, with more failures expected | Dafny reports at most five errors per lemma | fix those, and the next ones appear |

---

## Part 1 · `Inv`

Statement: write the inductive invariant. It must hold at `Init`, be kept by every action (the
milestone `InvNext`), and give `Safety` (`InvSafe`). `Safety` itself is not inductive: a delivery
appends `buf[rb]` to `out`, and `out <= input` says nothing about what `buf[rb]` is. The SKELETON
names five roles. The buffer and message conjuncts talk about maps and sets; the map operations
`DeliverRun` uses are known to Dafny by themselves:

**R1 · map update `m[k := v]` and map removal `m - {k}`** change the **context** with no help: the
keys are `m.Keys + {k}` and `m.Keys - {k}`, and every other key keeps its value. So conjuncts of
the form `forall k :: k in buf ==> P(k, buf[k])` survive buffering and delivering once `P` holds
for the new entry. Placeholders: `m: map<nat, int>`, `k: nat`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert m[k := v].Keys == m.Keys + {k};` | ✓ known |
| probe `assert (m - {k}).Keys == m.Keys - {k};` | ✓ known |
| probe `assert forall j :: j in m - {k} ==> (m - {k})[j] == m[j];` | ✓ known |
| probe `assert k !in m - {k};` | ✓ known |

The first error you will meet with a weak `Inv` is in `InvNext`, with a related location inside
`Inv`: that conjunct was broken by some action. Ask which fact about messages in flight (or about
`acked`) would have kept it. The roles that need the most thought are the Ack conjuncts: an
`Ack(k)` is evidence that the receiver had packet `k`, and `rb` not being in `buf` is what turns
"`sb` is acked" into "`sb < rb`".

## Part 2 · `DeliverRunOk` (milestone)

Statement: what `DeliverRun` does to a receiver whose buffer holds true payloads: `rb` only grows
and stays within `input`, `out` is still `input[..rb]`, the new `rb` is not buffered, and what
remains in the buffer was there before, above the new `rb`, with the same payload. `DeliverRun` is
recursive, so its properties take an induction that follows it.

**R2 · a recursive lemma call that follows a recursive function** changes the **context**: the
lemma's `ensures` at the function's next call becomes known (the induction hypothesis). Dafny
unfolds `Climb(lo, a)` one level by itself; the call supplies the rest. `{:induction false}` keeps
Dafny from finding the hypothesis on its own, so the call is visibly the step. Placeholders:
`Climb(lo, a)`, the first number at or above `lo` that is not in the set `a`; it removes each number
it passes, as `DeliverRun` removes each key it delivers.

| Experiment | Verifier |
|---|---|
| probe `assert Climb(lo, a) == Climb(lo + 1, a - {lo});` | ✓ known |
| probe `assert Climb(lo + 1, a - {lo}) !in a - {lo};` | ✗ unknown |
| off R2 `R2_climb(lo + 1, a - {lo});` | ✗ postcondition `ensures lo <= Climb(lo, a) && Climb(lo, a) !in a` · ✗ postcondition `ensures lo <= Climb(lo, a) && Climb(lo, a) !in a` |

One error per conjunct of the `ensures`. The two conjuncts need each other: "the result is not in
`a`" alone is not inductive, because the hypothesis says the result is not in `a - {lo}`, and only
"the result is at least `lo + 1`" rules out `lo`.

**R3 · `decreases |a|` on the lemma** changes the **goal list**: every recursive call must make the
measure smaller. With no `decreases`, a lemma's measure is its parameters in order, `(lo, a)`, and
`lo` comes first: the call passes `lo + 1`, which is bigger. Copy the function's own measure. In
the exercise the default measure is `(r, input)`, and `Rcv(r.rb + 1, …)` is not smaller than `r`;
the buffer is. Placeholders: as in R2.

| Experiment | Verifier |
|---|---|
| off R3 `decreases \|a\|` | ✗ termination `R3_measure(lo + 1, a - {lo});` |

The milestone's statement is enough for the parts of `Inv` about `out` and the buffer, but not for
the Ack conjuncts: they need "every number the receiver had before (below the old `rb`, or in the
old `buf`) it still has after". The solution adds that as a second `ensures`.

## Part 3 · `InvNext` (milestone)

Statement: every action keeps `Inv`. `SendData`, `RecvAck` and `Slide` need nothing (Dafny
unfolds `Next` and handles each by itself). `RecvData` applies `DeliverRun`, which Dafny cannot
see through, so it needs `DeliverRunOk` at the right receiver. But that receiver mentions the
message, which `Next` hides inside `exists m: Msg :: RecvData(s, s', m)`.

**R4 · `if x: T :| P(x) { … }`** (a binding `if`) changes the **context** inside its block: `x` is a
value with `P(x)`. A lemma can only be called at a named value, so the binding `if` names the
witness. When no such `x` exists, the block is skipped and the other actions are handled after it.
Placeholders: the toy machine `G(lo, a)` with actions `Put(x)` (add `x`, then `lo := Climb(lo, a)`)
and `Skip`, and `GNext` their disjunction.

| Experiment | Verifier |
|---|---|
| probe `assert Put(g, g', x);` | ✓ known |
| off R4 `R2_climb(g.lo, g.a + {x});` | ✗ postcondition `ensures g'.lo !in g'.a` |

## Part 4 · `SubCard` (milestone)

Statement: a subset is no bigger than the set it is in. Dafny knows the size of `A - {x}` and
`A + {x}`, but proves no size relation between two different sets by itself.

**R5 · `var x :| x in a;`** changes the **context**: `x` is some element of the nonempty set `a`.
Then `|a - {x}| == |a| - 1` is known, and a recursive call on smaller sets gives the induction
hypothesis. The default measure works here (`a - {x}` is a proper subset of `a`). Placeholders:
`a b c: set<int>` with `a <= b + c`: every element of `a` is in `b` or in `c`.

| Experiment | Verifier |
|---|---|
| probe `assert \|a - {x}\| == \|a\| - 1;` | ✓ known |
| off R5 `R5_cover(a - {x}, b - {x}, c - {x});` | ✗ postcondition `ensures \|a\| <= \|b\| + \|c\|` |

Remove `x` from every set in the call: the `requires` must still hold, and the sizes on the right
must drop when the size on the left does.

## Part 5 · `InvSafe` (milestone)

Statement: `Inv` gives `Safety`. The prefix part follows from `out == input[..rb]`, and `sb <= rb`
is a conjunct. The buffer bound is a size, so it needs the induction of Part 4.

### Worked combination

**W1 · R5 + a set literal:** a set of numbers that all lie in `[lo, lo + 3)` has at most 3
elements. The window has a fixed size, so it is the literal `{lo, lo + 1, lo + 2}`. Dafny knows the
literal's size and that the set is inside it; what it does not know is that a subset is no bigger.
`R5_cover` with `c = {}` supplies that.

| Experiment | Verifier |
|---|---|
| probe `assert \|{lo, lo + 1, lo + 2}\| == 3;` | ✓ known |
| probe `assert a <= {lo, lo + 1, lo + 2};` | ✓ known |
| probe `assert \|a\| <= \|{lo, lo + 1, lo + 2}\|;` | ✗ unknown |
| off W1 `R5_cover(a, {lo, lo + 1, lo + 2}, {});` | ✗ postcondition `ensures \|a\| <= 3` |

## Part 6 · `TraceInv` (milestone)

Statement: `Inv` holds at every state of a run. An induction on the index `k`.

**R6 · induction along a trace** changes the **context**: in a `{:induction false}` lemma about
`t[k]`, the recursive call at `k - 1` makes the `ensures` known at the previous state, and the
one-step lemma across `t[k - 1]` to `t[k]` carries it forward. At `k = 0` the initial state gives
it with no step. Placeholders: `GTrace(t)`, a run of the toy machine from `G(0, {})`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_trace(t, k - 1);` | ✗ precondition `requires g.lo !in g.a && GNext(g, g')` |
| off R6 `R4_next(t[k - 1], t[k]);` | ✗ postcondition `ensures t[k].lo !in t[k].a` |

Without the recursive call the error is at the one-step call: its `requires` (the invariant at
`t[k - 1]`) is not known.

### Worked combination

**W2 · R2 + R4 + R6:** `lo` never goes down along a run. Induction on `k` (R6). Across one step,
`Skip` moves `lo` up by itself; for `Put`, the binding `if` names `x` (R4), and R2's first `ensures`
at that `x` says `Climb` does not go below its start. The two states are named first: a binding `if`
over `Put(t[k - 1], t[k], x)` has no trigger, which the checker rejects.

| Experiment | Verifier |
|---|---|
| off W2 `W2_up(t, j, k - 1);` | ✗ postcondition `ensures t[j].lo <= t[k].lo` |
| off W2 `R2_climb(g.lo, g.a + {x});` | ✗ postcondition `ensures t[j].lo <= t[k].lo` |

## Part 7 · `TraceSafe`

Statement: every state of every run is `Safe`. `{:induction false}` is on the frozen lemma, so
Dafny tries no induction itself; the per-index facts come from `TraceInv` and `InvSafe`.

**R7 · `forall k | R(k) { L(k); }`** (a `forall` statement) changes the **context**: it calls `L`
at every `k` with `R(k)`, all at once, and afterwards `forall k :: R(k) ==> (L's ensures at k)` is
known. With several calls in the body, write `forall k | R(k) ensures Q(k) { L1(k); L2(k); }`.
Placeholders: `t: seq<G>`, `R(k)` = `0 <= k < |t|`, `L` = `R6_trace(t, ·)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < \|t\| ==> t[k].lo !in t[k].a;` | ✗ unknown |
| off R7 `forall k \| 0 <= k < \|t\| { R6_trace(t, k); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> t[k].lo !in t[k].a` |

## Traps

- **Delivery must happen inside the receive.** If buffering and delivering were separate actions,
  `Safety` is false: with `input = [7]`, the sender sends `Data(0, 7)`, the receiver buffers it
  (still `rb = 0`) and sends `Ack(0)`, the sender records the ack and slides to `sb = 1 > rb`. This
  4-step trace was checked on a copy of the model with the delivery taken out of `RecvData` (the
  verifier proves `!Safety` at its end). With `DeliverRun` inside `RecvData`, `rb` is never in
  `buf` after a step, and that is the conjunct that stops `Slide`.
- **Which window bounds the buffer.** The receiver's guard `m.sn < rb + W` does: on a copy of the
  solution with the sender's window `sb <= k < sb + W` deleted from `SendData`, everything still
  verifies. Deleting the receiver's guard instead makes `InvNext` fail at the window conjunct (with
  the H2 `Inv`). The sender's window would also bound it (since `sb <= rb`), but `Inv` would then
  need "every `Data` in flight is below `sb + W`". With neither window, the receiver could buffer
  packets 1 to 5 while it waits for 0. The `k !in acked` guard is not needed for safety either (a
  copy without it verifies): it saves bandwidth.
- **Ack only what you have.** On a copy where `RecvData` acks a packet beyond the window without
  buffering it, `InvNext` fails at the Ack-in-flight conjunct (with the H2 `Inv`). While the sender
  keeps its window no such packet is ever sent, but the H2 `Inv` does not record that; an ack for a
  packet the receiver does not hold would let `Slide` pass `rb`. That is why `RecvData`'s guard
  covers the ack too.
- **Put the bound on `rb` before the slice.** `out == input[..rb]` is well-formed only when
  `rb <= |input|` is known; a conjunct order with the slice first gives "upper bound below lower
  bound or above length of sequence".
- **`{:induction false}` on `DeliverRunOk`.** Without it, once `decreases |r.buf.Keys|` is there,
  Dafny's automatic induction proves the milestone with an empty body (measured on a copy). That is
  a correct proof, but it hides the induction this part teaches.
- **`SubCard`: remove the element from both sets.** `SubCard(a - {x}, b)` keeps the `requires` but
  leaves `|b|` unchanged, and the postcondition fails at the `if`.
- **A `forall` statement with two calls needs `ensures`.** Without it Dafny warns "the conclusion of
  the body of this forall statement will not be known outside the forall statement" (and finds no
  trigger), the checker rejects the warnings, and the lemma's postcondition fails.
- **A binding `if` over `t[k - 1]` has no trigger.** Name the states first:
  `var g, g' := t[k - 1], t[k]; if x: nat :| Put(g, g', x) { … }` (W2). In `InvNext` the states are
  parameters, so `if m: Msg :| RecvData(s, s', m)` is fine.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: look for the missing conjunct or call, not a bug in the model.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| map keys after an update or a removal | known: `m[k := v].Keys == m.Keys + {k}`, `(m - {k}).Keys == m.Keys - {k}` | R1 |
| a fact about a recursive function's result | `lemma {:induction false}` whose body calls itself where the function does: `if lo in a { R2_climb(lo + 1, a - {lo}); }` | R2 |
| termination when the arguments do not shrink | the function's own measure: `decreases \|a\|` | R3 |
| use the witness of an `exists` inside `Next` | `if x: nat :\| Put(g, g', x) { R2_climb(g.lo, g.a + {x}); }` | R4 |
| a size bound between two sets | `var x :\| x in a; R5_cover(a - {x}, b - {x}, c - {x});` | R5 |
| the size of a set inside a fixed window | the window as a literal `{lo, lo + 1, lo + 2}`, then a subset lemma | W1 |
| an invariant at every index of a run | `if k > 0 { R6_trace(t, k - 1); R4_next(t[k - 1], t[k]); }` | R6 |
| a lemma at every index | `forall k \| 0 <= k < \|t\| { R6_trace(t, k); }`; two calls: add `ensures Q(k)` | R7 |
| which conjunct an action broke | the "this proposition could not be proved" related location in `InvNext` | |
| Safety in every state of a run | `Inv` with `Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safety`, then induction on the index | R6, R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
