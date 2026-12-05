# H082 · Alternating-bit protocol over a lossy FIFO: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R3 and R4
also have steps inside the predicates `LiftInv` and `HInv`). Toggle its step and watch the same
errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices `s[1..]`, `s[..j]`, `forall`/`exists`, `if`. A protocol as a
state machine (`Init`, one predicate per action, `Next`, `Safety`) and the three obligations of an
inductive invariant, as in M138. **New here:** designing the inductive invariant yourself, a
disjunction of phases, a block shape over two positions of a queue, the queue operations of a
lossy FIFO channel, and an induction over the indices of a trace with a `forall` statement.

**The domain in one paragraph.** The alternating-bit protocol (Bartlett, Scantlebury and
Wilkinson, 1969) is stop-and-wait retransmission with 1-bit sequence numbers. The sender
repeats its current item until an ack with the item's bit comes back, then moves on and flips the
bit. The receiver accepts a copy only when its bit is the one it expects next, and acks every copy
it takes, accepted or not, with the copy's own bit. One bit is enough only because the queues are
FIFO: an old copy can wait in front of the new ones, never behind them. M140 shows the same
protocol delivering a wrong value once the network may reorder. Loss is allowed here (a corrupted
message is assumed caught by a checksum, which turns corruption into loss). The exercise proves
`out <= input` in every reachable state, for any input stream and any pattern of losses and
retransmissions; whether the transfer ever finishes (liveness) is not part of it.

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H082` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the call or conjunct that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** `Inv` at a conjunct | in `InvNext`: some step, from some state `Inv` allows, breaks that conjunct | a new conjunct that rules out that state (R4) |
| related location: the first line of the **last disjunct** `\|\| (…)` | the whole disjunction failed after some step; Dafny never says which fact inside which disjunct | in a copy, assert the fact you suspect for one case and one action (Part 3) |
| several postcondition errors on one lemma | one per conjunct of the `ensures` predicate that failed | often one conjunct of `Inv` (or one call) supplies them all |
| a precondition for this call could not be proved (at a lemma call such as `InvNext(…)`) | the lemma's `requires` (here `Inv` of the earlier state) is not known there; one error per conjunct | the call that gives it: the induction hypothesis (R5) |
| assertion might not hold | the asserted fact is not known there (a probe, or a localizing assert) | the step or conjunct that would supply it |
| Warning: Could not find a trigger for this quantifier | a `forall x :: x in c[..j] + c[j + 1..] ==> …` has no term to trigger on. Warnings fail the checker | name the new queue (`d == c[..j] + c[j + 1..]`, as `DropAt` names `c'`) and quantify over `x in d` |

---

## Part 1 · `Inv`

Statement: `Inv` is yours; its body is `true` in the stub, which makes `InvInit` and `InvNext`
pass and `InvSafe` fail. `Safety` (`out <= input`) holds in every reachable state but is not
inductive: from a state where, say, `dc` holds a copy with the expected bit and a wrong value,
`Deliver` breaks it. `Inv` is `Safety` plus the facts that rule such states out, and each of those
facts must itself be kept by every step. The state is small (the sender's index `i`, the
receiver's `out`, and the two queues), but what the queues may contain depends on how far the
receiver has got, so `Inv` is a case split.

### The queue operations

**R1 · `c + [m]`, `c[1..]` and `c[..j] + c[j + 1..]`** change the **context**. These are a lossy
FIFO's three operations: send, receive the head, and lose element `j`. Dafny knows by itself their
lengths and where each old element sits now (the index facts). A fact written with membership,
`forall x :: x in c ==> P(x)`, does not always carry over to the shorter queue in a small lemma:
the step says that every element of the new queue was in the old one. In the exercise's
`InvNext`, the solution's membership conjuncts carry over with no step (other index terms in the
proof trigger it), so this is the fix to try when a membership conjunct of your `Inv` is reported
broken after `Deliver`, `GetAck` or a loss. Placeholders: `c d: seq<int>`, `m: int`, `j: nat`, the
fact `x > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < \|c\| - 1 ==> c[1..][k] == c[k + 1];` | ✓ known |
| off R1 `assert forall x :: x in c[1..] ==> x in c;` | ✗ postcondition `ensures forall x :: x in c[1..] ==> x > 0` |
| probe `assert \|d\| == \|c\| - 1;` | ✓ known |
| probe `assert forall k :: j <= k < \|d\| ==> d[k] == c[k + 1];` | ✓ known |
| off R1 `assert forall x :: x in d ==> x in c;` | ✗ postcondition `ensures forall x :: x in d ==> x > 0` |
| probe `assert forall x :: x in c + [m] ==> x > 0;` | ✓ known |
| probe `assert (c + [m])[\|c\|] == m;` | ✓ known |

Appending needs nothing: the new element is the only new member.

### A block shape over a queue

**R2 · `forall j, l :: 0 <= j < l < |c| && c[j] ==> c[l]`** (the guide's `UpOnly`) changes the
**context**: a fact about every pair of positions, "a true is never followed by a false", so `c`
is some falses and then some trues. Dafny keeps it by itself through appending a true, removing
the head, and dropping any one element, and it tells by itself that a true head makes every
element true. Appending a false is the one operation that can break it. Building the shape from a
membership fact ("every element is false, so appending a true gives the shape") needs the step,
which restates membership as a fact at each index `k`. Placeholders: `c: seq<bool>`, `j: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert UpOnly(c + [true]);` | ✓ known |
| probe `assert UpOnly(c[1..]);` | ✓ known |
| probe `assert UpOnly(c[..j] + c[j + 1..]);` | ✓ known |
| probe `assert c[0] ==> forall k :: 0 <= k < \|c\| ==> c[k];` | ✓ known |
| probe `assert UpOnly(c + [false]);` | ✗ unknown |
| off R2 `assert forall k :: 0 <= k < \|c\| ==> c[k] in c;` | ✗ postcondition `ensures UpOnly(c + [true])` |

In the exercise the shape is about the bit field of the messages in a queue, which is what
`TwoBlocks` (Part 2) names. In the solution, building it after a `Deliver` from a membership fact
about `ac` needed no step.

### An invariant with phases

**R3 · `|| (phase 1 facts) || (phase 2 facts)`** changes the **goal**: after each step, Dafny must
show ONE of the disjuncts, and it may use the one that held before. A phase says exactly where the
machine stands (here, how far `hi` is ahead of `lo`), which a single fact such as `GSafe` cannot:
`GSafe` alone is not kept (the probe; `Catch` from `lo == hi` would give `lo > hi`). Dropping a
disjunct leaves a phase the lift really reaches outside the invariant. When a disjunction fails,
the related location is the first line of its last disjunct, here the disjunct that is left.
Placeholders: the lift `G(lo, hi, up)` with `GInit` (`G(0, 0, false)`), `GRaise` (`hi` up 2,
`up` true), `GCatch` (`lo` up 2, `up` false), `GSafe` (`lo <= hi`) and the invariant `LiftInv`.
`W1_inv` (Part 4) also uses `LiftInv`, so it fails too.

| Experiment | Verifier |
|---|---|
| probe `lemma R3_safe_only(g: G, g': G) requires GSafe(g) && GNext(g, g') ensures GSafe(g') {}` | ✗ postcondition `g.lo <= g.hi` |
| off R3 `\|\| (!g.up && g.lo == g.hi)` | ✗ postcondition `ensures LiftInv(g)` · ✗ postcondition `ensures LiftInv(g')` · ✗ postcondition `ensures LiftInv(t[k])` |
| off R3 `\|\| (g.up && g.hi == g.lo + 2)` | ✗ postcondition `ensures LiftInv(g')` · ✗ postcondition `ensures LiftInv(t[k])` |

In the exercise the phases are about the receiver against the sender, and each phase also says
what each queue may hold.

### Finding the missing conjunct

**R4 · a supporting conjunct** changes the **goal list** of the next-state lemma: the lemma may
assume it of the old state and must prove it of the new one, and in exchange it lets another
conjunct survive a step. `Sorted` alone is not kept, because `Put` appends `top` and nothing says
`top` is at least every element; the R4 conjunct says so, and it is itself kept by every step.
Without it, the error names the conjunct a step BROKE (`Sorted`'s body, as a related location),
not the one that is missing. Read it as: "which step breaks this line, from which state the
invariant allows? What fact about the old state would rule that state out?" Placeholders: the
queue `H(xs, top)` with `Put` (`xs + [top]`), `Bump` (`top + 1`), `Take` (`xs[1..]`) and `Lose`
(drop one), the invariant `HInv`.

| Experiment | Verifier |
|---|---|
| off R4 `&& (forall k :: 0 <= k < \|h.xs\| ==> h.xs[k] <= h.top)` | ✗ postcondition `forall j, l :: 0 <= j < l < \|xs\| ==> xs[j] <= xs[l]` |

In the exercise the conjunct a missing fact breaks is often the role-1 or role-2 conjunct, or the
last disjunct: start from `Inv := Safety` and add one fact per failure.

## Part 2 · `TwoBlocks` (milestone)

Statement: `TwoBlocks(c, y)` says the bits in `c` are some copies with bit `!y`, then some with
bit `y` (either part may be empty). It is R2's shape on the field `b` of a `Msg`; both message
kinds have that field, so one predicate serves both queues. Dafny keeps it through every queue
operation by itself, as in R2, and a head with bit `y` makes every bit `y`. Left `true` in the
solution, `InvNext` fails once, at the last disjunct of `Inv`.

## Part 3 · `InvInit`, `InvNext`, `InvSafe` (milestones)

Statement: the three obligations of an inductive invariant: `Init ==> Inv`, `Inv` and one `Next`
step give `Inv` after it, `Inv ==> Safety`. With the solution's `Inv`, all three verify with
empty bodies: `Next` is in the `requires`, and Dafny unfolds every action and checks every
conjunct. An `Inv` phrased otherwise may need a step in `InvNext`, such as R1's assert for a
membership conjunct reported broken after a receive or a loss. Until then they are your test
harness. Each `InvNext` error is a step that breaks a conjunct from
a state your `Inv` allows (R4); when the related location is the last disjunct (R3), say which
case and which action you suspect and assert the fact in a copy:

```
if |s.out| == s.i && Deliver(s, s') { assert <the fact you expect of s'>; }
```

On the solution without the `dc` order of the first case, such an assert of the second case's
`dc` fact gives one error, "assertion might not hold", and the postcondition error goes: that
fact was the one missing.

## Part 4 · `TraceInv` (milestone) and `TraceSafe`

Statement: `Safety` at every index of every trace. `IsTrace(t)` links each `t[k]` to `t[k + 1]` by
`Next`, so `Inv` holds at every index by induction on the index, and `InvSafe` turns that into
`Safety`. `{:induction false}` on `TraceSafe` and `TraceInv` means the induction is a call you
write: the recursive call in `TraceInv`.

**R5 · `lemma {:induction false} L(t, k)` with the call `L(t, k - 1)`** changes the **context**:
`L`'s `ensures` at `k - 1` becomes known (the induction hypothesis), and with the link between
`t[k - 1]` and `t[k]` Dafny gets it at `k`. Then **`forall k | R(k) { L(t, k); }`** calls the
lemma at every `k` at once, and `forall k :: R(k) ==> (L's ensures at k)` is known. That
works only when the body is a **single** lemma call: with two or more statements the body
concludes nothing unless the statement says what it proves, `forall k | R(k) ensures P(k) { … }`
(W1).
Placeholders: `t: seq<int>`, `Doubling(t)` (`t[0] == 0`, each element 2 more than the one
before), the fact `t[k] % 2 == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert t[k - 1] % 2 == 0;` | ✗ unknown |
| off R5 `R5_even(t, k - 1);` | ✗ postcondition `ensures t[k] % 2 == 0` |
| off R5 `forall k \| 0 <= k < \|t\| { R5_even(t, k); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> t[k] % 2 == 0` |

The probe sits just before the call: the hypothesis is not known until the call.

### Worked combination

**W1 · R3 + R5:** `GSafe` in every state of every run of the lift. `W1_inv` proves `LiftInv` at
every index by induction on `k` (R5). At `0` it comes from `GInit`, at `k` from `k - 1` and the
`GNext` step between them, both of which Dafny unfolds by itself here, as `R3_init` and `R3_next`
show. `W1_safe` applies it at every index with a `forall` statement whose body has two calls,
`W1_inv(t, k)` and then `LiftSafe(t[k])` (`LiftInv` gives `GSafe`). Because the body is more than
one call, the statement needs **`ensures GSafe(t[k])`**: without it, Dafny warns "the conclusion
of the body of this forall statement will not be known outside the forall statement; consider
using an 'ensures' clause" (and "Could not find a trigger for this quantifier"), and `W1_safe`'s
`ensures` is not proved.

| Experiment | Verifier |
|---|---|
| off W1 `W1_inv(t, k - 1);` | ✗ postcondition `ensures LiftInv(t[k])` |
| off W1 `ensures GSafe(t[k])` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> GSafe(t[k])` |
| off W1 `W1_inv(t, k);` | ✗ precondition `requires LiftInv(g)` |

The first row also prints the two warnings above (`tools/check-file` shows them; warnings fail
the checker). With the `ensures` kept and the body empty, the error is instead "possible violation
of postcondition of forall statement".

The exercise is the same shape, with `InvInit`, `InvNext` and `InvSafe` as the facts about one
state or one step, `TraceInv` in the role of `W1_inv`, and `InvSafe` also in the role of
`LiftSafe`. Without its recursive call, the
call `InvNext(t[k - 1], t[k])` reports "a precondition for this call could not be proved", once
per conjunct of `Inv`.

## Traps

- **FIFO is load-bearing.** Add a step that swaps two neighbours in `dc`
  (`s' == s.(dc := s.dc[j := s.dc[j + 1]][j + 1 := s.dc[j]])`) to `Next` on a copy of the solution:
  `InvNext` fails (one postcondition error, related location the last disjunct of `Inv`). That is
  no weakness of the proof. An old copy can then overtake a new one, arrive when the receiver
  expects its bit again, and be delivered as the next value: M140's run.
- **Safety cannot see a stall.** A receiver that acks only the copies it accepts (`ac` unchanged
  when it drops one) still verifies with the solution's `Inv`. But if the ack of the accepted copy
  is lost, the sender retransmits forever and the receiver drops every copy without a word. That
  is a liveness bug, out of this problem's scope; the real protocol acks every copy.
- **`Inv := Safety` is the start, not the answer.** It fails `InvNext` (related locations `Inv`'s
  body and `Safety`'s body). Add facts one failure at a time (R4).
- **A failing disjunction hides its insides.** The related location is the first line of the last
  disjunct, whatever failed inside either disjunct. Localize with an assert for one case and one
  action (Part 3).
- **Only an acceptable copy's value matters.** A copy whose bit is not the one the receiver
  expects is dropped, so its value never reaches `out`. Stating values for the old copies too is
  more than `Inv` needs, and as written it is ill-formed: adding
  `forall m :: m in s.dc && m.b != Bit(s.i) ==> m.v == s.input[s.i - 1]` to the solution gives
  "index out of range" (at `i == 0`) and "destructor 'v' can only be applied to datatype values
  constructed by 'D'" (nothing says `m` is a `D`).
- **The sender may have finished.** When `i == |input|`, `input[i]` does not exist, and a copy with
  bit `Bit(i)` would be accepted by a receiver with `|out| == i`. `Inv` must rule such copies out;
  in the solution the guard `s.i < |s.input|` in the role-2 conjunct does. Without it, the solution
  gives "index out of range" in `Inv` and a postcondition error in `InvNext` (related location
  the role-1 conjunct).
- **Membership facts after a receive or a loss.** In a small lemma, `forall x :: x in c ==> P(x)`
  does not give the same for `c[1..]` or a dropped queue without the step of R1. Quantifying over
  `x in c[..j] + c[j + 1..]` directly has no trigger, a warning that fails the checker: name the
  new queue first.
- **A `forall` statement with two calls needs `ensures`.** `forall k | R(k) { L(t, k); }`
  concludes `L`'s `ensures` at every `k`, but only because the body is one call. Add a second
  call and nothing is concluded (a warning, and the lemma's own `ensures` fails) until you write
  `forall k | R(k) ensures P(k) { …; …; }` (W1).
- **`{:induction false}`.** `TraceSafe` and `TraceInv` carry it: with it, the
  recursive call in `TraceInv` is visibly the step, and deleting it gives the errors listed in the SKELETON.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows: look for the missing fact (usually a conjunct of `Inv`), not a bug in the
  statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| send, receive, lose on a FIFO queue | `c + [m]`, `c[0]` and `c[1..]`, `c[..j] + c[j + 1..]` | R1 |
| a membership fact for a shorter queue | `assert forall x :: x in c[1..] ==> x in c;` (named `d` for a drop) | R1 |
| "falses, then trues" | `forall j, l :: 0 <= j < l < \|c\| && c[j] ==> c[l]` (`UpOnly`) | R2 |
| that shape from "all false" | `assert forall k :: 0 <= k < \|c\| ==> c[k] in c;` | R2 |
| an invariant with phases | `\|\| (phase 1 facts) \|\| (phase 2 facts)`, as `LiftInv` | R3 |
| find the missing conjunct | read the related location: the conjunct a step broke | R4 |
| look inside a failing disjunct | in a copy: `if <case> && <Action>(s, s') { assert <fact of s'>; }` | |
| a fact at every index, by induction | `lemma {:induction false} R5_even(t, k)` with `if k > 0 { R5_even(t, k - 1); }` | R5 |
| that fact for all indices at once | `forall k \| 0 <= k < \|t\| { R5_even(t, k); }` | R5 |
| the same with more than one call in the body | `forall k \| 0 <= k < \|t\| ensures GSafe(t[k]) { W1_inv(t, k); LiftSafe(t[k]); }` | W1 |
| Safety in every reachable state | `Inv` with `Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safety` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
