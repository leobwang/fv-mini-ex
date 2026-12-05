# M143 · Incremental credits are conserved: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, `if`, datatypes and
datatype update `d.(f := v)`, sequences, concatenation `s + t` and slices `s[1..]`,
`forall`/`exists`. **New here:** a conservation law as an inductive invariant, a protocol over
reliable FIFO channels, sequence extensionality to unfold a head-recursive function on `s + t`,
induction along a sequence in a helper lemma, `{:induction false}`, and naming an action's
parameter with a guarded such-that `if x :| P(x) { … }`.

**The domain in one paragraph.** Credit-based flow control keeps a fast sender from overrunning a
receiver's buffer. The receiver starts the sender with one credit per free buffer slot. The sender
spends one credit per packet and stops at zero, and the receiver hands credits back as the
application drains slots. With **incremental** credits, each return message says "here are n more"
(Fibre Channel's R_RDY returns one, HTTP/2's WINDOW_UPDATE an increment of any size). The safety
argument is a conservation law: every slot is in exactly one place (an unspent credit at the
sender, a packet on the wire, a full slot, or a credit on its way back), so the buffer can never
hold more than `B` packets. The law holds only if neither channel loses or duplicates messages
(a lost packet or credit breaks the `==`, and a packet or credit that arrives twice can overflow
the buffer), which is why the exercise uses reliable FIFO channels (see Traps for what goes wrong
otherwise).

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M143` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call or step that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** a predicate (the `==` of `Inv`) | Dafny unfolded the predicate in the `ensures` and names the part that failed | read that part: for `Inv`, one of its four terms is not known after the step |
| the error is reported at an `if` or `} else {` line | that branch (path) of the lemma is the one that fails | add the missing step on that branch |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var x :\| P(x);` needs "some `x` has `P(x)`", and that is not known there | use `if x :\| P(x) { … }`, which needs no proof of existence (R3) |
| value does not satisfy the subset constraints of 'nat' | a `nat` field gets a value that may be negative | the guard that keeps it at or above 0 |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `InvNext`

Statement: from `Inv(s)` and `Next(s, s')` prove `Inv(s')`. `Inv` is frozen, and `InvInit` and
`InvSafe` are already proved, so with `InvNext` the three obligations of an inductive invariant are
complete: `Inv` holds initially, every step keeps it, and it implies `Safety`, so `Safety` holds in
every reachable state. Each action moves units between the four terms of `Inv` (`Send` from
`credits` to `|wire|`, `Arrive` from `|wire|` to `|buf|`, `Free(n)` from `|buf|` to `Sum(ret)`,
`Return` from `Sum(ret)` to `credits`). Dafny follows a move by itself when it can evaluate every
term after the step. `Sum` is defined from the head of the sequence, so a change anywhere else in
`ret` is a fact Dafny cannot see without an induction.

### Unfolding a head-recursive function on a concatenation

**R1 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. A function that peels off
the first element (`Odds` in the guide, `Sum` in the exercise) unfolds `Odds(s + t)` to the head's
count plus `Odds((s + t)[1..])`. To relate that to `s[1..]`, Dafny needs "`s + t` without its head
is `s[1..] + t`". It does not see that by itself. The assert makes it compare the two sequences
element by element (extensionality), and afterwards the two terms are known to be equal.
Placeholders: `s t: seq<int>` with `|s| > 0`; `Odds(s)` counts the odd elements of `s`.

| Experiment | Verifier |
|---|---|
| off R1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Odds(s + t) == (if s[0] % 2 == 1 then 1 else 0) + Odds(s[1..] + t)` |

### Induction along a sequence

**R2 · a recursive lemma call `R2_concat(s[1..], t);`** changes the **context**: the lemma's own
`ensures` at the shorter sequence, `Odds(s[1..] + t) == Odds(s[1..]) + Odds(t)`, becomes known.
That is the induction hypothesis. With R1's unfolding of `Odds(s + t)` (here the call
`R1_peel(s, t);`) and Dafny's own unfolding of `Odds(s)`, the `ensures` at `s` follows.
`{:induction false}` on the lemma stops Dafny from finding the hypothesis on its own (automatic
induction), so the call is visibly the step. The base case `s == []` needs `[] + t == t`, again a
sequence equality Dafny checks only when asked. With a one-element `t = [x]` that base case needs
no help. Placeholders: `s t: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `R1_peel(s, t);` | ✗ postcondition `ensures Odds(s + t) == Odds(s) + Odds(t)` |
| probe `assert Odds(s[1..] + t) == Odds(s[1..]) + Odds(t);` | ✗ unknown |
| off R2 `R2_concat(s[1..], t);` | ✗ postcondition `ensures Odds(s + t) == Odds(s) + Odds(t)` |
| off R2 `assert s + t == t;` | ✗ postcondition `ensures Odds(s + t) == Odds(s) + Odds(t)` |

The probe sits just after `R1_peel(s, t);` and before the recursive call: the unfolding is known,
but the hypothesis about the rest is not. Only the call supplies it. Each `off` row's error is
reported at the branch that lost its step (`if |s| > 0 {` or `} else {`).

### Naming an action's parameter

**R3 · `if t: T :| P(t) { L(t); }`** changes the **context**: on the path where some `t` with
`P(t)` exists, Dafny picks one, names it `t`, and adds `P(t)`; the body can then call a lemma at
`t`. Where no such `t` exists, the body is skipped. A hypothesis such as `Next(s, s')` hides an
action's parameter under an `exists`, and a lemma call needs that parameter by name. The form
without `if`, `var t: T :| P(t);`, instead puts "some `t` has `P(t)`" on the **goal list**: it
fails when the hypothesis is a disjunction whose other side gives no such `t`. Placeholders:
`a b: seq<int>`; `Glue(a, b, t)` says `b == a + t`; the hypothesis is
`Odds(a) == 0 || exists t :: Glue(a, b, t)`.

| Experiment | Verifier |
|---|---|
| probe `var u: seq<int> :\| Glue(a, b, u);` | ✗ unknown ("cannot establish the existence of LHS values that satisfy the such-that predicate") |
| off R3 `if t: seq<int> :\| Glue(a, b, t) { R2_concat(a, t); }` | ✗ postcondition `ensures Odds(a) <= Odds(b)` |

### Worked combination

**W1 · R1 + R2 + R3:** two lists `p.x` and `p.y`, and two moves. `Flip(p, q)` swaps the lists;
Dafny checks it by itself. `Shift(p, q, k)` moves the first `k` elements of `p.x` to the end of
`p.y`. The total count of odd elements is the same after either move. For `Shift`, `W1_shift`
names `k` (R3), splits `p.x` into `p.x[..k]` and `p.x[k..]` with an extensionality step (R1), and
uses the concatenation fact (R2) twice: once for the split of `p.x`, once for the new `p.y`.

| Experiment | Verifier |
|---|---|
| off W1 `assert p.x[..k] + p.x[k..] == p.x;` | ✗ postcondition `ensures Odds(q.x) + Odds(q.y) == Odds(p.x) + Odds(p.y)` |
| off W1 `R2_concat(p.x[..k], p.x[k..]);` | ✗ postcondition `ensures Odds(q.x) + Odds(q.y) == Odds(p.x) + Odds(p.y)` |
| off W1 `R2_concat(p.y, p.x[..k]);` | ✗ postcondition `ensures Odds(q.x) + Odds(q.y) == Odds(p.x) + Odds(p.y)` |

Each error is reported at `if k: int :| Shift(p, q, k) {`: the `Shift` path fails and the `Flip`
path does not. The exercise has the same shape, with four actions instead of two. Find the one
whose effect on `Sum` Dafny cannot see, state the fact it needs as a helper, and call it at that
action's parameter.

## Traps

- **Three of the four actions need nothing.** `Send` and `Arrive` leave `ret` alone, and `Return`
  removes the head of `ret`, where `Sum` unfolds by itself. Only the action that adds to the far
  end of `ret` needs a helper. Call it at the `ret` *before* the step: called at `s'.ret`
  instead, `InvNext` still fails with the stub's message and related locations (ensures
  `Inv(s')`, the `==` of `Inv`), but the error is now reported at the `{` of your `if n … :| …`
  line: the Free branch is the path that still lacks the fact.
- **A duplicating network breaks conservation.** Over a SetNetwork (receive never removes), one
  `Credit(1)` can be received twice. From `Init`: send, arrive, free 1 (credits 3, one `Credit(1)`
  in flight), then receive that credit twice (credits 5), and five packets can reach a 4-slot
  buffer, so `Safety` is false. On a copy of the finished solution with an extra action
  `DupCredit` (`ret := ret + [ret[0]]`), `tools/check-file <copy>` reports `InvNext` failing even
  with the helper called for it (one postcondition error, related location the `==` of `Inv`).
  Real protocols that run over such networks send **absolute** limits instead ("you may have sent
  up to L packets in total": InfiniBand's FCCL, the right edge of TCP's window). A duplicate of an
  absolute limit changes nothing.
- **A lossy channel leaks credits.** With a `DropAt` action on `ret` (LossyFifo), a lost
  `Credit(n)` takes `n` slots out of circulation forever. The buffer still never overflows, but
  `Inv`'s `==` is false after the loss, and `InvNext` fails on such a copy. With enough losses the
  sender stalls at zero credits. Fibre Channel's credit recovery (BB_SC) exists for this reason.
- **The guard `s.credits > 0` is what makes the sender stop.** Without it, the spec itself is
  rejected: "value does not satisfy the subset constraints of 'nat'" at `credits := s.credits - 1`,
  since `credits` is a `nat`. The guard is the "send only while holding a credit" rule.
- **`var n :| …` needs a Free step to exist.** `Next` may be any of the four actions, so
  `var n: nat :| Free(s, s', n);` fails with "cannot establish the existence of LHS values that
  satisfy the such-that predicate". Use the guarded form (R3).
- **Automatic induction can hide the step.** Without `{:induction false}` on your helper, Dafny's
  automatic induction may verify it with the extensionality step alone and no recursive call.
  That proof is fine, but it hides the induction. With `{:induction false}` the call is needed.
  Even without the attribute, an empty helper body fails: Dafny does not prove the fact about
  `Sum` of a longer channel with no help at all.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: look for the missing fact (usually a helper about a recursive function), not a bug in
  the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a head-recursive function on `s + t` | `assert (s + t)[1..] == s[1..] + t;` | R1 |
| the base case `[] + t` | `assert s + t == t;` | R2 |
| the induction step along a sequence | `R2_concat(s[1..], t);` inside `if \|s\| > 0 { … }`, lemma marked `{:induction false}` | R2 |
| name the parameter of one action hidden in `exists` | `if t: seq<int> :\| Glue(a, b, t) { R2_concat(a, t); }` | R3 |
| split a sequence at `k` | `assert p.x[..k] + p.x[k..] == p.x;` | W1 |
| Safety in every reachable state | `Inv` with `Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safety` | |
| which part of the invariant failed | the "this proposition could not be proved" related location | |
| which action failed | the line the error is reported at (an `if` names its branch) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
