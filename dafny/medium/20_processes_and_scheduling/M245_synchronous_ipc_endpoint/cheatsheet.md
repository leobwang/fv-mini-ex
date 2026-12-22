# M245 · Synchronous IPC endpoint (rendezvous): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and the update syntax `d.(f := v)`, discriminators `d.C?`,
ghost predicates, lemmas with `requires`/`ensures`, recursive lemma calls, sequences, slices
`q[1..]` and concatenation `q + [x]`. **New here:** a queue as a sequence inside a datatype
constructor (`SendQ(q)`), membership `x in q` after a dequeue `q[1..]` and an enqueue `q + [t]`, a
"no repeats" invariant on a queue, and the trace induction with a separate step lemma.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M245` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| … + Related location: this proposition could not be proved (inside `Safety`'s body) | the part of Safety some step BROKE. A BlockedSend or BlockedRecv line: a dequeued head is still queued, so `Inv` lacks a fact. The `0 <= x < 3` line: the tail after a dequeue is not linked to `q` | add the missing fact to `Inv` (R1), or the membership assert (R2) |
| a precondition for this call could not be proved (at the step lemma call, one per conjunct) | the trace lemma knows nothing about `tr[k - 1]` | the recursive call first (R3) |
| destructor 'q' can only be applied to datatype values constructed by 'SendQ' or 'RecvQ' | `s.ep.q` is read where the endpoint may be `Idle` | guard it: `!s.ep.Idle? ==> …` or `if !s.ep.Idle? && … { … }` |
| Warning: Could not find a trigger for this quantifier (on a `forall` statement) | the statement has an empty body and concludes nothing; warnings fail the checker | put the lemma call in its body (R4) |

---

## Part 1 · `Inv`

Statement: yours to write. A predicate on one state that holds at `Init`, is kept by every `Next`
step, and gives `Safety`. `Safety` (blocked exactly when queued, on the matching side) is not kept by
the steps on its own: a step that dequeues the head makes it run, and nothing in `Safety` says the
head is not queued a second time further back.

**R1 · a distinctness fact** changes the **context**. With
`Distinct(p)` (`forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]`) known, Dafny knows that the head
`p[0]` is not in the tail `p[1..]`, and that the tail has no repeats either: once the head is taken
out, it is gone from the queue. Without it, the same element may wait again further back.
Placeholders: the jukebox queue `p: seq<int>`, the predicate `Distinct`.

| Experiment | Verifier |
|---|---|
| off R1 `requires Distinct(p)` | ✗ postcondition `ensures p[0] !in p[1..]` |
| probe `assert Distinct(p[1..]);` | ✓ known |
| probe `assert Distinct(p + [p[0]]);` | ✗ unknown |

The first probe is why the exercise needs no extra step for the dequeued queue: the tail of a queue
without repeats has none either. The second shows the other half: appending keeps "no repeats" only
when the new element is not already queued. In the exercise, the thread that blocks is `Running`, so
`Safety` already says it is not in the queue.

## Part 2 · `Safe`

Statement: every state of every trace satisfies `Safety`. Prove it through `Inv`: a step lemma (every
step keeps `Inv`), a helper lemma by induction on the index (`Inv` at every index of the trace), and
a `forall` statement.

**R2 · `assert forall x :: x in p[1..] ==> x in p;`** changes the **context**: it links membership in
the tail to membership in `p`. Dafny does not make that link by itself, so a fact about every element
of `p` (`OnAlbum(p)`: every song is on the album) does not carry over to `p[1..]` without it. The
other direction is free: after an append, Dafny knows that `x in p + [y]` means `x in p || x == y`.
Placeholders: `p: seq<int>`, the predicate `OnAlbum`.

| Experiment | Verifier |
|---|---|
| off R2 `assert forall x :: x in p[1..] ==> x in p;` | ✗ postcondition `ensures OnAlbum(p[1..])` |
| probe `assert forall x :: x in p + [3] ==> x in p \|\| x == 3;` | ✓ known |
| probe `assert OnAlbum(p + [3]);` | ✓ known |

In the exercise the same link is the one step of the step lemma: the "only real threads are queued"
part of `Safety` after a dequeue. Dafny opens `Next`'s `exists` and the steps' `match` by itself, so
the lemma needs no binding of `t` or `m`. Write the assert for `s.ep.q` under an `if` that makes
`s.ep.q[1..]` well-formed (the endpoint is not `Idle` and its queue is nonempty).

**R3 · a recursive call on `k - 1`, then the step lemma** change the **context**. The recursive call
is the induction hypothesis, the fact at `r[k - 1]`. `JRun` already links `r[k - 1]` to `r[k]` by
`JNext`; the step lemma carries the fact across that link. Both calls are needed: the step lemma's
`requires` needs the hypothesis, and the step itself needs R2's fact, which only the step lemma
supplies. At `k == 0`, `JInit` gives the fact with no step. Placeholders: `r: seq<Box>`, `k: nat`,
the step lemma `JStep`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_run(r, k - 1);` | ✗ precondition `requires OnAlbum(b.up) && JNext(b, b')` |
| off R3 `JStep(r[k - 1], r[k]);` | ✗ postcondition `ensures OnAlbum(r[k].up)` |
| probe `assert JNext(r[k - 1], r[k]);` | ✓ known |

In the exercise, without the recursive call there is one precondition error per conjunct of `Inv`
(Safety's four parts count separately).

**R4 · `forall k | R(k) { L(k); }`** changes the **context**: `L`'s `ensures` at every `k` with
`R(k)` becomes known. The body is a single lemma call, so the statement needs no `ensures` of its
own. With an empty body it concludes nothing, and Dafny also warns "Could not find a trigger for
this quantifier" on the `forall` line, which fails the checker. Placeholders: `r: seq<Box>`, the
per-index lemma `R3_run`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_run(r, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|r\| ==> OnAlbum(r[k].up)` |

`Inv(tr[i])` gives `Safety(tr[i])` with no step: Dafny unfolds `Inv` by itself.

### Worked combination

**W1 · R1 + R2** on the repeat button: the head moves to the tail (`p[1..] + [p[0]]`) instead of
leaving. "No repeats" carries over from `p` (R1), and Dafny checks the moved head against the tail by
itself. "Every song on the album" needs R2's link, stated for the whole new queue at once, because
the moved head needs it too.

| Experiment | Verifier |
|---|---|
| off W1 `requires Distinct(p)` | ✗ postcondition `ensures Distinct(p[1..] + [p[0]]) && OnAlbum(p[1..] + [p[0]])` |
| off W1 `assert forall x :: x in p[1..] + [p[0]] ==> x in p;` | ✗ postcondition `ensures Distinct(p[1..] + [p[0]]) && OnAlbum(p[1..] + [p[0]])` |
| probe `assert OnAlbum(p[1..]);` | ✗ unknown |
| probe `assert p[0] in p;` | ✓ known |

## Traps

- **`Inv := Safety` does not work.** From `SendQ([0, 0])` with thread 0 `BlockedSend`, a `Recv`
  dequeues the head: thread 0 runs and is still queued. No run reaches that state, and `Inv` must
  say why. The error points at Safety's BlockedSend and BlockedRecv lines: the parts a step BROKE,
  not the fact that is missing.
- **`s.ep.q` needs its discriminator first.** `q` exists only in `SendQ` and `RecvQ`; reading it where
  the endpoint may be `Idle` gives "destructor 'q' can only be applied to datatype values constructed
  by 'SendQ' or 'RecvQ'". Write `!s.ep.Idle? ==> …` in `Inv`, and `if !s.ep.Idle? && |s.ep.q| > 0`
  around the assert on `s.ep.q[1..]`.
- **Membership in a tail is not automatic.** Without the R2 assert, the step lemma fails on Safety's
  `0 <= x < 3` line after a dequeue. Appending needs no step.
- **The trace lemma's index is `k: nat`.** With `k: int`, `requires IsTrace(tr) && k < |tr|` does
  not rule out a negative `k`: "index out of range" at `ensures Inv(tr[k])`, and 5 postcondition
  errors (6 in all).
- **The trace lemma needs both calls.** The recursive call alone leaves the step unproved (Dafny
  cannot do the dequeue step on its own); the step lemma alone has its `requires` unproved.
- **An empty `forall` statement** gives a trigger warning, and warnings fail the checker.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property the steps keep | `ghost predicate Inv(s) { && Safety(s) && (extra fact) }` | R1 |
| no element twice in a queue | `forall i, j :: 0 <= i < j < \|q\| ==> q[i] != q[j]` | R1 |
| a fact about a constructor's field | `!s.ep.Idle? ==> … s.ep.q …` | R1 |
| membership in a dequeued tail | `assert forall x :: x in q[1..] ==> x in q;` | R2 |
| membership after an append | nothing: `x in q + [y]` is `x in q \|\| x == y` | R2 |
| every step keeps Inv | `lemma NextInv(s, s') requires Inv(s) && Next(s, s') ensures Inv(s') { … }` | R2 |
| Inv at every index of a run | `if k > 0 { L(tr, k - 1); NextInv(tr[k - 1], tr[k]); }` | R3 |
| a per-index lemma for every index | `forall i \| 0 <= i < \|tr\| { L(tr, i); }` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
