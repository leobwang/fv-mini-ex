# H141 · Futex mutex: mutual exclusion and no lost wakeup: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and sequence update `s[i := v]`, `exists` and `forall`, `forall`
statements; a protocol as ghost predicates `Init`/`Next`/`IsTrace` with an inductive invariant
stronger than the safety property, and induction along a trace (M244, H125). **New here:**
threads as a sequence of program counters, with every step taken by one named thread; facts that
say "some thread is at pc p" (an `exists`) and how they survive a step: naming a witness with
`:|`, giving one with `assert`, and a frame lemma that does both for every pc at once; splitting
off a step that hides a second thread with `if w :| …`; a two-thread step as two one-thread
moves through an intermediate state; and designing an invariant that ties a lock word to where
the threads are.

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
related location (the `ensures`, or the conjunct of a predicate that could not be proved). Every
row is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H141` checks
that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, then the conjunct) | on the path ending at the marked line (the lemma's `{`, an `if w :\|` line, `} else {`), what the verifier knows does not give that conjunct | an Inv conjunct, or the lemma call that supplies the fact on that path |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires` there | an earlier call that gives it (the induction hypothesis in InvAt), or a different call (AnyFrame on a step that moves two threads) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary value | the witness `assert` or the lemma call in the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (often a missing `:\|`) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` behind a `:\|` is not known in exactly that form | write the such-that with the predicate the `exists` uses (`ThreadStep(s, s', t)`) |

---

## Part 1 · `Inv`

**The domain.** A futex ("fast userspace mutex") is a lock word in ordinary memory plus a kernel
wait queue attached to its address. Taking a free lock is one atomic instruction with no system
call; only a thread that has to wait enters the kernel. `futex_wait(&val, 2)` checks, inside the
kernel and atomically with going to sleep, that `val` still equals 2; if not, it returns at once.
That check is what prevents a lost wakeup: the unlocking thread cannot slip in its wake between
the waiter's last look at `val` and its sleep. `futex_wake(&val, 1)` wakes one sleeper, if any.

Drepper's take 3 keeps three values in `val`: 0 free, 1 locked with no waiters, 2 locked with
possible waiters. A thread that has to wait first swaps in a 2 (`xchg(val, 2)`), so that the
owner's unlock knows to call `futex_wake`. The unlock is `atomic_dec`: if the old value was 1
nobody waits and it is done; if it was 2 it stores 0 and wakes one sleeper. A woken thread swaps
in 2 again: it cannot know whether other sleepers remain, so it keeps the "waiters" mark, and the
next unlock may make one unnecessary wake. That costs a system call, never correctness.

`NoLostWakeup` says a sleeping thread is never forgotten: some thread is on a path that ends in a
wake or in a fresh look at `val`. Either a thread owns the mutex while `val == 2` (its `atomic_dec`
sees 2 and takes the wake path), or a thread is between its store of 0 and its wake (U1, U2), or a
woken thread has not yet swapped in its 2 (L3). "`val == 2`" alone would not do: nothing in it
says anyone will ever unlock.

Statement: write the inductive invariant. `Safety` is not inductive. A state with a thread in CS
and `val == 0` satisfies `MutualExclusion`, yet another thread's cmpxchg at L0 then succeeds and
enters CS too. That state is unreachable because the owner's cmpxchg wrote 1, but `Safety` does not
say so. Inv must tie `val` to where the threads are: which pcs **hold** the lock (so that `val`
records it), that holding makes `val` nonzero, and that a nonzero `val` has a holder. The
SKELETON lists the roles. The design question is the set of holding pcs: walk each path of the
protocol and ask, at every pc, whether `val` still records that this thread has the lock.

Dafny proves `Init ==> Inv` by itself once the roles are right (`Init` fixes the three pcs as
literals), so InvAt's base case needs no step. `Inv ==> Safety` is the milestone InvSafe (Part 4),
whose body is empty when the roles are right.

## Part 2 · `AnyFrame`

Statement: thread `t` moves (from `s.pcs[t]` to `s'.pcs[t]`) and nobody else does. Then the pc
`t` entered is occupied in `s'` (first ensures); every pc other than the one `t` left that was
occupied in `s` is still occupied in `s'` (forward, second); and every pc other than the one `t`
entered that is occupied in `s'` was occupied in `s` (backward, third). `Any(s, p)` is an
`exists`, so all three are statements about witnesses.

**R1 · `assert P(t);` before an `exists` goal** changes the **context**. The verifier never
invents a witness: it tries only terms already in the proof. Asserting the fact at the witness
puts the term in, and the `exists` follows. Here the witness for `Has(xs[k := v], v)` is `k`,
and the assert mentions `xs[k := v][k]`. Placeholders: the guide's `Spot = Deck | Swim | Guard`
and `Has(xs, v)`, "some person in `xs` is at `v`".

| Experiment | Verifier |
|---|---|
| off R1 `assert xs[k := v][k] == v;` | ✗ postcondition `ensures Has(xs[k := v], v)` |

**R2 · `k :| P(k);` (exists elimination)** changes the **context**: a known `exists` becomes a
name `k` with `P(k)`, and nothing else about `k`. Then R1 moves the witness into the new
sequence: person `k` is not the mover `j`, so `xs[j := u][k] == v`. Before the such-that, `k` is
just 0 in the guide (declared so that the file resolves with the step commented out), and
nothing is known about `xs[k]` (the probe). Placeholders: as in R1, a mover `j` with
`xs[j] != v`.

| Experiment | Verifier |
|---|---|
| probe `assert xs[k] == v;` | ✗ unknown |
| off R2 `k :\| 0 <= k < \|xs\| && xs[k] == v;` | ✗ assertion `assert xs[j := u][k] == v;` |
| off R2 `assert xs[j := u][k] == v;` | ✗ postcondition `ensures Has(xs[j := u], v)` |

**R3 · `forall v | R(v) ensures Q(v) { … }`** changes the **context**: it proves `Q(v)` for an
arbitrary `v` with `R(v)`, and afterwards `forall v :: R(v) ==> Q(v)` is known. The body here is
the R2 lemma at `v`. In AnyFrame the body is R2's two lines themselves (name the thread, assert its
pc in `s'`), and the bound variable is a `Pc`. Placeholders: as in R2.

| Experiment | Verifier |
|---|---|
| off R3 `R2_stay(xs, j, u, v);` | ✗ forall postcondition `ensures Has(xs[j := u], v)` |

### Worked combination

**W1 · the backward direction needs no step.** The hypothesis `Has(xs[j := u], v)` hands the
verifier a person `k` with `xs[j := u][k] == v`. Since `v != u`, `k` is not `j`, so it reads
`xs[k] == v` from the update by itself, and that term is the witness for `Has(xs, v)`. The
guide's `W1_back` therefore has an empty body. The forward direction is different: the term in
the *new* sequence is missing until an assert supplies it, which is why the probe fails. The same
holds in AnyFrame: its first and third ensures need no step, only the second does.

| Experiment | Verifier |
|---|---|
| probe `assert forall v :: v != xs[j] && Has(xs, v) ==> Has(xs[j := u], v);` | ✗ unknown |

## Part 3 · `InvStep`

Statement: one Next step keeps Inv. Name the thread, split off WakeOne, and call AnyFrame once per
thread that moved.

**R4 · `var i :| PStep(xs, ys, i);` (naming the actor)** changes the **context**. `Next(s, s')`
is `exists t :: ThreadStep(s, s', t)`: it says only that SOME thread steps. To call a lemma at
that thread you need its name. Write the such-that with the same predicate the `exists` uses
(`ThreadStep`); restating its disjunction inline is not matched (see Traps). Placeholders: the
guide's pool, where `Sit(xs, ys, i)` puts person `i` in the lifeguard chair.

| Experiment | Verifier |
|---|---|
| off R4 `i :\| Sit(xs, ys, i);` | ✗ postcondition `ensures Has(ys, Guard)` |

**R5 · `if w :| P(w) { A } else { B }`** changes the **context** of each branch. In `A` some `w`
with `P(w)` exists, and `w` names it. In `B` no such `w` exists: `forall w :: !P(w)` is known,
so the steps left are the ones that move the actor alone. In the exercise `P` is
`WakeOne(s, s', t, w)`, the one step that moves a second thread (the woken `w`). Placeholders: the
guide's `Shift(xs, ys, i, j)`, where lifeguard `i` hands the chair to `j`.

| Experiment | Verifier |
|---|---|
| probe `assert ys == xs[i := Deck][j := Guard];` | ✓ known |
| probe `assert forall j :: !Shift(xs, ys, i, j);` | ✓ known |
| probe `assert ys == xs[i := ys[i]];` | ✓ known |

**R6 · an intermediate value** changes nothing you must prove, but it gives a one-thread lemma
something to apply to. Two updates at once, `xs[i := a][j := b]`, are one update after another:
name the middle `m := xs[i := a]`, and the lemma applies from `xs` to `m` (at `i`), then from `m`
to the result (at `j`). In the exercise the middle is a state, not a sequence: the waker is done,
the woken thread still sleeps. Write it with a datatype update of `pcs`. Placeholders: `i != j`, `xs[i] == Guard`,
`xs[j] == Deck`.

| Experiment | Verifier |
|---|---|
| probe `assert xs[i := Deck][j := Guard] == m[j := Guard];` | ✓ known |
| off R6 `R3_stayAll(xs, i, Deck);` | ✗ postcondition `ensures Has(xs, Swim) ==> Has(xs[i := Deck][j := Guard], Swim)` |
| off R6 `R3_stayAll(m, j, Guard);` | ✗ postcondition `ensures Has(xs, Swim) ==> Has(xs[i := Deck][j := Guard], Swim)` |

### Worked combination

**W2 · R4 + R5 + R3 + R1:** every pool step keeps `PSafe` ("nobody swims unguarded"). Name the
actor, split off Shift. In the else-branch one forward call at `i` carries `Has(…, Guard)` across
Dive and Out, and its argument `ys[i]` is the term that makes the mover's new spot a witness for
Sit; the backward direction is automatic (W1). In the Shift branch the new lifeguard `j` is the
witness, asserted in the middle sequence. InvStep has the same shape: in the else-branch one
AnyFrame at `t`; in the WakeOne branch, two AnyFrame calls through the middle state, because
both moves matter there.

| Experiment | Verifier |
|---|---|
| off W2 `R1_enter(m, j, Guard);` | ✗ postcondition `ensures PSafe(ys)` |
| off W2 `R3_stayAll(xs, i, ys[i]);` | ✗ postcondition `ensures PSafe(ys)` |

## Part 4 · `InvSafe`

Statement: Inv gives Safety. No step: Dafny unfolds both predicates, role 1 covers
`MutualExclusion` (every owner holds) and role 4 is `NoLostWakeup`. The lemma is there so that an
Inv too weak for Safety fails in one place, at InvSafe's `{`, with the failing part of `Safety`
(`MutualExclusion` or `NoLostWakeup`) as the related location. With the stub's `Inv := true` you
see both.

## Part 5 · `InvAt`

Statement: Inv holds at every index `k` of a trace. Induction on `k`: at `k > 0` the call at
`k - 1` is the induction hypothesis and InvStep links the pair; at `k == 0`, `Init` gives Inv by
itself. Dafny does not find this induction alone: without the call at `k - 1`, InvStep's
`requires Inv(s)` fails once per conjunct.

## Part 6 · `Safe`

Statement (the frozen goal): every state of every trace is safe. One `forall` statement whose body
is InvAt at `i`, then InvSafe at `tr[i]`. The body has two calls, so the statement needs its
`ensures Safety(tr[i])` (R3's form). A body that is a single call lets Dafny take that call's
`ensures` as the conclusion (W3); a longer body does not: without the `ensures`, Dafny warns "the
conclusion of the body of this forall statement will not be known outside the forall statement"
and Safe's own postcondition fails.

### Worked combination

**W3 · induction over a trace index, then a `forall` statement:** `PSafe` at every index of a
pool trace. The base case needs no step (`PInit` says everyone is on the deck). The `forall`
statement's body is a single lemma call, so Dafny takes that lemma's `ensures` as the conclusion
and no `ensures` clause is needed.

| Experiment | Verifier |
|---|---|
| off W3 `W3_at(t, k - 1);` | ✗ precondition `requires PSafe(xs) && PNext(xs, ys)` |
| off W3 `W2_step(t[k - 1], t[k]);` | ✗ postcondition `ensures PSafe(t[k])` |
| off W3 `W3_at(t, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> PSafe(t[k])` |

## Traps

- **"Holds" is about `val`, not about the critical section.** A pc holds the lock when `val`
  still records it there. With holders = the owners CS and U0 only, some step reaches a state the
  roles do not describe (two errors in InvStep at `} else {`, roles 2 and 3). Walk one thread
  through lock and unlock, write down `val` after each step, and compare it with the roles (H2).
- **Safety is not inductive.** `Inv := Safety` fails in InvStep, related locations
  MutualExclusion and NoLostWakeup: a holder with `val == 0` is allowed by Safety and broken by
  the next cmpxchg.
- **A forward `Any` needs a witness assert; a backward one does not.** The verifier never invents
  a witness: after naming the thread with `:|`, assert its pc in the new state (R1, R2). In the
  other direction the hypothesis already supplies the term (W1).
- **AnyFrame fits one-thread moves only.** Called on a WakeOne step its `requires` fails
  ("a precondition for this call could not be proved"): two threads moved. Split with
  `if w :|` and go through the middle state (R5, R6).
- **Name the thread with the predicate `Next` uses.** `var t :| ThreadStep(s, s', t);` works.
  Restating `ThreadStep`'s disjunction inline in the such-that gave "cannot establish the
  existence of LHS values that satisfy the such-that predicate" at the `:|`, plus follow-on
  errors further down.
- **No step for Init ==> Inv or for InvSafe.** Both follow by themselves from a right Inv; the
  solution's InvAt base case and InvSafe body are empty. If yours needs a step, a conjunct is
  probably missing.
- **No lost wakeup is a safety property here.** It says some thread is *placed* to wake the
  sleeper, never that the sleeper *eventually* runs; the eventual version is a liveness theorem
  (Lean topics).
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact (often a missing holding pc in Inv), not a bug in the
  model.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove "some element is v" | `assert xs[k] == v;` at the witness `k`, then the `exists` follows | R1 |
| use a known "some element is v" | `var k :\| 0 <= k < \|xs\| && xs[k] == v;` | R2 |
| an element other than the mover keeps its value | after naming it, `assert ys[k] == v;` in the new sequence | R1, R2 |
| a fact for every value at once | `forall p \| R(p) ensures Q(p) { … }` | R3 |
| backward: occupied after ⇒ occupied before | no step (the hypothesis brings the term) | W1 |
| name the one who stepped | `var i :\| PStep(xs, ys, i);` | R4 |
| split off a step with a second actor | `if j :\| Shift(xs, ys, i, j) { … } else { … }` | R5 |
| a step that moves two | `var m := xs[i := Deck];` then the one-move lemma from `xs` to `m` and from `m` to `ys` | R6, W2 |
| a fact at every index of a trace | base case by itself; at `k > 0` the call at `k - 1`, then the step lemma on the pair (`W3_at(t, k - 1); W2_step(t[k - 1], t[k]);`) | W3 |
| every state of a trace is safe | a `forall k \| 0 <= k < \|t\| { … }` statement whose body is one call of the per-index lemma | W3 |
| the same, through two lemmas | `forall k \| 0 <= k < \|t\| ensures Q(t[k]) { … }`: a two-call body needs the `ensures` | R3, W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
