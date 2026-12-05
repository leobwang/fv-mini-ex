# M225 · Barrier divergence: misplaced and early-exit __syncthreads: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, sequences,
`forall` in specs, helper lemmas called from a proof, the `forall` statement that lifts a per-pair
lemma to all pairs (as in M223). **New here:** barrier traces and barrier divergence (GPUVerify's
check), induction on a halving stride under `{:induction false}`, lambdas passed to a predicate,
refuting a `forall` with two named witnesses, and an iff proved by a case split.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M225` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: an `ensures` about `Trace(…, s)` at every `s`) | the fact needs induction on the stride | a recursive call at `s / 2` under `if s > 0` (R1) |
| cannot prove termination; try supplying a decreases clause (on a recursive call) | the call is reachable with `s <= 0`, where `s / 2 < s` fails | put the call under `if s > 0` (R1) |
| a postcondition could not be proved on this return path (related location: `ensures NonDivergent(…)`) | some pair of threads is not known to have equal traces | a per-pair fact lifted to all pairs with a `forall` statement (R2) |
| a postcondition could not be proved on this return path (related location: `ensures !NonDivergent(…)`) | the verifier found no pair of threads with different traces: no application `tr(t)` of the trace map is in the proof | `var tr := <the same lambda>;` and an assert about `tr(t)` and `tr(u)` (R3) |
| a postcondition could not be proved on this return path, pointing at an `if` (related location: an `<==>` ensures) | the path that skips the `if` (the other cases of the iff) is not proved | the step for those cases (R4, W2) |
| assertion might not hold | the asserted fact is not known there; on a witness assert, one of the two traces is not computed yet | the helper that computes it (W1), or a different pair of threads |

---

## Part 1 · `SameOutside`

Statement: in Harris's reduction kernel #3 the loop `for (s = ...; s > 0; s >>= 1)` runs
`if (tid < s) sdata[tid] += sdata[tid + s];` and then `__syncthreads();`. The barrier is outside
the branch, so `Meets(false, t, s)` is true for every thread, whatever `t < s` says. Prove that
any two threads `t`, `u` have the same trace `Trace(false, _, s)`, for every stride `s`. The lemma
carries `{:induction false}`: Dafny would otherwise do the induction by itself and the empty body
would verify.

### Induction on the stride

**R1 · a recursive call `L(…, k / 3);`** changes the **context**: it is the induction hypothesis,
the lemma's own `ensures` at the smaller argument. `Roll(h, k)` unfolds one level to
`[k] + Roll(h, k / 3)` by itself, and the recursive call says the two tails are equal. The call
sits under `if k > 0`, where `k / 3 < k`, so the default termination measure goes down; without
the `if` the call is also reached at `k <= 0` and termination fails. In the exercise the
stride halves instead of dividing by 3. Placeholders: `h g k: int`, `Roll` from the guide's
objects.

| Experiment | Verifier |
|---|---|
| probe `assert k > 0 ==> Roll(h, k) == [k] + Roll(h, k / 3);` | ✓ known |
| probe `assert Roll(h, k / 3) == Roll(g, k / 3);` | ✗ unknown |
| off R1 `if k > 0 { R1_same(h, g, k / 3); }` | ✗ postcondition `ensures Roll(h, k) == Roll(g, k)` |

The probes run before the call: unfolding is free, the equal tails come only from the call.

## Part 2 · `GoodNonDivergent`

Statement: prove `NonDivergent(t => Trace(false, t, s))`: all `BLOCK` threads of kernel #3 have
the same trace, for every start stride `s`. `t => Trace(false, t, s)` is a lambda, the trace map
sending each thread `t` to its trace.

### A predicate of a lambda

**R2 · `forall h, g ensures F(h) == F(g) { L(h, g); }`** changes the **context**, and that proves
a predicate of a lambda. When a lambda `h => Roll(h, k)` is passed as an argument, the verifier
applies it by itself: `InStep(h => Roll(h, k))` means `Roll(h, k) == Roll(g, k)` for every pair of
hikers in range. A single call `R1_same(0, N - 1, k)` gives that for one pair; the `forall`
statement gives it for all pairs (the same lift as in M223). Placeholders: `k: int`, the per-pair
lemma `R1_same`.

| Experiment | Verifier |
|---|---|
| probe `assert (h => Roll(h, k))(5) == Roll(5, k);` | ✓ known |
| probe `assert Roll(0, k) == Roll(N - 1, k);` | ✗ unknown |
| off R2 `forall h, g ensures Roll(h, k) == Roll(g, k) { R1_same(h, g, k); }` | ✗ postcondition `ensures InStep(h => Roll(h, k))` |

## Part 3 · `SilentInside`

Statement: the same loop with the barrier moved into the branch,
`if (tid < s) { sdata[tid] += sdata[tid + s]; __syncthreads(); }`. Now thread `t` reaches the
barrier of pass `s` only when `t < s` (`Meets(true, t, s)`). Prove that a thread `t >= s` never
reaches it: `Trace(true, t, s) == []`. This lemma also carries `{:induction false}`.

### An induction with a `requires`

This is R1 again, with a `requires` on the lemma. The recursive call must establish the callee's
`requires` at the smaller argument; when the `requires` stays true as the argument shrinks, that
is automatic. In the guide the `requires` is about the hiker only (`h % 2 == 1`), so it holds at
the call unchanged. In the exercise it is `t >= s`, and `t >= s >= s / 2` when `s > 0`, which
the verifier also sees by itself. The first experiment of W1 below is this step.

| Experiment | Verifier |
|---|---|
| off W1 `if k > 0 { W1_never_waits(h, k / 3); }` | ✗ postcondition `ensures Waits(h, k) == []` |

## Part 4 · `BadDiverges`

Statement: prove `!NonDivergent(t => Trace(true, t, s))` for every start stride `1 <= s < BLOCK`:
some thread is active in the first pass and some thread never is.

### Two witnesses

**R3 · `var f := h => Waits(h, 1); assert f(0) != f(N - 1);`** changes the **context**: it puts
two applications of the crew map into the proof. Refuting `InStep(f)` means finding a pair where
the `forall` inside it fails, and the verifier tries only pairs that occur as applications of
that map. A fact about `Waits(0, 1)` and `Waits(N - 1, 1)` written directly verifies, but mentions
no application, and the goal stays unproved: the guide keeps that line just above the step to show
it. Write the lambda the same way as in the `ensures`. Placeholders: the crew map
`h => Waits(h, 1)`, hikers `0` and `N - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert Waits(N - 1, 1) == [];` | ✓ known |
| off R3 `var f := h => Waits(h, 1); assert f(0) != f(N - 1);` | ✗ postcondition `ensures !InStep(h => Waits(h, 1))` |

### Worked combination

**W1 · R1 + R3:** when only the even-numbered hikers wait, the crew is out of step for every first
leg `k >= 1`. An odd hiker never waits: an induction (R1, Part 3). Hiker `0` waits after the first
leg (one unfolding, no step). Hiker `1`'s list comes only from the helper. Then the two hikers are
named as applications of the crew map (R3).

| Experiment | Verifier |
|---|---|
| probe `assert Waits(0, k)[0] == k;` | ✓ known |
| off W1 `W1_never_waits(1, k);` | ✗ assertion `assert f(0) != f(1);` |
| off W1 `var f := h => Waits(h, k); assert f(0) != f(1);` | ✗ postcondition `ensures !InStep(h => Waits(h, k))` |

In the exercise the guard is `t < s`, not a parity test, so the thread with the empty trace must
be one with `t >= s` for EVERY allowed `s`: check the `requires` of `BadDiverges` to pick it.

## Part 5 · `EarlyExitDivergence`

Statement: kernel #3 with `if (i >= n) return;` before the loop, where `i = Gid(b, t) =
b * BLOCK + t` is thread `t`'s global index in block `b`. A thread that returns reaches no barrier
(trace `[]`); the others run the loop (trace `Trace(false, t, BLOCK / 2)`). Prove that block
`b >= 0` is non-divergent exactly when it is not partial: `n <= b * BLOCK` (every thread returns)
or `(b + 1) * BLOCK <= n` (no thread does). The real kernel avoids the bug by padding:
`sdata[tid] = (i < n) ? g_idata[i] : 0;` and no return.

### An iff by cases

**R4 · `if C { <witness> }` in a proof of `A <==> B`** changes the **goal list**. An iff is two
goals, `A ==> B` and `B ==> A`, and every path through the `if` is checked against both. `B ==> A`
here holds in each case of `B` with no step (everybody gets `[1]`, or nobody does). `A ==> B` is
proved by contraposition: in the one case where `B` fails, `0 < m < N`, a witness (R3) refutes
`A`; here the two hikers on either side of the boundary, `m - 1` and `m`. Placeholders: `m: int`,
the crew map `h => if h < m then [1] else []`.

| Experiment | Verifier |
|---|---|
| probe `assert m <= 0 ==> InStep(h => if h < m then [1] else []);` | ✓ known |
| probe `assert N <= m ==> InStep(h => if h < m then [1] else []);` | ✓ known |
| off R4 `if 0 < m < N { assert f(m - 1) != f(m); }` | ✗ postcondition `ensures InStep(h => if h < m then [1] else []) <==> (m <= 0 \|\| N <= m)` |

### Worked combination

**W2 · R4 + R3 + R2:** `Leaves(h, m, k)` sends the first `m` hikers home (an empty list) and lets
the others walk `Roll(h, k)`. The crew is in step exactly when `m <= 0` or `N <= m`. The case
`0 < m < N` gets a witness: hiker `0` goes home, hiker `N - 1` walks (R4, R3). In the case
`m <= 0` everybody walks, and the verifier needs `Roll` lifted to all pairs (R2). In the case
`N <= m` everybody goes home: no step.

| Experiment | Verifier |
|---|---|
| off W2 `if 0 < m < N { assert f(0) != f(N - 1); }` | ✗ postcondition `ensures InStep(h => Leaves(h, m, k)) <==> (m <= 0 \|\| N <= m)` |
| off W2 `forall h, g ensures Roll(h, k) == Roll(g, k) { R1_same(h, g, k); }` | ✗ postcondition `ensures InStep(h => Leaves(h, m, k)) <==> (m <= 0 \|\| N <= m)` |

Without the lift, the error points at the `if`: the path that skips it (the cases where `B`
holds) is the one left unproved. In the exercise the guard runs the other way (the threads past
the end return), so work out which case of `B` has everybody running the loop; the `Gid`
arithmetic (`b * BLOCK + t` against `n`) needs no step.

## Traps

- **`{:induction false}` means the empty body fails.** `SameOutside` and `SilentInside` are
  frozen with the attribute, so their `{ }` gives "a postcondition could not be proved". The
  induction is yours to write: one recursive call at `s / 2`, under `if s > 0`.
- **One call is one pair.** `SameOutside(0, BLOCK - 1, s);` in `GoodNonDivergent` leaves the same
  postcondition error as no call. `NonDivergent` is about every pair of threads: lift with a
  `forall` statement (R2).
- **Witnesses must be applications.** `assert Trace(true, 0, s) != Trace(true, BLOCK - 1, s);`
  verifies and still leaves "a postcondition could not be proved". The verifier refutes the
  `forall` in `NonDivergent` only at terms `tr(t)`, so name the trace map
  (`var tr := t => Trace(true, t, s);`) and assert that `tr` differs at the two threads (R3).
  Mentioning only one application, `tr(0) != []`, is not enough either: the pair needs both.
- **Pick witnesses on both sides of the guard.** In the partial block, `tr(0)` and `tr(1)` both run
  the loop, so `assert tr(0) != tr(1);` fails ("assertion might not hold"). Use a thread that
  returns: `BLOCK - 1`, or `n - b * BLOCK`, the first one past the end.
- **The full block needs `SameOutside`, not `GoodNonDivergent`.** `EarlyExit` of every thread is
  `Trace(false, t, BLOCK / 2)` then, and the verifier does not see that these are equal without
  `SameOutside` lifted at `s = BLOCK / 2`. Calling `GoodNonDivergent(BLOCK / 2)` instead gives
  `NonDivergent` of a different lambda and leaves the error.
- **Barrier divergence is not a race.** No memory access is involved. The question is only
  whether every thread of the block reaches the same barriers in the same order; when it does, the
  synchronous phase model of this topic applies between consecutive barriers.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: the induction call,
  the lift, or a witness written as applications.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a halving recursion at every stride (`{:induction false}`) | `if s > 0 { Lemma(…, s / 2); }` | R1 |
| the same with a `requires` that stays true as `s` shrinks | the same call; the callee's `requires` is checked by itself | R1, W1 |
| prove `P(t => F(t))` for a "same for every pair" predicate `P` | `forall t, u ensures F(t) == F(u) { Helper(t, u, …); }` | R2 |
| refute it with two witnesses | `var tr := t => F(t); assert tr(t0) != tr(u0);` | R3 |
| a witness whose value needs a lemma | call the lemma for that thread before the assert | W1 |
| an iff where one side fails in one case | `if <that case> { <witness> }`, then the step for the other cases | R4, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
