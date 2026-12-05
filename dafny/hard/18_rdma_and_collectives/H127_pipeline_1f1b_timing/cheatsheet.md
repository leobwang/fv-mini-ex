# H127 · 1F1B timing: dependencies, one op per cycle, makespan: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and `match`, sequences, slices
`s[..k]` and `seq` comprehensions, recursive functions, ghost functions and predicates. M220
(the same `Order`) helps but is not needed. **New here:** a closed form checked by an empty lemma,
a well-formed invariant over a state vector, position witnesses for `x in s[..c]`, forall
statements with `ensures`, induction on time over a ghost simulation, and reading facts off the
simulation through a lemma about a plain state.

**The domain in one paragraph.** In pipeline parallelism a model is cut into S stages, each on its
own GPU, and a batch into M microbatches. A forward op F(m) on stage s needs the activations of
F(m) on stage s - 1; a backward op B(m) needs the gradient of B(m) on stage s + 1 and its own
stage's F(m). With every op one cycle long, the 1F1B order ("one forward, one backward", also
called PipeDream-Flush; the same `Order` as M220) runs as fast as these dependencies allow: the
first forwards ripple from stage 0 to stage S - 1 one cycle apart, the first backward starts on
the last stage at cycle S, and backwards ripple back from stage S - 1 to stage 0. Each stage is busy
for 2 * M cycles and idle for 2 * (S - 1): the pipeline bubble. The whole batch takes
2 * (M + S - 1) cycles, and this problem proves it for every S and M, from a frozen cycle-by-cycle
simulation.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H127` checks that. Try the problem's
checkpoints (in its SKELETONs) on a copy, with `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; for a disjunction or a long conjunction the related location is one line of it | a call, a witness (R3), or a right closed form (R1) |
| Related location: this proposition could not be proved | points into the body of a predicate (here usually your `Inv`) used by the failing goal | supply that part of the predicate |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary index | the lemma call for that index (R4) |
| a precondition for this call could not be proved | the callee's `requires` (often `Inv` at a state) is not known at the call | the recursive call or `SimInv` call that gives it (R5) |
| assertion might not hold | the asserted fact is not known; for a witness `assert o[j] == op;` the position `j` is wrong | fix the closed form for `j` |
| index out of range | an index into `p` or `Order(..)` is not known to be in range | put `Valid(S, M, p) &&` first in the predicate (R2) |
| value does not satisfy the subset constraints of 'nat' | an argument such as `2 * M - 1` may be negative where a `nat` is expected | guard the call (`if M > 0`) |
| Verification out of resource | the verifier gave up within the resource limit | a missing call (in `ReadyIff`, the `B` case's `InPrefix` call on stage `s + 1`; `InvStep` in `SimInv`), or name the state (Traps) |

---

## Part 1 · `Start`

Statement: write the cycle in which stage `s` runs `op`, as a closed form. `Start` is a compiled
`function`, so its body cannot call the ghost `Sim`. The table in SKELETON · Start is the greedy
run for S = 4, M = 5; read the backwards first (one formula), then the forwards (two regimes).

### A closed form and its check

**R1 · an empty lemma as a check of a closed form** changes nothing in the **context**: it shows
what the verifier does alone. An index into a concatenation of comprehensions is split into one
case per part, and linear arithmetic (with `/` and `%` by a literal) is decided outright. So a right
closed form verifies with an empty body, and a wrong one fails, with the related location on the
clause it gets wrong. In the exercise, the lemma `Greedy` is that check for `Start` (it is a
check, not a hole). Placeholders: `Deck(n)`, `n` red cards then `n` blue ones; `Slot(n, c)`, a card's position.

| Experiment | Verifier |
|---|---|
| probe `assert k < n ==> Deck(n)[k] == Red(k);` | ✓ known |
| probe `assert Deck(n)[k] == Red(k);` | ✗ unknown |
| probe `assert Slot(n, Deck(n)[k]) == k + 1;` | ✗ unknown |

The last probe is a wrong closed form: it fails, while the right one (the lemma's `ensures`) needs
no step.

## Part 2 · `Inv`

Statement: `Inv(S, M, t, p)` says `p` is the progress after `t` cycles, measured against `Start`.
Three roles (SKELETON · Inv): `p` is a progress vector; per stage, the last op run started before
`t`; per stage, the next op starts at `t` or later. Roles 2 and 3 pin `p[s]` down, because `Start`
increases along each `Order`.

**R2 · a predicate body that indexes `p`** changes the **goal list**: the body must be well-formed
on its own, for every `p`. A first conjunct `|p| == n &&` puts the length in the **context** of
everything after the `&&`, so `p[i]` behind it is in range. In the exercise, `Valid(S, M, p) &&`
does this. Placeholders: `n: nat`, `p: seq<nat>`.

| Experiment | Verifier |
|---|---|
| off R2 `\|p\| == n &&` | ✗ index `forall i :: 0 <= i < n ==> p[i] <= 5` |

## Part 3 · `Greedy`

Statement: two facts about `Start` alone. The lower bounds: one op per cycle in `Order`, and each
dependency at least one cycle earlier. The tightness: `op` starts at 0, or exactly one cycle after
its predecessor on the stage or after one of its dependencies. Together they say `Start` is the
earliest possible schedule. With the right `Start` the body is empty (R1).

## Part 4 · `InPrefix`

Statement: under `Inv`, `op` is among the ops stage `s` has run (`op in Order(S, s, M)[..p[s]]`)
exactly when `Start(S, s, M, op) < t`.

**R3 · `assert s[j] == x;` (a position witness)** changes the **context**: it puts the term `s[j]`
into the proof. `x in s[..c]` means "some index below `c` holds `x`", and the verifier never
invents that index. With `s[j] == x` known, it proves `x in s[..c]` whenever `j < c`. The other
direction needs no witness: from `x in s[..c]` the index comes with the fact. In the exercise, `j`
is the closed-form position of `F(m)` or `B(m)` in `Order`, one `match` case each. Placeholders:
`Deck(n)`, card `c`, prefix length `x`.

| Experiment | Verifier |
|---|---|
| probe `assert c in Deck(n)[..x] ==> Slot(n, c) < x;` | ✓ known |
| probe `assert Slot(n, c) < x ==> c in Deck(n)[..x];` | ✗ unknown |
| off R3 `assert Deck(n)[Slot(n, c)] == c;` | ✗ postcondition `ensures c in Deck(n)[..x] <==> Slot(n, c) < x` |

## Part 5 · `ReadyIff`

Statement: under `Inv`, stage `s` runs its next op in cycle `t` exactly when that op's `Start` is
`t`. Call `Greedy` at `p[s]`, then match on the next op, as `Ready` does, and call `InPrefix` once
for each `in` that `Ready`'s case tests.

**W2 · `match` on a sequence element + R3: a different witness per case.** `Seen` is defined by a
match on `Deck(n)[k]`, so the proof matches on the same expression. In each case
`Deck(n)[k] == Red(v)` (or `Blue(v)`) is known, and `Seen` unfolds to that case's test. A red card
tests itself, whose index `k` is already in the proof. A blue card tests its red twin, whose index
`v` is not, so only the `Blue` case needs the R3 lemma. In `ReadyIff`, the `B` case tests two ops
(`F(m)` on its own stage `s`, and `B(m)` on stage `s + 1`) and needs a call for each.

| Experiment | Verifier |
|---|---|
| off W2 `R3_in(n, Red(v), x);` | ✗ postcondition `ensures Seen(n, k, x) <==> (if k < n then k else k - n) < x` |

## Part 6 · `InvStep`

Statement: `Inv` at `t` and `p` gives `Inv` at `t + 1` and `Step(S, M, p)`.

**R4 · `forall i | R(i) ensures Q(i) { … }`** changes the **context**: the body proves `Q(i)` for an
arbitrary `i`, with lemma calls at `i`, and afterwards `forall i :: R(i) ==> Q(i)` is known. Here
`Q(i)` is the invariant's clause for one worker one cycle later. Readiness tests a card's
membership in a prefix, so each `i` needs the R3 lemma at its own card. In `InvStep`, `Q(s)` is
your `Inv`'s per-stage part at `t + 1`, and the body calls `ReadyIff` at `s`. Placeholders: the
relay `GStep`, `GInv`, `Handled`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_in(n, Red(p[i]), p[i - 1]);` | ✗ forall postcondition `ensures GStep(w, n, p)[i] == Handled(n, t + 1, i)` |

## Part 7 · `SimInv`

Statement: `Inv(S, M, t, Sim(S, M, t))` for every `t`. It carries `{:induction false}`: without it,
Dafny's automatic induction supplies the recursive call (measured: the lemma then verifies without
it).

**R5 · induction on time: `{:induction false}` and a recursive call** change the **context**. The
recursive call at `t - 1` puts the invariant at `GRun(w, n, t - 1)` into the context (the
induction hypothesis). The step lemma at that state then gives it at `GStep` of that state, which
is `GRun(w, n, t)` by `GRun`'s definition. `{:induction false}` turns off Dafny's own induction, so
the hypothesis is there only through your call. Placeholders: the relay `GRun`.

| Experiment | Verifier |
|---|---|
| off R5 `R5_run(w, n, t - 1);` | ✗ precondition `R4_step(w, n, t - 1, GRun(w, n, t - 1));` |
| off R5 `R4_step(w, n, t - 1, GRun(w, n, t - 1));` | ✗ postcondition `ensures GInv(w, n, t, GRun(w, n, t))` |

In the exercise, name the previous state first (`var p := Sim(S, M, t - 1);`) and call `InvStep`
at `p`. The guide's relay is small enough to do without the name; the exercise is not (Traps).

## Part 8 · `Runs`

Statement: after `t` cycles, stage `s` has run its `k`-th op exactly when that op's `Start` is
before `t`. `SimInv` at `t`, then a helper lemma with the same statement about any `p` with
`Valid` and `Inv` (its proof is empty).

**W1 · R5 + a call at a chosen time: reading a fact off the simulation.** The invariant holds at
`GRun(w, n, t)` for every `t` (R5); call it at the `t` you need, here the cycle by which worker `i`
has handled all `n` cards. The closed form does the rest. Before the call the fact is unknown: the
verifier never unfolds `GRun` `i + n` times.

| Experiment | Verifier |
|---|---|
| probe `assert GRun(w, n, i + n)[i] == n;` | ✗ unknown |
| off W1 `R5_run(w, n, i + n);` | ✗ postcondition `ensures GRun(w, n, i + n)[i] == n` |

## Part 9 · `Makespan` and `Tight`

Statement: every stage has run all `2 * M` ops after `2 * (M + S - 1)` cycles, and stage 0 has not
one cycle earlier. Each is one `Runs` call at the stage's last op, `k = 2 * M - 1`, as in W1. In
`Makespan` the call goes under `if M > 0`: with `M == 0`, `2 * M - 1` is not a `nat`.

## Traps

- **`Start` is compiled, `Sim` is ghost.** A body that calls `Sim` is rejected before
  verification ("a call to a ghost function is allowed only in specification contexts"). Write
  the closed form.
- **Test `Start` before anything else.** With a wrong `Start`, `Greedy` fails, and every lemma that
  calls `Greedy` gets its (false) `ensures` as a known fact, so those lemmas may verify for the
  wrong reason. Fix `Greedy` first.
- **`F(m)` has two regimes.** `s + m` for every `m`, or `s + 2 * m` for every `m`, each fails
  `Greedy` (SKELETON · Start lists the errors). The switch is at `m = S - 1 - s`, the first forward
  of the steady pairs, which still runs at `s + m`.
- **`Valid(S, M, p) &&` first in `Inv`.** Without it, `p[s]` in `Inv`'s body is "index out of
  range" (R2).
- **Every `in` needs its own witness.** `ReadyIff`'s `B` case tests two prefixes; without the call
  on its own stage `s` it fails, without the call on stage `s + 1` it runs out of resource.
- **`{:induction false}` on `SimInv` keeps the induction yours.** With it, the empty body fails
  and you write the recursive call (R5). Like the milestone itself, the attribute is yours to
  change: without it, Dafny's automatic induction supplies that call (measured: the lemma then
  verifies with no recursive call).
- **Name the state before the step lemma.** In `SimInv`, `InvStep(S, M, t - 1, Sim(S, M, t - 1))`
  with `Sim(S, M, t - 1)` written out runs out of resource; `var p := Sim(S, M, t - 1);` and the
  calls at `p` cost about 1.6 million resource units (the check allows 10 million).
- **Reason about a plain `p`, not about `Sim(S, M, t)`.** Runs with only the `SimInv` call verifies,
  but costs about 3.5 million resource units against 0.06 million through the helper over `p`: at
  `Sim(S, M, t)` the verifier keeps unfolding `Sim`.
- **Calls that only make a proof cheaper.** `Greedy` in `ReadyIff` (9.6 million units without it,
  just under the limit) and in `InvStep`, and the `F` case's `InPrefix` call, are not strictly
  needed. Keep them: a proof near the limit breaks at the next small change.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (a call, a witness, a
  conjunct of `Inv`), not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| test a closed form | an empty lemma whose `ensures` compares it along the sequence | R1 |
| a predicate that indexes `p` | `Valid(S, M, p) && forall s :: …` (length first) | R2 |
| prove `x in s[..c]` | `assert s[j] == x;` for the closed-form position `j < c` | R3 |
| a per-index fact for every index | `forall i \| 0 <= i < n ensures Q(i) { L(i); }` | R4 |
| a different witness per constructor | `match s[k] case A(v) => L(…) case B(v) => L(…)` | W2 |
| an invariant of a simulation, every `t` | `lemma {:induction false} SimInv(…, t)`: `if t > 0 { var p := Sim(…, t - 1); SimInv(…, t - 1); InvStep(…, p); }` | R5 |
| a fact about the simulation at one `t` | `SimInv(…, t);` then a lemma about a plain `p`, called at `Sim(…, t)` | W1 |
| makespan, tightness | one `Runs` call at the last op, `k = 2 * M - 1` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
