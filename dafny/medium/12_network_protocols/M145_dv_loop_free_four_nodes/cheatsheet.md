# M145 · Distance-vector routing stays loop-free (4 nodes): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, `if`, datatypes and
datatype update `d.(f := v)`, sequences and sequence update `s[i := v]`, `forall`/`exists`; a
protocol as a state machine (`Init`, action predicates, `Next`, `Safety`) and the three obligations
of an inductive invariant (as in the AS-path problem of this topic). **New here:** a potential
function (a quantity that never goes up along a walk) as the way to rule out cycles; strengthening a
claim so an induction can carry it (a non-strict bound at every start, used one step ahead where it
turns strict); induction on a step count whose recursive call also moves the start; the `forall`
statement over two variables with its own `ensures`.

**The domain in one paragraph.** In distance-vector routing (RIP, RFC 2453, and the Bellman-Ford
algorithm behind it) every router keeps, for each destination, a distance estimate `d[u]` and a next
hop `nh[u]`: the neighbour it forwards packets to. A router learns from a neighbour `v`'s distance:
if going through `v` (link cost plus `d[v]`) is cheaper than what it has, it switches to `v`. A
forwarding loop (`u` forwards to `v`, which forwards back towards `u`) makes packets circle until
their hop limit runs out. The exercise proves that, with fixed link costs and updates that read the
neighbour's current distance, no loop can ever form: along next hops the distance strictly falls,
and a falling walk cannot come back to where it started. Topology: links 0-1 (cost 1), 0-2 (4),
1-2 (2), 1-3 (5), 2-3 (1); router 0 is the destination.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed for a probe that is code |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the `requires` that a call does not meet. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M145` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call or step that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** a predicate | Dafny unfolded the predicate in the `ensures` and names the conjunct that failed (for `Safety`: the no-loop line) | read that conjunct: it is the fact still missing |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary choice of the bound variables | the lemma call in the body that gives it (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the arguments are not known to meet the callee's `requires` | call at a point where they hold, or weaken the callee's `requires` (R2's probe) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller in the default measure | a `decreases` clause with a measure that does shrink (R3) |
| decreases expression at index 0 must be bounded below by 0 | the measure's first component is an `int` that could go negative | the same `decreases` clause |
| Warning: Could not find a trigger for this quantifier (on a `forall` statement) | the conclusion Dafny would draw from the body has no term that mentions every bound variable; warnings count as errors here | give the `forall` statement its own `ensures` (Traps) |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `InvSafe`

Statement: from `Inv(s)` prove `Safety(s)`. `Inv` is frozen, and `InvInit` and `InvNext` are
already proved, so with `InvSafe` the three obligations of an inductive invariant are complete and
`Safety` holds in every reachable state. `Safety` has two parts after `WF`. "Every router with a
route delivers within 3 hops" needs no step: `Hop(s, u, 3)` has a literal step count, so Dafny
unfolds it to `nh[nh[nh[u]]]`, and the arithmetic on 4 routers (each hop lowers `d`, and four
falling values do not fit on routers 1..3) does the rest. "No router is forwarded back to itself,
for any `k`" speaks of walks of every length, which no fixed unfolding covers: that part needs an
induction on `k`, in a helper lemma. The helper cannot simply claim "never back to `u`": that is
not what the next step needs. It needs a bound on a quantity that the walk never increases.

### Induction that moves the start

**R1 · a recursive lemma call at the next point `R1_le(x / 2, k - 1);`** changes the **context**:
the lemma's own `ensures` at the next point, `Halve(x / 2, k - 1) <= x / 2`, becomes known. That is
the induction hypothesis, at a different first argument as well as a smaller `k`. With one
unfolding (`Halve(x, k) == Halve(x / 2, k - 1)` for `k > 0`) and `x / 2 <= x`, Dafny gets
`Halve(x, k) <= x`. The statement is a bound that holds at **every** start `x >= 0`, 0 included,
so the hypothesis can be used wherever the walk goes next. `{:induction false}` stops Dafny from
finding the hypothesis by itself (automatic induction), so the call is visibly the step.
Placeholders: `x: int`, `k: nat`; `Halve(x, k)` is `x` halved `k` times, and it stays at 0 once
there.

| Experiment | Verifier |
|---|---|
| probe `assert Halve(x / 2, k - 1) <= x / 2;` | ✗ unknown |
| off R1 `R1_le(x / 2, k - 1);` | ✗ postcondition `ensures Halve(x, k) <= x` |

The probe sits just before the call: the hypothesis at the next point is known only after it.

### Strict from non-strict, one step ahead

**R2 · the bound used one step ahead `R1_le(x / 2, k - 1);`** changes the **context**: it gives
`Halve(x, k) == Halve(x / 2, k - 1) <= x / 2`, and `x / 2 < x` because `x >= 1`, so the claim turns
strict: `Halve(x, k) < x`, hence `!= x`. The strict claim cannot carry its own induction: calling
`R2_drop` on the next point (the probe) fails both of its `requires`, because one step on the value
may already be 0 (`1 / 2 == 0`) and the steps may have run out (`k - 1 == 0`). That is why the
lemma that does the induction (R1) is non-strict and holds at 0. Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| probe `R2_drop(x / 2, k - 1);` | ✗ precondition `requires x >= 1 && k >= 1` · ✗ precondition `requires x >= 1 && k >= 1` |
| off R2 `R1_le(x / 2, k - 1);` | ✗ postcondition `ensures Halve(x, k) < x` |

### A measure for the step count

**R3 · `decreases k`** changes the **goal list**: every recursive call must make the measure
smaller, and this replaces the default measure. With no `decreases`, a lemma's measure is its
parameters in order: for `R3_rise(x, k)` that is `(x, k)`, and `x` comes first. The call
`R3_rise(x + 1, k - 1)` passes a larger `x` (and, as an `int`, `x` need not stay at or above 0:
the second error). `decreases k` says the steps left get fewer, which they do. Placeholders:
`x: int`, `k: nat`; `Rise(x, k)` counts `x` up `k` times.

| Experiment | Verifier |
|---|---|
| off R3 `decreases k` | ✗ termination `R3_rise(x + 1, k - 1);` · ✗ termination `R3_rise(x + 1, k - 1);` |

In the exercise the start is a `Node`, which lies in `0..3`, so only the first error ("cannot prove
termination") appears.

### A `forall` statement with its own `ensures`

**R4 · `forall x, k | R(x, k) ensures Q(x, k) { … }`** changes the **context**: the body proves
`Q(x, k)` for an arbitrary `x` and `k` with `R(x, k)` (the `ensures` is the body's goal), and
afterwards `forall x, k :: R(x, k) ==> Q(x, k)` is known. Without an `ensures`, Dafny concludes the
body's lemma `ensures` instead, which here is a fact about `x / 2` and `k - 1`, not `Q`.
Placeholders: `R(x, k)` = `x >= 1 && k >= 1`, `Q(x, k)` = `Halve(x, k) < x`.

| Experiment | Verifier |
|---|---|
| off R4 `R1_le(x / 2, k - 1);` | ✗ forall postcondition `ensures Halve(x, k) < x` |

### Worked combination

**W1 · R1 + R3 + R2 + R4:** doubling with a cap. `Dbl(x, k)` doubles `x` `k` times but never past
64 (`Cap`), where it stays. `W1_ge` proves the non-strict bound `Dbl(y, j) >= y` from every start in
`0..64` by induction (R1) on the measure `j` (R3: the first argument grows, so the default measure
fails). `W1_never` uses it one step ahead, where it turns strict (R2), for every `x` in `1..63` and
every `k >= 1` at once (R4): the value never comes back to `x`. The direction is mirrored (up, not
down), and the cap plays the part of a value that stays put.

| Experiment | Verifier |
|---|---|
| off W1 `decreases j` | ✗ termination `W1_ge(Cap(2 * y), j - 1);` |
| off W1 `W1_ge(Cap(2 * y), j - 1);` | ✗ postcondition `ensures Dbl(y, j) >= y` |
| off W1 `W1_ge(Cap(2 * x), k - 1);` | ✗ forall postcondition `ensures Dbl(x, k) != x` |

`W1_ge`'s first parameter is bounded (`0 <= y <= 64`), so only one termination error appears. The
exercise has the same shape: decide which quantity is the potential, which starts the bound holds
at, and where to use it.

## Traps

- **Only strictly better updates.** On a copy of your finished solution, delete
  `&& Cost(u, v) + s.d[v] < s.d[u]` from `Update` and `tools/check-file <copy>` reports `InvNext`
  failing with 3 errors, related locations the `d[0] == 0` conjunct (router 0 may now "update" to a
  positive distance), the `0 <= s.d[u] <= INF` conjunct and the next-hop conjunct of `Inv`. The bug
  is real: router 1 takes `d = 1` via 0, router 2 takes `d = 3` via 1, and then router 1 switches to
  2 although that is worse, `d = 2 + 3 = 5`, so 1 and 2 forward to each other. A distance that can
  go up breaks the potential. Real RIP never switches to a worse neighbour, but its other rule (a
  router always believes its current next hop, even when the news is worse) lets a distance go up
  after a link fails; the next problem of this topic shows that. Changing `<` to `<=` keeps
  everything verifying: switching between equally short routes is harmless, because each hop still
  pays a positive link cost.
- **The link check is load-bearing.** Deleting `&& Adj(u, v)` from `Update` breaks `InvNext` with one
  postcondition error, related location the next-hop conjunct of `Inv`: without a link there is no
  positive cost, and `d` need not fall along that hop.
- **A strict helper cannot call itself.** Stating the helper as "from `u != 0` with `k >= 1`, the
  distance after `k` hops is below `d[u]`" fails: its recursive call at the next hop with `k - 1`
  steps gives "a precondition for this call could not be proved", because the next hop may be 0 and
  `k - 1` may be 0. Prove the non-strict bound at every start with a route, 0 included (R1), and get
  the strict one by using it one hop ahead (R2).
- **The bound at `u` itself proves nothing strict.** In `InvSafe`, calling the helper at `u` with `k`
  steps gives `d[Hop(s, u, k)] <= d[u]`, which allows `Hop(s, u, k) == u`: "possible violation of
  postcondition of forall statement". Call it one hop ahead.
- **The `forall` statement needs its `ensures`.** Without it, the body's lemma call has an `ensures`
  about the next hop and `k - 1`, and no term in it mentions both `u` and `k` the way a trigger must
  (`k - 1` is arithmetic). Dafny reports "Could not find a trigger for this quantifier" at the
  `forall` line. It is a warning, and the checker treats warnings as errors.
- **`decreases` on the helper.** The recursive call passes the next hop for `u`, so the default
  measure `(s, u, k)` fails ("cannot prove termination; try supplying a decreases clause" at the
  call). Measure the steps left (R3).
- **Automatic induction can hide the step.** Without `{:induction false}`, once the measure is `k`,
  Dafny proves the helper with an empty body. That proof is fine, but it hides the induction. With
  `{:induction false}` the call is needed, and deleting it gives one postcondition error at
  `if k > 0 {`.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: look for the missing fact (usually an induction call or a lemma use), not a bug in the
  statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim about walks of every length | a helper `lemma {:induction false}` with a step-count parameter and an induction on it | R1 |
| the induction step when the start moves too | `if k > 0 { R1_le(x / 2, k - 1); }` | R1 |
| no cycle along a walk | a potential that never goes up: a non-strict bound from every start, used one step ahead where it is strict | R1, R2 |
| strict from non-strict | `R1_le(x / 2, k - 1);` in `R2_drop`, with `x / 2 < x` | R2 |
| termination when the first parameter does not shrink | `decreases k` | R3 |
| a claim for every pair `(x, k)` | `forall x: int, k: nat \| R(x, k) ensures Q(x, k) { … }` | R4 |
| Safety in every reachable state | `Inv` with `Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safety` | |
| a recursive function at a literal depth | nothing: Dafny unfolds `Hop(s, u, 3)` by itself | |
| which conjunct failed | the "this proposition could not be proved" related location | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
