# H001 · Ackermann monotonicity: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call; a lexicographic `decreases m, n` on a lemma, recursive calls as induction
hypotheses, a lemma call at a spec-fn value, and unfolding one more level with an `assert` (M007).
**New here:** an induction on the upper end of an interval, a lemma call's `requires` as a goal
(opened with `if`), a non-strict fact from a strict lemma, a lemma at a nested argument whose
`requires` another lemma supplies, the order of lemma calls (bottom-up, so no cycle), unfolding
chains at literals.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H001` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end of the lemma (or of one branch) does not imply the clause | the missing lemma call: an induction hypothesis, a milestone, or a lemma at a nested argument (R3) |
| precondition not satisfied (on a lemma call, with `failed precondition` under the callee's `requires`) | the callee's `requires` at these arguments is not known at the call | open the case where it holds with `if` (R1, R2), or call the lemma that proves it first (R3) |
| recursive function must have a decreases clause (on a lemma's `proof fn` line) | the lemma is recursive, either by calling itself or through a cycle of calls (R4); nothing is verified | add `decreases …` after `END SPEC`; for a cycle, either give every lemma in it a `decreases` that each call lowers, or (as here) remove the call that goes back up |
| could not prove termination (on a recursive call) | the call's arguments are not smaller in the `decreases` measure | `decreases n2` for an induction on the upper end (R1); `decreases m, n` for a lexicographic one |
| assertion failed (on an unfolding `assert(f(k) == v)`) | `f(k - 1)`'s value is not known yet | assert the level below first (R5) |
| a note under `note: diagnostics via expansion` | the failed clause, with `old(n)` for the argument `n` and `clip(nat, x)` for an `int` value turned into a `nat` | read it as the clause itself |

---

## Part 1 · `lemma_ack_mono_n`

Statement: `n1 < n2 ==> ack(m, n1) < ack(m, n2)`. Before it come the milestones `lemma_ack_gt`
(`ack(m, n) > n`, M007's lemma) and `lemma_ack_succ` (`ack(m, n) < ack(m, n + 1)`: for `m > 0`,
`ack(m, n + 1)` unfolds by itself to `ack(m - 1, ack(m, n))`, and `lemma_ack_gt` at that nested
argument closes it). The monotonicity is then an induction on the upper end `n2` (`decreases n2`),
with `n1` fixed.

### Induction on the upper end

**R1 · `requires a < b` with `decreases b`** changes the **goal list**: the recursive call at
`(a, b - 1)` is the induction hypothesis, and its `requires a < b - 1` is a goal at the call. Open
that case with `if a < b - 1 { … }`. The other case, `a == b - 1`, is one step, which the
verifier unfolds by itself for `trip` (in the exercise, `lemma_ack_succ` supplies it). Placeholders:
the guide's `trip(n) = 3 * n`, written as a recursion.

| Experiment | Verifier |
|---|---|
| probe `r1_trip_lt(a, (b - 1) as nat);` | ✗ precondition `r1_trip_lt(a, (b - 1) as nat);` |
| off R1 `r1_trip_lt(a, (b - 1) as nat);` | ✗ postcondition `trip(a) < trip(b),` |

The probe is the same call without its `if`: Verus refuses it, because `a < b - 1` fails when
`a == b - 1`.

### Lemma call order

**R4 · the order of lemma calls** changes the **goal list**. A call adds the callee's `ensures` to
the context, and the order of the lemmas in the text does not matter. Lemmas that call each other
in a cycle are one recursion: Verus accepts the cycle only when each lemma in it has a `decreases`
measure that every call in the cycle lowers (mutual recursion). Without one it reports "recursive
function must have a decreases clause" and stops before verifying anything. Here no cycle is
needed: prove lemmas bottom-up, each calling only lemmas below it. Placeholders: `r4_low` (`trip(n) >= n`) and `r4_high`, which calls it.

| Experiment | Verifier |
|---|---|
| probe `r4_high(n);` | ✗ termination `proof fn r4_low(n: nat)` |
| off R4 `lemma_trip_gt(n);` | ✗ postcondition `trip(n) >= n,` |
| off R4 `r4_low(n);` | ✗ precondition `r2_trip_le(n, trip(n));` |

The probe puts a call of `r4_high` inside `r4_low`, which `r4_high` calls: the error lands on
`r4_low`, a lemma with no recursive call of its own. In the exercise the bottom-up order is gt,
succ, mono_n, diag, mono_m, one, two, three.

## Part 2 · `lemma_ack_diag`

Statement: `ack(m, n + 1) <= ack(m + 1, n)`: one step right on level `m` is at most one level up.
An induction on `n`. For `n > 0` the right side unfolds by itself to `ack(m, k)` with
`k = ack(m + 1, n - 1)`, so the goal compares `ack(m, _)` at `n + 1` and at the nested argument
`k`. That is `lemma_ack_mono_n` once `n + 1 <= k` is known.

### A non-strict fact from a strict lemma

**R2 · `if a < b { strict_lemma(a, b); }`** changes the **goal list**: a call adds the callee's
`requires` as a goal, so a strict lemma (`requires a < b`) cannot be called where `a == b` may
hold. Call it under `if a < b`; when `a == b` the goal `f(a) <= f(b)` holds as it stands.
Placeholders: `trip(a) <= trip(b)` from `r1_trip_lt`.

| Experiment | Verifier |
|---|---|
| probe `r1_trip_lt(a, b);` | ✗ precondition `r1_trip_lt(a, b);` |
| off R2 `r1_trip_lt(a, b);` | ✗ postcondition `trip(a) <= trip(b),` |

### A lemma at a nested argument

**R3 · a lemma at a nested argument, its `requires` supplied first** changes the **context** in
order: `r1_trip_lt(b, trip(b))` compares `trip` at `b` and at the spec value `trip(b)`. Its
`requires b < trip(b)` is a fact about that value, which another lemma (`lemma_trip_gt(b)`)
supplies first. Placeholders: `trip(b) < trip(trip(b))` for `b >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(b < trip(b));` | ✗ unknown |
| off R3 `lemma_trip_gt(b);` | ✗ precondition `r1_trip_lt(b, trip(b));` |
| off R3 `r1_trip_lt(b, trip(b));` | ✗ postcondition `trip(b) < trip(trip(b)),` |

The probe sits before both calls: nothing says `trip(b) > b` until `lemma_trip_gt` runs.

### Worked combinations

**W1 · induction hypothesis + R3:** `nest(n) > n`, where `nest(n) = 3^n` is `trip` applied `n`
times to 1. `nest(n)` unfolds to `trip(x)` with `x = nest(n - 1)`. The hypothesis gives
`x > n - 1`, so `x >= 1`, the `requires` of `lemma_trip_gt` at the nested argument `x`; that call
gives `trip(x) > x >= n`.

| Experiment | Verifier |
|---|---|
| off W1 `w1_nest_gt((n - 1) as nat);` | ✗ precondition `lemma_trip_gt(nest((n - 1) as nat));` · ✗ postcondition `nest(n) > n,` |
| probe `assert(nest(n) > n);` | ✗ unknown |
| off W1 `lemma_trip_gt(nest((n - 1) as nat));` | ✗ postcondition `nest(n) > n,` |

The probe sits between the two calls: the hypothesis alone does not give the goal.

**W2 · W1 + R2:** `trip(n + 1) <= nest(n + 1)`. The right side unfolds to `trip(nest(n))`, so the
goal compares `trip` at `n + 1` and at the nested argument `nest(n)`: the non-strict lemma there,
once W1 has given `n + 1 <= nest(n)`.

| Experiment | Verifier |
|---|---|
| off W2 `w1_nest_gt(n);` | ✗ precondition `r2_trip_le(n + 1, nest(n));` |
| off W2 `r2_trip_le(n + 1, nest(n));` | ✗ postcondition `trip(n + 1) <= nest(n + 1),` |

The exercise's `n > 0` case has W2's shape with two facts behind `n + 1 <= k` instead of one, each
a lemma call (W1 needs only one). Its strict
`lemma_ack_mono_n` is called under `if n + 1 < k` (R2). With the `if` in place a missing fact does
not give "precondition not satisfied": the call is skipped, and the error is "postcondition not
satisfied".

## Part 3 · `lemma_ack_mono_m`

Statement: `ack(m, n) < ack(m + 1, n)`. No induction and no new entry: a strict step and a
non-strict one, chained like M007's W1: from `ack(m, n)` one step right to `ack(m, n + 1)`, then
from there one level up to `ack(m + 1, n)`. Both steps are lemmas proved above.

## Part 4 · `lemma_ack_two`

Statement: `ack(2, n) == 2 * n + 3`. Before it comes the milestone `lemma_ack_one`
(`ack(1, n) == n + 2`, M007's lemma). An induction on `n`: `ack(2, n)` unfolds to `ack(1, k)` with
`k = ack(2, n - 1)`, so the step is W1's shape with an equation in place of a bound. The
hypothesis gives `k`, and `lemma_ack_one` at the nested argument `k` gives `ack(1, k) == k + 2`.
The base case `ack(2, 0)` unfolds to `ack(1, 1)`: `lemma_ack_one(1)`.

## Part 5 · `lemma_ack_three`

Statement: `ack(3, n) + 3 == pow2(n + 3)`. The step case is Part 4's shape one level up, with
`lemma_ack_two` at the nested argument `ack(3, n - 1)`; `pow2(n + 3) == 2 * pow2(n + 2)` unfolds by
itself. The base case needs `pow2(3) == 8`.

### Unfolding at literals

**R5 · a chain `assert(f(0) == v0); assert(f(1) == v1); …`** changes the **context** one level at
a time. Each `assert(f(k) == v)` unfolds `f(k)` one level, to an expression in `f(k - 1)`, and
needs `f(k - 1)`'s value already known. So the chain starts at `f(0)` and climbs; the top level
then unfolds by itself inside the goal. Placeholders: `trip(3) == 9`.

| Experiment | Verifier |
|---|---|
| probe `assert(trip(3) == trip(2) + 3);` | ✓ known |
| off R5 `assert(trip(0) == 0);` | ✗ assertion `assert(trip(1) == 3);` |
| off R5 `assert(trip(1) == 3);` | ✗ assertion `assert(trip(2) == 6);` |
| off R5 `assert(trip(2) == 6);` | ✗ postcondition `trip(3) == 9,` |

The probe shows the first unfolding is automatic: what is missing is the value of `trip(2)`, and
under it `trip(1)` and `trip(0)`. Removing one link makes the next one fail, not the goal.

## Traps

- **`decreases` is not part of the frozen signature.** Write it after `// END SPEC`, between the
  `ensures` and the `{` of the body. In a milestone, write it after the `ensures`.
- **A cycle of lemma calls with no shared measure** gives "recursive function must have a
  decreases clause" on a lemma that never calls itself (R4). Look for a call that goes back up the
  dependency order (for example `lemma_ack_mono_n` inside `lemma_ack_succ`) and prove that fact
  another way. (A cycle is legal when every lemma in it has a `decreases` that each call lowers;
  this exercise does not need one.)
- **A strict lemma has a `requires`.** Calling `lemma_ack_mono_n(m, a, b)` where `a == b` may hold
  is "precondition not satisfied" (R1, R2): call it under `if a < b`.
- **The `if` hides a missing fact.** Under `if n + 1 < k` the verifier does not complain that it
  cannot prove `n + 1 < k`: it skips the call in that case, and the postcondition fails instead.
  To find out which fact is missing, probe it with `assert(n + 1 <= k);` before the `if`.
- **`pow2(3) == 8` is not known by itself**, and neither is `pow2(2) == 4`: each `assert` unfolds
  one level (R5). Assert `pow2(0)`, `pow2(1)`, `pow2(2)` in that order. `reveal_with_fuel(pow2, 4);`
  in place of the chain also works (fuel 3 is one short: "postcondition not satisfied"); the chain
  is the tool that works for any recursive spec fn without guessing the fuel.
- **`compute` and `compute_only` are banned**, so the base cases are proved by unfolding, not by
  evaluation. `rlimit` is banned as everywhere in this topic.
- **`m - 1` is an `int`** in spec code; a `nat` argument needs `(m - 1) as nat`. `ack(m, n + 1)`
  unfolds to the call at `n` by itself: the verifier simplifies `(n + 1 - 1) as nat`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `f(a) < f(b)` for all `a < b`, from a one-step fact | `requires a < b`, `decreases b`; the step lemma at `b - 1`; `if a < b - 1 { lemma(a, (b - 1) as nat); }` | R1 |
| `f(a) <= f(b)` from a strict lemma | `if a < b { strict(a, b); }` | R2 |
| a lemma at a nested argument `g(x)` | first the call that proves its `requires` at `g(x)`, then `lemma(x, g(x));` | R3 |
| lemmas that use each other | prove bottom-up; a cycle of calls needs a `decreases` on each lemma that every call in it lowers | R4 |
| the value of `f` at a small literal | `assert(f(0) == v0); assert(f(1) == v1); …` up to one below the literal | R5 |
| a bound for an outer call from a bound on the inner one | induction hypothesis, then the lemma at the nested argument | W1 |
| compare `f` at `a` and at a nested argument `k` | prove `a <= k` (W1), then the non-strict lemma at `(a, k)` | W2 |
| name a spec value inside a proof | `let k = ack(m + 1, (n - 1) as nat);` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
