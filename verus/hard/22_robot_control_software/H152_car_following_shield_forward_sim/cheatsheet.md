# H152 · Car-following shield that simulates both vehicles forward (RSS-style): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R6's step is in
`leak_exec`), and **W1**, **W2** are `w1_never_13` and `w2_other_hour`. Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `i64`, `spec fn`, `proof fn`, tuples, arithmetic in spec code on `int`. **Seen before,
repeated here** so the sheet stands alone: a recursive spec fn unfolds one level, induction by a
self-call, a bound by progress (M266). **New here:** an invariant that is a statement about the
simulated future (a `forall` over ticks), and moving it from one state to the next; `assert forall`
with a lemma call inside; a finite loop that decides a claim about infinitely many ticks; a ghost tick
counter; an environment (the leader) that may do anything in its range.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H152` checks that.
To try a step of the exercise on its own, copy your `problem.rs` somewhere, edit the copy, and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed on the line `assert forall … by {` | the block does not prove the body for an arbitrary `k` | an instance of a known `forall` (R4, W2), or a lemma call for that `k` (R5) |
| postcondition not satisfied, `at this exit` on a `return false` | the `forall` in `b == …` is not known to be false | name the tick where it fails (R7); inside a loop, also say in the invariant what your ghost names stand for |
| postcondition not satisfied on `inv(…)` | a conjunct of your invariant is not known for that state; the tree marks it `✘` | the missing step, or another invariant |
| postcondition not satisfied in a lemma | the induction step or the base case is missing | the self-call (R2, R3); an assert that mentions the base case (R1) |
| precondition not satisfied, `failed precondition` in `tick_exec` or `check_exec` | an argument's range is not known at the call | in the loop: position bounds and a progress line (R8); in `shield`: a conjunct of `inv`, or the range test |
| invariant not satisfied before loop / at end of loop body | the exec cars and the spec cars differ, at the start or after a pass | the first tick's accelerations, or the braking of the pass |
| could not prove termination | the self-call is not known to be on a smaller argument | put it under the `if` that excludes the base case (R3) |
| cannot use `vstd::prelude::spec_chained_cmp` in executable context | `lo <= a <= hi` is spec-only | in exec: `lo <= a && a <= hi` |
| note: function body check (or: while loop): not all errors may have been reported | Verus listed only the first failures of that function or loop | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(x)` is the parameter `x` as passed, `tmp%%` is a value without a name (so a chained
range check prints as `tmp%% <= tmp%%`), a constant prints as a call (`BF()`), `-BF` prints as
`0 - BF()`, and a pair is compared part by part (`.0`, `.1`).

---

## Part 1 · `inv`

Statement: write what is true of every state that the shielded system can reach. Nothing here is
verified on its own: `inv` is right when Parts 2–4 and Part 6 go through.

`xf < xl` alone passes the three frozen obligations (`init_inv`, `step_inv`, `inv_safe`): `next` only
allows an `af` that passed the check, so one shielded tick is always safe. What it does not give is
such an `af`. With the follower at 0 at speed 100 and a parked leader at 1, `xf < xl` holds and no
acceleration passes: even braking takes the follower to 98. `shield` has nothing to return there, and
`lemma_fallback_passes` is false. So `inv` must also say that braking is still good enough.

The shield's `check` is a promise about the future, made for one command: "after `af` now, braking at
every later tick keeps us behind". When that tick is over, the promise is a statement about the new
state, with no command in it. Ask what the check has promised about the state it leads to: that is
the invariant.

This is an **infinite** promise (`k >= 0`, no upper end). A promise up to tick 50 would still pass
`step_inv`, because the next state gets its promise from `check(s, af)`, which covers every tick. It
fails when `inv(s)` has to give back `check(s, -BF)`: one tick of braking and then `k` more is
`k + 1` ticks from `s`, so already `check` at tick 50 needs tick 51 of the promise.

**R4 · a `forall` in the context is used only at terms that match its trigger.** It changes the
**context** when you mention such a term: `assert(P(c));` adds the instance at `c`. A goal about
plain numbers mentions no `P`, so nothing fires. A named spec fn as the trigger (`#[trigger]
fuller(a, b, k)`) makes the instance easy to name. In the guide a tank loses `d` litres per hour,
`drain(m, d, k)` is its level after `k` hours, and `fuller(a, b, k)` compares two tanks after `k`
hours. Placeholders: `a b: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(a > b);` | ✗ unknown |
| off R4 `assert(fuller(a, b, 0));` | ✗ postcondition `a > b,` |

## Part 2 · `init_inv`

Statement: two parked cars, the follower behind, satisfy `inv`. For every tick `k` you need where a
parked car is after `k` ticks. That is a fact about every level of the recursion, so it takes an
induction, once, in `lemma_later`.

### Recursion and induction

**R1 · a recursive `spec fn` unfolds one level** for each call that appears. The calls which that
unfolding produces stay folded, also a call at `0`, whose value looks obvious. An `assert` that
mentions one changes the **context**: it is unfolded too. `drain` peels off the last hour:
`drain(m, d, k)` is one hour (`sip`) after `drain(m, d, k - 1)`. Placeholder: `m: int` with `m >= 10`.

| Experiment | Verifier |
|---|---|
| probe `assert(drain(m, 5, 2) == sip(drain(m, 5, 1), 5));` | ✓ known |
| probe `assert(drain(m, 5, 1) == m - 5);` | ✗ unknown |
| off R1 `assert(drain(m, 5, 0) == m);` | ✗ assertion `assert(drain(m, 5, 1) == m - 5);` |
| off R1 `assert(drain(m, 5, 1) == m - 5);` | ✗ postcondition `drain(m, 5, 2) == m - 10,` |

The second probe stands above the two steps.

**R2 · induction on the number of steps** changes the **context**: after the self-call at `k - 1` the
lemma's own `ensures` is known for one hour less, and one unfolding adds the last hour. The verifier
does not do induction by itself. Placeholders: `m d k: int` with `0 <= m`, `0 <= d`.

| Experiment | Verifier |
|---|---|
| probe `assert(drain(m, d, k) <= m);` | ✗ unknown |
| off R2 `r2_in_range(m, d, k - 1);` | ✗ postcondition `0 <= drain(m, d, k) <= m,` |

**R3 · induction from a start that is not 0** changes the **context** in the same way. Here the claim
is "what holds at hour `k` still holds at every later hour `j`": `k` stays fixed, `j` comes down to
`k`, and `decreases j` allows the self-call. At `j == k` the claim is the `requires`. Placeholders:
`k j: int` with `0 <= k <= j`.

| Experiment | Verifier |
|---|---|
| probe `r3_stays_empty(m, d, k, j - 1);` | ✗ termination `r3_stays_empty(m, d, k, j - 1);` · ✗ precondition `0 <= k <= j,` |
| off R3 `r3_stays_empty(m, d, k, j - 1);` | ✗ postcondition `drain(m, d, j) == 0,` |

The probe stands before the `if`, where `j` may equal `k`.

### Proving a forall

**R5 · `assert forall|k| R(k) implies P(k) by { … }`** changes the **goal**: `P(k)` for one arbitrary
`k`, with `R(k)` known in the block. A lemma called there with `k` is used for every `k` at once. The
verifier never calls a lemma by itself. Placeholders: `m: int` with `0 <= m < 13`; `lucky(m, k)` says
that the level after `k` hours of losing 7 is not 13.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| k >= 0 ==> #[trigger] lucky(m, k));` | ✗ unknown |
| off R5 `r2_in_range(m, 7, k);` | ✗ assertion `assert forall\|k: int\| k >= 0 implies #[trigger] lucky(m, k) by {` |

## Part 3 · `step_inv`

Statement: from a state with `inv`, one tick, with any `af` that passes the check and any leader
acceleration `al` in `-BL ..= AL`, leads to a state with `inv`. The leader is the environment: `al`
is a parameter of the lemma, so the claim holds for every choice.

The check was made against a leader that brakes at `-BL`. The real one did something no worse for us.
"No worse" is an order on cars: no further back **and** no slower. The position alone is not
kept from tick to tick: a slower car falls back. `lemma_monotone` says that the order is kept; it is R2 with two cars. Compare the
two leaders **after** the tick, since that is where the check starts to count.

The rest is one forall proved from another, R4 inside R5:

**W2 · R4 + R5:** what is known at hour `i` is used for the goal at hour `k`, and `i` need not be `k`.
`fuller_later(a, b, k)` speaks about the hour after hour `k`. Placeholders: `a b: int`, with
`fuller(a, b, k)` known for all `k >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| k >= 0 ==> #[trigger] fuller_later(a, b, k));` | ✗ unknown |
| probe `assert(fuller(a, b, k));` | ✓ known |
| off W2 `assert(fuller(a, b, k + 1));` | ✗ assertion `assert forall\|k: int\| k >= 0 implies #[trigger] fuller_later(a, b, k) by {` |

The second probe is known but is no help: it is the wrong hour. In the exercise both forms come up:
`step_inv` needs an instance and then a lemma, `lemma_fallback_passes` two lemmas and an instance at
another tick.

## Part 4 · `inv_safe`

Statement: `inv(s)` implies `xf < xl`. R4 as it stands.

## Part 5 · `check_exec`

Statement: return exactly whether `af` passes the check. `check` speaks about every `k >= 0`; the loop
must end. After the follower has stopped nothing can go wrong any more, because the leader never moves
backward. The follower loses `BF` per tick, so this takes at most `VMAX / BF` ticks.

**R6 · an exec step that mirrors a spec step on pairs** changes the caller's **context**: the caller
learns only the `ensures`, so the equation with the spec fn is what ties the two together. A pair of
`i64` is not a pair of `int`: cast the parts, `(r.0 as int, r.1 as int) == …`. In the guide
`leak((m, lost), d)` is a tank's level and the litres lost so far, after one more hour. Placeholders:
`m lost: i64` in `0 ..= 1000`.

| Experiment | Verifier |
|---|---|
| off R6 `(r.0 as int, r.1 as int) == leak((m as int, lost as int), 7),` | ✗ postcondition `r.0 == 13,` · ✗ postcondition `r.1 == 7,` |

**R7 · a `bool` that decides a `forall`** (`ensures b == (forall …)`) changes the **goal** at each
return. At `return true` the `forall` must be proved. At `return false` it must be refuted: the
verifier needs one `k` where it fails, and does not search. An `assert` that mentions the trigger term
at that `k` supplies it. Placeholder: `m: i64` in `0 ..= 13`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(!lucky(m as int, 0));` | ✗ postcondition `b == (forall\|k: int\| k >= 0 ==> #[trigger] lucky(m as int, k)),` · ✘ `lucky(old(m), k)` |

**R8 · a ghost counter**, `let ghost mut k: int = 0;` with `proof { k = k + 1; }` in the body, changes
the **goal list**: invariants may speak about "after `k` hours" although no exec variable counts them.
Two of them also give the overflow bound: the sum grows by at most `1000` per hour (`t <= 1000 * k`),
and every hour costs the level at least 1 (`k + m <= m0`), so there are at most `m0` hours.
Placeholders: `m0: i64` in `0 ..= 1000`, the level `m`, the sum `t`.

| Experiment | Verifier |
|---|---|
| off R8 `k + m <= m0,` | ✗ overflow `t = t + m;` · ✗ postcondition `0 <= t <= 1_000_000,` |
| off R8 `0 <= t <= 1000 * k,` | ✗ overflow `t = t + m;` · ✗ postcondition `0 <= t <= 1_000_000,` |
| off R8 `proof { k = k + 1; }` | ✗ invariant maintained `0 <= t <= 1000 * k,` |

**W1 · R3 + R5 + R7 + R8:** does a tank that starts with `m0` litres and loses 7 per hour ever hold
exactly 13? The claim is about all hours; the loop stops when the tank is empty. Hours before `k` were
checked in the loop (an invariant). From hour `k` on nothing changes any more (R3). Placeholders:
`m0: i64` in `0 ..= 1000`.

| Experiment | Verifier |
|---|---|
| off W1 `m == drain(m0 as int, 7, k),` | ✗ invariant maintained `forall\|j: int\| 0 <= j < k ==> #[trigger] lucky(m0 as int, j),` · ✗ assertion `assert(!lucky(m0 as int, k));` · ✗ precondition `drain(m, d, k) == 0,` |
| off W1 `forall\|j: int\| 0 <= j < k ==> #[trigger] lucky(m0 as int, j),` | ✗ assertion `assert forall\|j: int\| j >= 0 implies #[trigger] lucky(m0 as int, j) by {` |
| off W1 `assert(!lucky(m0 as int, k));` | ✗ postcondition `b == (forall\|k: int\| k >= 0 ==> #[trigger] lucky(m0 as int, k)),` · ✘ `lucky(old(m0), k)` |
| probe `assert(forall\|j: int\| j >= 0 ==> #[trigger] lucky(m0 as int, j));` | ✗ unknown |
| off W1 `r3_stays_empty(m0 as int, 7, k, j);` | ✗ assertion `assert forall\|j: int\| j >= 0 implies #[trigger] lucky(m0 as int, j) by {` |

The exercise differs in three ways. There are two cars, and only one of them has stopped when the loop
ends. The tick at which the loop ends has not been compared yet (an empty tank is not at 13, but a
stopped car may well have hit something). And the simulation starts one tick from now, so you need a
name for the two cars at that point. The name is a `let ghost`; inside the loop its definition is
forgotten, like every fact from before the loop, unless the invariant repeats it.

## Part 6 · `shield`

Statement: return the untrusted proposal whenever it is in range and passes the check; otherwise some
other acceleration that passes. Two parts of the contract pull against each other: "always brake"
breaks the last `ensures`, "always pass the proposal on" breaks the second.

That braking passes is the reason for `inv`, and it is `lemma_fallback_passes`. `inv(s)` speaks about
ticks from `s`; `check(s, -BF)` about ticks from the state one braking tick later. The spec fn peels
off the **last** tick, and here the **first** one has to move, so the two are not one unfolding apart:
`lemma_shift` is an induction (R2), whose base case needs R1.

## Traps

- **Passing `init_inv`, `step_inv` and `inv_safe` does not make `inv` strong enough.** `xf < xl` with
  the speed ranges passes all three (in `step_inv` with the instance of `check(s, af)` at tick 0). Only
  `lemma_fallback_passes` rejects it: "assertion failed". Try that lemma early.
- **A bounded promise does not work.** With `0 <= k <= 50` in `inv`, braking for one tick needs tick
  51: "assertion failed" in `lemma_fallback_passes`. (Cars do stop, so a horizon can be made to work,
  but you then have to prove that it is long enough.)
- **`check(s, 0)` is not an invariant.** The shield may let an acceleration through that leaves just
  enough room to brake, and then keeping the speed no longer passes. Example: follower at 0 with speed
  0, leader at 1 with speed 4, `af = 1`; if the leader brakes, the next state is 1 and 1, 2 and 1,
  and there `check(s2, 0)` fails at tick 0 (2 against 2). Do not put a fixed command other
  than full braking into `inv`.
- **`while` the follower moves, not `while` both move.** A stopped leader is the dangerous case.
- **The first tick is not a braking tick for the follower.** It uses `af`, and the leader brakes with
  `-BL` in that same tick. Tick `k == 0` of `check` is the state after it.
- **Two different brakes.** The follower brakes with `-BF`, the leader with `-BL`. The wrong one in
  the loop gives "invariant not satisfied at end of loop body" on that car's invariant.
- **The position bound needs one spare tick.** Both cars have already moved once before the loop, so
  the bound at `k == 0` must allow for `VMAX`: with `VMAX * k` you get "invariant not satisfied before
  loop".
- **Keep the trigger a named spec fn.** With the comparison of the two `hold` calls written out in
  `inv`, a proof whose `assert forall` speaks about `behind(…)` no longer gives `inv(s2)`:
  "postcondition not satisfied".
- **`-BF` in spec code is an `int`, `s.vf` is an `i64`.** Use `fol(s)` and `lead(s)`, which cast. In
  exec code `lemma_…(*s)` needs the `*`, because `s` is a `&Cars`.
- **`tick`, `hold` and `check` cannot be called in exec code.** Compute the clamp with `if`, in
  `tick_exec`.
- **While `inv` is `true // TODO`, `init_inv` and `step_inv` pass with empty bodies.** They are not
  done until `inv` is written.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the base case of a recursive spec fn | `assert(f(c, 0) == c);` | R1 |
| a fact after `k` steps | `if k > 0 { l(…, k - 1); }` with `decreases k` | R2 |
| "from step `k` on" | `if k < j { l(…, k, j - 1); }` with `decreases j` | R3 |
| use a known `forall` | `assert(P(c));` for the instance you need | R4 |
| prove a `forall` with a lemma | `assert forall\|k: int\| k >= 0 implies #[trigger] P(k) by { l(k); }` | R5 |
| a `forall` at `k` from another one at `k + 1` | the instance `assert(P(k + 1));` in the block | W2 |
| an exec pair equals a spec pair | `(r.0 as int, r.1 as int) == f(…)` | R6 |
| `return false` for `b == (forall …)` | `assert(!P(w));` first | R7 |
| count passes for the proof only | `let ghost mut k: int = 0;` … `proof { k = k + 1; }` | R8 |
| a sum or position stays small | `invariant x <= START + STEP * k, k + v <= V` | R8 |
| decide a claim about all ticks | loop until nothing changes, then `assert forall` with `if j >= k { … }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
