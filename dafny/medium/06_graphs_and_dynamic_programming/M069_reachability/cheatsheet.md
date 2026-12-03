# M069 · Reachability: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and predicates, lemmas with `requires`/`ensures`, `if`,
recursion on `nat`. **New here:** inductive definitions (`least predicate`), how far the verifier
unfolds them, induction on a derivation (`least lemma`) with `{:induction false}`, splitting on the
rule that fired, and building derivations by recursion.

A **least predicate** `P` is the smallest predicate closed under its rules (the disjuncts of its
body). `P(a)` holds exactly when finitely many rule uses, a **derivation**, lead to it. `CanReach` in
the exercise is reachability on the graph of the integers with edges `x → x + 3` and `x → x + 5`; the
guide's `Hop` uses edges `x → x + 2` and `x → x + 7`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M069` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" in the predicate's body) | what the verifier knows at the end of the lemma does not give that `ensures` | the recursive call on the premise (R2, R3, R4), or an intermediate `assert` for a long derivation (R1) |
| a precondition for this call could not be proved (+ related location: the `requires`) | the call's premise is not known at that point, e.g. a least lemma called on a premise whose rule did not fire | split on the rule that fired, and call in the branch where the premise holds (R4) |
| cannot prove termination; try supplying a decreases clause | the recursive call does not shrink the lemma's default measure, its parameters in order | `decreases n` with the parameter that does shrink (W1) |
| decreases expression must be bounded below by 0 | the measure is an `int` that may be negative, as in a plain lemma recursing on an `int` premise | a `least lemma` (it recurses on the derivation, R2), or a `nat`/bounded measure |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 2` may be negative where a `nat` is expected | put the call under `if n > 0` |
| assertion might not hold | the asserted fact is not known there | the lemma call or intermediate `assert` that would supply it |

---

## Part 1 · `EvSound`

Statement: every `n` with a derivation of `Ev(n)` is a nonnegative even number. The lemma is a
`least lemma` with `{:induction false}`.

### Inductive definitions

**R1 · `least predicate`** changes the **context**: `P(args)` is known to equal its body, and the
verifier unfolds that about two levels by itself. So a derivation of two steps (edges) is found
automatically (`Hop(x, x + 9)`: one edge of 2, one of 7), but a longer one is not: assert the
derivation from an intermediate point first, and the rest is again within two unfoldings. A
**negative** fact (no derivation exists, as for `Hop(x, x - 1)`) is never found by unfolding; it
needs a least lemma (R2). Placeholders: `Hop` with edges `+2` and `+7`, `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Hop(x, x + 9);` | ✓ known |
| probe `assert Hop(x, x + 6);` | ✗ unknown |
| probe `assert !Hop(x, x - 1);` | ✗ unknown |
| off R1 `assert Hop(x + 2, x + 6);` | ✗ postcondition `ensures Hop(x, x + 6)` |

`Hop(x, x + 6)` takes three edges of 2. The step asserts the two-edge derivation from `x + 2`; one
more unfolding gives the `ensures`.

### Induction on a derivation

**R2 · `least lemma {:induction false}` plus a recursive call** changes the **context**. A least
lemma whose `requires` is `P(n)` proves its `ensures` by induction on the **derivation** of `P(n)`.
In its body the rule that fired is visible: past the base case, the premise (`Pow2(n / 2)`) is known.
The body may call the lemma on that premise, even though the argument is an `int` with no lower
bound, and the call adds the `ensures` at the premise. `{:induction false}` turns off Dafny's
automatic induction, which proves this lemma with an empty body (`R2_auto` in the guide).
Placeholders: `Pow2(n)`, "n is a power of two" (`n == 1`, or `n` even and `Pow2(n / 2)`).

| Experiment | Verifier |
|---|---|
| probe `assert Pow2(n / 2);` | ✓ known |
| probe `assert n / 2 >= 1;` | ✗ unknown |
| off R2 `R2_pow2_pos(n / 2);` | ✗ postcondition `ensures n >= 1` |

The two probes sit just before the call: the premise is known, the fact about it is not until the
call adds it. In the exercise the premise of `Ev(n)` with `n != 0` is `Ev(n - 2)`.

## Part 2 · `EvComplete`

Statement: every even `n: nat` has a derivation of `Ev(n)`. The converse of Part 1, proved by
ordinary induction on `n`.

### Building a derivation

**R3 · building a derivation by recursion** changes the **context**. To prove `P(f(k))` for every
`k`, an ordinary `{:induction false}` lemma calls itself on `k - 1`, under `if k > 0`: the call adds
`P(f(k - 1))`, and one unfolding of `P` (R1) turns that into `P(f(k))`. Placeholders:
`Pow(k) = 2^k`; the lemma proves `Pow2(Pow(k))`.

| Experiment | Verifier |
|---|---|
| probe `assert Pow2(Pow(k - 1));` | ✗ unknown |
| off R3 `R3_pow_is_pow2(k - 1);` | ✗ postcondition `ensures Pow2(Pow(k))` |

## Part 3 · `ReachForward`

Statement: if `y` is reachable from `x` with steps of 3 and 5, then `x <= y` and `y` is not `x + 1`.
A least lemma with three rules, two of them recursive.

### Splitting on the rule that fired

**R4 · a case split on the rule that fired** changes the **context**. With two recursive rules the
verifier knows only that **one** of the premises holds, not which. `if P(premise1) { L(premise1); }
else { L(premise2); }` makes each call's `requires` known in its branch. Placeholders: `OddZ(n)`,
the smallest set of integers containing 1 and closed under `n - 2` and `n + 2`; the lemma proves
`n % 2 == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert OddZ(n - 2) \|\| OddZ(n + 2);` | ✓ known |
| off R4 `R4_odd(n - 2);` | ✗ postcondition `ensures n % 2 == 1` |
| probe `R4_odd(n - 2);` | ✗ precondition `R4_odd(n - 2);` |
| off R4 `R4_odd(n + 2);` | ✗ postcondition `ensures n % 2 == 1` |

The probe in the `else` branch calls the lemma on the premise that is false there: the call's
`requires` cannot be proved.

## Part 4 · `ReachFar`

Statement: every distance `n >= 8` is reachable from any `x` with steps of 3 and 5. Building
derivations again (R3), with base cases that use R1.

### Worked combination

**W1 · R1 + R3:** every distance `6 + 2n` is a `Hop`. The recursion on `n` moves the **start
point** one edge along: the call from `x + 2` gives `Hop(x + 2, x + 6 + 2 * n)`, and one unfolding
gives it from `x`. The base case is a three-edge derivation, so it needs an intermediate point
(R1). The measure is `n`, not Dafny's default (the parameters in order, starting with `x`, which
grows and has no lower bound), hence `decreases n`.

| Experiment | Verifier |
|---|---|
| off W1 `decreases n` | ✗ termination `W1_hop_far(x + 2, n - 1);` |
| off W1 `assert Hop(x + 4, x + 6);` | ✗ postcondition `ensures Hop(x, x + 6 + 2 * n)` |
| probe `assert Hop(x + 2, x + 6 + 2 * n);` | ✗ unknown |
| off W1 `W1_hop_far(x + 2, n - 1);` | ✗ postcondition `ensures Hop(x, x + 6 + 2 * n)` |

The exercise has the same shape with steps of 3 and 5: its `decreases n` is already in the spec.
A step of 3 needs `n - 3 >= 8`, hence three base cases; of those, only `9 = 3 + 3 + 3` is longer
than two steps.

## Traps

- **`{:induction false}` on the spec lemmas** (why it is there): it turns off Dafny's automatic
  induction, so each proof makes its own recursive call (R2, R3). Without it, `EvSound`,
  `EvComplete` and `ReachForward` verify with empty bodies; only `ReachFar` still fails.
- **A plain `lemma` cannot do a least lemma's job.** Recursing on an `int` premise (`n / 2`,
  `n - 2`) in an ordinary lemma gives "cannot prove termination" and "decreases expression must be
  bounded below by 0". A `least lemma` recurses on the derivation instead.
- **Call the lemma only on a premise that holds.** A single `ReachForward(x + 3, y)` without the
  split gives "a precondition for this call could not be proved" (R4). So does the split without
  the `x != y` test: when `x == y`, neither step rule fired.
- **`n - 2` on a `nat`.** `EvComplete(n - 2)` not guarded by `n > 0` gives "value does not satisfy
  the subset constraints of 'nat'".
- **Move the start point.** In `ReachFar`, recursing from `x` (`ReachFar(x, n - 3)`) proves
  `CanReach(x, x + n - 3)`, which says nothing about `x + n`: "a postcondition could not be proved".
- **Three steps are too many to find alone.** `CanReach(x, x + 9)` with no intermediate `assert`
  fails; 8 and 10 (two steps) need nothing (R1).
- **A probe can pass because of a LATER line.** A term such as `Hop(x + 2, x + 6)` written further
  down the same lemma lets the verifier unfold it, and an `assert Hop(x, x + 6)` above it then
  verifies. That is why R1's failing probes sit in a lemma of their own.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing call or intermediate point.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an inductive definition | `least predicate P(n: int) { base \|\| P(smaller) }` | R1 |
| a derivation of at most two steps (edges) | nothing: the verifier unfolds two levels | R1 |
| a longer derivation | `assert P(intermediate);` first, then the goal is two unfoldings away | R1 |
| prove `P(n) ==> Q(n)` by induction on the derivation | `least lemma {:induction false} L(n) requires P(n) ensures Q(n)`, body `if not base { L(premise); }` | R2 |
| two recursive rules: which one fired? | `if P(premise1) { L(premise1); } else { L(premise2); }` | R4 |
| prove `P(f(k))` for every `k` | `if k > 0 { L(k - 1); }` in a plain `{:induction false}` lemma | R3 |
| reach distance `n` from any start | recurse from the start moved one step along, on `n - step` | W1 |
| recursion on the second parameter | `decreases n` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
