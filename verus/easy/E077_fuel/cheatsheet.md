# E077 · Fuel: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`. E009 (*Unfold pow2 by hand*): a recursive spec fn unfolds one level per use, so a value
that needs several unfoldings is reached with a chain of `assert`s. **New here:**
`reveal_with_fuel`, counting the fuel a goal needs, and what fuel costs when a function has two
recursive calls.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E077` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the unfoldings available did not reach the terms the `ensures` mentions | `reveal_with_fuel(f, k);` (R1) with enough fuel (R2, R3) |
| assertion failed | the asserted fact is not known there | more fuel, or a `reveal_with_fuel` line above the `assert` (it acts from its line on) |
| function body check: Resource limit (rlimit) exceeded | the solver gave up; with large fuel on a function with two recursive calls, too many unfoldings | less fuel, or split the proof into lemmas with small fuel (W1) |

A postcondition that fails for lack of fuel shows no ✔/✘ tree: the clause is one equation, and the
verifier simply could not see far enough into the definition. Instead, `note: diagnostics via
expansion` repeats the clause as the verifier sees it, e.g. `pow2(clip(nat, old(n) + 3)) == clip(nat,
8 * pow2(old(n)))`: `clip(nat, e)` is `e` cast to `nat` (Verus computes `n + 3` as an `int`), and
`old(n)` is the parameter `n` as it was passed in.

---

## Part 1 · `pow2_plus3`

Statement: `pow2(n + 3) == 8 * pow2(n)` for every `n: nat`, where `pow2(n)` is `2^n`, defined by
`pow2(0) == 1` and `pow2(n) == 2 * pow2(n - 1)` for `n ≥ 1`.

### Fuel

**R1 · `reveal_with_fuel(f, k);`** changes the **context**: from that line on, the definition of the
recursive spec fn `f` may be unfolded up to `k` levels deep. By default the fuel is 1: Verus unfolds
each occurrence once, so `pow3(n + 2)` becomes `3 * pow3(n + 1)` and the new `pow3(n + 1)` stays
closed. With fuel 2 it is unfolded too, and the goal becomes arithmetic. E009 did the same by hand:
each `assert` there unfolded one more level. Placeholders: `pow3(n) = 3^n` (one recursive call),
`n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(n + 2) == 3 * pow3(n + 1));` | ✓ known |
| probe `assert(pow3(n + 2) == 9 * pow3(n));` | ✗ unknown |
| off R1 `reveal_with_fuel(pow3, 2);` | ✗ postcondition `pow3(n + 2) == 9 * pow3(n),` |

The probes sit above the step, so they run with the default fuel 1: one level is known, two are not.

### Counting the fuel

**R2 · the fuel count** changes the **context** by the number of levels revealed, so count before
writing `k`. A symbolic goal needs the levels between the terms it mentions: `pow3(n + 2)` down to
`pow3(n)` is 2. A concrete value needs every level down to the base, plus one to unfold the base
itself: `pow3(4) -> pow3(3) -> … -> pow3(0)` is 4 levels, and seeing `pow3(0) == 1` is a fifth.
The fuel acts from its line on: an `assert` above the line runs with fuel 1, while a `by { … }`
block below the line inherits the fuel. Fuel revealed inside a `by { … }` block does not carry past
the end of that block. With one recursive call, large fuel is cheap.
Placeholders: `pow3`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(4) == 81) by { reveal_with_fuel(pow3, 4); }` | ✗ unknown |
| probe `assert(pow3(4) == 81);` | ✗ unknown |
| off R2 `reveal_with_fuel(pow3, 5);` | ✗ postcondition `pow3(4) == 81,` |
| probe `assert(pow3(30) == 205891132094649) by { reveal_with_fuel(pow3, 31); }` | ✓ known |

## Part 2 · `fib_plus4`

Statement: `fib(n + 4) == 3 * fib(n + 1) + 2 * fib(n)` for every `n: nat`, where `fib(0) == 0`,
`fib(1) == 1` and `fib(n) == fib(n - 1) + fib(n - 2)` for `n ≥ 2`.

### Two recursive calls

**R3 · fuel with two recursive calls** changes the **context** along every branch: each level
unfolds both calls. `lucas(n + 3)` unfolds (level 1) to `lucas(n + 2) + lucas(n + 1)`, and
`lucas(n + 2)` unfolds (level 2) to `lucas(n + 1) + lucas(n)`. Every term the goal needs is
reached by level 2, so fuel 2 suffices: count the **shortest** path to each needed term, not the
longest (the chain `n + 3 -> n + 2 -> n + 1 -> n` is 3 long, but `lucas(n)` is already reached at
level 2). Fuel is not free here: `lucas(30)` with fuel 31 runs out of resources, while `pow3(30)`
with the same fuel verifies at once (R2). Placeholders: `lucas(n)`, the Lucas numbers
`2, 1, 3, 4, 7, 11, …` (each the sum of the previous two).

| Experiment | Verifier |
|---|---|
| off R3 `reveal_with_fuel(lucas, 2);` | ✗ postcondition `lucas(n + 3) == 2 * lucas(n + 1) + lucas(n),` |
| probe `assert(lucas(10) == 123) by { reveal_with_fuel(lucas, 11); }` | ✓ known |
| probe `assert(lucas(30) == 1860498) by { reveal_with_fuel(lucas, 31); }` | ✗ out of resource `proof fn r3_two_calls(n: nat)` |

## Part 3 · `pow2_12`

Statement: `pow2(12) == 4096`. No new construct: R1 with R2's count for a concrete
value (every level down to `pow2(0)`, plus one for `pow2(0)` itself).

### Worked combinations

**W1 · R1 + a lemma call:** instead of one large fuel, reuse a lemma proved with small fuel.
`r1_fuel(m)` gives `pow3(m + 2) == 9 * pow3(m)`; calling it at `m = n + 2` and at `m = n` chains
`pow3(n + 4)` down to `pow3(n)`. This is the way out when fuel gets expensive (R3).

| Experiment | Verifier |
|---|---|
| off W1 `r1_fuel(n + 2);` | ✗ postcondition `pow3(n + 4) == 81 * pow3(n),` |
| off W1 `r1_fuel(n);` | ✗ postcondition `pow3(n + 4) == 81 * pow3(n),` |

The exercise needs only R1 with the right count: one `reveal_with_fuel` line per lemma.

## Traps

- **The default fuel is 1.** One level of unfolding is automatic, which is why a goal one level deep
  verifies with an empty body and a goal two levels deep does not (R1).
- **A concrete value needs one more level than the distance to the base** (R2): `pow2(12)` needs 12
  levels to reach `pow2(0)`, and one more to see `pow2(0) == 1`.
- **`reveal_with_fuel` acts from its line on.** An `assert` above it runs with fuel 1 (R2).
- **Two recursive calls: count the shortest path to each needed term** (R3). `fib(n + 4)` needs less
  fuel than the chain `n + 4 -> n + 3 -> n + 2 -> n + 1` suggests.
- **Large fuel on a two-call function can exceed the resource limit** (R3). For a big concrete
  value, prove small lemmas and chain them (W1). Fuel a little above the count is harmless in this
  exercise.
- **`by (compute)` and `by (compute_only)` are banned here**: either would evaluate the concrete
  goal `pow2(12) == 4096` with the interpreter, without any fuel. `#[verifier::rlimit]` is banned
  too: the fix for fuel that costs too much is less fuel (W1), not a larger resource limit.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a recursive spec fn `k` levels from here on | `reveal_with_fuel(f, k);` | R1 |
| fuel for a symbolic goal | the number of levels between the terms the goal mentions | R2 |
| fuel for a concrete value `f(c)` | levels down to the base, plus one for the base itself | R2 |
| fuel with two recursive calls | the longest of the shortest paths to the needed terms | R3 |
| a value too deep for cheap fuel | lemmas with small fuel, chained by calls | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
