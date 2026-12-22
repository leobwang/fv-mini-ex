# E142 · Fixed-timestep accumulator with a spiral-of-death clamp: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with one or more out-parameters, `requires`/`ensures`, `if`,
`const`. **New here:** splitting a number with `/` and `%` by a named constant, and clamping a
value with one `if`, on the frame loop of a game or physics engine.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E142` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `… steps <= MAXSTEPS …`) | the frame may run too many steps | the clamp (R2) |
| the same, related location `… acc2 < DT` | a whole step or more is still in the accumulator | keep only a remainder (R1), or 0 when clamped |
| the same, related location `acc + ft < … ==> steps * DT + acc2 == acc + ft` | time is lost although the clamp was not needed | split the whole total, and use both `/` and `%` (R1) |
| out-parameter 'acc2', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning that result | assign both results on every path |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Advance`

Statement: a renderer draws frames at an uneven rate, but physics is simulated in equal steps. The
standard loop ("Fix Your Timestep!", Glenn Fiedler, *Gaffer On Games*) keeps an **accumulator** of
real time not simulated yet. Once per frame it adds the frame's duration and spends it in whole
steps:

| Name | Meaning |
|---|---|
| `DT = 16` | the length of one physics step, in milliseconds (about 60 steps per second) |
| `MAXSTEPS = 5` | the most physics steps one frame may run |
| `acc` | the accumulator before this frame, `0 <= acc < DT` |
| `ft` | this frame's duration (frame time), `ft >= 0` |
| `steps` | how many physics steps this frame runs |
| `acc2` | the accumulator after this frame, again in `0 .. DT - 1` |

Time is an integer number of milliseconds, so "no time is lost" is an exact equation. With floats it
would hold only up to rounding.

The **spiral of death**: a physics step costs time to compute. If a frame has many steps to run, it
takes longer, so the next frame has even more. The clamp breaks the loop: at most `MAXSTEPS` steps,
and the time left over (the **backlog**) is dropped. The game then slows down instead of freezing.

The four `ensures`, in order:

1. Both results are in range. `acc2` meets the same bound as `acc`, so the next call's `requires`
   holds again.
2. The simulated time plus the saved time is at most the real time: physics never runs ahead.
3. While the total `acc + ft` is below `(MAXSTEPS + 1) * DT = 96` ms, it needs at most 5 steps, and
   no time is lost.
4. From 96 ms on, the frame runs exactly `MAXSTEPS` steps. Here `acc2` is free in `0 .. DT - 1`:
   keeping the total's remainder and resetting to 0 both verify.

### Splitting the total

**R1 · `x / d` and `x % d` with a constant `d > 0`** change the **context**: `0 <= x % d < d` and
`x / d * d + x % d == x` are known with no step. So `/` counts the whole groups of `d`, `%` is what
is left, and together they lose nothing. A `const` declared with a value counts as that number, so
`d` may be a name. In the guide, eggs are packed into full cartons and the rest stay loose.
Placeholders: `eggs: int` with `eggs >= 0`, `CARTON = 12`.

| Experiment | Verifier |
|---|---|
| probe `assert full * CARTON <= eggs;` | ✓ known |
| probe `assert full * CARTON == eggs;` | ✗ unknown |
| off R1 `loose := eggs % CARTON;` | ✗ postcondition `ensures full * CARTON + loose == eggs` |
| probe `assert f == 2 && l == 6;` | ✓ known |

The first two probes show that the quotient alone rounds down: it never counts too much, but it can
miss some. The last one is in a caller that packs 30 eggs. It sees only the `ensures`, and "in
range" plus "nothing lost" leaves one possible answer.

### The clamp

**R2 · `if v > LIMIT { v := LIMIT; }`** changes the **context**: after an `if`, the verifier knows
what holds on both paths. Either the branch ran and `v == LIMIT`, or it did not run and `v <= LIMIT`
with `v` unchanged. So `v <= LIMIT` holds afterwards, with no `assert`. Placeholders: `want: int`,
the volume asked for; `LOUDEST = 10`, where the dial stops.

| Experiment | Verifier |
|---|---|
| probe `assert v <= LOUDEST;` | ✗ unknown |
| off R2 `if v > LOUDEST { v := LOUDEST; }` | ✗ postcondition `ensures v <= LOUDEST` |
| probe `assert v <= want;` | ✓ known |
| probe `assert v == want;` | ✗ unknown |

The first probe sits before the clamp, the last two after it. A clamp only lowers the value
(`v <= want`), and it may really change it (`v == want` is unknown).

### Worked combinations

**W1 · R1 + R2:** a kitchen scale shows `w` grams as kilograms and grams, with one digit for the
kilograms. Split `w` with `/` and `%` (R1). If the kilograms do not fit in one digit, show the
largest reading, 9 kg 999 g (R2). The `requires` matters too: for a negative `w` the quotient is
negative, and `0 <= kg` fails. Placeholders: `w: int`, `KG = 1000`, `TOP = 9`.

| Experiment | Verifier |
|---|---|
| off W1 `requires w >= 0` | ✗ postcondition `ensures 0 <= kg <= TOP && 0 <= g < KG` |
| probe `assert kg * KG + g == w;` | ✓ known |
| off W1 `if kg > TOP { kg, g := TOP, KG - 1; }` | ✗ postcondition `ensures 0 <= kg <= TOP && 0 <= g < KG` |
| probe `assert kg * KG + g <= w;` | ✓ known |
| probe `assert kg * KG + g >= w;` | ✗ unknown |

Before the clamp the split is exact. After it only `<=` is left: the reading never shows too much,
and it may show too little. The exercise has the same shape, with time instead of weight.

## Traps

- **Keeping the backlog breaks the range.** With `acc2 := total - MAXSTEPS * DT` in the clamp, `acc2`
  can be 16 or more, and the first `ensures` fails at `acc2 < DT`. The backlog must be dropped: that
  is what stops the spiral.
- **Split the total, not the frame time.** `ft / DT` and `ft % DT` forget what the last frame saved in
  `acc`, and the third `ensures` fails.
- **`acc2 := 0` on every frame loses time.** It is right only when the clamp is active. Otherwise the
  third `ensures` fails.
- **Exactly `MAXSTEPS` steps is not yet clamped.** For a total of 80 to 95 ms the 5 steps fit, and the
  rest must be kept. `if steps >= MAXSTEPS { steps, acc2 := MAXSTEPS, 0; }` fails the third
  `ensures`; the test is `>`.
- **Clamping means the most steps, not none.** Skipping the physics on a slow frame
  (`steps, acc2 := 0, 0` in the clamp) fails the last `ensures`.
- **An error can hide a later one.** A failed `ensures` is reported and then assumed, so fix the first
  one and look again.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| how many whole groups of `d` fit in `x` | `x / d` | R1 |
| what is left over | `x % d`, known to be in `0 .. d - 1` | R1 |
| "the split loses nothing" | `x / d * d + x % d == x`, known with no step | R1 |
| assign two results at once | `q, r := x / d, x % d;` | R1, W1 |
| cap a value at a limit | `if v > LIMIT { v := LIMIT; }` | R2 |
| "exact while it fits" | `ensures x <= LIMIT ==> r == x` | R2, W1 |
| split, then cap | the split first, then one `if` on the quotient | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
