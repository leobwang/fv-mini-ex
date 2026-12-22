# E149 · Fixed timestep: how many physics steps this frame: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `spec fn`, `requires`/`ensures`, `if`/`else`, `u64`, structs,
`&mut self` methods with `old(self)` (the value at the call) and `final(self)` (the value at the
return). E114 (*Bump frame allocator*) has a ghost field and a `wf()` predicate too, and explains them
at more length. **New here:** a clock that splits elapsed time into equal steps with `/` and `%`, and
a ghost total that proves no time is lost. This topic (simulation engines) models time as an
integer number of nanoseconds and never uses floats, so "no time is lost" is an exact equation.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E149` checks that.
To try a variant of the exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, `final(self).wf()` marked, `✘` on the line with `consumed` | the three fields no longer agree: time was lost, invented or not recorded | split the whole total (R2); update `steps` and the ghost field too (R3, R4) |
| postcondition not satisfied, the `consumed` clause marked | the ghost total did not grow by exactly the clamped duration | the ghost update (R4), with the clamped value (R1) |
| possible arithmetic underflow/overflow | an exec `+` may leave the range of `u64` | clamp before adding (R1); a bound from the state predicate (R3) |
| mismatched types: expected `int`, found `u64`, on a ghost update | the update is outside `proof { }`, so it is read as exec code | put it in `proof { … }` (R4) |
| cannot add `vstd::prelude::int` to `u64` | exec code used the result of a spec fn such as `clamped`, which is an `int` | compute the value with an exec `if` (R1) |

In the ✔/✘ tree, `mut_ref_current(old(self))` is `old(self)`, `mut_ref_future(old(self))` is
`final(self)`, and constants are written as calls: `DT()`.

---

## Part 1 · `advance`

Statement: a game draws frames at an uneven rate, but its physics is simulated in equal steps. The
loop keeps an **accumulator** of real time not simulated yet. Each frame adds its duration to it, runs
as many whole steps as fit, and saves the rest.

| Name | Meaning |
|---|---|
| `DT` | the length of one physics step: 16 666 667 ns, about 1/60 s |
| `MAX_FRAME` | the most one frame may count for: 250 000 000 ns, a quarter of a second |
| `frame_ns` | how long this frame took, in ns |
| `clamped(frame_ns)` | the smaller of `frame_ns` and `MAX_FRAME` |
| `acc` | the accumulator, always less than `DT` |
| `steps` | physics steps run so far |
| `consumed` | ghost: all the time taken in so far, after clamping |
| `n` | the result: how many physics steps this frame must run |

The **spiral of death**: a physics step costs time to compute. If a slow frame had to run very many
steps, the next frame would be slower still. The clamp breaks the loop: a frame longer than
`MAX_FRAME` counts as `MAX_FRAME`, and the game slows down instead of freezing.

`wf()` holds before and after every call: `acc < DT`, `steps < 2^40`, and
`consumed == steps * DT + acc`. With the `ensures` on `consumed` and `steps`, this leaves exactly one
possible `n`, so returning `0` every time fails.

### The clamp

**R1 · `if v > TOP { v = TOP; }`** changes the **context**: after the `if`, the verifier knows what
holds on both paths. Either the branch ran and `v == TOP`, or it did not and `v <= TOP`. So `v` is
the smaller of the two values, and its bound makes the next `+` safe. The contract names that value
with a `spec fn`; exec code cannot call it and computes the value itself. Placeholders: `want: u64`,
the speed a driver asks for; `TOP = 120`; `allowed(want)`, the smaller of the two.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = v + 10;` | ✗ overflow `let bad: u64 = v + 10;` · ✘ `v + 10 < 18446744073709551616` |
| off R1 `if v > TOP { v = TOP; }` | ✗ postcondition `v == allowed(want)` |
| probe `let good: u64 = v + 10;` | ✓ known |
| probe `assert(v == want);` | ✗ unknown |

The first probe sits before the clamp, the last two after it.

### Splitting the total

**R2 · `x / K` and `x % K` with a constant `K`** change the **context**:
`x == x / K * K + x % K` and `x % K < K` are known with no step. The quotient counts the whole groups
of `K`, the remainder is what is left, and together they lose nothing. A `const` with a value counts
as that number. Placeholders: `cents: u64`, changed into `coins` quarters of `QUARTER = 25` cents and
`rest` loose cents.

| Experiment | Verifier |
|---|---|
| probe `assert(coins * QUARTER <= cents);` | ✓ known |
| probe `assert(coins * QUARTER == cents);` | ✗ unknown |
| off R2 `rest = cents % QUARTER;` | ✗ postcondition `r.0 * QUARTER + r.1 == cents` · ✘ `r.0 * QUARTER() + r.1 == old(cents)` |

The quotient alone rounds down: it never counts too much, but it can miss some. The remainder is what
it misses.

### The state predicate

**R3 · `requires old(self).ok()` with `ensures final(self).ok()`** changes the **context** at the
start (the predicate's bounds and equations are known) and the **goal list** at the end (they must
hold again, for the new field values). A counter with a bound in the predicate needs room to grow,
which the predicate alone does not give: a second `requires` asks for it. Placeholders: an
`Odometer` with a three-digit display `shown`, a counter `trips` and the ghost true distance `total`;
`ok()` is `trips < 1_000_000` and `shown == total % 1000`.

| Experiment | Verifier |
|---|---|
| probe `let far: u64 = self.shown + 500;` | ✓ known |
| off R3 `old(self).ok(),` | ✗ postcondition `final(self).ok()` · ✘ `(mut_ref_future(old(self))).shown == (mut_ref_future(old(self))).total % 1000` |
| off R3 `old(self).trips + 1 < 1_000_000,` | ✗ postcondition `final(self).ok()` · ✘ `(mut_ref_future(old(self))).trips < 1000000` |

The probe verifies because `ok()` gives `shown < 1000`. In the exercise `wf()` bounds `acc` in the
same way.

### The ghost total

**R4 · `proof { self.total@ = e; }`** changes the **context**: the `Ghost<int>` field `total` gets the
spec value `e`. It is an `int`, so it never overflows. Verus does not update a ghost field by itself.
After an exec field has changed, a predicate that links it to `total` is not known again until `total`
has been updated too. Placeholders: `km: u64`, the distance of one drive.

| Experiment | Verifier |
|---|---|
| probe `assert(self.total@ == old(self).total@);` | ✓ known |
| probe `assert(self.ok());` | ✗ unknown |
| off R4 `proof { self.total@ = self.total@ + km; }` | ✗ postcondition `final(self).ok()` · ✗ postcondition `final(self).total@ == old(self).total@ + km` · ✘ `(mut_ref_future(old(self))).shown == (mut_ref_future(old(self))).total % 1000` |
| probe `assert(self.shown == self.total@ % 1000);` | ✓ known |

The first two probes sit between the exec update and the ghost update, the last one after both.

The exercise uses all four in one method: R3's predicate at the start and the end, R1 on the frame's
duration, R2 on the accumulator plus that duration, and R4 for `consumed`.

## Traps

- **Split the total, not the frame's duration.** `frame / DT` and `frame % DT` forget the time that was
  still waiting in `acc`, and `final(self).wf()` fails.
- **`self.acc = 0` loses the remainder** on every frame. The game would run slightly slow, and
  `final(self).wf()` fails.
- **Clamp before adding.** `self.acc + frame_ns` can overflow, since `frame_ns` may be any `u64`.
- **Record the clamped duration.** `consumed` grows by what was taken in, not by `frame_ns`: the time
  beyond `MAX_FRAME` is dropped on purpose.
- **Clamping means a long frame, not an empty one.** Counting a frame above `MAX_FRAME` as 0 ns fails
  the `consumed` clause.
- **One clamped frame can run 15 steps, not only 14.** `MAX_FRAME / DT` is 14, but the time waiting in
  `acc` can complete one more step. That is the `+ 1` in the contract.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| cap a value at a limit | `if v > LIMIT { v = LIMIT; }`, or `let w = if v > LIMIT { LIMIT } else { v };` | R1 |
| how many whole groups of `K` fit in `x` | `x / K` | R2 |
| what is left over | `x % K`, known to be less than `K` | R2 |
| "the split loses nothing" | `x / K * K + x % K == x`, known with no step | R2 |
| a fact that every call keeps | `requires old(self).ok()`, `ensures final(self).ok()` | R3 |
| room for a bounded counter | `requires old(self).count + k < BOUND` | R3 |
| update a ghost total | `proof { self.total@ = self.total@ + x; }` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
