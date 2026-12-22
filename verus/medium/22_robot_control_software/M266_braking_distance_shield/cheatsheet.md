# M266 · Braking-distance shield for a static obstacle: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `i32`/`i64`, `spec fn`, `proof fn`, `Seq`, arithmetic in spec code on `int`.
**New here:** a loop that computes a recursive spec fn from the top ("done + rest == whole"); a bound
by progress for a loop without a counter; an induction lemma called from exec code to bound one part
of a sum; an untrusted input; an invariant of a closed loop, for every sequence of inputs.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M266` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | after the loop: the missing invariant (R2, R3); in a lemma: the self-call (R4, R7) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the pass, then the body, do not give the invariant again | the body does not do what one unfolding of the spec fn does (R2), or another invariant is too weak (R3) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | a bound by progress (R3), a lemma that bounds one part of a sum (R5), a range test before the operation (R6) |
| precondition not satisfied | a `requires` of the called `fn` is not known at the call | bring the argument into range first (the clamp in `shield`) |
| could not prove termination | the self-call is not known to be on a smaller argument | put it under the `if` that excludes the base case (R7) |
| loop must have a decreases clause | a `while` without `decreases`; Verus stops before verifying | `decreases` on the value that comes down |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code calls a spec fn, or calls a lemma outside `proof { }` | compute with exec operations; wrap the lemma call in `proof { … }` (R5) |
| cannot use `vstd::prelude::spec_chained_cmp` in executable context | `lo <= a <= hi` is spec-only | in exec: `lo <= a && a <= hi`, or its negation (R6) |
| note: function body check (or: while loop): not all errors may have been reported | Verus listed only the first failures of that function or loop | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(x)` is the parameter `x` as passed, `tmp%` is a value without a name, `clip(u32, e)`
is a cast, a constant prints as a call (`OBS()`), and `2^31` and `2^63` print as `2147483648` and
`9223372036854775808`.

---

## Part 1 · `shield`

Statement: a cart at position `x` with speed `v` is brake-safe (`x + stop_dist(v) <= OBS`). An
untrusted planner proposes an acceleration `a_prop`, any `i64`. Return `a_prop` if it lies in
`-AMAX ..= AMAX` and the state after one tick with it is brake-safe, and full braking `-AMAX`
otherwise. The second `ensures` is the point: the state after the returned acceleration is
brake-safe again.

### Computing a recursive spec fn

**R1 · a recursive `spec fn` unfolds one level** for each call that appears; the calls which that
unfolding produces stay folded. Mentioning one of them in an `assert` changes the **context**: it is
unfolded one more level. The guide's `digits(n)` is the sum of the decimal digits of `n`, defined from
`digits(n / 10)`. Placeholders: none, closed values.

| Experiment | Verifier |
|---|---|
| off R1 `assert(digits(5) == 5 + digits(0));` | ✗ postcondition `digits(57) == 12` |
| probe `assert(digits(57) == 7 + digits(5));` | ✓ known |
| probe `assert(digits(123) == 6);` | ✗ unknown |

`digits(57)` needs three levels: `7 + digits(5)`, `5 + digits(0)`, `0`. In the exercise most facts are
one level deep, so they need no step.

**R2 · the invariant `done + rest == whole`** changes the **goal list**: every pass must keep the sum
"added so far, plus the spec fn of what is left". One pass moves one term from `rest` to `done`, which
is exactly one unfolding of the spec fn (R1), so no `assert` is needed. After the loop the rest is
`digits(0) == 0`, and `done` is the answer. Placeholders: `n: u8`, what is left `m`, the total
`acc: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `acc + digits(m as int) == digits(n as int),` | ✗ postcondition `acc == digits(n as int)` |
| probe `assert(digits(m as int) == m % 10 + digits(m as int / 10));` | ✓ known |
| probe `assert(digits(m as int) == 0);` | ✓ known |

The last probe stands after the loop.

**R3 · a bound by progress** changes the **goal list**: it is proved for each pass, and in exchange
the next `+` is safe. This loop has no counter `i`, but `n - m` says how far `m` has come down. A pass
adds at most 9 and lowers `m` by at least 1, so `acc <= 9 * (n - m)` is kept. A literal (or a
constant) times a difference is linear, so the verifier needs no help. The largest value of the bound
is known only with an upper bound on `n` in the invariant: the function's `requires` are not known
inside a loop. Placeholders: `n: u32` with `n <= 1_000_000`, `m`, `acc: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `m <= n <= 1_000_000,` | ✗ overflow `acc = acc + m % 10;` |
| off R3 `acc <= 9 * (n - m),` | ✗ overflow `acc = acc + m % 10;` · ✗ postcondition `acc <= 9_000_000` |

### A fact by induction, and its use in exec code

**R4 · a `proof fn` that calls itself** changes the **context**: after the self-call the lemma's own
`ensures` is known at the smaller argument, and one unfolding carries it to `n`. The verifier does not
do induction by itself: `digits(n) >= 0` depends on every level of the recursion, and one unfolding
only moves the question to `digits(n / 10)`. The `decreases` clause makes the self-call legal, and the
`if` excludes the base case. Placeholder: `n: int`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_nonneg(n / 10);` | ✗ postcondition `digits(n) >= 0` |
| probe `assert(digits(n) >= 0);` | ✗ unknown |

**R5 · a lemma call in `proof { … }`** changes the **context** of the exec code after it. Here it
turns a bound on a sum into a bound on one part: `x + digits(n) <= 1000` says nothing about `x` alone
until `digits(n) >= 0` is known, since the result of `digits` is an `int` and could be negative.
Placeholders: `x: i32`, `n: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x <= 1000);` | ✗ unknown |
| off R5 `proof { r4_nonneg(n as int); }` | ✗ overflow `x + 1` · ✘ `x + 1 < 2147483648` |
| probe `assert(digits(n as int) >= 0);` | ✓ known |

The first probe stands before the lemma call, the last one after it.

### An untrusted input

**R6 · test the range first, then compute** changes the **context**: after the early return, the range
of `delta` is known, so `level + delta` cannot overflow. The input has no `requires`, so any arithmetic
on it before the test is unsafe. A `const` can be used in the exec test and in the `ensures`.
Placeholders: `level: i32` in `0 ..= 100`, the untrusted `delta: i32`, `const STEP: i32 = 10`.

| Experiment | Verifier |
|---|---|
| off R6 `if delta < -STEP \|\| delta > STEP { return level; }` | ✗ postcondition `r == if -STEP <= delta <= STEP { level + delta } else { level as int }` · ✗ overflow `level + delta` |
| probe `let bad = level + delta;` | ✗ overflow `let bad = level + delta;` · ✘ `level + delta < 2147483648` |

### Worked combination

**W1 · R2 + R3:** count the coins that a cash machine pays out greedily for the amount `c0`, in 25s,
5s and 1s. `coins(c)` is the number of coins still to come. Invariants: the range of `c`, the sum
"coins paid + coins to come", and a bound by progress (each coin lowers `c` by at least 1).
Placeholders: `c0: i32` in `0 ..= 10_000`, the amount left `c`, the count `k: i32`.

| Experiment | Verifier |
|---|---|
| off W1 `0 <= c <= c0 <= 10_000,` | ✗ postcondition `0 <= k <= 10_000` |
| off W1 `k + coins(c as int) == coins(c0 as int),` | ✗ postcondition `k == coins(c0 as int)` · ✘ `k == coins(old(c0))` |
| off W1 `0 <= k <= c0 - c,` | ✗ overflow `k = k + 1;` · ✗ postcondition `0 <= k <= 10_000` · ✘ `k + 1 < 2147483648` |

In the exercise the loop adds an amount that differs from pass to pass (the speed), not 1, so the
bound by progress has a factor.

A recursive exec `fn` with a `decreases` clause also verifies there, with no invariant: each call is
one unfolding. Its range `ensures` must then depend on `v0` (`0 <= d <= 1000 * v0`); a fixed upper
bound such as `1_000_000` fails with "postcondition not satisfied". That is a valid solution too, but
the loop is what this exercise practises, and it needs no stack frame per tick.

## Part 2 · `never_passes`

Statement: `run(s, props)` is the state after the planner's proposals `props`, each one filtered as
`shield` does. From a brake-safe state, for every `props`, the state is brake-safe again and the
position is at most `OBS`.

**R7 · induction over an input sequence** changes the **context**: the self-call on `ds.drop_last()`
gives the claim for the run without its last input. What is left is one step from a good state, which
the verifier unfolds by itself. The self-call goes under `if ds.len() > 0`, because an empty sequence
has no shorter one. In the guide, a volume knob ignores a turn that would leave `0 ..= 100`, and
`turned(l, ds)` is the volume after the turns `ds`. Placeholders: `l: int`, `ds: Seq<int>`.

| Experiment | Verifier |
|---|---|
| off R7 `r7_in_range(l, ds.drop_last());` | ✗ postcondition `0 <= turned(l, ds) <= 100` |
| probe `r7_in_range(l, ds.drop_last());` | ✗ termination `r7_in_range(l, ds.drop_last());` |

The probe stands before the `if`, where `ds` may be empty.

The property proved by induction must be strong enough to be kept by one step. For the cart,
"`x <= OBS`" is not: a cart just before the obstacle at full speed satisfies it and passes the
obstacle in the next tick. Brake-safety is kept, and it implies `x <= OBS` (R4, R5).

## Traps

- **Braking moves the cart by the new speed.** The speed changes first and the cart then moves by it,
  so the loop lowers `w` before adding it. Adding the old speed gives "invariant not satisfied at end
  of loop body" on the "covered + still to come" invariant.
- **`while w > AMAX` stops one level early.** It looks equivalent, because the last tick covers no
  distance, but after it `stop_dist(w)` is `0 + stop_dist(0)`, two levels deep, and the exact `ensures`
  fails with "postcondition not satisfied". Either loop while `w > 0`, or add
  `assert(stop_dist(0) == 0);` after the loop (R1).
- **The lemma is needed at the current speed.** `requires` bounds `x + stop_dist(v)`, so
  `stop_dist(v) >= 0` bounds `x`. The lemma at the new speed leaves both overflow errors. Calling
  your simulation `fn` at `v` works in place of the lemma, because its `ensures` give the same two
  facts about `stop_dist(v)`, but it runs the loop once more.
- **Rewriting the test as `… <= OBS - x` does not avoid the overflow.** `x` may be close to
  `i64::MIN`, and then `OBS - x` leaves the range (✘ `OBS() - x < 9223372036854775808`).
- **In `never_passes` the lemma goes after the `if`, not inside it.** The empty run needs it too:
  `s.0 <= OBS` is not a `requires`.
- **Spec functions take `int`.** Write `stop_dist(w as int)`; a bare `w: i64` is rustc error E0308,
  "mismatched types". `v + a` in spec code is already an `int`.
- **`next_v` and `stop_dist` cannot be called in exec code.** Compute the clamp with `if`, and the
  distance with your own `fn`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one more level of a recursive spec fn | `assert(f(c) == …);` for the call that is still folded | R1 |
| a loop that computes a recursive spec fn | `invariant acc + f(m as int) == f(n as int)` | R2 |
| a running total in a loop without a counter | `invariant m <= n <= N, 0 <= acc <= K * (n - m)` | R3 |
| a fact about every level of the recursion | `proof fn l(n: int) ensures …, decreases n, { if n > 0 { l(…smaller…); } }` | R4 |
| use a lemma in exec code | `proof { l(n as int); }` before the line that needs it | R5 |
| bound `x` from a bound on `x + f(n)` | the lemma `f(n) >= 0` | R5 |
| an input nobody vouches for | `if a < -K \|\| a > K { return …; }` before any arithmetic on `a` | R6 |
| an invariant of a run over all input sequences | `if s.len() > 0 { l(…, s.drop_last()); }` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
