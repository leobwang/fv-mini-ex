# M244 · Fat-finger gate: size, price band, notional: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else`, `u64`, `spec fn`, enums,
`Result`. **New here:** checks as early returns of `Err`, whose order is the priority; an absolute
difference in `u64` without underflow; `assert(F) by (nonlinear_arith) requires A;` to show that a
product of two variables fits in `u64`.

**The domain.** A fat-finger check is a pre-trade risk check: the trading system refuses an order
that is obviously mistyped (an extra zero in the size, a price far from the market) before it
reaches the exchange. A **tick** is the smallest price step the exchange allows, and prices are
whole numbers of ticks. The **limit price** `px` is the worst price the order accepts (the most a
buyer pays, the least a seller takes). The **reference price** `ref_px` is the system's view of
the current market price, for example the last trade or the mid-quote (halfway between the best
bid and the best ask). Sizes are shares, and the **notional** (the order's value) is in
tick-shares, ticks times shares.

| Check | Fails when | Reason |
|---|---|---|
| size | `qty == 0` or `qty > max_qty` | `Reject::Size` |
| price band | `dist(px, ref_px) * 10_000 > band_bps * ref_px`: px is more than `band_bps` basis points (1 bp = 1/10_000) from the reference price | `Reject::Band` |
| notional | `px * qty > max_notional` | `Reject::Notional` |

The gate returns the reason of the first check that fails, in the order of the table, and `Ok(())`
when all three pass. The band test is the fraction `|px - ref_px| / ref_px > band_bps / 10_000`
with both sides multiplied by `10_000 * ref_px`, so it needs no division.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M244` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, ✘ `x * y < 18446744073709551616` | an exec product of two variables may leave `u64`; the verifier does not bound it by itself | a `by (nonlinear_arith)` fit before the product (R3) |
| possible arithmetic underflow/overflow, ✘ `0 <= x - y` | an exec `x - y` on `u64` where `x >= y` is not known | subtract inside a branch that knows which is larger (R2) |
| postcondition not satisfied, ✘ `r == Err(Size)` under the first clause | that case returned something else: a later check ran first, or the check is missing | put the check earlier, or add it (R1) |
| postcondition not satisfied, ✘ `r == Ok(())` | the code refused an input every check accepts | a test that is too strict, often `>=` where the spec has `>` |
| assertion failed on a `by (nonlinear_arith)` assert | the solver could not prove F from the `requires` of the assert | add the bounds it needs to that `requires` (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(qty)` for the argument `qty`, and the variant without its enum
(`Size` for `Reject::Size`). Two `Result`s are compared with `==`: first the variant (`!(r is Ok)`),
then the payload (`r.0 == Size`, which lists the variants it is not: `!(r.0 is Band)`).

---

## Part 1 · `gate`

Statement: `gate(px, qty, ref_px, band_bps, max_qty, max_notional)` returns `Err(Reject::Size)`,
`Err(Reject::Band)` or `Err(Reject::Notional)` for the first of the three checks that fails, and
`Ok(())` when all pass. The four ensures clauses are the four cases, each pinned to its exact
result. The `requires` bound `px`, `qty` and `ref_px` by `0xFFFF_FFFF` and `band_bps` by `10_000`,
so each product fits in `u64`, but the verifier needs to be shown that.

### The order of the checks

**R1 · `if c { return Err(Fault::V); }`** changes the **context**: the code after it knows `!c`. So
the order of the checks is the priority. A later check runs only when every earlier one passed,
which is what the `!earlier && later ==>` guards in the ensures say. A check placed too late
returns a later reason, or `Ok(())`, for an input an earlier check refuses. Placeholders: `c`
is the condition under which a check fails, `V` the variant of `Fault` it returns as its reason;
in the guide `a b: u64` and the reasons `Fault::Zero` (`c` is `a == 0`) and `Fault::Far` (`c` is
`b > 9`).

| Experiment | Verifier |
|---|---|
| probe `if b > 9 { return Err(Fault::Far); }` | ✗ postcondition `a == 0 ==> r == Err(Fault::Zero)` · ✘ `r.0 == Zero` · ✘ `!(r.0 is Far)` |
| off R1 `if a == 0 { return Err(Fault::Zero); }` | ✗ postcondition `a == 0 ==> r == Err(Fault::Zero)` · ✘ `r == Err(Zero)` · ✘ `!(r is Ok)` |
| probe `assert(a != 0);` | ✓ known |

The first probe runs the second check first: with `a == 0` and `b > 9` it returns `Far`, and the
tree says the payload is not `Zero`. The step's row has two errors at the same clause, one per exit
(`Ok(())` and `return Err(Fault::Far)`) that is wrong when `a == 0`.

### A distance without underflow

**R2 · a branch on which is larger** changes the **goal list**: exec `x - y` on `u64` has an
underflow goal `0 <= x - y`, which nothing proves for arbitrary `x`, `y`. Code under a branch knows
its condition (the **context**), so each subtraction can take the smaller value from the larger.
The guide branches with an early return, `if x <= y { return y - x; }` and then `x - y` (known
`x > y` there). The expression `if x <= y { y - x } else { x - y }` is the same branch in one line.
Either is the exec form of `gap(u, v) = |u - v|` (`dist` in the exercise). Placeholders: `x y: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = x - y;` | ✗ overflow `let bad: u64 = x - y;` · ✘ `0 <= x - y` |
| off R2 `if x <= y { return y - x; }` | ✗ overflow `x - y` · ✘ `0 <= x - y` |

The step's row shows where the goal comes from: without the early return, the last `x - y` runs
for every input, and `x <= y` is possible there.

### A product that fits

**R3 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**, then the **context**. An
exec product of two variables, `x * y`, has the overflow goal `x * y < 2^64`. The verifier does not
prove it from `x <= 0xFFFF` and `y <= 0xFFFF_FFFF`, since a product of two unknowns is nonlinear
arithmetic. The `nonlinear_arith` solver proves `F` from `A` alone: it does not see the function's
`requires`, so `A` restates the bounds it needs. Afterwards `F` is known, and the product fits. A
variable times a literal (`y * 1000`) is linear and needs nothing. Placeholders: `x y: u64` with
`x <= 0xFFFF`, `y <= 0xFFFF_FFFF` (in the exercise `band_bps <= 10_000` for one product and
`0xFFFF_FFFF` for both sides of the other).

| Experiment | Verifier |
|---|---|
| probe `assert(x * y <= 0xFFFF * 0xFFFF_FFFF);` | ✗ unknown |
| probe `assert(x * y <= 0xFFFF * 0xFFFF_FFFF) by (nonlinear_arith);` | ✗ unknown |
| probe `let lin: u64 = y * 1000;` | ✓ known |
| off R3 `assert(x * y <= 0xFFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires x <= 0xFFFF, y <= 0xFFFF_FFFF;` | ✗ overflow `x * y` · ✘ `x * y < 18446744073709551616` |

The first probe is the plain assert: the default solver does not prove it. The second has no
`requires`, so the solver knows nothing about `x` and `y`.

### Worked combination

**W1 · R1 + R3:** a parcel check. A side of length 0 is refused first (`Zero`); then an area
`w * h` above `max_area` (`Big`). The area is a product of two variables, so the fit comes before
the `if` that computes it. Placeholders: `w h: u64`, both at most `0xFFFF_FFFF`, and `max_area`.

| Experiment | Verifier |
|---|---|
| off W1 `if w == 0 \|\| h == 0 { return Err(Fault::Zero); }` | ✗ postcondition `w == 0 \|\| h == 0 ==> r == Err(Fault::Zero)` · ✘ `r == Err(Zero)` · ✘ `!(r is Ok)` |
| off W1 `assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires w <= 0xFFFF_FFFF, h <= 0xFFFF_FFFF;` | ✗ overflow `if w * h > max_area` · ✘ `w * h < 18446744073709551616` |
| probe `if w * h >= max_area { return Err(Fault::Big); }` | ✗ postcondition `w != 0 && h != 0 && w * h <= max_area ==> r == Ok(())` · ✘ `r == Ok(())` · ✘ `!(r is Err)` |

The probe moves the boundary: an area exactly `max_area` is allowed by the spec, but `>=` refuses it.

The exercise is W1 with one more check between the two: the band, which needs the distance of R2
and a second fit whose bounds differ (`band_bps <= 10_000`, not `0xFFFF_FFFF`).

## Traps

- **A boundary is part of the spec.** The band and notional checks fail on a strict `>`. With `>=`
  in the band test, an order exactly on the band edge is refused, and the third and fourth ensures
  clauses fail (✘ `r == Ok(())`, ✘ `r.0 == Notional`).
- **"Always reject" fails the pinned ensures.** Each case clause names its exact result, so
  `Err(Reject::Notional)` everywhere fails the `Ok(())` clause. The stub's `Ok(())` fails all
  three `Err` clauses, but Verus reports only two errors (the Size and Band clauses), then says
  "not all errors may have been reported"; the Notional clause shows only as a ✘ in the tree.
- **`qty == 0` is a size failure** (`size_ok` is `0 < qty <= max_qty`). Testing only
  `qty > max_qty` fails the first ensures.
- **Exec `-` can underflow** (R2): `px - ref_px` fails when the price is below the reference.
  Branch on which is larger.
- **`band_bps * ref_px` and `px * qty` need a fit; `d * 10_000` does not** (R3). Only a product of
  two variables is nonlinear.
- **The `requires` of a `nonlinear_arith` assert is all it sees.** Restate there the bounds the fit
  needs, even though the function's `requires` already says them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| refuse with a reason, checks in priority order | `if c { return Err(E::V); }`, the highest-priority check first | R1 |
| all checks passed | `Ok(())` | R1 |
| `\|x - y\|` in `u64`, no underflow | `let d: u64 = if x >= y { x - y } else { y - x };` or `if x <= y { return y - x; }` then `x - y` | R2 |
| a product of two variables fits in `u64` | `assert(x * y <= A * B) by (nonlinear_arith) requires x <= A, y <= B;` | R3 |
| a variable times a literal | `d * 10_000` (linear, nothing to prove) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
