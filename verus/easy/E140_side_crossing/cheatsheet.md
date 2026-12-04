# E140 · Does the order cross?: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `u64`, `bool`; Rust enums
and `match`. **New here:** a spec `match` on an enum inside an `ensures`, what an exec `match` arm
knows, the two directions of a `bool` result specified with `<==>`, and the topic's trading
vocabulary: the order side `Side`, the best bid and best ask, the limit price, and a marketable
order.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E140` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `<==>` clause) | for some variant and some prices, the returned bool differs from the condition: either true where the order does not cross, or false where it does | compare each arm's code with the spec match's arm for the same variant (R1, R2), boundary included (R3) |
| assertion failed | the asserted fact is not known there, e.g. the other variant inside an arm | nothing: such a probe shows what an arm does not know |
| a ✔/✘ tree under `note: diagnostics via expansion` | the clause split into its parts. A spec `match` on a two-variant enum is printed as `if old(side) is Buy { … } else { … }`, and `<==>` as its two directions | the ✘ marks under a `<==>` are not reliable for one return: check each arm with a probe |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `crosses`

Statement: an order book holds resting orders on two sides. `best_bid` is the highest price a
resting buy order will pay, and `best_ask` the lowest price a resting sell order will accept.
A new **limit order** has a side, `Side::Buy` or `Side::Sell`, and a **limit price**: the most a
buy will pay, the least a sell will accept. Prices are integer ticks. The order is **marketable**,
or **crosses** the spread (the gap between `best_bid` and `best_ask`), when it would trade on
arrival: a buy when `limit >= best_ask`, a sell when `limit <= best_bid`. Return `r`, true exactly
when it crosses. Later problems of this topic reuse `Side`, which is `Copy`, so it is passed by
value.

### Reading the spec

**R1 · a spec `match` on an enum in an `ensures`** changes the **goal**: its value is the arm of
the variant the value has. So the goal is "if `m` is `Heat`, the `Heat` arm; if `m` is `Cool`, the
`Cool` arm". Where the context knows the variant (from a `requires`, an `if`, or an exec match
arm), only that arm's formula is left to prove. `m is Heat` is the spec test for a variant, and for
a variant without fields it means the same as `m == Mode::Heat`. Placeholders: `m: Mode` (a
thermostat mode, `Heat` or `Cool`), `a b: u64`.

| Experiment | Verifier |
|---|---|
| off R1 `m is Heat,` | ✗ postcondition `r == match m { Mode::Heat => a, Mode::Cool => b },` |
| probe `assert(m == Mode::Heat);` | ✓ known |
| probe `assert(!(m is Cool));` | ✓ known |

Without the `requires` the variant is unknown, and returning `a` is wrong for `Cool` unless
`a == b`.

### One arm per variant

**R2 · an exec `match` on an enum** changes the **context**: inside the arm `Mode::Heat => …` the
verifier knows `m is Heat`, and inside a later arm it knows that every earlier arm did not match.
With two variants, a `_` arm therefore knows `m is Cool`. Each arm's code is checked against the
`ensures` with the variant fixed. Placeholders: `m: Mode`, the result `code: u8` (1 for `Heat`, 2
for `Cool`).

| Experiment | Verifier |
|---|---|
| probe `assert(m is Heat);` | ✓ known |
| probe `assert(m == Mode::Cool);` | ✗ unknown |
| off R2 `code = 1;` | ✗ postcondition `m is Heat ==> code == 1,` · ✘ `code == 1` |
| probe `assert(m is Cool);` | ✓ known |

The last probe sits in the `_` arm.

### The exact condition

**R3 · `ensures r <==> P` on a `bool` result** changes the **goal list**: two goals at every
return, `r ==> P` (return true only when `P` holds) and `P ==> r` (return true whenever `P`
holds). The constant `false` meets the first and fails the second. So does a comparison that is
off at the boundary: `t > lo` is false at `t == lo`, where `P = (t >= lo)` is true. Placeholders:
`t lo: u64`.

| Experiment | Verifier |
|---|---|
| probe `return false;` | ✗ postcondition `r <==> t >= lo,` · ✘ `old(t) >= old(lo)` |
| probe `return t > lo;` | ✗ postcondition `r <==> t >= lo,` |

The probes are placed above the real `t >= lo`, which they make unreachable; that is only a
warning.

### Worked combinations

**W1 · R1 + R2 + R3:** does the thermostat run? In `Heat` mode while `temp < set`, in `Cool` mode
while `temp > set`. One exec match on the mode; each arm sets `r` to that mode's condition (R2),
which is the arm of the spec match the `ensures` picks (R1), with the exact comparison the `<==>`
asks for (R3). The probe puts the `Cool` comparison into the `Heat` arm, as if the arms were
swapped.

| Experiment | Verifier |
|---|---|
| off W1 `r = temp < set;` | ✗ postcondition `r <==> match m { Mode::Heat => temp < set, Mode::Cool => temp > set },` · ✘ `r` |
| probe `r = temp > set;` | ✗ postcondition `r <==> match m { Mode::Heat => temp < set, Mode::Cool => temp > set },` |
| off W1 `r = temp > set;` | ✗ postcondition `r <==> match m { Mode::Heat => temp < set, Mode::Cool => temp > set },` · ✘ `r` |

The exercise is W1 with the order side for the mode, the limit for the temperature, and a
different price on each side: a buy is compared with `best_ask`, a sell with `best_bid`. Its arms
can return their comparison directly, `Side::Buy => …,`, with no `let mut`.

## Traps

- **Each side meets the other side of the book.** A buy trades against resting sells, so its
  limit is compared with `best_ask`; a sell is compared with `best_bid`. Swapping them gives
  "postcondition not satisfied".
- **Equality crosses.** A buy limit exactly at the best ask trades, so the comparison is `>=`,
  not `>` (R3); for a sell it is `<=`.
- **The result is pinned down by `<==>`** (R3): returning `false`, "never trade", fails.
- **Write the variant with its enum:** `Side::Buy` in a pattern. A bare `Buy` in a pattern would be
  a new variable that matches everything; rustc rejects it (error E0170) before Verus runs.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a result that depends on the variant, in a spec | `ensures r == match m { Mode::Heat => a, Mode::Cool => b }` | R1 |
| test a variant in spec code | `m is Heat` (same as `m == Mode::Heat` for a variant without fields) | R1 |
| one case per variant in code | `match m { Mode::Heat => …, Mode::Cool => … }`; each arm knows its variant | R2 |
| a `bool` that is exactly a condition | `ensures r <==> P`; return the condition itself, boundary included | R3 |
| a buy crosses | `limit >= best_ask` | Part 1 |
| a sell crosses | `limit <= best_bid` | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
