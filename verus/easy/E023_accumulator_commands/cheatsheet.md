# E023 · Accumulator commands: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` and `return`, `u16`/`u32`/`u64`,
`spec fn`, arithmetic on `int` in spec code. **New here:** an `enum` with data-carrying variants
(`Add(u32)`), a `struct`, and `match` on the enum in exec code, where each arm tells the verifier
which variant it has; widening with `as`; an unsigned subtraction guarded by a comparison.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E023` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | at the end of the function, what the verifier knows does not imply that clause; after a `match`, often one arm returns the wrong value | check each arm against the spec fn's arm for the same variant (R1) |
| possible arithmetic underflow/overflow | an exec `+` may pass the type's maximum, or an exec `-` on an unsigned type may go below 0 | a bound in `requires` (R2); a comparison before the subtraction (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| error[E0308]: mismatched types (expected `u64`, found `u32`), with error[E0277] cannot add `u32` to `u64` | a Rust error, before verification: exec `+` needs both sides of one type | widen the smaller one: `k as u64` (R2) |
| error[E0004]: non-exhaustive patterns: `Cmd::Sub(_)` not covered | a Rust error: a `match` must cover every variant | add the missing arm (or a `_` arm) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a cast `v as u32` as `clip(u32, v)`, and `old(x)` for a parameter `x` as
it was passed in.

---

## Part 1 · `apply`

Statement: `Cmd` is an enum with the variants `Add(u32)`, `Sub(u32)` and `Reset`; `Acc` is a struct
with one field `val: u64`. `step(c, v)` says what command `c` does to the value `v` (an `int`): add
`k`, subtract `k` but never below 0, or reset to 0. `apply(a, c)` returns the new `Acc` whose `val`
is `step(c, a.val)`, given `a.val <= u32::MAX`.

### Matching on the command

**R1 · exec `match`** changes the **context** of each arm: in the arm `Coin::Token(t) => …` the
verifier knows `c == Coin::Token(t)`, with the payload bound to `t`. So a spec fn defined by a
`match` on `c` (`cents` in the guide, `step` in the exercise) reduces to that arm by itself:
`cents(c) == t` there. Before the match it knows neither the variant nor the value. A `_` arm takes
every variant not matched above it, so leaving out an arm in front of a `_` sends that variant
there. Placeholders: `Coin`, an enum `Nickel | Dime | Token(u16)`; `cents(c)`, its value in cents.

| Experiment | Verifier |
|---|---|
| probe `assert(cents(c) == 5);` | ✗ unknown |
| off R1 `Coin::Token(t) => t,` | ✗ postcondition `r == cents(c)` |
| probe `assert(cents(c) == 10);` | ✓ known |

The first probe is before the `match`: the verifier does not know which coin `c` is. The second is
inside the `Coin::Dime` arm.

### Building the result and adding

**R2 · a struct literal, a field read, and widening with `as`.** `Till { cents: e }` builds a
value whose field is known to be `e`; `t.cents` reads it, in exec and spec code alike. Exec `+`
needs both sides of one type (Rust rejects `u32 + u16`), so the smaller one is widened first:
`v as u32`. The sum adds an **overflow** goal to the **goal list**: it must stay below `2^32`. A
`requires` on the field puts the bound into the **context**: from `t.cents <= 0xFFFF` and
`v <= 0xFFFF` the sum is below `2^17`. Placeholders: `Till`, a struct with one field
`cents: u32`; `v: u16`.

| Experiment | Verifier |
|---|---|
| off R2 `t.cents <= 0xFFFF,` | ✗ overflow `let r = Till { cents: t.cents + v as u32 };` · ✘ `t.cents + clip(u32, v) < 4294967296` |
| probe `let bad: u16 = v + v;` | ✗ overflow `let bad: u16 = v + v;` · ✘ `v + v < 65536` |
| probe `assert(r.cents == t.cents + v);` | ✓ known |

The second probe adds without widening: two `u16`s can sum past `u16::MAX`. The last shows the
literal's field is known right after it.

### Subtracting without going below 0

**R3 · a comparison before an unsigned subtraction.** An exec `x - y` on an unsigned type adds an
**underflow** goal to the **goal list**: the result must not go below 0, so the **context** must
contain `y <= x`. A test before it supplies that: past `if v as u32 > t.cents { return t; }` the
verifier knows `v <= t.cents`, and `t.cents - v as u32` is safe. An `if … { x - y } else { … }`
expression does the same inside its first branch. Placeholders: `t: Till`, `v: u16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = t.cents - v as u32;` | ✗ overflow `let bad: u32 = t.cents - v as u32;` · ✘ `0 <= t.cents - clip(u32, v)` |
| off R3 `if v as u32 > t.cents { return t; }` | ✗ overflow `Till { cents: t.cents - v as u32 }` · ✘ `0 <= t.cents - clip(u32, v)` |
| probe `assert(v <= t.cents);` | ✓ known |

The first probe subtracts before the test; the last asks, after it, whether `v <= t.cents` is known.

### Worked combinations

**W1 · R1 + R2 + R3:** one coin goes through the machine. A `Nickel` or a `Dime` is put in (its
value is added to the till); a `Token` is a refund voucher: the machine pays its value out, or
keeps the till as it is when it holds too little. One arm per variant (R1), each a `Till` literal
(R2), the `Token` arm a guarded subtraction (R3); a `_` arm takes the `Nickel`. The `requires`
bounds the till for the two additions. In the `ensures`, `c is Token` tests the variant (for
any payload).

| Experiment | Verifier |
|---|---|
| off W1 `t.cents <= 0xFFFF,` | ✗ overflow `Coin::Dime => Till { cents: t.cents + 10 },` · ✗ overflow `_ => Till { cents: t.cents + 5 },` · ✘ `t.cents + 10 < 4294967296` |
| off W1 `if v as u32 > t.cents { return t; }` | ✗ overflow `Till { cents: t.cents - v as u32 }` · ✘ `0 <= t.cents - clip(u32, v)` |
| probe `assert(cents(c) == v && v <= t.cents);` | ✓ known |
| off W1 `Coin::Dime => Till { cents: t.cents + 10 },` | ✗ postcondition `!(c is Token) ==> r.cents == t.cents + cents(c),` · ✘ `r.cents == old(t).cents + cents(old(c))` |

The probe sits in the `Token` arm past the test: the arm gives `cents(c) == v` (R1), the test
gives `v <= t.cents` (R3). With the `Dime` arm off, a `Dime` falls into the `_` arm and gets 5
cents instead of 10: the trap of a `_` arm hiding a case.

## Traps

- **Widen before mixing integer types.** `a.val + k` with `a.val: u64` and `k: u32` is a Rust type
  error, not a verification failure; write `a.val + k as u64`. `as` binds tighter than `+` and `-`.
- **Unsigned subtraction underflows.** `a.val - k as u64` alone fails even though `step` gives 0
  in that case: the exec code must compare first (R3).
- **The `requires` does the overflow work for `Add`.** `a.val <= u32::MAX` and `k <= u32::MAX`
  give a sum below `2^33`, far below `u64::MAX`; no bound of your own is needed.
- **`step` works on `int`, `apply` on `u64`.** In spec code `v + k` and `v >= k` mix `int` and
  `u32` freely; in exec code every value has one machine type.
- **A `_` arm can hide a missing case.** It compiles, and the variant it swallows returns the
  wrong value: "postcondition not satisfied". One explicit arm per variant is clearer.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one case per variant, with the payload bound | `match c { Coin::Token(t) => …, Coin::Dime => …, _ => … }` | R1 |
| a spec fn's arm for the current variant | nothing: inside a `match` arm it reduces by itself | R1 |
| a new struct value / a field | `Till { cents: e }` / `t.cents` | R2 |
| add a `u16` to a `u32` (or a `u32` to a `u64`) | `x + v as u32` | R2 |
| a sum that cannot overflow | a bound on each side, from `requires` | R2 |
| a subtraction that cannot underflow | `if y > x { … } else { x - y }`, or an early `return` when `y > x` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
