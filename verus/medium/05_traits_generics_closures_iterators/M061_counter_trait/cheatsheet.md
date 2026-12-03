# M061 · Counter trait: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **R1** here is **impl Level for Plain** there, **R2**
is the `requires` line of the trait **Level**, **R3** is **r3_widen**, **R4** is **r4_lower_twice**
(with the `ensures` line of **Level**), **W1** is **impl Level for Tenths** and **W2** is
**w2_lower_then_read**. Toggle a step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and their fields,
`u8`/`u16`/`u32`/`u64`, `spec fn`, `&mut` parameters with `old(x)` in `ensures`. **New here:** a
trait whose value is an abstract `spec fn` and whose exec methods carry contracts, implementing it
(`impl Trait for S`, the contract inherited), `final(self)` in a `&mut self` contract, widening
before multiplying, and a client generic over `C: Trait`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M061` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at an `ensures` **in the trait**, with `at the end of the function body` on an impl's fn | that impl's body does not establish the trait's ensures for its type | fix the body (R1); the trait's contract is the goal, the impl does not restate it |
| postcondition not satisfied on a generic fn's own `ensures` | the trait's ensures of the calls made so far do not imply it | the missing call (R4) |
| precondition not satisfied, pointing at a call `c.m()` and at the `requires` in the trait | the caller does not know the trait's requires at the receiver's current value | a `requires` of the caller, or an earlier call's ensures (W2) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | widen first (R3), or a fact from the inherited requires (R2), or a branch (W1) |
| trait method implementation cannot declare requires clauses | a `requires` written on an impl's fn (an error before verification) | delete it: the impl's fn has exactly the trait's `requires` (R2). An extra `ensures` on an impl's fn is allowed |
| integer literal out of range U(32) | a literal too large for the type it is used at (`0x1_0000_0000` next to a `u32`) | widen the other operand first: `(x as u64) * 0x1_0000_0000` (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees and notes, `mut_ref_current(self)` is `self` now (in a body), `mut_ref_future(self)` is
`final(self)`. In a failed `ensures` the forms wrap `old`: `mut_ref_current(old(x))` is `old(x)` and
`mut_ref_future(old(x))` is `final(x)`. `clip(nat, e)` is `e` clipped at 0 (the value is a `nat`);
`clip(u32, e)` is the `u32` result of the exec `e`, whose range was already checked.

---

## Part 1 · `Simple::get` and `Simple::inc`

Statement: the trait `Counter` declares `spec fn value(&self) -> nat` with no body, and two exec
methods: `get` returns the value as a `u64` (when it fits), and `inc` adds one to it when it is
below 1000. `impl Counter for Simple` gives `value` the body `self.n as nat`; you write `get` and
`inc`.

### Implementing the trait

**R1 · `impl Trait for S`** changes the **goal list**: every exec fn of the trait needs a body in the
impl, and each body's goal is the trait's `ensures`, with `self.level()` read as `S`'s level. Inside
the impl that spec fn's body is known, so the goal is about `S`'s fields. The contract is written
once, in the trait. An impl's fn may add an `ensures` of its own (it is then one more goal), but
not a `requires`: that is an error, `trait method implementation cannot declare requires clauses`. In a `&mut self` body, `self` is the current
value and `old(self)` the value at entry; `final(self)`, the value at return, appears only in
`ensures`. Placeholders: trait `Level` with `spec fn level(&self) -> nat` and
`fn lower(&mut self) requires self.level() > 0 ensures final(self).level() == old(self).level() - 1`;
`Plain { v: u32 }` with level `self.v as nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.level() == self.v);` | ✓ known |
| off R1 `self.v = self.v - 1;` | ✗ postcondition `final(self).level() == old(self).level() - 1` |
| probe `assert(self.level() == old(self).level() - 1);` | ✓ known |

The failure points at the `ensures` line in the trait, not at the impl: that is where the goal is
written. The first probe shows that inside the impl, `level` unfolds to Plain's body.

### The inherited requires

**R2 · the trait's `requires`** changes the **context** of every impl's fn: `self.level() > 0` is known
at the start of `Plain::lower`, with `level` unfolded, so `v > 0` and `self.v - 1` cannot underflow.
An impl cannot add `requires` of its own; it gets exactly the trait's. The step is the `requires`
line of the trait, so toggling it affects both impls. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `self.level() > 0,` | ✗ overflow `self.v = self.v - 1;` · ✗ overflow `self.whole = self.whole - 1;` · ✘ `0 <= (mut_ref_current(self)).v - 1` |
| probe `assert(self.v > 0);` | ✓ known |

Without the line, `Plain::lower` and `Tenths::lower` (W1) both lose the fact that kept their `- 1`
from going below zero.

## Part 2 · `Split::get` and `Split::inc`

Statement: `Split { hi: u32, lo: u32 }` stores the value `hi * 2^32 + lo`. Write `get` (the value as
a `u64`) and `inc` (add one).

### Arithmetic that fits

**R3 · widening before multiplying** changes the **goal list**: exec `*` and `+` on `u16` add an
overflow obligation, the result below `2^16`, which `dollars * 100` need not meet. Widen each
operand first, `(dollars as u32) * 100 + cents as u32`: the bounds the narrow types give
(`dollars < 2^16`, `cents < 2^8`) then make the `u32` result fit, with no further help. Casting the
result instead is too late: the `u16` product is checked before the cast. The entry has no step,
only probes: each is a failing alternative. Placeholders: `dollars: u16`, `cents: u8`, the result
`r: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = dollars * 100;` | ✗ overflow `let bad: u16 = dollars * 100;` · ✘ `dollars * 100 < 65536` |
| probe `let late: u32 = (dollars * 100) as u32 + cents as u32;` | ✗ overflow `let late: u32 = (dollars * 100) as u32 + cents as u32;` · ✘ `dollars * 100 < 65536` |

For `Split::get` the same move is `u32` to `u64`: `(2^32 - 1) * 2^32 + (2^32 - 1)` is exactly
`2^64 - 1`, so it fits.

### Worked combination

**W1 · R1 + R2 + R3:** `impl Level for Tenths`, where `Tenths { whole: u16, tenth: u8 }` has level
`whole * 10 + tenth`. `read` widens both fields to `u32` (R3). `lower` borrows: if `tenth` is 0 it
becomes 9 and `whole` goes down by one; otherwise `tenth` goes down by one. The goal is the trait's
ensures with Tenths's level (R1), and `whole - 1` cannot underflow because the inherited
`level > 0` (R2) with `tenth == 0` forces `whole >= 1`.

| Experiment | Verifier |
|---|---|
| probe `self.tenth = self.tenth - 1;` | ✗ overflow `self.tenth = self.tenth - 1;` · ✘ `0 <= (mut_ref_current(self)).tenth - 1` |
| probe `assert(self.whole >= 1);` | ✓ known |
| off W1 `self.tenth = 9;` | ✗ postcondition `final(self).level() == old(self).level() - 1` |
| off W1 `self.whole = self.whole - 1;` | ✗ postcondition `final(self).level() == old(self).level() - 1` |
| off W1 `self.tenth = self.tenth - 1;` | ✗ postcondition `final(self).level() == old(self).level() - 1` |

The first probe is the naive decrement inside the `tenth == 0` branch: that is where it underflows,
and why the borrow branch exists. `Split::inc` has the mirror shape, a carry when `lo` is
`u32::MAX`.

## Part 3 · `inc_twice`

Statement: for any type `C` that implements `Counter`, with `c.value() < 999`, add two to the value.

### A generic client

**R4 · a fn generic over `G: Level`** sees only the trait's contracts: `G`'s level has no known body.
Each call `g.lower()` changes the **goal list** (the trait's `requires`, at `g`'s current value,
must hold) and then the **context** (the trait's `ensures`, with `old` = `g` before the call and
`final` = `g` after it). The trait's `ensures` line is one step: without it, a caller knows
nothing after a call. Placeholders: `g: &mut G` with `requires g.level() >= 2`, ensuring
`final(g).level() == old(g).level() - 2`.

| Experiment | Verifier |
|---|---|
| off R4 `final(self).level() == old(self).level() - 1,` | ✗ precondition `g.lower();` · ✗ postcondition `final(g).level() == old(g).level() - 2,` · ✗ precondition `g.read()` · ✗ postcondition `r == old(g).level() - 1,` |
| probe `assert(g.level() == old(g).level() - 1);` | ✓ known |
| off R4 `g.lower();` | ✗ postcondition `final(g).level() == old(g).level() - 2,` |
| probe `g.lower();` | ✗ precondition `g.lower();` · ✗ postcondition `final(g).level() == old(g).level() - 2,` |

Without the trait's `ensures`, both generic clients fail (`r4_lower_twice` and W2's
`w2_lower_then_read`), while the impls still verify: a weaker ensures is easier to implement and
useless to call. In the generic fns `old(g)` is `g` at the fn's entry, not before the latest
call. The last probe is a third call: after two calls the level may be 0, so its requires fails.

### Worked combination

**W2 · R4 with two methods:** a generic client that lowers, then reads. Each call's requires must come from the
client's own `requires` or from an earlier call's `ensures`: `lower` needs `level > 0` (the first
requires line), and `read` needs `level <= u32::MAX` after lowering (from the second requires line
and lower's ensures).

| Experiment | Verifier |
|---|---|
| off W2 `1 <= g.level(),` | ✗ precondition `g.lower();` |
| off W2 `g.level() <= 1000,` | ✗ precondition `g.read()` |
| probe `assert(g.level() < 1000);` | ✓ known |

The exercise's `inc_twice` is the same chain: `c.value() < 999` gives the first `inc`'s
`value < 1000`, and that call's ensures gives the second's.

## Traps

- **Split's value is `hi * 2^32 + lo`:** `lo` is the low 32 bits. Adding one carries into `hi` only
  when `lo` is `u32::MAX` (W1 is the mirror image, a borrow).
- **The carry is never taken here.** `inc` requires `value < 1000`, which for Split forces `hi == 0`
  and `lo < 1000`. So `hi + 1` cannot overflow, and the solution verifies even without the carry
  branch. The carry keeps `inc` correct for the representation; the verifier does not need it.
- **Don't repeat the trait's contract in the impl** (R1, R2). The impl's fns inherit `requires` and
  `ensures`; a failure points at the trait's line. A `requires` on an impl's fn is a hard error
  (`trait method implementation cannot declare requires clauses`); an extra `ensures` is legal but
  only adds a goal.
- **Widen before multiplying** (R3). `self.hi * 0x1_0000_0000` with `hi: u32` does not compile (the
  literal does not fit a `u32`); `(self.hi * 65536 * 65536 + self.lo) as u64` overflows in `u32`
  before the cast.
- **A generic client knows only the trait's contracts** (R4). It cannot see `Simple` or `Split`, and
  nothing about `c.value()` changes except through `inc`'s `ensures`.
- **`old(c)` is the value at the fn's entry,** in the body as in `ensures`, not the value before the
  latest call; `final(c)` exists only in `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| implement a trait method | `impl Counter for S { fn get(&self) -> (r: u64) { … } }`, no `requires` (an extra `ensures` is allowed, not needed) | R1 |
| the impl's goal | the trait's `ensures`, with `self.value()` unfolded to `S`'s body | R1 |
| a fact for exec arithmetic in an impl | it comes from the trait's `requires`, unfolded | R2 |
| `hi * 2^32 + lo` in `u64` | `(hi as u64) * 0x1_0000_0000 + lo as u64` | R3 |
| call a trait method generically | `fn f<C: Counter>(c: &mut C) { c.inc(); }` | R4 |
| what a call gives | the trait's `ensures`, `old` = before the call, `final` = after | R4 |
| a call's `requires` in a client | from the client's `requires` or an earlier call's `ensures` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
