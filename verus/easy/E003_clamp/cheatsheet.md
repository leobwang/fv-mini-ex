# E003 · Clamp: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else`, `u32`/`u64`/`i64`,
arithmetic in spec code on `int`. **New here:** a `spec fn` called in an `ensures`, `as int` on its
arguments, and what `open` means.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E003` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `r == f(…)`) | on some path the returned value is not the spec fn's value for those arguments | a branch for the case that path misses (R1) |
| mismatched types: expected `int`, found `u32` (at a spec fn's argument) | this spec fn's parameter is `int`; a machine integer is not converted by itself | pass `x as int` (R1) |
| cannot call function `…` with mode spec | exec code called a spec fn; spec fns are never compiled | compute the value in exec code (R1) |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code used `as int` (e.g. to call a spec fn) | keep `int` to `ensures`, `assert` and `proof` blocks |
| postcondition not satisfied, with a closed spec fn from another module | its body is not visible here, so its value is unknown | call the module's lemma about it (R2) |

In the ✔/✘ tree, `old(x)` is the parameter `x` as it was passed in. A spec fn call is printed as
the call, without the `as int` casts or a module prefix: `r == unit_price(old(qty))`,
`r == with_fee(old(c))`, `r == clamp_spec(old(x), old(lo), old(hi))`. It gets no ✘ mark of its
own: the verifier does not split a spec fn's body into parts there.

---

## Part 1 · `clamp`

Statement: for `x, lo, hi: i64` with `lo <= hi`, return `lo` when `x < lo`, `hi` when `x > hi`,
and `x` otherwise: the value of `clamp_spec(x as int, lo as int, hi as int)`.

### A spec function in the postcondition

**R1 · an `ensures` that calls a spec fn** changes the **goal**. Verus unfolds a non-recursive
`open` spec fn by itself, so the goal `r == unit_price(qty as int)` is the body of `unit_price`
with `qty` put in: `r == if qty >= 100 { 8 } else { 10 }`. Exec code cannot call a spec fn (it is
spec code, never compiled), so it computes the same value itself, one branch per case; here an early
`return` for one case and the final value for the other. `unit_price` takes `int`, so a machine
integer is passed to it as `qty as int`. Placeholders: `qty: u32`, the spec fn
`unit_price(qty: int) -> int`.

| Experiment | Verifier |
|---|---|
| probe `assert(unit_price(150) == 8);` | ✓ known |
| off R1 `if qty >= 100 { return 8; }` | ✗ postcondition `r == unit_price(qty as int),` |
| probe `assert(qty < 100);` | ✓ known |

The first probe shows the unfolding: no lemma or step is needed to evaluate `unit_price` on a
number. The last probe sits after the early `return`: execution only gets there when
`qty >= 100` was false.

### Open and closed

**R2 · `open`** changes the **context** outside the spec fn's module. There the body of a
`pub open spec fn` is known; a `pub closed spec fn` is only a name, and facts about it come from a
lemma of its module (calling the lemma adds its `ensures` to the context). Inside the module,
every spec fn's body is visible: the exercise is one module, so `open` on `clamp_spec` matters only
to code in other modules. Placeholders: the module `fees` with `cents` (open), `with_fee` (closed)
and `lemma_with_fee`; `c: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(fees::cents(2) == 200);` | ✓ known |
| probe `assert(fees::with_fee(0) == 30);` | ✗ unknown |
| off R2 `proof { fees::lemma_with_fee(c as int); }` | ✗ postcondition `r == fees::with_fee(c as int),` |

The exercise is R1 with three cases instead of two: one branch per case of `clamp_spec`, written
there as an `if` / `else if` / `else` expression instead of an early `return`.

## Traps

- **Exec code cannot call `clamp_spec`.** Spec fns are never compiled; the body has to compute the
  value with `i64` comparisons (R1).
- **`as int` belongs to spec code.** The spec writes `clamp_spec(x as int, …)`; in exec code
  `as int` is an error, and nothing needs it there: comparing `i64`s cannot overflow.
- **The order of the tests is free here.** Testing `x > hi` before `x < lo` also verifies, because
  `requires lo <= hi` means at most one of the two holds. Without that precondition the order would
  have to be `clamp_spec`'s.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a spec fn in a postcondition | `ensures r == f(x as int),` | R1 |
| meet it | compute the same value in exec code, one branch per case of `f` | R1 |
| pass a machine integer to a spec fn | `x as int` (spec code only) | R1 |
| a spec fn whose body other modules see | `pub open spec fn f(x: int) -> int { … }` | R2 |
| use a closed spec fn from another module | call its module's lemma: `proof { m::lemma_f(x as int); }` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
