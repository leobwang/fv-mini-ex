# E030 · Division with remainder: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `proof fn`, `assert`,
`x as int`. **New here:** calling a vstd arithmetic lemma (`lemma_fundamental_div_mod`), a
`proof { … }` block inside exec code, and tuple results (`r.0`, `r.1`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E030` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a lemma call that supplies the missing fact (R1, R2) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a fact that bounds it: a lemma's `ensures` (R2) or a callee's `ensures` (R3) |
| precondition not satisfied (`failed precondition`, pointing into vstd's source) | the lemma's `requires` does not hold at the call | call it only where its `requires` is known (`d != 0` for R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| arguments to this function are incorrect … expected `int`, found `u64` | a type error, before any verification: a lemma takes `int` | cast: `x as int` (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(a)` is the parameter `a` as it was passed in, and `clip(u64, e)` is `e` read as a
`u64`. `tmp%` is Verus's temporary for an operand it evaluated first (in `d * (x / d)` it holds the
left operand `d`). `18446744073709551616` is `2^64`.

---

## Part 1 · `divmod`

Statement: for `b > 0`, return the pair `r: (u64, u64)` with `a == b * r.0 + r.1` and `r.1 < b`:
`r.0` is the quotient and `r.1` the remainder of `a` divided by `b`.

### The vstd lemma

**R1 · `lemma_fundamental_div_mod(x, d);`** (from `vstd::arithmetic::div_mod`) changes the
**context**: its `requires` `d != 0` becomes a goal at the call, and its `ensures`
`x == d * (x / d) + x % d` becomes known after it. By a **variable** divisor `d` the verifier does
not link `x / d` with `x % d` by itself, although it does know `0 <= x % d < d` when `d > 0`. The
lemma supplies the link. Placeholders: `x d: int` with `0 <= x` and `0 < d`, the goal
`d * (x / d) <= x`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * (x / d) + x % d);` | ✗ unknown |
| probe `assert(0 <= x % d && x % d < d);` | ✓ known |
| off R1 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `d * (x / d) <= x` |
| probe `lemma_fundamental_div_mod(x, 0);` | ✗ precondition `lemma_fundamental_div_mod(x, 0);` |

The first probe sits before the call, so it is not known yet; the second is the remainder bound,
known with no step (this is why the exercise's `r.1 < b` needs nothing).

### A lemma call in exec code

**R2 · `proof { lemma(x as int, …); }` in an exec `fn`** changes the **context** of the exec code
after it: the lemma's `ensures` become known there, so they can discharge an overflow goal or a
postcondition. A lemma's parameters are `int`, so an exec `u64` is passed as `x as int`; a bare
`x` is a type error ("expected `int`, found `u64`"). Placeholders: `x d: u64` with `d > 0`, the
result `r == d * (x / d)`, the goal `r <= x`.

| Experiment | Verifier |
|---|---|
| off R2 `proof { lemma_fundamental_div_mod(x as int, d as int); }` | ✗ postcondition `r <= x` · ✗ overflow `d * (x / d)` · ✘ `tmp% * clip(u64, x / d) < 18446744073709551616` |

Without the fact, `d * (x / d)` is a product of two unknowns: the verifier can bound neither the
`u64` multiplication nor the result.

### Tuple results

**R3 · a tuple result `-> (r: (u32, u32))`** names the pair: `r.0` and `r.1` are its parts in the
`ensures` and wherever the result is used, and `(a, b)` builds one. An `ensures` about the parts
changes the **context** of every caller: after `let r = r3_order(x, y);` the caller knows
`r.0 <= r.1`. Placeholders: `x y: u32`; `r3_order` returns them in order, `r3_gap` subtracts.

| Experiment | Verifier |
|---|---|
| off R3 `r.0 <= r.1,` | ✗ overflow `r.1 - r.0` · ✘ `0 <= r.1 - r.0` |
| probe `assert(r.0 <= r.1);` | ✓ known |

The failure shows in the caller `r3_gap`, not in `r3_order`: the caller knows about the parts only
what the callee's `ensures` say.

The exercise combines the three: return a pair (R3) whose first `ensures` clause comes from R1's
lemma, called in a `proof` block of the exec body with `int` arguments (R2).

## Traps

- **The identity is not automatic.** `(a / b, a % b)` is right, but without the lemma call the
  first `ensures` is "not satisfied" (✘ `old(a) == old(b) * r.0 + r.1`); the second, `r.1 < b`, is
  ✔ on its own (R1).
- **Lemma arguments are `int`.** `lemma_fundamental_div_mod(a, b)` with `a b: u64` is a type error
  before any verification; write `a as int, b as int` (R2).
- **A lemma is not exec code.** In an exec `fn` the call goes inside `proof { … }`; its facts are
  known after the block (R2).
- **The lemma's form is `d * (x / d)`, divisor first.** `x / d * d` is a different product to the
  ordinary solver: in R2's experiment, writing `x / d * d` keeps the overflow error even with the
  lemma call, since multiplication of two variables is nonlinear. In the exercise the spec writes
  `b * r.0`, which matches.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| link `/` and `%` by a variable `d != 0` | `lemma_fundamental_div_mod(x, d);` gives `x == d * (x / d) + x % d` | R1 |
| the remainder bound `0 <= x % d < d` | nothing: known when `d > 0` | R1 |
| a lemma's fact in an exec `fn` | `proof { lemma_fundamental_div_mod(x as int, d as int); }` | R2 |
| return two values | `fn f(…) -> (r: (u64, u64)) ensures … r.0 … r.1 …` and `(p, q)` | R3 |
| use a returned pair | `let r = f(…);` then `r.0`, `r.1` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
