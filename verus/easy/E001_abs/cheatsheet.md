# E001 · Absolute value: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Rust basics: `fn`, integer types (`u8`, `i8`, `i64`), `if`/`else`. **New here:**
everything Verus-specific: the `verus! { … }` block, a named return value `-> (r: i64)`,
`requires`/`ensures`, exec vs spec code, overflow goals on exec arithmetic, and spec arithmetic on
`int`. **Exec code** is the function body, the code that runs; **spec code** is `requires`,
`ensures` and `assert(…)`, which only the verifier reads. Verus code sits inside
`verus! { … }`; `-> (r: i64)` names the result `r` so that `ensures` can talk about it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E001` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | on some path to the end, what the verifier knows does not imply that clause | return a value that meets it on that path, e.g. a separate branch (R2) |
| possible arithmetic underflow/overflow | an exec `+ - *` or unary `-` may leave its type's range | a fact that rules out the bad values: a `requires` (R1) or a branch condition (R2) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ trees `old(x)` is the parameter `x` as it was passed in, both spec and exec `-x` are
printed as `0 - x`, and `A || B` is printed as `!(A) ==> B` ("if not A, then B"). So the stub's
`r == x || r == -x` shows as `!(r == old(x)) ==> r == 0 - old(x)`. In the tree for an overflow the
bound is the first value out of range: for `i8`, `0 - x < 128` means "`-x` is at most 127".

---

## Part 1 · `abs`

Statement: for `x: i64` with `x > i64::MIN`, return `r` with `r >= 0` and `r == x || r == -x`.
The `ensures` are spec code, so `-x` there is the mathematical negation and cannot overflow.

### The precondition rules out the overflow

**R1 · `requires P`** changes the **context**: `P` is known from the first line of the body on, and
every caller must prove it. Exec arithmetic adds an **overflow** goal to the goal list: `-x` on `i8`
must stay in `-128 ..= 127`, and `-(-128) == 128` does not fit. So `-x` needs a fact that rules out
the smallest value, and `requires` is where it comes from. In spec code (`requires`, `ensures`,
`assert`) arithmetic is on mathematical `int` and never overflows. A `requires` covers only what it
says: `x > -128` bounds `x` from below, so `x + 1` can still overflow. Placeholders: `x: i8`, the
result `r == -x`.

| Experiment | Verifier |
|---|---|
| off R1 `requires x > -128,` | ✗ overflow `-x` · ✘ `0 - x < 128` |
| probe `assert(-x <= 127);` | ✓ known |
| probe `let bad: i8 = x + 1;` | ✗ overflow `let bad: i8 = x + 1;` · ✘ `x + 1 < 128` |

Without the `requires` the postcondition `r == -x` is not reported: only the overflow is.

### Branching on a condition

**R2 · `if c { … }`** changes the **context**: inside the braces `c` is known, and when that branch
ends in `return`, the code after the `if` knows `!c`. The same holds for an if-expression
`if c { a } else { b }` (in Rust `if` has a value, and as the last line of a body it is the
result): `c` is known in `a`, `!c` in `b`. Every path to the end is a return, and each must meet
every `ensures` clause. Placeholders: `a, b: u8`, the result `r <= a` (subtraction cut off at 0).

| Experiment | Verifier |
|---|---|
| probe `assert(a >= b);` | ✗ unknown |
| off R2 `return 0;` | ✗ overflow `a - b` · ✘ `0 <= a - b` |
| probe `assert(b <= a);` | ✓ known |

The first probe sits before the `if`, the last one after it. They ask for the same fact: it is
unknown before the `if` and known after it, so the branch (with its `return`) is what supplies it. The exercise uses the if-expression form: in its negative branch both R1's `requires` and R2's
branch condition are known, which is everything `-x` and the `ensures` need.

## Traps

- **`-i64::MIN` does not fit in `i64`** (R1): the range is `-2^63 ..= 2^63 - 1`, one further below
  zero than above. That is why the spec `requires x > i64::MIN`. Unary `-` gets an overflow goal
  like `+`, `-` and `*`.
- **Spec arithmetic is on `int`.** `r == -x` in `ensures` is the mathematical negation and never
  overflows; only exec code (the body) has overflow goals.
- **The result needs its own name in `ensures`:** `-> (r: i64)` names it `r`. The frozen signature
  already does this. `r` exists only in `ensures`, not in the body: `r = x;` there is the Rust
  error "cannot find value `r` in this scope". Write the body as an expression (or `return`).
- **Each `ensures` clause is a separate goal**, checked on every path to the end. The error marks
  the clause that failed (`failed this postcondition`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| verified code | `use vstd::prelude::*;` then `verus! { … }` around it | |
| a fact the body may assume | `requires P,` (callers must prove `P`) | R1 |
| a negation that cannot overflow | a `requires` (or branch condition) excluding the type's minimum | R1 |
| a result the `ensures` can mention | `fn f(x: i64) -> (r: i64) ensures Q(r),` | |
| a different result per case | `if c { a } else { b }` as the last line; `c` is known in `a`, `!c` in `b` | R2 |
| an early exit that leaves `!c` known afterwards | `if c { return v; }` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
