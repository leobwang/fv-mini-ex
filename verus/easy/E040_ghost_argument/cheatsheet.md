# E040 · Ghost argument: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u64`, `spec fn`, `nat` (the
mathematical natural numbers, spec code only), `assert`. **New here:** ghost parameters
`Ghost(k): Ghost<nat>`, and passing a spec value with `Ghost(e)` at a call.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E040` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `requires` that ties the runtime value to the ghost one (R1), or the call whose `ensures` supplies the fact (R2) |
| precondition not satisfied at a call, `failed precondition` pointing at the callee's `requires` | the callee's `requires`, with its ghost parameter replaced by your `Ghost(..)` argument, is not known here | pass the ghost value that matches the runtime value (R2) |
| cannot access spec-mode place in executable context | exec code read a ghost parameter; it is erased at runtime | compute from the runtime arguments; use the ghost value only in `requires`, `ensures`, `assert` and `Ghost(..)` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees the callee's parameter is replaced by the argument: `x == rep(n)` at the call
`r1_append_one(x, Ghost(a))` appears as `x == rep(a)`. A compound argument may appear as `tmp%`.

---

## Part 1 · `double_pow`

Statement: `x == pow2(k)`, where `pow2(n)` is `2^n` and the exponent `k: nat` is passed only as a
ghost argument. Return `pow2(k + 1)`. The bound `x <= 2^62` keeps the result in `u64`.

### The ghost parameter

**R1 · a ghost parameter `Ghost(n): Ghost<nat>`** changes the **context** of the function: `n` is a
spec value, usable in `requires`, `ensures` and `assert`, and erased when the code runs. Exec code
cannot read it (a compile error: "cannot access spec-mode place in executable context"), so the body
computes from the runtime arguments alone. What ties a runtime `x` to the ghost `n` is a `requires`
such as `x == rep(n)`: it is the only thing that links `x` to `n`. Placeholders: the guide's
`rep(n)`, the number written with `n` ones (`rep(2) == 11`), so `rep(n + 1) == 10 * rep(n) + 1`;
`x: u64` with `x <= 1000`.

| Experiment | Verifier |
|---|---|
| off R1 `x == rep(n),` | ✗ postcondition `r == rep(n + 1),` |
| probe `assert(10 * x + 1 == rep(n + 1));` | ✓ known |

The probe sits in the exec body and mentions the ghost `n`: spec code inside an exec function may
use it.

## Part 2 · `quad`

Statement: with the same `x == pow2(k)` and `x <= 2^61`, return `pow2(k + 2)` by calling
`double_pow`.

### Passing a ghost argument

**R2 · a call `f(x, Ghost(e))`** changes the **goal list** at the call: `f`'s `requires`, with its
ghost parameter replaced by `e`, become goals here, and afterwards `f`'s `ensures` with `e` are
known. The argument `e` inside `Ghost(..)` is spec code: any spec expression of the parameter's
type, such as `a + b`. Pick `e` so that the `requires` hold for the runtime value you pass.
Placeholders: `x: u64` with `x == rep(a + b)` and `x <= 1000`, ghost `a b: nat`, the callee
`r1_append_one` from R1.

| Experiment | Verifier |
|---|---|
| off R2 `r = r1_append_one(r, Ghost(a + b));` | ✗ postcondition `r == rep(a + b + 1),` |
| probe `assert(r == rep(a + b + 1));` | ✓ known |
| probe `let bad = r1_append_one(x, Ghost(a));` | ✗ precondition `let bad = r1_append_one(x, Ghost(a));` · ✘ `x == rep(a)` |

The last probe passes the right runtime value with the wrong ghost value: `x` is `rep(a + b)`, not
`rep(a)`, so the callee's first `requires` fails at the call.

## Traps

- **Exec code cannot read `k`.** `if k == 0 { … }` or `let e = k;` in `double_pow` does not compile.
  The body needs only `x`.
- **The ghost argument must match the runtime value**, not the caller's own parameter. After one
  doubling the value has exponent `k + 1`; passing `Ghost(k)` again fails the callee's `requires`
  (R2's `bad` probe).
- **`Ghost(..)` takes spec code**: `Ghost(k + 1)` is `int`/`nat` arithmetic and never overflows.
- **Overflow is still checked on the exec `x * 2`.** It is safe because of `x <= 2^62`; `quad`'s
  tighter bound `x <= 2^61` is what lets the second call's `requires` hold.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a parameter that exists only in specs | `fn f(x: u64, Ghost(n): Ghost<nat>)` | R1 |
| tie the runtime value to the ghost one | `requires x == rep(n)` | R1 |
| use the ghost value inside the body | only in spec code: `assert(… n …);`, `Ghost(… n …)` | R1 |
| call it | `f(x, Ghost(e))`, `e` any spec expression of type `nat` | R2 |
| what the call needs and gives | `f`'s `requires` and `ensures` with `n` replaced by `e` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
