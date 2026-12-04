# E127 · Sliding-window causal mask: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `usize`, `spec fn`, and `x as int` (a
machine integer read as a mathematical integer). **New here:** the underflow goal of an exec `-`
on an unsigned type, checked for `usize` at both widths; `&&` and `||` as guards for the code on
their right; and the topic's `attends`, the sliding-window causal mask.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E127` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, tree `0 <= a - b ✘` | an exec `a - b` on an unsigned type may go below 0: `b <= a` is not known where it runs | a `requires`, an `if`, or a test on the left of `&&` that gives `b <= a` (R1, R2) |
| possible arithmetic underflow/overflow, tree `a + b < 4294967296 ✘` | an exec `a + b` may pass the type's maximum | keep a subtraction under a guard instead (W1), or a bound in `requires` |
| a tree in two parts, `usize::BITS == 32 ==>` and `usize::BITS == 64 ==>` | Verus does not fix the size of `usize`: the goal must hold for both | nothing extra; the ✘ is the same part in both |
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | the returned value is not known to equal the spec | return the expression the spec describes |

After a failed overflow check Verus assumes it and goes on. So a subtraction without its guard
reports only the underflow, not also the postcondition.

---

## Part 1 · `may_attend`

Statement: positions are token indices `0, 1, 2, …` in one sequence. In causal attention the
query at position `q` may only look at keys at positions `k <= q` (never the future). With a
sliding window of `w` positions (Mistral's sliding-window attention), it also looks back fewer
than `w` positions: `q - k < w`. `attends(q, k, w)` is the conjunction, on mathematical integers.
`may_attend` computes it on `usize`, for every input and with no `requires`, so it must never
underflow or overflow. The mask for `w = 3` (`1`: `q` attends `k`):

```
          k = 0 1 2 3 4
  q = 0       1 . . . .
  q = 1       1 1 . . .
  q = 2       1 1 1 . .
  q = 3       . 1 1 1 .
  q = 4       . . 1 1 1
```

Later problems of this topic (the rolling-buffer KV cache) reuse `attends`.

### Subtraction on usize

**R1 · an exec `x - y` on an unsigned type** changes the **goal list**: it adds the underflow
goal `0 <= x - y`, so `y <= x` must be known where the subtraction runs. In spec code (`ensures`,
`spec fn`) `-` is on `int` and has no such goal, which is why `attends` can write `q - k` freely.
For `usize` the goal is checked twice, for a 32-bit and a 64-bit `usize`. Placeholders:
`now t: usize` with `requires t <= now`.

| Experiment | Verifier |
|---|---|
| off R1 `t <= now,` | ✗ overflow `now - t` · ✘ `0 <= now - t` |
| probe `let bad: usize = t - now;` | ✗ overflow `let bad: usize = t - now;` · ✘ `0 <= t - now` |

The probe runs under `requires t <= now`, which says nothing about `t - now` unless `t == now`.

### A guard on the left of `&&`

**R2 · `A && B` in exec code** changes the **context** of `B`: `B` runs only when `A` is true, so
the verifier checks `B`'s goals knowing `A`. A test on the left guards a subtraction on the right,
with no `requires` and no `if`. Order matters: `B && A` checks the subtraction before the test.
`A || B` is the mirror: `B` runs, and is checked, knowing `!A`. Placeholders: `a b: usize`, the
expression "`a` is at most 8 above `b`".

| Experiment | Verifier |
|---|---|
| off R2 `b <= a &&` | ✗ overflow `a - b < 8` · ✘ `0 <= a - b` |
| probe `let bad = a - b < 8 && b <= a;` | ✗ overflow `let bad = a - b < 8 && b <= a;` · ✘ `0 <= a - b` |

### Worked combination

**W1 · R1 + R2 with `||`:** a cache entry written at tick `t` is stale at tick `now` when
`t > now` or when `now - t >= ttl`. On the right of `||` the left test is false, so `t <= now` is
known and `now - t` cannot underflow. The probe moves `t` to the other side as an addition,
`now >= t + ttl`: no subtraction, but `t + ttl` overflows when both are large.

| Experiment | Verifier |
|---|---|
| off W1 `t > now \|\|` | ✗ overflow `now - t >= ttl` · ✘ `0 <= now - t` |
| probe `let bad = t > now \|\| now >= t + ttl;` | ✗ overflow `let bad = t > now \|\| now >= t + ttl;` · ✘ `t + ttl < 4294967296` · ✘ `t + ttl < 18446744073709551616` |

The two `✘` lines of the probe are the two sizes of `usize`. The exercise is W1's shape with `&&`
in place of `||`: the causal test on the left, the window test on the right.

## Traps

- **The spec's text is not safe exec code in every order.** `attends` may test `q - k < w` first
  because spec arithmetic is on `int`. In exec code the same order underflows when `k > q`.
- **Rewriting `q - k < w` as `q < k + w`** removes the subtraction but adds an overflow: `k + w`
  passes `usize::MAX` for large `k` and `w`, and there is no `requires` to bound them (W1).
- **`usize` has no fixed size in Verus.** Every overflow goal is proved for 32 and for 64 bits.
- **A failed overflow check hides the rest.** Verus assumes it after reporting it, so a later
  postcondition error may appear only once the underflow is fixed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| subtract on an unsigned type | make `y <= x` known first, then `x - y` | R1 |
| a test that guards the code after it | `a_ok && uses_a`, the guard on the left | R2 |
| the guard for `\|\|` | `bad_case \|\| uses_not_bad_case`: the right side knows `!bad_case` | R2, W1 |
| compare a gap without overflow | `b <= a && a - b < d`, not `a < b + d` | W1 |
| read a usize overflow tree | one branch per width: `usize::BITS == 32`, `usize::BITS == 64` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
