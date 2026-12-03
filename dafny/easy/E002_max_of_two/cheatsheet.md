# E002 · Max of two: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E001: a method with an out-parameter and `ensures`, assigning the out-parameter, and
`if … else`. **New here:** calling a method, binding its result to a new local variable
(`var t := …`), assigning an existing variable from a call, and what a caller knows about a call.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E002` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path, what the verifier knows at the end does not imply that `ensures` | for a call: check that the callee's `ensures` say what you need, and that the call's arguments are the right ones |
| out-parameter 'm', which is subject to definite-assignment rules, might be uninitialized at this return point | on some path the method never assigns `m` | assign `m` on every path (from an assignment or a call) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| expression is not allowed to invoke a method (Max), then method call is not allowed to be used in an expression context (Max) (2 resolution/type errors) | a method call was used inside an expression (not verifier errors: the file does not even resolve) | call the method on its own line, `var t := Max(…);`, then use `t` |

---

## Part 1 · `Max`

Statement: return `m`, the larger of `a` and `b`: `m` is at least both, and `m` is one of them.

Max needs nothing new: it is E001's pattern (`if … else`, assign the out-parameter in each branch,
one side of the `||` on each path). No entry here; see E001's R1, R2 and W1.

## Part 2 · `Max3`

Statement: return `m`, the largest of `a`, `b` and `c`, by calling `Max` twice.

### Calling a method

**R1 · a call `var t := M(e);`** changes the **context**: after the call, `M`'s `ensures` are known,
with `M`'s parameters replaced by the arguments `e` and its out-parameter by `t`. Nothing else is:
the caller never sees `M`'s body, so the body may change without breaking any caller as long as
the `ensures` still hold. `var t := …` declares a new local variable `t`; its type (`int`) comes
from `M`'s out-parameter. (If `M` had a `requires`, it would become a goal at the call, with the
arguments plugged in.) Placeholders: `Up(x)` with `ensures r > x` and body `r := x + 1`; the caller
`R1_call(x)` with `ensures r >= x + 1`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures r > x` | ✗ postcondition `ensures r >= x + 1` |
| probe `assert t > x;` | ✓ known |
| probe `assert t == x + 1;` | ✗ unknown |

The step is in the callee, the error in the caller: without `Up`'s `ensures`, `Up` itself still
verifies, but `R1_call` knows nothing about `t`. And `t == x + 1` is unknown even though `Up`'s
body returns exactly `x + 1`: the caller sees only the contract `t > x`.

### Assigning an existing variable from a call

**R2 · `r := M(r);`** assigns an existing variable from a call, and changes the **context**: `M`'s
`ensures` now describe the new `r`, with the old `r` as the argument. What was known about `r`
before is a fact about the old value: it still helps to prove facts about the new `r` (the facts
chain), but it is no longer a fact about `r`. Placeholders: `Twice(x)` with `ensures r == 2 * x`;
`R2_chain(x)` with `ensures r == 4 * x`, which calls `Twice` twice.

| Experiment | Verifier |
|---|---|
| probe `assert 2 * x == r;` | ✓ known |
| off R2 `r := Twice(r);` | ✗ postcondition `ensures r == 4 * x` |
| probe `assert r == 2 * (2 * x);` | ✓ known |
| probe `assert r == 2 * x;` | ✗ unknown |

After the second call, the verifier chains the two contracts (new `r` is twice the old `r`, which
was twice `x`), and the old fact `r == 2 * x` is gone.

The exercise combines the two: a first call bound to a new local (R1), and a second call, on that
local and the third input, assigned to the out-parameter (R2). Max3's two `ensures` follow from the
two calls' `ensures` alone: `m >= t` and `t >= a` give `m >= a`, and `m == t` with `t == a || t == b`
gives one side of the three-way `||`.

## Traps

- **A method call is a statement, not an expression.** `m := Max(Max(a, b), c);` or
  `m := Max(t, c) + 0;` gives two resolution errors, "expression is not allowed to invoke a method
  (Max)" and "method call is not allowed to be used in an expression context (Max)", before any
  verification. Give each call its own line and bind its result.
- **A caller knows only the callee's `ensures`** (R1). Max3 verifies even while Max's body is still
  empty: the errors then are only in Max. Conversely, a fact that Max's body makes true but its
  `ensures` do not state is unknown in Max3.
- **The arguments matter.** Calling the second `Max` on `t` and `b` instead of `t` and `c` verifies
  nothing about `c`: "a postcondition could not be proved" on `m >= c`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| call a method, keep its result in a new local | `var t := M(e);` | R1 |
| a local with an explicit type | `var t: int := e;` | R1 |
| what a caller knows after `t := M(e)` | `M`'s `ensures`, with `e` and `t` plugged in; never its body | R1 |
| store a call's result in an existing variable | `r := M(e);` (also the out-parameter) | R2 |
| use one call's result in the next call | `var t := M(a); r := M(t);`, one call per line | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
