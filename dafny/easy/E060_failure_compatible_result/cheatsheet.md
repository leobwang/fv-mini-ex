# E060 · Two digits with :-: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with an expression body and `ensures`, datatypes with
constructors, field names and the constructor tests `.Ok?`/`.Err?`, `if … then … else` expressions,
`char` comparisons and `c as int`, strings as `seq<char>` (`"abc" + [c]`). **New here:**
failure-compatible datatypes (the members `IsFailure`, `PropagateFailure`, `Extract`) and
`var x :- e; body` inside a function.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E060` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | for some inputs the function's value breaks that `ensures`; with `:-`, usually two `:-` lines in the wrong order (the wrong error comes out) or a wrong success value | swap the `:-` lines, or fix the final `Ok(…)` |
| assertion might not hold | the asserted fact is not known there; before a `:-` line, nothing is known about whether `e` succeeds | ask after the `:-` line, where `e`'s success is known |
| The right-hand side of ':-', which is of type '`Opt<int>`', must have functions 'IsFailure()', 'PropagateFailure()', and 'Extract()' (resolution error: nothing verifies) | the type after `:-` is not failure-compatible | add the three members after the constructors (as `Result` and the guide's `Res` have them) |
| type of left argument to * (int) must agree with the result type (`Result<int>`) (resolution error) | `var x := Digit(a);` with `:=`: `x` is the whole `Result<int>`, not the digit | `:-` instead of `:=` |
| Function body type mismatch (expected int, got Res<?>) (resolution error) | `:-` inside a function whose result type is not failure-compatible: on a failure, the value would be a `Res`, not an `int` | `:-` only in a function (or method) that returns the failure-compatible type |
| destructor 'value' can only be applied to datatype values constructed by 'Ok' | `Digit(a).value` read without knowing `Digit(a)` is an `Ok` | read the value through `:-`, or after a test `Digit(a).Ok?` |

---

## Part 1 · `TwoDigits`

Statement: `Digit(c)` is `Ok` of `c`'s value (`0` to `9`) when `c` is one of `'0'..'9'`, and
otherwise `Err("not a digit: " + [c])`. `TwoDigits(a, b)` is the number written `ab`: `Ok(10 * x + y)`
when `a` and `b` are digits with values `x` and `y`, otherwise the `Err` of the first non-digit, `a`
before `b`. The messages differ (each names its character), so which error comes out is visible to
the `ensures`.

### Failure-compatible types and `:-`

**R1 · `var x :- e; body`** changes the **context** and the value. A datatype is
*failure-compatible* when it has three members after its constructors:

| Member | Says | In `Result` / the guide's `Res` |
|---|---|---|
| `predicate IsFailure()` | which values are failures | `Err?` / `Fail?` |
| `function PropagateFailure<U>(): T<U> requires IsFailure()` | the same failure, as a value of any result type `T<U>` | `Err(msg)` / `Fail(code)` |
| `function Extract(): V requires !IsFailure()` | the value inside a success | `value` / `val` |

For such an `e`, Dafny reads `var x :- e; body` as
`if e.IsFailure() then e.PropagateFailure() else (var x := e.Extract(); body)`. So on a failure the
whole expression **is** `e`'s failure, passed on unchanged, and `body` is never evaluated; inside
`body` the verifier knows that `e` succeeded and that `x` is its value. The function containing it
must return the failure-compatible type (so the failure can be its value). Placeholders: the guide's
`Res<T> = Pass(val) | Fail(code)`, `Half(n) = Pass(n / 2)` for even `n` and `Fail(n)` for odd `n`,
and `R1_quarter(n) = var h :- Half(n); Half(h)`.

| Experiment | Verifier |
|---|---|
| probe `assert Half(n).Pass?;` | ✗ unknown |
| probe `assert n % 2 == 0;` | ✓ known |
| probe `assert h == n / 2;` | ✓ known |

The first probe stands before the `:-` line, the other two after it: the `:-` line is where
"`Half(n)` succeeded, and `h` is its value" enters the context. On literals the verifier evaluates
the function by itself (`R1_values`):

| Experiment | Verifier |
|---|---|
| probe `assert R1_quarter(8) == Pass(2);` | ✓ known |
| probe `assert R1_quarter(6) == Fail(3);` | ✓ known |
| probe `assert R1_quarter(6) == Fail(6);` | ✗ unknown |
| probe `assert R1_quarter(5) == Fail(5);` | ✓ known |

`6` halves to `3`, which is odd, so the **second** `Half` fails, with code `3`, not `6`. The failure
that comes out is the first one met, unchanged.

### Worked combinations

**W1 · R1 twice, in order, values unused:** `var _ :- e;` is a **check**: stop with `e`'s failure,
or go on. Two in a row: the first failure is the result, so the order of the lines decides which
code comes out when both fail. `W1_both_even(m, n)` checks `Half(m)`, then `Half(n)`, then returns
`Pass(m + n)`.

| Experiment | Verifier |
|---|---|
| off W1 `var _ :- Half(m);` | ✗ postcondition `ensures m % 2 != 0 ==> W1_both_even(m, n) == Fail(m)` |
| off W1 `var _ :- Half(n);` | ✗ postcondition `ensures m % 2 == 0 && n % 2 != 0 ==> W1_both_even(m, n) == Fail(n)` |

Without the first check, an odd `m` no longer stops the function: the result is `Fail(n)` or a
`Pass`. Without the second, an odd `n` is never noticed.

The exercise is R1 twice with the values used: two `:-` lines, `a`'s first, as in W1, then the
success `Ok(…)` from the two bound values.

## Traps

- **Order of the `:-` lines.** With `b`'s line first, the error when both are non-digits is `b`'s,
  and the second `ensures` (`Digit(a).Err? ==> …`) fails with "a postcondition could not be proved
  on this return path".
- **`:-`, not `:=`.** `var x := Digit(a);` binds the whole `Result<int>`, and `10 * x + y` is then a
  type error (resolution: nothing verifies).
- **The checker cannot force `:-`.** An `if Digit(a).Err? then Err(Digit(a).msg) else if …` chain
  verifies too, and so do checks `var _ :- Digit(a); var _ :- Digit(b);` followed by
  `Ok(10 * Digit(a).value + Digit(b).value)`. The exercise asks for `var x :- …` because the topics
  write parsers and validators as a column of `:-` lines; the guide's probes and H3 show it.
- **Reading `.value` without a test fails.** `Ok(10 * Digit(a).value + Digit(b).value)` alone gives
  two "destructor 'value' can only be applied to datatype values constructed by 'Ok'" errors: the
  field exists only on `Ok`. `:-` gives you the value exactly where it exists.
- **No standard library.** At the pin, the checker's flags give no `Std.Wrappers`, so every problem
  declares its own `Result`/`Option` with the three members.
- **With `Extract`, `:-` needs a left-hand side.** A type with only `IsFailure` and
  `PropagateFailure` (a status, no value) is used as `:- e;` with nothing bound. On a type with
  `Extract`, such as `Result`, that form is a resolution error ("… must have functions
  'IsFailure()' and 'PropagateFailure()', but not 'Extract()'"); write `var _ :- e;` when the value
  is not used.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a result type that `:-` accepts | `datatype R<T> = Ok(value: T) \| Err(msg: string) { predicate IsFailure() { Err? } … }` with `PropagateFailure<U>()` and `Extract()` | R1 |
| use a success's value, pass a failure on | `var x :- e;` then an expression using `x` | R1 |
| the meaning of `var x :- e; body` | `if e.IsFailure() then e.PropagateFailure() else var x := e.Extract(); body` | R1 |
| a check whose value is not needed | `var _ :- e;` | W1 |
| several steps, first error wins | one `:-` line per step, in the order the errors should win | W1 |
| the final success | `Ok(…)` from the bound values | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
