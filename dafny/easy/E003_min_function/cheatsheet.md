# E003 · Min as a function: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** methods with `returns` and `ensures`, assigning the out-parameter, and the `if … else`
statement (E001, E002). `int` is unbounded. **New here:** functions (a body that is one
expression), `ensures` on a function, the conditional expression `if … then … else …`, and calling
a function from a method.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E003` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing into a function body (+ related location: the `ensures`) | on that arm of the body (the error points at it), the expression's value does not satisfy that `ensures` | fix the value of that arm, or the test that chooses it |
| a postcondition could not be proved on this return path, pointing at a method's `{` (+ related location) | at the end of the method, what the verifier knows does not imply that `ensures` | assign the out-parameter a value that satisfies it |
| out-parameter 'm', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns `m` | assign `m` |
| then expected | an `if` inside an expression (a function body) is written as a statement, with braces | `if c then e1 else e2` |
| invalid UnaryExpression / rbrace expected | a statement (`return a;` / `m := a`) where an expression is expected | write the value as an expression |
| else expected | a conditional expression without its `else` arm | add `else e2` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Min`

Statement: `Min(a, b)` is at most `a` and at most `b`, and it is one of the two.

### Functions

**R1 · `function F(x: int): int ensures Q { e }`** changes the **goal list**. The body is one
expression `e`: no statements, no `:=`, no `return`. `F(x)` simply *is* `e`. Each `ensures Q` of a
function (`Q` a formula) is a goal about that expression, written with the call `F(x)` standing for
the result.
The expression may span several lines. Placeholders: `x: int`, the body `x + 1` over two lines,
`ensures R1_Next(x) > x`.

| Experiment | Verifier |
|---|---|
| off R1 `+ 1` | ✗ postcondition `ensures R1_Next(x) > x` |

Without the step the body is just `x`; the error points at that line, and its related location is
the `ensures`.

### The conditional expression

**R2 · `if c then e1 else e2`** changes the **context** inside it: in `e1` the verifier knows `c`,
in `e2` it knows `!c`. Both arms are required, because an expression always has a value. It is the
expression form of the `if … else` statement, without braces. To probe inside a function body, put
`assert P;` (`P` a formula) in front of the expression: `assert P; e` is itself an expression. Placeholders:
`x: int`, the test `x < 0`, `ensures R2_Clamp0(x) >= 0` and `ensures R2_Clamp0(x) >= x`.

| Experiment | Verifier |
|---|---|
| probe `assert x >= 0;` | ✗ unknown |
| off R2 `if x < 0 then 0 else` | ✗ postcondition `ensures R2_Clamp0(x) >= 0` |

Without the step the body is `x`, which satisfies `>= x` but not `>= 0`. Before the test, `x >= 0`
is unknown; in the `else` arm it is known, which is why that arm may return `x`.

## Part 2 · `Min3`

Statement: `m` equals `Min(a, Min(b, c))`, the smallest of the three.

### Calling a function

**R3 · a call `F(t)`** changes the **context**. In code, `r := F(t);` gives `r == F(t)`, and the
verifier also knows `F`'s body at `t` (for a function without recursion, like these). A method's
body is hidden from its callers: they know only its `ensures`. So a function may appear in specs
(`ensures r == F(x)`) and a method may not, while code may call both. Placeholders: `x: int`,
`R3_Twice(x)` is `x + x`, the method `R3_TwiceM` computes the same with no `ensures`.

| Experiment | Verifier |
|---|---|
| probe `assert r == 2 * x;` | ✗ unknown |
| off R3 `r := R3_Twice(x);` | ✗ postcondition `ensures r == 2 * x` |
| probe `assert r == x + x;` | ✓ known |
| probe `assert t == x + x;` | ✗ unknown |
| probe `assert u == x + x;` | ✓ known |

`t` comes from the method and `u` from the function: same computation, but only the function's body
is known at the call.

### Worked combinations

**W1 · R1 + R2 + R3:** the distance between two numbers as a function with an `ensures`, and a
method that calls it with the arguments the other way round, `d := W1_Dist(b, a);`, under
`ensures d == W1_Dist(a, b)`. The two calls are written differently, and `W1_Dist`'s `ensures` says
only `>= 0`, so here the body is what proves them equal: the verifier sees it at both argument
orders. Min3 does not need this: Min's two `ensures` already pin each call to the smaller argument,
so every grouping equals the smallest of the three even with Min's body hidden.

| Experiment | Verifier |
|---|---|
| off W1 `if a < b then b - a else` | ✗ postcondition `ensures W1_Dist(a, b) >= 0` |
| probe `assert d >= 0;` | ✓ known |
| probe `assert d == b - a;` | ✗ unknown |

Without the step the error is only in the function: the method still verifies, because callers rely
on the function's `ensures` even while it is unproved (with the body `a - b` and `>= 0` at both
argument orders, `a == b` follows). After the call, `d >= 0` is known from the `ensures`, but
`d == b - a` holds only when `a < b`.

The exercise combines them: Min's body is a conditional expression (R1, R2) proved against its two
`ensures`; Min3 calls Min twice (R3), and Min's `ensures` make any grouping equal to the smallest
of the three.

## Traps

- **A function body is an expression, not a block of statements.** `return a;` there is a parse
  error ("invalid UnaryExpression"), `m := a` gives "rbrace expected", and
  `if a <= b { a } else { b }` gives "then expected".
- **The conditional expression needs both arms.** `if c then e` alone gives "else expected".
- **A failing function `ensures` is reported only at the function.** Callers still assume it, so a
  method can verify against a function whose own proof is broken: fix errors in the function first.
- **Only functions may appear in specs.** A method's body is invisible to its callers (R3); its
  result is known only through its `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function | `function F(x: int): int { e }` (e one expression) | R1 |
| a promise about a function's result | `ensures Q` (`Q` a formula, `F(x)` for the result), before the body | R1 |
| choose between two values in an expression | `if c then e1 else e2` (both arms, no braces) | R2 |
| probe inside a function body | `assert P;` in front of the expression | R2 |
| use a function in code | `r := F(t);` (its body is known at `t`) | R3 |
| use a function in a spec | `ensures r == F(x)` (methods are not allowed there) | R3 |
| two calls written differently but equal | nothing: the verifier unfolds both bodies | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert P;` | |
