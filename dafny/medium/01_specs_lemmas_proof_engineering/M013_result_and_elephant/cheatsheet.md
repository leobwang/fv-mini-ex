# M013 · Result and :-: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes with a discriminator `x.C?` per constructor `C` and a
destructor `x.f` per field `f`, methods, `requires`/`ensures`, `if`. **New here:** a member block
on a datatype, failure-compatible types (`IsFailure`, `PropagateFailure`, `Extract`), `return e;`
with a named result, and the `:-` ("elephant") operator.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M013` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return (a `return`, the end, or the early return of a `:-`), what the verifier knows does not imply that `ensures` | a guard with an early `return` (R3), or a callee `ensures` that supplies the fact (R4) |
| function precondition could not be proved (+ related location: the callee's `requires`) | a call of `Extract()` or `PropagateFailure()` where the value is not known to be a success / a failure | call it only where the case is known (R1, R2); `:-` does this for you |
| destructor 'f' can only be applied to datatype values constructed by 'C' | a field read `f` (or `x.f`) where `x` is not known to be built by `C` | a `requires` (members R1, R2) or a guard `x.C? ==> …` |
| member IsFailure does not exist in `Result<int>`, in :- statement | `:-` on a type without the member block | add the block (R1, R2) |
| possible division by zero | `a / b` where `b != 0` is not known | check `b` first and return early (R3) |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` | check `i` first and return early (W1) |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | a path reaches the end without giving `r` a value | `return e;` on every path (R3) |
| incorrect argument type for datatype constructor parameter 'value' (expected int, found `Result<int>`) | a whole `Result` where its value was meant | `:-` instead of `:=` (R4) |

---

## Part 1 · `Result`

Statement: give `datatype Result<T> = Success(value: T) | Failure(error: string)` the three members
that make it failure-compatible, in a `{ … }` block right after the constructors.

**R1 · the member block, and `Extract()`.** A datatype becomes failure-compatible when its member
block has `predicate IsFailure()`, `function PropagateFailure<U>()` and `function Extract()`:
only then may `:-` (R4) be used on it. The block goes in braces right after the last constructor,
and inside it the fields and discriminators are written bare (`v`, `Err?`). `Extract()` returns
the value, so it carries `requires !IsFailure()`, which changes the **goal list** of every direct
call: the caller must prove the value is not a failure. Without that `requires`, the body `v`
alone is rejected (a destructor of a value that may be an `Err`). Placeholders: the guide's
`Outcome<T> = Ok(v: T) | Err(code: int)`, `o: Outcome<int>`.

| Experiment | Verifier |
|---|---|
| off R1 `requires !o.IsFailure()` | ✗ precondition `x := o.Extract();` |
| probe `assert o.Ok?;` | ✓ known |
| probe `assert x == o.v;` | ✓ known |

The first probe passes because `IsFailure()` is a predicate whose body the verifier sees: `!o.IsFailure()`
is `!o.Err?`, which is `o.Ok?`.

**R2 · `PropagateFailure<U>()`** turns a failure of `Outcome<T>` into a failure of `Outcome<U>`
with the same error: the type parameter `U` may differ from `T`, so a method returning
`Outcome<bool>` can pass on the failure of a call that returned `Outcome<int>` (W2). It reads
the field `code`, so it carries `requires IsFailure()`, which changes the **goal list** of every
direct call, as for `Extract`. The probe member `Code()` in the guide's `Outcome` reads `code`
with no `requires`: Dafny rejects it with the destructor message. Placeholders:
`o: Outcome<string>`, `e: Outcome<bool>`.

| Experiment | Verifier |
|---|---|
| probe `function Code(): int { code }` | ✗ unknown |
| off R2 `requires o.IsFailure()` | ✗ precondition `e := o.PropagateFailure();` |
| probe `assert e.Err?;` | ✓ known |
| probe `assert e.code == o.code;` | ✓ known |

## Part 2 · `SafeDiv`

Statement: return a `Failure` exactly when `b == 0`, and otherwise `Success(a / b)`.

**R3 · `return e;`** in a method with a named result `r` changes the **goal list**: it sets
`r := e` and leaves the method, so the `ensures` must hold right there, and the code after it runs
only when the method did not return. After `if c { return e; }`, the lines below the `if` know
`!c`. Placeholders: `n: int`, the result `m`.

| Experiment | Verifier |
|---|---|
| off R3 `if n < 0 { return -n; }` | ✗ postcondition `ensures m >= 0` |
| probe `assert n >= 0;` | ✓ known |

### Worked combination

**W1 · R1 + R3:** a lookup `s[i]` that checks `i` first and returns an `Err` early. Below the
guard, `0 <= i < |s|` is known, so `s[i]` is safe, and the iff in the first `ensures` holds on both
paths. Without the guard Dafny reports only the index error.

| Experiment | Verifier |
|---|---|
| off W1 `if !(0 <= i < \|s\|) { return Err(4); }` | ✗ index `return Ok(s[i]);` |
| probe `assert 0 <= i < \|s\|;` | ✓ known |

The exercise's `SafeDiv` is the same shape with `b == 0` for the bad case and `a / b` for the
unsafe operation.

## Part 3 · `DivTwice`

Statement: compute `(a / b) / c` with two calls of `SafeDiv`, failing exactly when `b == 0` or
`c == 0`.

**R4 · `var x :- M(args);`** (the "elephant" operator) changes the **goal list** and the
**context**. It runs `M`, giving a value `tmp`:

- if `tmp.IsFailure()`, the method returns at once with `r := tmp.PropagateFailure()`. That is one
  more return path, where every `ensures` must hold;
- otherwise the lines after it know `!tmp.IsFailure()` and `x == tmp.Extract()`.

All the caller knows about `tmp` is `M`'s `ensures`. In the guide both steps are `ensures` lines of
the callee `Dec` (`n - 1` for a positive `n`, else `Err(1)`); the caller `R4_elephant` returns
`Ok(2 * m)`. Placeholders: `n: int`, the value `m`.

| Experiment | Verifier |
|---|---|
| off R4 `ensures r.Err? <==> n <= 0` | ✗ postcondition `ensures r.Err? <==> n <= 0` |
| off R4 `ensures r.Ok? ==> r.v == n - 1` | ✗ postcondition `ensures r.Ok? ==> r.v == 2 * (n - 1)` |
| probe `assert n > 0;` | ✓ known |
| probe `assert m == n - 1;` | ✓ known |

Both failures are reported at `return Ok(2 * m);`: Dafny reports each failing `ensures` once, on
one return path. The probe `assert n > 0;` is the context half of R4: below the `:-` line the
call did not fail, and Dec's iff turns that into `n > 0`.

### Worked combination

**W2 · R2 + R4:** two `:-` calls in a row, the second on the value the first produced
(`j := s[i]`, then `s[j]`), in a method that returns `Outcome<bool>`: a failed lookup, an
`Outcome<int>`, is carried across the type change by `PropagateFailure` (R2). Each `:-` adds a
return path, so the first `ensures` (`Err` exactly when `i` is out of range) must hold if *either*
lookup fails. The `requires` (every element of `s` is an index of `s`) says the second one cannot.

| Experiment | Verifier |
|---|---|
| off W2 `requires forall k :: 0 <= k < \|s\| ==> 0 <= s[k] < \|s\|` | ✗ postcondition `ensures r.Err? <==> !(0 <= i < \|s\|)` |
| probe `assert 0 <= j < \|s\|;` | ✓ known |

Without the `requires`, the error points at the second `:-` line: its early return gives an `Err`
with `i` in range. The exercise's `DivTwice` needs no `requires`, because its `ensures` already
says "fails if `b == 0` **or** `c == 0`": both early returns are allowed.

## Traps

- **The check does not ask for the members.** `DivTwice` with `if b == 0 || c == 0 { return
  Failure(…); }` and no member block also verifies. The exercise is the member block and the two
  `:-` calls.
- **The member block goes after the constructors**, in braces, outside the spec region (the TODO
  line). Inside it, write fields and discriminators bare: `Failure?`, `error`, `value`.
- **`PropagateFailure` and `Extract` need their `requires`.** Without them the bodies `Failure(error)`
  and `value` are rejected: "destructor 'error' can only be applied to datatype values constructed
  by 'Failure'" and "destructor 'value' can only be applied to datatype values constructed by
  'Success'".
- **`PropagateFailure<U>` is generic** so that a failure can be passed on at another type (W2).
  `DivTwice` passes a `Result<int>` on as a `Result<int>`, so a non-generic
  `function PropagateFailure(): Result<T>` verifies here too; the generic form is the usual one.
- **`:=` is not `:-`.** `var y := SafeDiv(x, c);` gives `y` the whole `Result<int>`, and
  `Success(y)` is then a type error.
- **A method needs a value for `r` on every path.** Forgetting the final `return Success(…);` gives
  postcondition errors and "out-parameter 'r' … might be uninitialized".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| members on a datatype | `datatype D = A(x: int) \| B { predicate P() { A? } }` | R1 |
| "is this a failure?" | `predicate IsFailure() { Failure? }` | R1 |
| the value of a success | `function Extract(): T requires !IsFailure() { value }` | R1 |
| pass a failure on, at another type | `function PropagateFailure<U>(): Result<U> requires IsFailure() { Failure(error) }` | R2 |
| leave the method with a result | `return e;` (sets `r := e`) | R3 |
| reject bad input first | `if bad { return Failure("…"); }` then the safe code | R3, W1 |
| call, and return its failure if it failed | `var x :- M(args);` | R4 |
| a second call on the first one's value | `var y :- N(x);` after `var x :- M(a);` | W2 |
| what the caller knows after `:-` | `M`'s `ensures` at the result, and that it did not fail | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
