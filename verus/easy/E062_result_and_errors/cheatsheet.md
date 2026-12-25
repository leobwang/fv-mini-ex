# E062 · Result and errors: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u32`, `enum`, `assert`. E020
(*Checked double subtraction*): `Option<T>`, `r is Some`, `r->0`. E042 (*ASCII upper case*): byte
literals such as `b'0'`. E048 (*Question mark on Option*): `?` on an `Option`. **New here:**
`Result<T, E>` as a return type (`Ok`/`Err`, and in specs `r is Ok`, `r->Ok_0`, `r->Err_0`,
`r matches Ok(v) && …`), and `?` on a `Result`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E062` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, at a `return Err(…)` or `return Ok(…)` line | that return's value breaks the `ensures` clause marked `failed this postcondition` | the right variant (R1), or the right payload |
| postcondition not satisfied, with `- at this exit` under a `?` | on the path where that `?` met an `Err`, the fn returned it there, and that `Err` breaks the clause | check the call before the `?`: its `Err` must mean what the spec's `Err` means (R2) |
| possible arithmetic underflow/overflow on `c - b'0'` (or `x - 1`) | the subtraction runs on a path where the value may be below the subtrahend | return the `Err` first, so the subtraction runs only on the good path (R1) |
| assertion failed on `r->Err_0 == …` for an `Ok` value | the payload accessor of the other variant says nothing | test the variant first: `r is Err ==> r->Err_0 == …` |
| `` `DigitErr` doesn't implement `std::fmt::Debug` `` (a Rust error, before verification) | `.unwrap()` on a `Result` needs a printable error type | use `?` instead (R2), or a `match` |
| mismatched types: expected `Result<u8, DigitErr>`, found `u8` | the last expression is a plain value | wrap it in `Ok(…)` (R1) |
| the `?` operator can only be used in a function that returns `Result` or `Option` | `?` sits in a fn with another return type | change the return type, or use `match` |

In the ✔/✘ trees `old(c)` is the parameter `c` as it was passed in, `b'0'` is printed as `48`,
`r->Ok_0` and `r->Err_0` are printed as `r.0`, and a variant such as `Fault::Zero` as `Zero`.

---

## Part 1 · `digit`

Statement: a byte `c: u8` is an ASCII digit when `b'0' <= c <= b'9'` (bytes 48 to 57; that is
`is_digit(c)`); its value is `c - b'0'`, from 0 to 9. `digit(c)` returns `Ok(c - b'0')` for a digit
and `Err(DigitErr::NotDigit)` otherwise. In the spec `c - b'0'` is on `int`, so it never
underflows; in exec code it does when `c < 48`.

### Returning a Result

**R1 · A `Result<T, E>` return** changes the **goal**. Every `Ok(v)` the fn returns must satisfy
the `ensures` with `r is Ok` and `r->Ok_0 == v`; every `Err(e)` with `r is Err` and
`r->Err_0 == e`. In specs, `r is Ok` and `r is Err` test the variant, `r->Ok_0` and `r->Err_0` read
the payload (and say nothing for the other variant), and `r matches Ok(v) && P(v)` does both at
once, binding `v` to the payload. Placeholders: `Fault` is an enum with variants `Zero` and `Odd`;
`x: u32`; `res` is the local `Ok(x - 1)`.

| Experiment | Verifier |
|---|---|
| probe `return Err(Fault::Odd);` | ✗ postcondition `r is Err ==> r->Err_0 == Fault::Zero,` · ✘ `r.0 == Zero` |
| off R1 `return Err(Fault::Zero);` | ✗ overflow `let res: Result<u32, Fault> = Ok(x - 1);` · ✘ `0 <= x - 1` |
| probe `assert(res is Ok && res->Ok_0 == x - 1);` | ✓ known |
| probe `assert(res matches Ok(v) && v + 1 == x);` | ✓ known |
| probe `assert(res->Err_0 == Fault::Zero);` | ✗ unknown |
| probe `return Ok(x);` | ✗ postcondition `r is Ok ==> r->Ok_0 == x - 1,` · ✘ `r.0 == old(x) - 1` |

Without the step, the path with `x == 0` runs on to `x - 1`: the early `Err` is what keeps the
subtraction safe, as the early `Err` in `digit` keeps `c - b'0'` safe. The wrong variant
(`Fault::Odd`) and the wrong payload (`Ok(x)`) each break one clause, and Verus points at the
`return` line.

## Part 2 · `two_digits`

Statement: `two_digits(a, b)` reads the two-digit decimal number with digits `a` and `b`: it
returns `Ok(10 * (a - b'0') + (b - b'0'))`, from 0 to 99, when both are digits, and an `Err`
otherwise. The spec does not say which `Err`; `DigitErr` has one variant anyway.

### The `?` operator on a Result

**R2 · `e?` on a Result** changes the **goal list** and the **context**. In a fn that returns a
`Result`, the line with `e?` becomes a return point: when `e` is `Err(err)`, the fn returns
`Err(err)` right there, and the `ensures` must hold for that `Err` at that line. (Rust passes `err`
through `From::from`, the identity when the two error types are the same, and Verus knows that, so
`r->Err_0 == err`.) On the path that goes on, `e is Ok` is known, and `let v = e?;` binds
`v == e->Ok_0`. So `e?` is short for `match e { Ok(v) => v, Err(err) => return Err(err) }`; the
bare statement `e?;` keeps only the check. Placeholders: `halve(x)` is `Ok(x / 2)` for even
`x: u32` and `Err(Fault::Odd)` for odd `x`; `y: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x % 2 == 0);` | ✗ unknown |
| probe `assert(x % 2 == 0 && h == x / 2);` | ✓ known |
| off R2 `halve(y)?;` | ✗ postcondition `r is Ok <==> (x % 2 == 0 && y % 2 == 0),` · ✘ `old(y) % 2 == 0` |

The first probe sits above `let h = halve(x)?;`, the second below it: the `?` line is what makes
`x` even known. The third clause of `r2_question`, `r is Err ==> r->Err_0 == Fault::Odd`, holds at
both `?` lines because `halve`'s only error is `Fault::Odd` and `?` passes it on unchanged.

### Worked combinations

**W1 · R1 + R2:** a quarter of `x`, by halving twice. `let h = halve(x)?;` takes the payload of the
first halve (R2), and `halve(h)` is the last expression. It is already a `Result<u32, Fault>`, so
it is returned as it is, with no `?` and no `Ok` (R1). The `ensures` uses
`r matches Ok(q) ==> q == x / 4`, the `matches` form of `r is Ok ==> r->Ok_0 == x / 4`. Returning
`Ok(h / 2)` instead skips the second check.

| Experiment | Verifier |
|---|---|
| probe `return Ok(h / 2);` | ✗ postcondition `r is Ok <==> x % 4 == 0,` · ✘ `old(x) % 4 == 0` |

The exercise is W1's shape with two `?` lines in front of an `Ok(…)`.

## Traps

- **The checker does not force `?`.** `match` is banned here, but `if let Ok(x) = digit(a) { … }`
  with an `Err` in the `else` also verifies. The point is the `?` form: write two
  `let … = digit(…)?;` lines (R2).
- **The subtraction goes after the test** (R1). `c - b'0'` in exec code underflows for bytes below
  48; return `Err` on that path first. In the spec, `c - b'0'` is an `int` and never underflows.
- **`?` gives the value, not the Result.** After `let x = digit(a)?;`, `x` is a `u8`. Ending with
  a plain `u8` is a type error: wrap it in `Ok(…)`.
- **`.unwrap()` on a `Result` is a Rust error here**: it needs `DigitErr: Debug`, which the frozen
  enum does not derive. Even with `Debug` it would need a proof that the value is `Ok`, where `?`
  simply returns the `Err`.
- **`r->Ok_0` is meaningful only when `r is Ok`** (R1). Write `r is Ok ==> r->Ok_0 == …` or
  `r matches Ok(v) ==> …`, never a bare `r->Ok_0 == …` for a value that may be an `Err`.
- **`10 * x + y` fits in a `u8`** only because `?` made `x <= 9` and `y <= 9` known (R2); with
  `b - b'0'` in place of `digit(b)?`, both the subtraction and the sum get overflow errors.
- **Every `?` is a return point** (R2). The `ensures` must hold for the `Err` at each one; here
  `digit`'s spec (`r is Ok <==> is_digit(c)`) makes it hold by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| return success with a value | `Ok(v)` | R1 |
| return failure with an error | `Err(e)` (for an enum error, `Err(MyErr::Variant)`) | R1 |
| say "succeeded" / "failed" in a spec | `r is Ok` / `r is Err` | R1 |
| the payload in a spec | `r is Ok ==> r->Ok_0 == …`, `r is Err ==> r->Err_0 == …` | R1 |
| test the variant and bind the payload | `r matches Ok(v) && P(v)`, `r matches Ok(v) ==> P(v)` | R1, W1 |
| take the Ok value, or return the Err from here | `let v = e?;` | R2 |
| return the Err from here if `e` failed (value unused) | `e?;` | R2 |
| what is known after `let v = e?;` | `e is Ok`, `v == e->Ok_0` | R2 |
| end a fn with a step that is already a Result | the Result itself: no `?`, no `Ok` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
