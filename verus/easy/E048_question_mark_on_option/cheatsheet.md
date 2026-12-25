# E048 · Question mark on Option: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `assert`. E020 (*Checked
double subtraction*): `Option<T>`, `r is Some`, `r->0`, `match` on an Option. E047 (*Checked
area*): the std `checked_mul`/`checked_add` specs, repeated here as R2. **New here:** the `?`
operator on an `Option` in an exec fn, and what it adds to the goal list (a return point) and to
the context.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E048` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `- at this exit` under a `?` | on the path where that `?` met a None, the function returned None there, and `r == None` breaks the `ensures` clause marked `failed this postcondition` | check the step before the `?`: its None must mean what the spec's None means (R1, R2) |
| postcondition not satisfied, with `- at the end of the function body` | the final expression does not satisfy the clause | a missing `?` check (R1), or the wrong final value |
| precondition not satisfied (pointing at `std_specs/option.rs`) | `.unwrap()` needs `o is Some`, which is not known | use `?` instead (R1), or prove `o is Some` first |
| possible arithmetic underflow/overflow | an exec `+` or `*` may leave its type's range | the checked form, `x.checked_add(y)` / `x.checked_mul(y)` (R2) |
| the `?` operator can only be used in a function that returns `Result` or `Option` (a Rust error, before verification) | `?` sits in a fn whose return type is not an Option | change the return type, or use `match` |
| mismatched types: expected `Option<u64>`, found `u64` | the last expression is a plain value (for example after a `?`) | wrap it in `Some(…)`, or return the Option without `?` |

In the ✔/✘ trees `old(a)` is the parameter `a` as it was passed in, `u64::MAX` is printed as
`18446744073709551615`, and `r->0` is printed as `r.0`.

---

## Part 1 · `dot2`

Statement: for `a, b, c, d: u64`, `dot2` returns `Some(a * b + c * d)` (the dot product of the
pairs `(a, c)` and `(b, d)`) when `a * b`, `c * d` and their sum are each at most `u64::MAX` (that
is, `2^64 - 1`), and `None` otherwise. In the spec the arithmetic is on `int`, so it never
overflows.

### The `?` operator

**R1 · `e?` on an Option** changes the **goal list** and the **context**. In a fn that returns an
`Option`, the line with `e?` becomes a return point: when `e` is `None` the fn returns `None` right
there, and the `ensures` must hold with `r == None` at that line (Verus marks it `at this exit`).
On the path that goes on, `e is Some` is known, and `let v = e?;` binds `v == e->0`. So `e?` is
short for `match e { Some(v) => v, None => return None }`; the bare statement `e?;` keeps only the
check. Unlike `e.unwrap()`, it needs no proof that `e` is `Some`. Placeholders: `half(x)` is
`Some(x / 2)` for even `x: u32` and `None` for odd `x`; `y: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x % 2 == 0);` | ✗ unknown |
| probe `assert(x % 2 == 0 && h == x / 2);` | ✓ known |
| probe `let k = half(y).unwrap();` | ✗ precondition `let k = half(y).unwrap();` |
| off R1 `half(y)?;` | ✗ postcondition `r is Some <==> (x % 2 == 0 && y % 2 == 0),` · ✘ `old(y) % 2 == 0` |
| probe `half(1)?;` | ✗ postcondition `half(1)?;` · ✘ `r is Some` |

The first probe sits above `let h = half(x)?;`, the second below it: the `?` line is what makes
`x` even known. The last probe always returns `None` at its own line, and Verus points at that
line as the exit where the postcondition fails.

### Checked arithmetic

**R2 · `a.checked_mul(b)` and `a.checked_add(b)`** change the **context**: the result is `Some`
exactly when the `int` result `a * b` (or `a + b`) is at most the type's `MAX`, and then its payload
is that `int` result. These are std methods whose specs come from vstd; E047 introduced them. A plain
exec `a * b` instead adds an overflow goal that nothing proves for arbitrary `a`, `b`. Placeholders:
`a b: u32`, `p = a.checked_mul(b)`, `q = a.checked_add(b)`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = a * b;` | ✗ overflow `let bad: u32 = a * b;` · ✘ `a * b < 4294967296` |
| probe `assert(p is Some <==> a * b <= u32::MAX);` | ✓ known |
| probe `assert(p is Some ==> p->0 == a * b);` | ✓ known |
| probe `assert(q is None <==> a + b > u32::MAX);` | ✓ known |

### Worked combinations

**W1 · R1 + R2:** halve `x`, then add `y` without overflow: `let h = half(x)?;` takes the payload
(R1), and `h.checked_add(y)` is the last expression. It is already an `Option<u32>`, so it is
returned as it is, with no `?` and no `Some` (R2). Returning `Some(h + y)` instead brings back the
overflow goal.

| Experiment | Verifier |
|---|---|
| probe `return Some(h + y);` | ✗ overflow `return Some(h + y);` · ✘ `h + y < 4294967296` |

The exercise is W1's shape with two `?` lines in front of the checked sum.

## Traps

- **The checker does not force `?`.** `match` is banned here, but nested `if let`s on the two
  `checked_mul` results also verify, and so does `a.checked_mul(b)?.checked_add(c.checked_mul(d)?)` on one line.
  The point is the `?` form: write it with two `let … = …?;` lines (R1).
- **`?` gives the value, not the Option.** After `let x = a.checked_mul(b)?;`, `x` is a `u64`.
  Ending with a plain `u64` is a type error ("expected `Option<u64>`, found `u64`"): wrap it in
  `Some(…)` or end with an Option.
- **The last step needs no `?`.** `x.checked_add(y)` is already the right `Option<u64>`.
  `Some(x.checked_add(y)?)` also verifies, but it says the same thing twice.
- **`Some(x + y)` overflows** (R2, W1): the plain `+` adds an overflow goal that the two products
  being in range do not discharge.
- **`.unwrap()` is not `?`** (R1): it needs a proof that the Option is `Some`, so it fails with
  "precondition not satisfied" where `?` would simply return `None`.
- **Every `?` is a return point** (R1). The `ensures` must hold for `None` at each one; here the
  `checked_mul` spec (R2) makes it hold by itself.
- **`?` works only in a fn that returns an `Option` (or `Result`)**: elsewhere Rust rejects it
  before Verus runs.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take the value of an Option, or return None from here | `let v = e?;` | R1 |
| return None from here if `e` is None (value unused) | `e?;` | R1 |
| what is known after `let v = e?;` | `e is Some`, `v == e->0` | R1 |
| a product that may not fit, as an Option | `a.checked_mul(b)` (Some iff `a * b <= MAX`) | R2 |
| a sum that may not fit, as an Option | `a.checked_add(b)` (Some iff `a + b <= MAX`) | R2 |
| end a fn with a step that is already an Option | the Option itself: no `?`, no `Some` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
