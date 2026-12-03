# E047 · Checked area: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, arithmetic in spec code on
`int`, `assert(F) by (nonlinear_arith) requires …;` (E016). E020 (*Checked double subtraction*):
`Option` with `Some`/`None`, `r is Some`, `r->0` (the value inside a `Some`), `match`.
**New here:** the vstd specs of the std methods `checked_mul` and `checked_add`, and chaining two
of them with a `match`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E047` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on an exec `x * y` or `x + y`) | nothing rules out the result leaving the type's range | the checked form, `x.checked_mul(y)` / `x.checked_add(y)` (R1) |
| postcondition not satisfied (`failed this postcondition` under `r is Some <==> …`) | some path returns `None` where the value fits, or `Some` where it does not | return the checked call's own result in the `Some` arm (R1) |
| postcondition not satisfied, at the `None` arm of a chain | the arm knows the first step overflowed, but not that the final value does | a fact linking the two; nonlinear when the multiplication comes second (W1) |

In the ✔/✘ tree, `old(w)` is the parameter `w` as it was passed in, and `r.0` is `r->0`. Verus
writes `u64::MAX` as `18446744073709551615` and `u32::MAX` as `4294967295`.

---

## Part 1 · `area_plus`

Statement: for `w, h, m: u64`, return `Some(w * h + m)` when the integer `w * h + m` is at most
`u64::MAX` (`2^64 - 1`), and `None` otherwise.

### Checked arithmetic

**R1 · `x.checked_mul(y)`** changes the **context**. vstd gives the std method a spec: its result
`r` satisfies `r is Some <==> x * y <= u32::MAX` and `r is Some ==> r->0 == x * y`, where `x * y`
is the integer product (spec code never overflows). So a `Some(c)` branch knows `c == x * y`, and
a `None` branch knows the product does not fit. `checked_add` and `checked_sub` have the same
shape, and the same holds for `u64` and `u128`. For signed types the condition has two sides:
`i64::MIN <= x * y <= i64::MAX`. Placeholders: `price, qty: u32`, the result `r: u32` (the cost,
or `u32::MAX` when it does not fit).

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = price * qty;` | ✗ overflow `let bad: u32 = price * qty;` · ✘ `price * qty < 4294967296` |
| off R1 `if let Some(c) = price.checked_mul(qty) { return c; }` | ✗ postcondition `price * qty <= u32::MAX ==> r == price * qty,` · ✘ `r == old(price) * old(qty)` |
| probe `assert(price * qty > u32::MAX);` | ✓ known |

The last probe sits after the step: execution only gets there when `checked_mul` returned `None`,
so the verifier knows the product does not fit.

### Worked combinations

**W1 · R1 twice, chained with a `match`:** `(a + b) * k` with the addition first. The `Some(s)` arm
returns `s.checked_mul(k)`, whose spec is already the answer. The `None` arm returns `None`, so it
must show that the **final** value does not fit. It knows `a + b > u32::MAX` (R1), but
`(a + b) * k > u32::MAX` is nonlinear, and holds only with `k >= 1` (with `k == 0` the final value
`0` fits while the sum does not). Placeholders: `a, b, k: u32` with `requires k >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(a + b > u32::MAX);` | ✓ known |
| off W1 `assert((a + b) * k > u32::MAX) by (nonlinear_arith) requires a + b > u32::MAX, k >= 1;` | ✗ postcondition `r is Some <==> (a + b) * k <= u32::MAX,` · ✘ `r is Some == ((old(a) + old(b)) * old(k) <= 4294967295)` |

The exercise is the other order: the multiplication first, then adding `m >= 0`. From
`w * h > u64::MAX` the fact `w * h + m > u64::MAX` is linear (the verifier treats `w * h` as one
unknown), so its `None` arm needs no assert.

## Traps

- **Exec `w * h` and `a + m` can overflow**, and the checker asks for proof that they don't. The
  checked forms never overflow: they return `None` instead (R1).
- **Do not unwrap and re-add.** `Some(a + m)` in the `Some` arm brings the overflow check back;
  `a.checked_add(m)` is already the whole answer for that arm.
- **A chain's `None` arm must show the final value does not fit** (W1). Multiplication first, then
  an addition of something `>= 0`: free. Addition first, then a multiplication: a nonlinear assert
  and a factor `>= 1`.
- **Other routes also verify, and the checker cannot rule them out.** Widening to `u128` (E046)
  with a `by (nonlinear_arith)` bound on the product, or a division test `w <= u64::MAX / h`, also
  prove `area_plus`, with more lines and a nonlinear assert each. The lesson is the checked forms.
- **Not every std integer method has a usable spec at this Verus version.** `i64::rem_euclid` is
  not supported (Verus rejects the call); `checked_rem_euclid` is, with
  `r is Some ==> r->0 == a % b`. `checked_next_multiple_of(b)` only gives bounds
  (`r->0 >= a`, `r->0 < a + b`), not `r->0 % b == 0`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x * y`, or `None` if it overflows | `x.checked_mul(y)` | R1 |
| `x + y`, or `None` if it overflows | `x.checked_add(y)` | R1 |
| `x - y`, or `None` if it goes below 0 | `x.checked_sub(y)` | R1 |
| what a `Some(c)` arm knows | `c == x * y` (the int product) | R1 |
| what a `None` arm knows | `x * y > u32::MAX` (unsigned) or outside `i64::MIN ..= i64::MAX` (signed) | R1 |
| two checked steps in a row | `match a.checked_add(b) { Some(s) => s.checked_mul(k), None => … }` | W1 |
| `None` arm when the multiplication is second | `assert((a + b) * k > u32::MAX) by (nonlinear_arith) requires a + b > u32::MAX, k >= 1;` | W1 |
| Euclidean remainder on `i64` | `a.checked_rem_euclid(b)` (`rem_euclid` is unsupported) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
