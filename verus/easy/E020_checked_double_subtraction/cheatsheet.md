# E020 · Checked double subtraction: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` as an expression and early
`return`, `u32`/`u64`, arithmetic in spec code on `int`. E005 (*Saturating add*): the overflow and
underflow goals of exec `+` and `-`, and moving a sum to the other side of a test.
**New here:** `&&` as a guard for the arithmetic on its right, `Option<T>` with `Some`/`None`, the
spec forms `r is Some`, `r is None` and `r->0`, and `match` on an `Option`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E020` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on an exec `x - y`), tree `0 <= x - y ✘` | nothing known at that point rules out `y > x` | a test `y <= x` in front of it, joined with `&&` (R1) or an enclosing `if` |
| possible arithmetic underflow/overflow (on an exec `b + c`), tree `b + c < 18446744073709551616 ✘` | the exec sum may pass `u64::MAX` | do not form the sum: compare with guarded subtractions (R1) |
| postcondition not satisfied (`failed this postcondition` under `r is Some <==> …` or `r is None <==> …`) | some return picks the wrong variant | return `Some` exactly on the path where the condition holds (R2) |
| postcondition not satisfied under `r is Some ==> r->0 == …` | a `Some` carries the wrong value | fix the value inside the `Some` |

In the ✔/✘ tree, `old(x)` is the parameter `x` as it was passed in, and `r.0` is `r->0`. Verus
writes `u32::MAX + 1` as `4294967296` and `u64::MAX + 1` as `18446744073709551616`.

---

## Part 1 · `checked_sub2`

Statement: for `a, b, c: u64`, return `Some(a - b - c)` when that integer is at least `0`, and
`None` when it would be negative (when `a < b + c`).

### A test that guards the arithmetic after it

**R1 · `A && B` in exec code** changes the **context** of `B`: `B` is evaluated only when `A` is
true (short-circuit evaluation, as in Rust), so the overflow and underflow goals of `B` are proved
knowing `A`. A test on the left of `&&` can make a subtraction on its right safe. In spec code
(`ensures`, `assert`) `x - y` is an `int` and may be negative; in exec code on `u32` it must not go
below `0`. Placeholders: `x, y: u32`, the result `r: bool` ("`x` is at least `y`, and an even
distance from it").

| Experiment | Verifier |
|---|---|
| probe `assert(x - y >= 0);` | ✗ unknown |
| probe `let bad: u32 = x - y;` | ✗ overflow `let bad: u32 = x - y;` · ✘ `0 <= x - y` |
| off R1 `y <= x &&` | ✗ overflow `(x - y) % 2 == 0` · ✘ `0 <= x - y` |

The first probe fails because spec `x - y` is an integer that is negative when `y > x`. With the
step commented out, the body is the bare `(x - y) % 2 == 0`, and its subtraction has nothing to
stand on. The order matters: `(x - y) % 2 == 0 && y <= x` fails the same way.

### Building an Option

**R2 · `Some(v)`, `None`, `r is Some`, `r->0`** change the **goal list** when an `ensures` uses
them. `Some(v)` and `None` build an `Option<T>` as in Rust. In spec code `r is Some` and `r is None`
test which variant `r` is, and `r->0` is the value inside a `Some` (its field `0`). Every return
must then pick the right variant, and a `Some` must carry the right value. `r->0` of a `None` means
nothing, so it is written only under `r is Some ==>`. Placeholders: `x: u32`, the result
`r: Option<u32>` (half of `x` when `x` is even).

| Experiment | Verifier |
|---|---|
| off R2 `if x % 2 == 0 { return Some(x / 2); }` | ✗ postcondition `r is Some <==> x % 2 == 0,` · ✘ `r is Some == (old(x) % 2 == 0)` |
| probe `assert(x % 2 == 1);` | ✓ known |

With the step commented out, the function always returns `None`, which is wrong for even `x`. The
probe sits after the step: execution only gets there when `x` is odd.

### Reading an Option back

**R3 · `match o { Some(v) => …, None => … }`** changes the **context** of each arm: the `Some(v)`
arm knows `o is Some` and `v == o->0`, the `None` arm knows `o is None`. A fact about `o->0` stated
under `o is Some ==>` (a `requires` here) is then usable for `v`. `checked_sub2` only builds an
`Option`, but E047 and E048 read them back this way. Placeholders: `o: Option<u32>` (an optional
score), the result `r: u32` (one more than the score, or `0`).

| Experiment | Verifier |
|---|---|
| off R3 `o is Some ==> o->0 < 1000,` | ✗ overflow `v + 1` · ✘ `v + 1 < 4294967296` |
| probe `assert(o is Some && v == o->0);` | ✓ known |

Without the `requires`, nothing bounds the score, so `v + 1` may overflow. The probe, in the
`Some(v)` arm, shows what the arm knows.

## Traps

- **In exec code, `b + c` can itself overflow.** In the `ensures`, `b + c` is an `int`, so
  `a < b + c` is a real condition there; the same text in exec code is a `u64` sum with an overflow
  goal. Compare with subtractions instead (E005's move), each guarded by the test before it (R1).
- **A guard must come first.** `a - b >= c && a >= b` fails: the left side is evaluated (and
  checked) first.
- **`r->0` only under `r is Some`.** The value of `r->0` for a `None` is unspecified, so a clause
  like `r->0 == …` without `r is Some ==>` cannot be proved for the `None` path.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec `x - y` only when it is safe | `y <= x && (x - y) …` | R1 |
| compare `a` with `b + c` in exec code | subtract in steps, each guarded by `&&`; never form `b + c` | R1 |
| return a value, or nothing | `Some(v)` / `None` | R2 |
| in a spec: which variant | `r is Some`, `r is None` | R2 |
| in a spec: the value inside a `Some` | `r is Some ==> r->0 == …` | R2 |
| use the value inside an `Option` | `match o { Some(v) => …, None => … }` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
