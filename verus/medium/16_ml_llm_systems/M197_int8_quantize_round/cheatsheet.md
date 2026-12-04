# M197 · Symmetric int8 quantization: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_tiles` and `w2_cap_one`/`w2_cap_all`. Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, loop isolation, `i32`/`i8`, `Vec` and its view `v@`, `push`, `spec fn`, `proof { … }`
blocks in exec code, `if`/`else`. A `Vec` built by `push` with the invariant "every entry pushed so
far is right". That for a divisor `d >= 1` the verifier knows `0 <= x % d < d` by itself.
**New here:** exec signed `/` (truncates toward zero) against spec `/` (floor), `-x` overflow at
`i32::MIN`, the floor sandwich from `lemma_fundamental_div_mod`, `assert(A0 ==> B) by
(nonlinear_arith) requires A;` (a nonlinear implication proved from `A` alone), clamping before a
narrowing cast, `(-c) * s == -(c * s)`.

**Domain words.** *Quantization* stores a tensor of numbers in fewer bits. *Symmetric int8*
quantization keeps one *scale* `s` per tensor and stores a value `x` as an 8-bit integer `q` with
`q * s ≈ x` (*dequantization* reads back `q * s`). The scale is usually chosen as the largest
magnitude in the tensor over 127 (*absmax*, as in LLM.int8()). `q` is `x / s` rounded to the
nearest integer and *saturated* (clamped) to `[-127, 127]`. The range is symmetric: `-128`, which
int8 could hold, is never produced, so `-q` is always an int8 and positive and negative values are
treated alike. Here `x` and `s` are integers (fixed point: a real value `v` is stored as `x = v * 2^k`),
so the spec states "nearest" as an error bound, `-s <= 2 * (x - q * s) <= s`, with no rounding function
and no floats.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M197` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call (R3), nonlinear assert (R4, R6) or clamp (R5) that supplies the missing fact |
| possible arithmetic underflow/overflow, tree `0 - d < 2147483648` | `-d` on `i32` may overflow (at `d == i32::MIN`) | a lower bound on `d` in `requires` (R1) |
| requires not satisfied, on an `assert … by (nonlinear_arith) requires A` | one of the assert's own `requires` `A` is not known at that point | supply it first: usually the lemma call (R3) |
| precondition not satisfied, pointing at a call `f(v[i])` inside a loop | `f`'s `requires` is not known there; inside the loop the function's `requires` are forgotten | restate them in the loop invariant (W2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast `m as i8` of a value not known to fit; not an error by itself, but the cast's value is then unknown | clamp before the cast (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(x)` is the parameter `x`, `0 - 127` is `-127` |
| note: automatically chose triggers for this expression | information about a `forall`, not an error; `./check` hides it, `./check -v` shows it | nothing |

---

## Part 1 · `quantize_one`

Statement: for a scale `1 <= s <= 2^15` and a value `|x| <= 2^24`, return `q: i8` with
`quantizes(x, s, q)`: `-127 <= q <= 127`; for `-127 * s <= x <= 127 * s` the error `x - q * s` is
at most half a step, `-s <= 2 * (x - q * s) <= s`; above `127 * s` the answer is `127`, below
`-127 * s` it is `-127`. A tie (an error of exactly half a step, `2 * (x - q * s) == ±s`) may round
either way; for odd `s` there are no ties.

### Magnitude first

**R1 · unary `-d` on `i32`** changes the **goal list**: it adds an overflow goal that fails only at
`i32::MIN = -2^31`, whose negation `2^31` is one above `i32::MAX`. A lower bound on `d` in `requires`
closes it, and then the sign split `if d < 0 { -d } else { d }` is `|d|` with no overflow. In the
exercise `x >= -2^24` is that bound. Placeholders: a signed offset `d` from a mark.

| Experiment | Verifier |
|---|---|
| off R1 `-1_000_000 <= d,` | ✗ overflow `if d < 0 { -d } else { d }` · ✘ `0 - d < 2147483648` |

### Exec division is not spec division

**R2 · exec `/` on `i32`** changes the **goal**: exec `n / w` truncates toward zero (exec `-7 / 2` is
`-3`), while `/` in spec code is floor division (spec `-7 / 2` is `-4`). They agree when `n >= 0` and
`w >= 1`, so there `ensures k == n / w` holds for the exec `n / w`, and every fact about spec `/`
applies to it. Divide the magnitude, never the signed value. Placeholders: `n w: i32`.

| Experiment | Verifier |
|---|---|
| off R2 `0 <= n,` | ✗ postcondition `k == n / w,` |
| probe `assert(-7 / 2 == -4);` | ✓ known |

The probe is spec code: floor division. The exec division by a variable on a negative `n` gives
a different number, so without `0 <= n` the postcondition is not provable (and is false for
`n = -7, w = 2`).

### The floor sandwich

**R3 · `lemma_fundamental_div_mod(n, w)`** (from `vstd::arithmetic::div_mod`) changes the
**context**: afterwards `n == w * (n / w) + n % w` is known. With `0 <= n % w < w`, which is known
by itself, that is the sandwich `w * k <= n < w * k + w` for `k = n / w`, and from it the rest is
linear arithmetic. By a literal divisor (`w / 2`, `s / 2`) the link `w == 2 * (w / 2) + w % 2` is
known with no call. In exec code call the lemma inside `proof { … }` with `as int` arguments, on the
exact dividend the code divides. Placeholders: `n w: i32`, `n >= 0`, `w >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(n == w * (n / w) + n % w);` | ✗ unknown |
| probe `assert(0 <= n % w && n % w < w);` | ✓ known |
| probe `assert(w == 2 * (w / 2) + w % 2);` | ✓ known |
| off R3 `lemma_fundamental_div_mod(n as int, w as int);` | ✗ postcondition `w * k <= n,` · ✗ postcondition `n < w * k + w,` · ✘ `old(w) * k <= old(n)` · ✘ `old(n) < old(w) * k + old(w)` |

### Dividing an inequality by a variable

**R4 · `assert(A0 ==> B) by (nonlinear_arith) requires A;`** changes the **goal**: inside, `A0` is
assumed together with `A`, so a case condition goes on the left of `==>`, and afterwards the
implication is known for the rest of the function. Going from `w * k <= n < 10 * w` to `k < 10`
divides by the variable `w`, which is nonlinear. The function's `requires`, earlier asserts and the
branch condition are **not** visible inside: put in `A` what `B` needs. `A0`, `B` and `A` may mix
`int` terms with exec variables (`m: i32`): inside, each counts as a plain number, known to lie in
its type's range. Placeholders: `k w n: int`, `w >= 1`, `w * k <= n`.

| Experiment | Verifier |
|---|---|
| probe `assert(n < 10 * w ==> k < 10);` | ✗ unknown |
| probe `assert(n < 10 * w ==> k < 10) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(n < 10 * w ==> k < 10) by (nonlinear_arith) requires w >= 1, w * k <= n;` | ✗ postcondition `n < 10 * w ==> k < 10,` |

The second probe fails because `nonlinear_arith` does not see the function's `requires`.

### Worked combination

**W1 · R2 + R3 + R4:** the number of tiles of width `w` that cover a wall of length `len` is a
ceiling, `n = (len + w - 1) / w`: an offset added before a floor division decides which quotients
go up (here every one with a nonzero remainder). R2: `len + w - 1 >= 0`, so exec `/` is floor. R3 on
the dividend `len + w - 1` gives the two linear postconditions `len <= w * n < len + w`. R4: one
implication assert gives `len <= 50 * w ==> n <= 50`, with the lower half of the sandwich in its
`requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(len <= 50 * w ==> n <= 50);` | ✗ unknown |
| off W1 `assert(len <= 50 * w ==> n <= 50) by (nonlinear_arith) requires w * n <= len + w - 1, w >= 1;` | ✗ postcondition `len <= 50 * w ==> n <= 50,` · ✘ `n <= 50` |

Deleting W1's lemma call (not a marked step) gives "requires not satisfied" on the assert (its
`w * n <= len + w - 1` is no longer known) and "postcondition not satisfied" on `w * n < len + w`.

`quantize_one` rounds to the **nearest** integer, not up: the same shape with a different offset,
which you work out from the remainder rule in its SKELETON, step 2. Then two R4 asserts, one per
clamp case (`a <= 127 * s` and `a > 127 * s`). The in-range error bound needs no assert of its own:
with R3 on the dividend, `s == 2 * (s / 2) + s % 2`, and the in-range R4 assert (so the clamp leaves
`m` alone) it is linear.

### Clamp, then cast

**R5 · `m as i8` after a clamp** changes the **context**: a narrowing cast equals `m` only where `m`
is known to fit in `-128..=127`. Elsewhere its value is unknown (not `m % 256`), and Verus adds
"note: recommendation not met: value may be out of range of the target type". After the clamp the
cast is exact. In the exercise the clamp is at `127`, never `128`. Placeholders: `m: i32`, `m >= 0`,
a shelf that holds at most 100.

| Experiment | Verifier |
|---|---|
| off R5 `if m > 100 { return 100; }` | ✗ postcondition `r <= 100,` · ✘ `r <= 100` |
| probe `assert(m as i8 == m);` | ✓ known |

### Putting the sign back

**R6 · `assert((-c) * w == -(c * w)) by (nonlinear_arith);`** changes the **context**: the solver
does not move a minus sign out of a product by itself. After the assert, facts about `c * w` carry
over to `(-c) * w` by linear arithmetic. It needs no `requires`. In the exercise, the error bound
proved for the magnitude `a` and `c` becomes the one for `x = -a` and `q = -c`. Placeholders:
`c w n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((-c) * w == -(c * w));` | ✗ unknown |
| off R6 `assert((-c) * w == -(c * w)) by (nonlinear_arith);` | ✗ postcondition `-n == (-c) * w - 3,` |

## Part 2 · `quantize`

Statement: one scale `s` for the whole tensor; return `q` with `q.len() == x.len()` and
`quantizes(x[i], s, q[i])` for every index `i`.

### Worked combination

**W2 · R1 + R5 + a push loop:** `w2_cap_one(d)` caps the size of one stock change at 100;
`w2_cap_all` applies it to every entry of a `Vec`. The helper's `requires` (`-1_000_000 <= d`) is a
goal at each call, and inside the loop the function's `requires` are not known (loop isolation),
so the loop restates the `forall` over `v`. The helper's `ensures` at `v[i]` is what keeps the
invariant "every entry pushed so far is right", together with `out.len() == i` (where the next
push lands).

| Experiment | Verifier |
|---|---|
| off W2 `forall\|i: int\| 0 <= i < v.len() ==> -1_000_000 <= v[i],` | ✗ precondition `let r = w2_cap_one(v[i]);` |
| off W2 `forall\|k: int\| 0 <= k < i ==> 0 <= out[k] && out[k] <= 100,` | ✗ postcondition `forall\|i: int\| 0 <= i < v.len() ==> 0 <= out[i] && out[i] <= 100,` · ✘ `0 <= out.view().index(i)` · ✘ `out.view().index(i) <= 100` |

`quantize` is W2 with `quantize_one` as the helper. Its call needs two kinds of `requires`, the
bounds on `s` and the bound on `x[i]`, so the loop restates both.

## Traps

- **Exec `/` on a negative `i32` truncates toward zero** (R2). `(x + offset) / s` on the signed `x`
  rounds negative values the wrong way, and no proof can fix it: `x = -11, s = 4` gives exec
  `-9 / 4 == -2`, while the nearest multiple is `-12 = -3 * 4`. Divide `a = |x|`, then negate.
- **`-x` overflows only at `i32::MIN`** (R1). The `requires` `x >= -2^24` is what makes the sign
  split safe.
- **`-128` must never appear.** Clamp at `127` and negate: `-c` is then in `[-127, 0]`.
- **Cast after the clamp** (R5). Before it, `m` can be as large as `2^24` (for `s = 1`), and
  `m as i8` is then a value the verifier knows nothing about.
- **The lemma goes on the exact dividend** (R3): `(a + offset) as int`, not `a`. On `a` it says
  nothing about `m`.
- **`nonlinear_arith` sees only its own `requires`** (R4). The function's `requires` and the facts
  from the lemma call are invisible inside: restate what the inequality needs.
- **A case goes on the left of `==>`** (R4). The two clamp facts hold in different cases, so each
  is an implication; asserting `m <= 127` outright is false when `a` is large.
- **The minus sign does not leave a product by itself** (R6): the negative branch needs
  `(-c) * s == -(c * s)`.
- **Inside the loop, restate the `requires`** that the call to `quantize_one` needs (W2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `\|x\|` of an `i32` without overflow | `requires` a lower bound, then `if x < 0 { -x } else { x }` | R1 |
| exec `/` that equals spec floor `/` | divide a value known `>= 0` by one known `>= 1` | R2 |
| `n == w * (n / w) + n % w` for a variable `w` | `proof { lemma_fundamental_div_mod(n as int, w as int); }` | R3 |
| floor sandwich | after R3: `w * (n / w) <= n < w * (n / w) + w` (linear) | R3 |
| `w == 2 * (w / 2) + w % 2` | nothing: `/` and `%` by a literal are known | R3 |
| divide an inequality by a variable, in one case | `assert(A0 ==> B) by (nonlinear_arith) requires A1, A2;` | R4 |
| ceiling of `n / w` | `(n + w - 1) / w`, then R3 on `n + w - 1` | W1 |
| narrow to `i8` | clamp to the range, then `m as i8` | R5 |
| move a minus out of a product | `assert((-c) * w == -(c * w)) by (nonlinear_arith);` | R6 |
| call a helper on every entry | restate its `requires` in the loop invariant; push its result | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
