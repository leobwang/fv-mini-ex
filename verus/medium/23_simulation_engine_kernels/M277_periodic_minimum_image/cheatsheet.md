# M277 · Periodic box: wrap and minimum image: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or functions **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `i32`/`i64`, `spec fn`, `proof fn`, arithmetic
in spec code on `int`, `if` in exec and proof code, reading `forall` and `exists`. From E030: the division
lemma (`lemma_fundamental_div_mod`). From M022: exec division on signed types truncates toward zero, while
the spec's rounds down. From M019 and M021: `assert … by (nonlinear_arith) requires …`. From M003:
`assert forall … by { … }`. From E014 and E151: a witness for an `exists` goal. R2 and R4–R7 review these on
the guide's own objects. **New here:** what Verus knows about exec `%` for each sign of `x` (R1);
`lemma_fundamental_div_mod_converse_mod`, the remainder half of the converse that M026 uses for quotients
(R3); a quotient, and so a witness, that has one value per case (W1, and in the exercise `k0`); and proving
that one image is the nearest among all of them, for every integer `k`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M277` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | `r == … % …`: the converse lemma (R3). `exists`: a witness (R6). `forall`: an `assert forall` (R7) |
| precondition not satisfied | a `requires` of the called lemma is not known at the call; the tree marks which one with `✘` | for the converse lemma: a wrong quotient, or a product that is not multiplied out (R3, R4) |
| assertion failed | the asserted fact is not known there. On an `assert forall` it means that the block does not prove the body | the missing product fact (R4, R5) |
| requires not satisfied | a fact listed after `by (nonlinear_arith) requires` is not known at that point | prove it first, or list the fact you do know (R5) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave the range of its type | here: add `l` only to a negative remainder (Traps) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `old(x)` for a parameter `x`, and `tmp%` for a value without a name. A chain
`0 <= r < l` is split into its two halves, `tmp%% <= tmp%%` and `tmp%% < tmp%%`, in that order.

---

## Part 1 · `wrap`

Statement: `x` is a position on an axis that repeats with period `l`. `wrap(x, l)` is the image of `x`
in the box: `0 <= r < l` and `r == x % l`, where `%` is the spec's. For `l > 0` the spec's `%` is the
remainder of the division that rounds down ("Euclidean"), so it is never negative: `-3 % 10 == 7`.
There is no bound on `x` or `l` other than the range of `i64`. M022 (Euclidean division for `i64`) computes
the same remainder, together with the quotient, from `u64` magnitudes; here exec `%` does the work, and the
proof only names the quotient.

### Two different `%`

**R1 · exec `x % d` on a signed type** changes the **context** by what the machine computes: a remainder
with the sign of `x` ("truncating"), so `-7 % 5` is `-2` in exec code and `3` in spec code. For `x > 0`
the two agree, and Verus knows it. For `x < 0` it knows the exec result as `-((-x) % d)`, with the spec's
`%` of the positive number `-x`. For `x == 0` both are 0, but Verus sees that only when `x == 0` is
singled out. Placeholders: `x: i32`, a divisor `d: i32` with `d > 0`, `m` the exec `x % d`.

| Experiment | Verifier |
|---|---|
| off R1 `x > 0,` | ✗ postcondition `m == x as int % d as int` |
| probe `assert(-d < m < d);` | ✓ known |
| probe `assert(x < 0 ==> m == -((-x) % (d as int)));` | ✓ known |
| probe `assert(x >= 0 ==> m == x as int % d as int);` | ✗ unknown |
| probe `assert(x == 0 ==> m == x as int % d as int);` | ✓ known |

### Quotient and remainder

**R2 · `lemma_fundamental_div_mod(x, d);`** changes the **context**: afterwards
`x == d * (x / d) + x % d` is known. For a variable divisor Verus knows by itself only that
`0 <= x % d < d`, not how quotient and remainder add up to `x`. The arguments are `int`s, any sign of `x`
is allowed, and `/` is the spec's, which rounds down. Placeholders: `x: int`, `d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= x % d < d);` | ✓ known |
| off R2 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `d * (x / d) <= x` |

**R3 · `lemma_fundamental_div_mod_converse_mod(x, d, q, r);`** changes the **context** in the other
direction: you name a quotient `q` and a remainder `r`, and afterwards `r == x % d` is known. Its
`requires` become goals: `0 <= r < d` and `x == q * d + r` (note the order `q * d`). Only one `r` in the
range `0 .. d` fits, which is why this is enough. Placeholders: ints `x`, `d`, `q`, `r`.

| Experiment | Verifier |
|---|---|
| probe `lemma_fundamental_div_mod_converse_mod(x, d, q, r - d);` | ✗ precondition `lemma_fundamental_div_mod_converse_mod(x, d, q, r - d);` |
| off R3 `lemma_fundamental_div_mod_converse_mod(x, d, q, r);` | ✗ postcondition `x % d == r` |

### Multiplying out

**R4 · `assert((a + b) * d == a * d + b * d) by (nonlinear_arith);`** changes the **context**. For the
verifier a product of two unknowns is one opaque number. It knows `a * d == d * a` (the first probe;
inside `%`, or with a quotient as a factor, the swap can need `lemma_mul_is_commutative`, M229), but it
does not multiply out a sum or move a minus sign out of a product. After the step the rest is linear in
`a * d` and `b * d`, which it handles alone. Placeholders: ints `a`, `b`, `d`, and `t == a * d`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * d == d * a);` | ✓ known |
| off R4 `assert((a + b) * d == a * d + b * d) by (nonlinear_arith);` | ✗ postcondition `t + b * d == (a + b) * d` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** the slot before `x` in a ring of `d` slots: `(x - 1) % d`, for `x > 0`. The
exec remainder `m` is the spec's (R1), and `x == d * q + m` (R2). When `m` is 0, the slot before is the
last one of the previous lap: remainder `d - 1`, quotient `q - 1`. So the quotient `k` handed to the
converse lemma (R3) depends on the case, and the changed one must be multiplied out (R4).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(x as int, d as int);` | ✗ precondition `lemma_fundamental_div_mod_converse_mod(x - 1, d as int, k, r as int);` · ✘ `== k * d + r` |
| off W1 `assert((q - 1) * d == q * d - d) by (nonlinear_arith);` | ✗ precondition `lemma_fundamental_div_mod_converse_mod(x - 1, d as int, k, r as int);` · ✘ `== k * d + r` |
| probe `assert(x - 1 == q * d + r);` | ✗ unknown |
| probe `assert(x - 1 == k * d + r);` | ✓ known |
| off W1 `lemma_fundamental_div_mod_converse_mod(x - 1, d as int, k, r as int);` | ✗ postcondition `r == (x - 1) % (d as int)` |

In the exercise it is `x` that is not positive, so the lemma of R2 is applied to another number than `x`.

---

## Part 2 · `min_image`

Statement: `dx` is the difference of two positions. Its images are `image(dx, l, k) == dx + k * l`, one
for every integer `k`. The result `d` lies in `-(l / 2) < d <= l / 2`, is one of the images (`exists`), and
no image is nearer to 0 (`forall`; `abs(x)` is the distance of `x` from 0). `l` is even, so `l / 2` is exact.

The guide's object for quantifiers is a timetable: bus number `k` leaves at minute
`leaves(first, gap, k) == first + k * gap`, for every integer `k`.

### Product inequalities

**R5 · `assert(F) by (nonlinear_arith) requires A;`** changes the **context**: `F` is known afterwards.
Verus does not multiply an inequality by a number on its own. A separate solver mode does, but it proves
`F` from `A` alone, so every bound that `F` needs is listed there, and each one is a **goal** first.
Placeholders: `F` is `n * p >= p`, with ints `n >= 1` and `p >= 0`. In `r5_named_sum`, `F` multiplies out
`n * d`, where `n` is a name for `a + b`.

| Experiment | Verifier |
|---|---|
| probe `assert(n * p >= p);` | ✗ unknown |
| probe `assert(n * p >= p) by (nonlinear_arith) requires p >= 0;` | ✗ unknown |
| off R5 `assert(n * p >= p) by (nonlinear_arith) requires n >= 1, p >= 0;` | ✗ postcondition `n * p >= p` |
| probe `assert(n * d == a * d + b * d) by (nonlinear_arith);` | ✗ unknown |
| off R5 `assert(n * d == a * d + b * d) by (nonlinear_arith) requires n == a + b;` | ✗ postcondition `n * d == a * d + b * d` |

The second probe fails although the function's `requires` has `n >= 1`: it is not listed after `requires`.
The third fails for the same reason: without `n == a + b`, `n` could be any number. A name from a `let` in a
proof is no different: list what it stands for, or write `(a + b) * d` in place of `n * d`, as R4 does.

### A witness

**R6 · an assert about the term at your witness** changes the **context** for a goal
`exists|k: int| t == #[trigger] leaves(first, gap, k)`. The verifier does not search for a `k`. It tries
only those `w` for which a term `leaves(first, gap, w)` already appears (`#[trigger]` marks the term it
looks for). `assert(t == leaves(first, gap, w));` makes the term appear and proves the fact for it.
Placeholders: `t == first + 3 * gap`, so the witness is 3.

| Experiment | Verifier |
|---|---|
| off R6 `assert(t == leaves(first, gap, 3));` | ✗ postcondition `exists\|k: int\| t == #[trigger] leaves(first, gap, k)` |

### Every k

**R7 · `assert forall|k: int| A(k) implies B(k) by { … }`** changes the **goal**: inside the block `k` is
one arbitrary int, `A(k)` is known, and `B(k)` is the goal. The block can hold steps about this `k`, and an
`if` can split on it, with one step per case. Afterwards the whole `forall` is known. With no condition,
write `assert forall|k: int| B(k) by { … }`. Placeholders: `A(k)` is `k != 0`, `B(k)` says that bus `k`
does not leave at minute `first`; `gap >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(k * gap != 0);` | ✗ unknown |
| off R7 `assert(k * gap >= gap) by (nonlinear_arith) requires k >= 1, gap >= 1;` | ✗ assertion `assert forall\|k: int\| k != 0 implies #[trigger] leaves(first, gap, k) != first by {` |
| probe `assert(k <= -1);` | ✓ known |
| off R7 `assert(k * gap <= -gap) by (nonlinear_arith) requires k <= -1, gap >= 1;` | ✗ assertion `assert forall\|k: int\| k != 0 implies #[trigger] leaves(first, gap, k) != first by {` |

### Worked combination

**W2 · R1 + R2 + R6:** the last bus that has left by minute `now`, for `now > first`. It leaves at
`r = now - (now - first) % gap`. The witness is not a constant but is computed from the inputs: the
quotient `q = (now - first) / gap`. The lemma relates `gap * q`, `now` and `r`, and then the verifier sees
that `r` is `leaves(first, gap, q)`. Placeholders: `i32` minutes `first`, `now` and `gap > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| r == #[trigger] leaves(first as int, gap as int, k));` | ✗ unknown |
| off W2 `lemma_fundamental_div_mod(now - first, gap as int);` | ✗ assertion `assert(r == leaves(first as int, gap as int, q));` |
| off W2 `assert(r == leaves(first as int, gap as int, q));` | ✗ postcondition `exists\|k: int\| r == #[trigger] leaves(first as int, gap as int, k)` |

In the exercise the witness has two cases, as `k` in W1 has, and one of them needs R4. The `forall` clause
is not covered by a worked combination: compare image `k` with the witness, not with 0.

## Traps

- **Exec `%` is not the spec's `%`** on a negative number (R1). `x % l` alone puts a particle at `-3`
  outside the box, at `-3`.
- **The idiom `(x % l + l) % l` overflows** when `l > 2^62`. Add `l` only when the remainder is negative:
  then the sum lies between 0 and `l`.
- **`x == 0` belongs to the case that needs a proof** (R1): split on `x <= 0`, not on `x < 0`.
- **The lemma has `d * q`, the converse lemma has `q * d`.** Verus knows that these are equal. It does not
  know that `(-q) * l` is `-(l * q)`: even a minus sign needs R4.
- **Half a box.** With `r >= l / 2` in place of `r > l / 2`, `d` can be `-(l / 2)`. That image is as near as
  `l / 2`, so only the range clause fails.
- **`by (nonlinear_arith)` sees only its own `requires`** (R5). A fact from the line above it is unknown
  there unless you list it.
- **Lemma arguments are `int`s.** Write `l as int` for a machine integer. `-x` and `x - 1` in proof code are
  `int`s already.
- **`/` in a `proof` block is the spec's division**, which rounds down. In exec code `x / l` rounds toward zero.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec remainder of a positive number | `x % d` is the spec's `x % d` | R1 |
| exec remainder of a negative number | `x % d` is `-((-x) % d)` with the spec's `%` | R1 |
| take `x` apart | `lemma_fundamental_div_mod(x as int, d as int);` gives `x == d * (x / d) + x % d` | R2 |
| prove `r == x % d` | `lemma_fundamental_div_mod_converse_mod(x as int, d as int, q, r as int);` with `x == q * d + r` | R3 |
| multiply out a product | `assert((a + b) * d == a * d + b * d) by (nonlinear_arith);` | R4 |
| multiply out, with a name for the sum | `assert(n * d == a * d + b * d) by (nonlinear_arith) requires n == a + b;` | R4, R5 |
| at least one whole `p` | `assert(n * p >= p) by (nonlinear_arith) requires n >= 1, p >= 0;` | R5 |
| prove `exists\|k\| t == f(k)` | `assert(t == f(w));` for your witness `w` | R6 |
| prove a `forall` with steps | `assert forall\|k: int\| A(k) implies B(k) by { … }` | R7 |
| a value that depends on the case, in proof code | `let k = if m == 0 { q - 1 } else { q };` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
