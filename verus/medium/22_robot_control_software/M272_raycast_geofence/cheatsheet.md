# M272 · Ray-casting polygon geofence: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if` with an early `return`, `for` loops
with invariants, `i32`/`i64`, `Vec` and its view `v@`, structs, `spec fn`, `forall`. **New here:**
comparing with a fraction by cross-multiplication, whose direction depends on a sign; two-sided
bounds on a product of signed values (E147 is the warm-up); a parity kept by toggling a `bool`; the
next place on a ring, `(i + 1) % n`; a helper `fn` that returns a specified `bool`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M272` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow on a comparison of products, tree `… < 9223372036854775808` (2^63) | one of the products is not known to fit `i64` | one `by (nonlinear_arith)` bound per product (R1, W1) |
| the same, tree `… < 2147483648` (2^31) | the product is computed in `i32` | widen the factors to `i64` first (W1) |
| assertion failed, on a `by (nonlinear_arith)` assert | its own `requires` do not imply the bound | give both ends of the range of both factors (R1) |
| requires not satisfied | a fact in that assert's `requires` is not known at that point | the enclosing `fn` must require the range of the points (R3) |
| postcondition not satisfied, on the helper | for some input it returns the wrong `bool` | check the case where the divisor is negative (R2) |
| precondition not satisfied, `failed precondition` in the helper's `requires` | the call does not know that clause | restate the fact in the loop invariant (R6) |
| precondition not satisfied, on `v[j]` | `j < v.len()` is not known | wrap the index with `%` (R5) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | the helper's `ensures` (R3), the toggle (R4), the same `%` as in the spec (R5) |
| note: while loop (or: function body check): not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that loop (`while` also means a `for` loop) or function body | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts, but see below for a failed `r == …` |

In the trees `old(x)` is the parameter `x` as passed in, `tmp%` and `tmp%%` are values without a
name, and hex literals print in decimal. For a failed `r == crosses(…)` the tree expands both
branches of the spec and can mark both `✘`. It does not say which branch of your code is wrong.

---

## Part 1 · `inside`

Statement: `poly` holds the `n >= 3` vertices of a polygon, each a `Pt` with `i32` coordinates `x`
(to the right) and `y` (up) in mm, within `±(2^30 - 1)`. Edge `k` runs from `poly[k]` to
`poly[(k + 1) % n]`. A ray leaves `p` in the `+x` direction. `crosses(a, b, p)` says that it crosses
the edge from `a` to `b`: exactly one end lies strictly above `p.y`, and `p.x` is less than the `x`
at which the edge has height `p.y`. `crossings(poly, p, k)` counts the crossed edges among the first
`k`. Return whether the count over all `n` edges is odd. A point on the boundary gets whatever the
rule says: a corner of a square can be inside while the opposite corner is outside.

### One comparison, without overflow and without rounding

**R1 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved by a
separate prover that reasons about products of variables, which the default solver does not do. That
prover sees **only** `A` and the types of the variables. Two very negative factors have a huge
positive product, so `A` gives both ends of both factors. `F` bounds the product on both sides,
because exec `f * arm` has an overflow goal at each end. Placeholders: a force `f` and a lever arm
`arm`, `i32` within `±30_000`; their product is the torque.

| Experiment | Verifier |
|---|---|
| probe `assert(f * arm <= 900_000_000);` | ✗ unknown |
| probe `assert(f * arm <= 900_000_000) by (nonlinear_arith) requires f <= 30_000, arm <= 30_000;` | ✗ unknown |
| off R1 `assert(-900_000_000 <= f * arm <= 900_000_000) by (nonlinear_arith) requires -30_000 <= f <= 30_000, -30_000 <= arm <= 30_000;` | ✗ overflow `f * arm` · ✘ `-2147483648 <= f * arm` · ✘ `f * arm < 2147483648` |

**R2 · comparing with a fraction, `x * d < n`, reversed when `d < 0`** changes the **context** in the
branch where `d` is negative. Multiplying both sides of `x < n / d` by `d` removes the division, and
a negative `d` turns `<` into `>`. The result is exact. Integer division is not: `1 < 3/2` is true,
but `3 / 2` rounds to `1`. Placeholders: `x, n, d: i32` with `d != 0`; `below(x, n, d)` is the
guide's spec of "`x` is strictly below the fraction `n / d`".

| Experiment | Verifier |
|---|---|
| off R2 `r = x * d > n;` | ✗ postcondition `r == below(x as int, n as int, d as int),` |
| probe `assert(below(1, 3, 2) && !(1 < 3int / 2));` | ✓ known |
| probe `return x < n / d;` | ✗ postcondition `r == below(x as int, n as int, d as int),` |

### A helper that decides

**R3 · `ensures r == P` on a helper `fn` that returns a `bool`** changes the **context** of its
caller. In `if helper(x) { … } else { … }` the first branch knows `P` and the second knows `!P`. The
caller sees nothing of the helper's body. In exchange each call has the helper's `requires` as a
goal. With only `r ==> P` the else branch would know nothing. Placeholders: a sensor reading `x: i32`
with `valid(x)`; `pressed(x)` says that the button counts as pressed.

| Experiment | Verifier |
|---|---|
| off R3 `ensures r == pressed(x),` | ✗ postcondition `n == if pressed(x) { 1int } else { 0int },` |
| probe `let bad = r3_is_pressed(2000);` | ✗ precondition `valid(x),` |

The failure for `off R3` is in the caller `r3_call`, not in the helper.

### The loop

**R4 · a toggle keeps a parity** and changes the **goal list**. A lamp that switches at every `true`
is on exactly when the number of `true`s so far is odd. That sentence, for the first `i` entries, is
the invariant. No counter is needed, so nothing can overflow. The count `ons` is recursive and peels
off its last entry; the solver unfolds the one level from `i + 1` to `i` by itself, and it reasons
about `% 2` because `2` is a literal. Placeholders: `s: &Vec<bool>`, the lamp `on: bool`.

| Experiment | Verifier |
|---|---|
| off R4 `on == (ons(s@, i as int) % 2 == 1),` | ✗ postcondition `on == (ons(s@, s.len() as int) % 2 == 1),` |
| off R4 `on = !on;` | ✗ invariant maintained `on == (ons(s@, i as int) % 2 == 1),` |
| probe `assert(ons(s@, i + 1) == ons(s@, i as int) + if s[i as int] { 1int } else { 0int });` | ✓ known |

**R5 · the next place on a ring, `(i + 1) % n`** changes the **context** in two ways. The result is
known to be less than `n`, so it is an index. And it is the same term as `(i + 1) % n` in a spec, so
the two match with no proof. Exec `%` also adds the goal `n != 0`; `i < n` gives it. Beyond that the
solver knows little about `%` by a **variable**: not even that `(i + 1) % n` is `i + 1` when
`i + 1 < n`. That fact is the library lemma `lemma_small_mod`. Placeholders: `ring: &Vec<u32>`, a
place `i < ring.len()`, its neighbour `j`.

| Experiment | Verifier |
|---|---|
| off R5 `j = j % ring.len();` | ✗ precondition `ring[i] == ring[j]` · ✗ postcondition `same == (ring[i as int] == ring[(i + 1) % ring.len() as int]),` |
| probe `assert(j < ring.len());` | ✓ known |
| probe `assert(i + 1 < ring.len() ==> j == i + 1);` | ✗ unknown |
| probe `proof { if i + 1 < ring.len() { vstd::arithmetic::div_mod::lemma_small_mod((i + 1) as nat, ring.len() as nat); assert(j == i + 1); } }` | ✓ known |

**R6 · a `forall` from `requires`, restated in the invariant** changes the **context** inside the
loop. The function's `requires` are not known there (loop isolation). The `forall` is used only at an
index where its trigger `v[k]` appears: reading `v[i]` makes `valid(v[i])` known, which is what the
call needs. Reading two entries gives the fact for both. Placeholders: `v: &Vec<i32>`, every entry
`valid`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| 0 <= k < v.len() ==> valid(#[trigger] v[k]),` | ✗ precondition `valid(x),` |
| probe `assert(b == pressed(v[i as int]));` | ✓ known |

### Worked combination

**W1 · R1 + R2:** run 1 covered `d1` mm in `t1` ms, run 2 covered `d2` mm in `t2` ms (backwards:
negative). Was run 1 slower, `d1 / t1 < d2 / t2`? Multiplied out this is `d1 * t2 < d2 * t1`; the
times are positive, so nothing reverses (R2). Widen all four values to `i64` before multiplying, then
bound **each** product (R1). The comparison itself adds no overflow goal, unlike a subtraction.
Placeholders: `i32` values within `10^9`, widened to `a, b, c, d: i64`.

| Experiment | Verifier |
|---|---|
| probe `let bad = d1 * t2;` | ✗ overflow `let bad = d1 * t2;` · ✘ `d1 * t2 < 2147483648` |
| off W1 `assert(-1_000_000_000_000_000_000 <= a * b <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= a <= 1_000_000_000, 0 < b <= 1_000_000_000;` | ✗ overflow `a * b < c * d` · ✘ `a * b < 9223372036854775808` |
| off W1 `assert(-1_000_000_000_000_000_000 <= c * d <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= c <= 1_000_000_000, 0 < d <= 1_000_000_000;` | ✗ overflow `a * b < c * d` · ✘ `c * d < 9223372036854775808` |

In the exercise the factors are coordinate differences and the divisor `b.y - a.y` can have either
sign, so W1's bounds meet R2's two cases. The loop combines R3 to R6, and no entry shows it whole.

## Traps

- **Dividing to get the crossing point loses exactness** (R2). For the edge from `(0, 0)` to `(3, 2)`
  and `p = (1, 1)` the edge has height 1 at `x = 1.5`, so the ray crosses it. The integer quotient
  is `3 * 1 / 2 = 1`, and `1 < 1` is false.
- **The inequality reverses for a downward edge**, `b.y < a.y`. A fence always has edges in both
  directions, so one comparison for all of them is wrong.
- **An end at exactly the height of `p` counts as below.** The test is `>` at both ends, as in
  PNPOLY. PX4's own code has `>=` here (and `<=` for the crossing point). That classifies some
  boundary points differently, so with `>=`, or with `<`, at both ends the postcondition fails.
- **Widen before multiplying** (W1). In this range the differences also fit `i32`, but their product
  does not.
- **Write the end of edge `i` with the spec's own `%`** (R5). `if i + 1 == n { 0 } else { i + 1 }`
  computes the same index, but Verus does not know that. The `else` branch needs `lemma_small_mod`.
  The other needs `assert(n % n == 0);`, which is known without a lemma, but only where it is named.
- **PNPOLY's loop starts with the closing edge** (a previous index that starts at `n - 1`).
  `crossings` starts with edge 0, so with that loop the invariant about "the first `i` edges" is not
  kept: "invariant not satisfied at end of loop body".
- **A counter instead of a toggle** needs a bound for its `+ 1`: a `u8` overflows, and a `usize`
  needs an invariant that it is at most `i` (R4 avoids both).
- **`requires` are forgotten inside loops** (R6), the one about `p` included.
- **"Inside" is about one point.** For a fence that is not convex, two waypoints can be inside while
  the straight leg between them leaves the fence.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bound a product of signed values | `assert(-K <= x * y <= K) by (nonlinear_arith) requires -A <= x <= A, -B <= y <= B;` with `K = A * B` | R1 |
| the limits as literals | `0x8000_0000` is 2^31, `0x4000_0000_0000_0000` is 2^62 | R1 |
| `x < n / d`, exactly | `if d > 0 { x * d < n } else { x * d > n }` | R2 |
| a yes/no helper the caller can use | `fn h(…) -> (r: bool) requires … ensures r == P(…)` | R3 |
| odd or even, without a counter | `if … { on = !on; }` with `invariant on == (count so far % 2 == 1)` | R4 |
| the next place on a ring of `n` | `(i + 1) % n`, in the code and in the spec | R5 |
| a `requires` fact inside the loop | restate it in the invariant; read `v[i]` to use a `forall` | R6 |
| compare two products | widen, one bound per product, then `<` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
