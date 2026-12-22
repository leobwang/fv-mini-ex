# M270 · Bresenham raytrace picks the nearest cells: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear (R1 has no step, only probes to uncomment). Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`/`i64`,
`Vec` with `push` and its view `v@`, `spec fn`, arithmetic in spec code on `int`. **New here:** an error
term kept in an invariant instead of a division; products of two variables and
`by (nonlinear_arith)`; a relation between neighbouring entries of a `Vec`; signed differences of `u32`
values.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M270` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the same clause as an invariant, for the entries pushed so far (R2); for a fact about the last entry, a cancelling step (R6) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | the product at `i + 1` multiplied out (R4), a `requires` restated (R5), or a wrong test or correction in the body (R3) |
| invariant not satisfied before loop | the invariant is false, or not known, at the first `i` | check the start values; if the clause only says `0 == w * 0`, mention `w * 0` in an `assert` (R4) |
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | widen before doubling or subtracting (R1); a bound on the counter (R2) |
| requires not satisfied | a `requires` of an `assert … by (nonlinear_arith)` is not known at that point | the invariant that gives it (R3), or a clause closer to what is known (R6) |
| assertion failed on an `assert … by (nonlinear_arith)` | the fact does not follow from its own `requires` | add the fact it needs to that `requires` (R6) |
| note: while loop (or: function body check): not all errors may have been reported | Verus listed only the first failures of that loop (`while` also means a `for` loop) or function body | fix the listed ones and rerun |
| Resource limit (rlimit) exceeded | the solver gave up before it could decide the goal. With products in the context this can happen when an invariant is missing | fix the other errors first |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a cast as
`clip(u64, …)`, a value it has no name for as `tmp%%`, and limits in decimal: `4294967296` is `2^32`.
`old(n)` is the parameter `n` as passed.

---

## Part 1 · `bresenham`

Statement: for a beam from cell `(0, 0)` to cell `(dx, dy)` with `0 <= dy <= dx` and `0 < dx`, return
the rows `ys[0], …, ys[dx]`, one per column. `ys[i]` is the row nearest to the ideal height
`dy * i / dx`, the lower one of two equally near rows. `nearest` says that without a division, over
the products `dy * x` and `dx * y`. Neighbouring rows differ by 0 or 1, and the last row is `dy`.

### Numbers and lists

**R1 · widening with `as i64`** changes the **goal**: exec arithmetic must stay in its type's range.
A difference of two `u32` values may be negative, and a doubled `u32` may pass `2^32`, so both goals
fail. Widen each operand first: every value is then below `2^32` in size, and `i64` has room for the
doubling and for the sign. Placeholders: `a b: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = a - b;` | ✗ overflow `let bad: u32 = a - b;` · ✘ `0 <= a - b` |
| probe `let bad: i64 = (2 * a) as i64;` | ✗ overflow `let bad: i64 = (2 * a) as i64;` · ✘ `2 * a < 4294967296` |

**R2 · a relation between neighbours, and a link** change the **goal list**. The guide's list `h` never
goes down: `h[k - 1] <= h[k]`. The invariant says so for the entries pushed so far. When the next value
is pushed, its left neighbour is the last entry, `h[i]`, and the verifier has to know that this is the
value `x` the body started from. The link `h[i as int] == x` says that. The bound `x <= i` is there
for the next `x + 1`: a counter that rises at most once per pass is at most the number of passes.
Placeholders: `up: &Vec<bool>`, `h: Vec<usize>`, the current height `x: usize`.

| Experiment | Verifier |
|---|---|
| off R2 `h[i as int] == x,` | ✗ invariant maintained `forall\|k: int\| 1 <= k <= i ==> h[k - 1] <= #[trigger] h[k]` |
| off R2 `x <= i,` | ✗ overflow `x = x + 1;` · ✘ `x + 1 < 4294967296` · ✘ `x + 1 < 18446744073709551616` |
| off R2 `forall\|k: int\| 1 <= k <= i ==> h[k - 1] <= #[trigger] h[k],` | ✗ postcondition `forall\|k: int\| 1 <= k < h.len() ==> h[k - 1] <= #[trigger] h[k]` · ✘ `h.view().index(k - 1) <= h.view().index(k)` |
| probe `assert(h[i + 1] == x);` | ✓ known |

The two `✘` lines for `x <= i` are Verus checking both possible sizes of `usize` (32 and 64 bits).

### The error term

**R3 · an equality and a window** change the **goal list**: both must be kept by every pass, and
together they pin the counter. In the guide 5 litres flow into a tank per tick and a full bucket takes
8 away. `level == 5 * i - 8 * b` says what the running value means: the inflow so far, minus what `b`
buckets took. `level < 8` says that the correction always comes in time. The code never divides
`5 * i` by 8, yet at the end `b` is the exact quotient, because `level` is the remainder. In the body
the equality is broken twice and repaired twice: the inflow makes it true for `i + 1`, and a bucket
changes `b` and `level` together. Placeholders: `n: u32`, `b level: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `level == 5 * i - 8 * b,` | ✗ overflow `b = b + 1;` · ✗ postcondition `8 * b <= 5 * n < 8 * b + 8` · ✘ `b + 1 < 4294967296` |
| off R3 `level < 8,` | ✗ postcondition `8 * b <= 5 * n < 8 * b + 8` · ✘ `tmp%% < tmp%%` |
| probe `assert(level == 5 * i - 8 * b);` | ✗ unknown |
| off R3 `level = level - 8;` | ✗ invariant maintained `level == 5 * i - 8 * b` · ✗ invariant maintained `level < 8` |
| probe `assert(level == 5 * (i + 1) - 8 * b);` | ✓ known |

The probes stand after the inflow and after the bucket. The rates 5 and 8 are literals, so everything
here is linear. With variables in their place, R4 is needed too.

### Products of two variables

**R4 · `assert(w * (i + 1) == w * i + w) by (nonlinear_arith);`** changes the **context**. The verifier
does not multiply out: to it `w * i` and `w * (i + 1)` are two unrelated numbers. The assert proves the
identity in a separate query, and afterwards the rest is linear again. State one identity for each
product that changes, in the values it has before the change. The grouping matters as well:
`3 * w * i` is `(3 * w) * i`, which the verifier does not connect with `3 * (w * i)`. So keep the same
products, `w * i`, in every line. Placeholders: `w n: u32`, the total `t: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(w * 0 == 0);` | ✗ invariant on entry `t == w * i` |
| probe `assert(w * (i + 1) == w * i + w);` | ✗ unknown |
| off R4 `assert(w * (i + 1) == w * i + w) by (nonlinear_arith);` | ✗ invariant maintained `t == w * i` |
| probe `assert(3 * w * i == 3 * (w * i));` | ✗ unknown |

The first row is a quirk of the solver. At the start `i` is 0, and it does not always work out that
`w * i` is then 0. Whether it does can depend on other lines of the function or of the file. If
"invariant not satisfied before loop" points at a clause that only says `0 == w * 0`, add such an
assert before the loop. The exercise's reference solution does not need it.

**R5 · a `requires` restated in the invariant** changes the **context** inside the loop. The function's
`requires` are not known there (loop isolation). In the guide's fuel gauge, `burn <= refuel` is what
keeps `fuel` from going below 0, so the loop must be told. Neither value changes, so keeping the clause
costs nothing. Placeholders: `burn refuel: u32`, `fuel: i64`.

| Experiment | Verifier |
|---|---|
| off R5 `burn <= refuel <= 100,` | ✗ invariant maintained `0 <= fuel <= 100 * i` |

**R6 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal list**, then the **context**.
First `A` is a goal at this point. Then `F` is proved from `A` (and the ranges of machine integers)
alone: the function's `requires`, the invariants and earlier asserts are not visible in that query. Here it cancels a factor. The multiples
`c * a` and `c * b` of whole numbers are less than `c` apart, so `a` and `b` are equal. Placeholders:
`c a b: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(a == b);` | ✗ unknown |
| probe `assert(a == b) by (nonlinear_arith);` | ✗ unknown |
| off R6 `assert(a == b) by (nonlinear_arith) requires -c < c * a - c * b < c;` | ✗ postcondition `a == b,` |

### Worked combination

**W1 · R2 + R4 + R5:** the positions of `n + 1` fence posts, `s` apart, computed by adding only.
Each post has a closed form, `w[k] == s * k`, and a relation to its left neighbour. No link between `w`
and `p` is needed here, because `p` and the last post have the same closed form. Placeholders:
`s n: u32`, `w: Vec<u64>`, the current position `p: u64`.

| Experiment | Verifier |
|---|---|
| off W1 `s <= 1000,` | ✗ invariant maintained `p <= 1000 * i` |
| off W1 `w.len() == i + 1,` | ✗ invariant maintained `forall\|k: int\| 0 <= k <= i ==> #[trigger] w[k] == s * k` · ✗ invariant maintained `forall\|k: int\| 1 <= k <= i ==> #[trigger] w[k] - w[k - 1] == s` · ✗ postcondition `w.len() == n + 1` · ✘ `spec_vec_len(w) == old(n) + 1` |
| off W1 `p == s * i,` | ✗ invariant maintained `forall\|k: int\| 0 <= k <= i ==> #[trigger] w[k] == s * k` · ✗ invariant maintained `forall\|k: int\| 1 <= k <= i ==> #[trigger] w[k] - w[k - 1] == s` |
| off W1 `p <= 1000 * i,` | ✗ overflow `p = p + s as u64;` · ✘ `p + clip(u64, s) < 18446744073709551616` |
| off W1 `forall\|k: int\| 0 <= k <= i ==> #[trigger] w[k] == s * k,` | ✗ invariant maintained `forall\|k: int\| 1 <= k <= i ==> #[trigger] w[k] - w[k - 1] == s` · ✗ postcondition `forall\|k: int\| 0 <= k <= n ==> #[trigger] w[k] == s * k` · ✘ `w.view().index(k) == old(s) * k` |
| off W1 `forall\|k: int\| 1 <= k <= i ==> #[trigger] w[k] - w[k - 1] == s,` | ✗ postcondition `forall\|k: int\| 1 <= k <= n ==> #[trigger] w[k] - w[k - 1] == s` · ✘ `w.view().index(k) - w.view().index(k - 1) == old(s)` |
| off W1 `assert(s * (i + 1) == s * i + s) by (nonlinear_arith);` | ✗ invariant maintained `p == s * i` · ✗ invariant maintained `forall\|k: int\| 0 <= k <= i ==> #[trigger] w[k] == s * k` |

The exercise needs what W1 leaves out: an error term like R3's `level`, whose two rates are now the
variables `dy` and `dx`, and whose window lies around zero instead of starting there.

## Traps

- **The solver does not multiply out** (R4). Two products change in a pass that moves up a row:
  `dy * i` and `dx * y`. Each needs its own identity.
- **An assert speaks about the current `y`.** After `y = y + 1`, an identity for `dx * (y + 1)` is about
  the row after the new one, and the e equation is "not satisfied at end of loop body". Put the
  product steps first.
- **`2 * dy * i` is not `2 * (dy * i)`** to the solver. With the first grouping in the e equation, the
  steps for `dy * (i + 1)` and `dx * (y + 1)` no longer fit, and neither does `nearest`. Group as
  `nearest` does.
- **A tie goes to the lower row.** `nearest` is strict on one side only, so the test in the code must be
  strict too. With `>=` the window and the `nearest` invariant are "not satisfied at end of loop body".
- **The error term can be negative.** With `e: u32`, moving e is "possible arithmetic
  underflow/overflow". Use `i64`, and write `2 * (dy as i64)`: in `(2 * dy) as i64` the doubling is
  still a `u32` one (R1).
- **Exec comparisons need equal types.** `e > dx` with `e: i64` and `dx: u32` is rustc error E0308;
  write `e > dx as i64`. In spec code the two may be mixed.
- **A `Seq` index is an `int`.** `ys[i]` in the invariant is E0308 as well: write `ys[i as int]`.
  `nearest` takes `int`s, so its machine-integer arguments need `as int`.
- **`for i in 0..dx`, not `0..dx + 1`:** column 0 is pushed before the loop. One pass too many makes the
  length clause a "postcondition not satisfied".
- **A nonlinear step sees only its own `requires`** (R6). Leaving them out gives "assertion failed", even
  where the facts are known just above.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a signed difference of `u32` values | `2 * (a as i64) - b as i64` | R1 |
| the last entry pushed is the current value | `invariant h.len() == i + 1, h[i as int] == x` | R2 |
| neighbouring entries are related | `invariant forall\|k: int\| 1 <= k <= i ==> h[k - 1] <= #[trigger] h[k]` | R2 |
| a counter that rises at most once per pass cannot overflow | `invariant x <= i` | R2 |
| divide by repeated correction | an equality that says what the error term means, and a window | R3 |
| a product after one more step | `assert(w * (i + 1) == w * i + w) by (nonlinear_arith);` | R4 |
| `0 == w * i` not known before the loop | `assert(w * 0 == 0);` | R4 |
| a `requires` fact inside the loop | restate it in the invariant | R5 |
| cancel a factor | `assert(a == b) by (nonlinear_arith) requires -c < c * a - c * b < c;` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
