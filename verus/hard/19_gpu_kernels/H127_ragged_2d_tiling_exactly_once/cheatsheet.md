# H127 · 2D ragged tiling covers the matrix once: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `while` loops with invariants and `decreases`,
`&mut` parameters with `old`/`final`, a `mod` with private fields. M229 (*Each element owned by
exactly one thread*): `/` and `%` by a variable need vstd lemmas, `lemma_fundamental_div_mod`, its
converse, `lemma_mul_inequality` with the distributive lemma. M230 (*vectorAdd launch writes each
output once*): the `gmem` buffer whose closed `data()`/`writes()` change only through `store`, the
"exactly once" counter, nested loop invariants of a frozen kernel body. **New here:** a written
set that is not a prefix, described by a predicate you define (`done`); a loop invariant you write
once, as a spec fn (`inv`), that a fully frozen launch uses at all four loop levels; a step lemma
whose `ensures` speaks of the state after the store (`s.update(i, v)`); a 2D index `r * n + c`
taken apart again with `k / n` and `k % n` (`lemma_multiply_divide_lt` for the row bound);
`assert forall … by { lemma(k); }` to apply a one-element lemma to every element;
`#[verifier::loop_isolation(false)]`; choosing the trigger of a quantified invariant (`#[trigger]`,
`#![trigger …]`) so that it fires where the invariant is used.

**Symbols.** The matrix has `m` rows and `n` columns, stored row by row: the element in row `r`,
column `c` is at index `k = r * n + c`, and index `k` is row `k / n`, column `k % n`. A block is
16 x 16 threads. The grid has `gy = (m + 15) / 16` block rows and `gx = (n + 15) / 16` block
columns (ceiling division), so the last block row and column stick out past the matrix: the
**ragged edges**. Thread `(ty, tx)` of block `(by, bx)` handles `r = by * 16 + ty`,
`c = bx * 16 + tx`, and stores only when the **mask** `r < m && c < n` holds.
`relu(x) = max(x, 0)`. The launch runs blocks in row-major order (`by` outer, `bx` inner) and
each block's threads in row-major order (`ty` outer, `tx` inner); "lexicographic order" on
`(by, bx, ty, tx)` is that order: compare `by` first, then `bx`, then `ty`, then `tx`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H127` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (on a lemma's `ensures`) | the calls in the body do not give that clause | the vstd lemma that states it (R1–R4) |
| precondition not satisfied (at a vstd lemma call) | the lemma's `requires` is not known in the form it is written, often a product in the other order (`n * m` for `m * n`) | `lemma_mul_is_commutative(m, n)` before the call |
| assertion failed (on an `assert forall`) | for an arbitrary `k`, the by-block does not prove the body | call the per-element lemma at `k` inside the block (R5) |
| invariant not satisfied at end of loop body (on an outer loop's `inv`) | the `inv` the inner loop exits with does not give the next `inv` of this loop. Either a carry fails (`done` is not in launch order; every lemma verifies), or a `forall` in `inv` is triggered on `done(..)`, which does not fire there (`lemma_finish` fails too) | a trigger on `done(..)`: trigger on `writes[k]` / `data[k]` instead (R8). Otherwise `done` in launch order, with the innermost counter compared last (Part 1) |
| invariant not satisfied before loop | `inv` at counters `(0, 0, 0, 0)` does not follow from the `requires` | check `done` at the start counters (nothing is done yet) |
| possible arithmetic underflow/overflow (on `r * n + c`) | nothing bounds the index | the bound `r * n + c < m * n` in the `ensures` of the lemma called before it (W2) |
| not all errors may have been reported | Verus stopped at the first failure in that function | fix it and run again; later failures show up then |
| Could not automatically infer triggers for this quantifier | a `forall` whose only terms mentioning the bound variable are arithmetic (`p / w < h`) | give it a term that can be the trigger, one that the goals using the fact mention: in a per-element `assert forall` (R5) a spec fn call such as `painted(p, …)`; in `inv`, the indexed term `writes[k]` or `data[k]` (R8) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| the error is in the frozen launch | the launch only calls your code: its errors come from `inv`, `done` or a lemma's `ensures` | the launch's SKELETON maps each error to its cause |

In the trees Verus writes every parameter as `old(x)`, even by-value ones such as `old(row)`.

---

## Part 1 · `done` (milestone)

Statement: `done(k, n, by, bx, ty, tx)` holds when element `k`'s thread has already run, at the
moment the launch is about to run thread `(ty, tx)` of block `(by, bx)`. Element `k` is row
`k / n`, column `k % n`, so its thread is thread `(row % 16, col % 16)` of block
`(row / 16, col / 16)`; `done` says those four come strictly before `(by, bx, ty, tx)`
lexicographically.

No entry is needed to write it. `/` and `%` by the literal `16` are automatic everywhere. The
guide's `painted(p, w, col, row)` is the same idea for a painter that goes column by column: two
coordinates instead of four.

Why this shape pays off. At a loop exit Verus knows only that the counter reached its bound
(`tx >= 16`). With `col % 16 < tx` as the last comparison, `done(k, n, by, bx, ty, tx)` for any
`tx >= 16` says the same as `done(k, n, by, bx, ty + 1, 0)`, because `col % 16 < 16`. So the carry
from one loop to the loop around it needs no proof and no range invariant, which matters here: the
frozen launch has no proof slot at a loop exit. The same holds one level
up (`row % 16 < 16`) and at the block-column level, where `col / 16 < gx` follows from
`col = k % n < n` (Verus knows `0 <= k % n < n` by itself once `0 < n`).

## Part 2 · `lemma_flatten` (milestone)

Statement: for `0 <= r < m` and `0 <= c < n`, the index `r * n + c` is below `m * n`, and it
decodes back to `(r, c)`.

### Decoding an index you built

**R3 · `lemma_fundamental_div_mod_converse(x, d, q, r)`** changes the **context**: when
`x == q * d + r` and `0 <= r < d` (its requires), it gives `q == x / d` and `r == x % d`. The
requires is in the order `q * d + r`, the same as a row-major index. Placeholders: a frame of width
`w`, pixel `(y, x)` at `y * w + x`.

| Experiment | Verifier |
|---|---|
| off R3 `lemma_fundamental_div_mod_converse(y * w + x, w, y, x);` | ✗ postcondition `(y * w + x) / w == y` · ✗ postcondition `(y * w + x) % w == x` · ✘ `(old(y) * old(w) + old(x)) / old(w) == old(y)` · ✘ `(old(y) * old(w) + old(x)) % old(w) == old(x)` |

### The index is in range

**R4 · `lemma_mul_inequality(y + 1, h, w)` and `lemma_mul_is_distributive_add_other_way(w, y, 1)`**
change the **context**. To the solver `y * w` and `h * w` are opaque products. Since `x < w`, it
is enough that one row more still fits: `(y + 1) * w <= h * w` (the first lemma: multiplying
`y + 1 <= h` by `w >= 0` keeps `<=`), and `(y + 1) * w == y * w + 1 * w` (the second). This is
M229's `lemma_gid_bound`, with rows of pixels for blocks of threads. Placeholders: `0 <= y < h`,
`0 <= x < w`.

| Experiment | Verifier |
|---|---|
| off R4 `lemma_mul_inequality(y + 1, h, w);` | ✗ postcondition `y * w + x < h * w` |
| off R4 `lemma_mul_is_distributive_add_other_way(w, y, 1);` | ✗ postcondition `y * w + x < h * w` |

## Part 3 · `lemma_unflatten` (milestone)

Statement: for `0 < n` and `0 <= k < m * n`, the row `k / n` is below `m`, and
`k == (k / n) * n + k % n`.

### Taking an index apart

**R1 · `lemma_fundamental_div_mod(p, w)`** changes the **context**: `p == w * (p / w) + p % w`.
With a variable `w`, Verus knows only `0 <= p % w < w` by itself; nothing ties `p` to its row and
column. Placeholders: `p: int`, a width `w > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= p % w < w);` | ✓ known |
| probe `assert(p == w * (p / w) + p % w);` | ✗ unknown |
| off R1 `lemma_fundamental_div_mod(p, w);` | ✗ postcondition `p == (p / w) * w + p % w` |

The lemma writes the product `w * (p / w)` and the goal `(p / w) * w`. Here the solver treats the
two as one product. Inside a trigger (M229's exists witness) it does not; there,
`lemma_mul_is_commutative(w, p / w)` turns it round.

### The row is in range

**R2 · `lemma_multiply_divide_lt(p, w, h)`** changes the **context**: from `p < w * h` (its
requires, divisor first) it gives `p / w < h`. Placeholders: a frame of `h` rows of width `w`,
`0 <= p < h * w`.

| Experiment | Verifier |
|---|---|
| probe `assert(p / w < h);` | ✗ unknown |
| off R2 `lemma_multiply_divide_lt(p, w, h);` | ✗ postcondition `p / w < h` |

In the guide the solver matches `h * w` (the requires of `r2_row_bound`) with the lemma's `w * h`.
Whether it does depends on the file: in the exercise's `lemma_unflatten` it does not, and the call
fails with "precondition not satisfied" until `lemma_mul_is_commutative(m, n)` comes before it.

## Part 4 · `inv`

Statement: `inv(inp, data, writes, m, n, by, bx, ty, tx)` is what holds of `out` when the launch
is about to run thread `(ty, tx)` of block `(by, bx)`. The frozen launch keeps
`inv(inp@, out.data(), out.writes(), …)` in all four loops, with `0` for the counters of the loops
inside each one, next to `out.wf()` and the length.

### A counter invariant for a set that is not a prefix

**R6 · `hits[p] == if D(p) { 1 } else { 0 }`** in an invariant changes the **goal list**. M230
split at one index: count 1 below, count 0 from there on. That works only when the done set is a
prefix. With a predicate `D` the done set can be any set the loop builds; the count-0 part is still
what makes the next store's count `0 + 1`. The example paints back to front: after `i` passes the
painted set is the last `i` pixels. Placeholders: `f: &mut Frame`, `n` pixels.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|p: int\| 0 <= p < n ==> f.hits()[p] == if p >= n - i { 1int } else { 0int },` | ✗ postcondition `forall\|p: int\| 0 <= p < n ==> final(f).hits()[p] == 1,` |
| probe `forall\|p: int\| 0 <= p < i ==> f.hits()[p] == 1,` | ✗ invariant maintained `forall\|p: int\| 0 <= p < i ==> f.hits()[p] == 1,` |

The probe is M230's prefix shape: false here, since pixel 0 is painted last.

### Loops that see what is around them

**R7 · `#[verifier::loop_isolation(false)]`** on a fn changes the **context** inside its loops:
they see the fn's `requires` and what is known before each loop about the variables the loop does
not change, including the guard of the loop around it. The invariants then describe only what the
loop changes. The exercise's launch carries it, so its frozen invariants and your `inv` describe
only `out`.
Placeholders: `rows <= 1000`, a sum `s` counted in an inner loop of 4 passes.

| Experiment | Verifier |
|---|---|
| off R7 `#[verifier::loop_isolation(false)]` | ✗ overflow `s = s + 1` · ✘ `s + 1 < 4294967296` |

### Where a quantified invariant fires

**R8 · `#[trigger] s[p]` (or `#![trigger s[p]]`)** on a `forall` in a `requires` or an invariant
changes the **context**: the `forall` is used only where a term matching its trigger appears.
Choose a term that the goals using the fact mention. A goal about a value is about `px[p]`; a goal
about the next step's painted set mentions `painted` with the next step's arguments, not the
current ones. The example: the values of the pixels painted at `(col, row)` are 1, and the painted
set at `(col, row)` equals the one at `(col + 1, 0)`; the goal is the value fact at `(col + 1, 0)`.
With only `#![trigger painted(p, w, col, row)]` the fact never fires, since the goal has
`painted(p, w, col + 1, 0)` and `px[p]`. In the exercise this is `inv`: the next loop's `inv` and
`lemma_finish`'s `ensures` mention `writes[k]`, `data[k]` and `done` with other counters, so each
part of `inv` is triggered on its indexed term. Placeholders: `px: Seq<u32>` of length `h * w`.

| Experiment | Verifier |
|---|---|
| off R8 `#![trigger px[p]]` | ✗ postcondition `forall\|p: int\| 0 <= p < h * w && painted(p, w, col + 1, 0) ==> px[p] == 1,` |

`#![trigger A]` written twice gives two alternative triggers: either one makes the `forall` fire.
The guide keeps `painted(p, w, col, row)` as a second one, so that turning off R8 leaves exactly that
trigger (with no trigger written, Verus picks its own).

## Part 5 · `lemma_step`

Statement: with `r = by * 16 + ty`, `c = bx * 16 + tx` and `k0 = r * n + c`, `inv` at `tx` gives
`inv` at `tx + 1` for the state after the thread: `data` and `writes` updated at `k0` (as `store`'s
`ensures` say) when the mask is on, unchanged when it is off; and when the mask is on, `k0` is in
range. The core is the done set: moving from `tx` to `tx + 1` adds exactly `k0` when the mask is on,
and nothing when it is off.

### A one-element lemma for every element

**R5 · `assert forall|p| R(p) implies Q(p) by { lemma(p); }`** changes the **context**: the
by-block proves `Q(p)` for an arbitrary `p` with `R(p)` known, here by calling a lemma about one
pixel, and afterwards `forall|p| R(p) ==> Q(p)` is known. A lemma whose `ensures` is about one
element is never applied by itself to the elements of a `forall`. The example: once the painter
has passed the last row (`row >= h`), the whole column counts as painted, because every pixel's row
is below `h` (R2 at `p`). Placeholders: `painted(p, w, col, row)`, `h <= row`.

| Experiment | Verifier |
|---|---|
| off R5 `r2_row_bound(h, w, p);` | ✗ assertion `assert forall\|p: int\| 0 <= p < h * w implies (#[trigger] painted(p, w, col, row) <==> painted(p, w, col + 1, 0)) by {` · ✘ `painted(p, w, col + 1, 0)` · ✘ `p / w < 0` |

The quantified `ensures` marks `#[trigger] painted(p, w, col, row)`: a later use mentions that term,
and the `forall` fires there. A bare `forall|p| 0 <= p < h * w ==> p / w < h` is rejected: its
only term with `p` is arithmetic, which cannot be a trigger (see Traps).

### Worked combination: one step of a painter

**W1 · R1 + R2 + R3 + R4 + R5:** the column-by-column painter runs `row` over `0 .. hp-1` with
`hp >= h` and paints only when `row < h`. Moving it one row down adds exactly pixel
`row * w + col`, or nothing when the mask is off. When the mask is on, R4 bounds the pixel and R3
decodes it to `(row, col)`, which `painted(…, row)` excludes. For every `p` (R5), R1 decodes `p`
to `(p / w, p % w)` and R2 puts its row inside the frame; then `p` is the new pixel exactly when
its row is `row` and its column `col`. `lemma_step` is this with the four coordinates of a tile.

| Experiment | Verifier |
|---|---|
| off W1 `r4_offset_bound(row, col, w, h);` | ✗ postcondition `row < h ==> row * w + col < h * w && !painted(row * w + col, w, col, row),` · ✘ `old(row) * old(w) + old(col) < old(h) * old(w)` |
| off W1 `r3_decode(row, col, w);` | ✗ assertion `assert forall\|p: int\| 0 <= p < h * w implies (#[trigger] painted(p, w, col, row + 1) <==> (painted(p, w, col, row)` · ✗ postcondition `row < h ==> row * w + col < h * w && !painted(row * w + col, w, col, row),` |
| off W1 `r1_split(p, w);` | ✗ assertion `assert forall\|p: int\| 0 <= p < h * w implies (#[trigger] painted(p, w, col, row + 1) <==> (painted(p, w, col, row)` · ✘ `p == row * w + col` |
| off W1 `r2_row_bound(h, w, p);` | ✗ assertion `assert forall\|p: int\| 0 <= p < h * w implies (#[trigger] painted(p, w, col, row + 1) <==> (painted(p, w, col, row)` · ✘ `row < h` |

Without `r2_row_bound` a pixel could have row `row` with `row >= h`, the masked-off case, and still
be counted as newly painted.

### Worked combination: the painter

**W2 · R6 + R7 + W1:** the painter of W1 as an exec fn, with its loop invariant written once as a
spec fn, `pinv` (R6's counter shape over `painted`), used by both loops (the outer one at
`row = 0`). The lemma `w2_step`, called in a proof block before the mask test, states `pinv` at
`row + 1` for the state **after** the paint: `hits.update(i, hits[i] + 1)`, the very term that
`paint`'s `ensures` produce, so the loop body matches it with no more proof. Its body is W1; the
step from W1's two facts (pixel `i` had count 0, the painted set grows by exactly `i`) to `pinv` of
the updated sequence is automatic. When the inner loop ends, `row >= hp >= h`, and the whole column
counts as painted only because every row is below `h`: R5 says so, for every pixel at once.

| Experiment | Verifier |
|---|---|
| off W2 `w1_step(h, w, col, row);` | ✗ postcondition `row < h ==> row * w + col < h * w && pinv(hits.update(row * w + col, hits[row * w + col] + 1), w, h, col, row + 1),` · ✗ postcondition `!(row < h) ==> pinv(hits, w, h, col, row + 1),` · ✘ `old(row) * old(w) + old(col) < old(h) * old(w)` |
| off W2 `w2_step(f.hits(), w as int, h as int, col as int, row as int);` | ✗ overflow `f.paint(row * w + col, 1);` · ✗ overflow `f.paint(row * w + col, 1);` · ✘ `row * w < 4294967296` |
| off W2 `r5_column_done(w as int, h as int, col as int, row as int);` | ✗ invariant maintained `pinv(f.hits(), w as int, h as int, col as int, 0),` |

In the exercise, `lemma_step` is `w2_step` with tiles for columns, and the frozen launch calls it at
the same place. Its masked-on `ensures` names the updated sequences the way `store`'s `ensures` do:
`data.update(k, if inp[k] > 0 { inp[k] } else { 0 })` and `writes.update(k, writes[k] + 1)`.

## Part 6 · `lemma_finish`

Statement: after the last block row (`by >= (m + 15) / 16`), `inv` at `(by, 0, 0, 0)` gives the
launch's `ensures`: `data[k] == relu(inp[k])` and `writes[k] == 1` for every `k < m * n`.

No new entry. `inv` gives both facts exactly for the `k` with `done(k, n, by, 0, 0, 0)`, that is,
when `k`'s block row `(k / n) / 16` is below `by`. That needs `k`'s row below `m`, the ragged-edge
fact, for every `k`: an `assert forall` (R5) whose by-block calls `lemma_unflatten` at `k`, as
`r5_column_done` calls `r2_row_bound` at `p`. It is needed only here, because the block-column carry
uses `k % n < n`, which Verus knows by itself.

## Traps

- **The done set is not a prefix.** After block `(0, 0)` of a 20 x 20 matrix, rows 0..15 of
  columns 0..15 are stored: index 16 is not, index 20 is. M230's "below the split / from the split
  on" invariant is false here; use `done` (R6).
- **`done` compares thread coordinates in launch order** `(by, bx, ty, tx)`, not the row and
  column `(r, c)`: row-major order on `(r, c)` is a different order.
- **`/` and `%` by `n` say almost nothing by themselves.** Verus knows `0 <= k % n < n` (when
  `0 < n`) and `0 <= k / n` (when `k >= 0`); `k == (k / n) * n + k % n` and `k / n < m` are
  lemmas (R1, R2). That is why the launch requires `0 < n`.
- **A product in the other order.** `lemma_multiply_divide_lt(k, n, m)` requires `k < n * m`. Whether
  the solver matches that with `k < m * n` depends on the file; in the exercise it does not. Call
  `lemma_mul_is_commutative(m, n)` first.
- **Arithmetic cannot be a trigger.** `forall|k: int| 0 <= k < m * n ==> k / n < m` is rejected
  with "Could not automatically infer triggers for this quantifier". Keep the fact per element and
  call the lemma inside an `assert forall` (R5), or state it about a spec fn call that the later
  goal mentions.
- **Do not trigger `inv`'s parts on `done(..)`.** The goals that use `inv` (the next loop's `inv`
  at a loop exit, `lemma_finish`'s `ensures`) mention `done` with other counters than the
  hypothesis: `done(k, .., by, bx + 1, 0, 0)` against `done(k, .., by, bx, ty, 0)` with `ty >= 16`.
  A `#[trigger] done(k, ..)` never fires there; `lemma_finish` fails on that part, and the launch
  on the `by` and `bx` loops' `inv`. Trigger on `writes[k]` and `data[k]` (R8).
- **The ghost counter has type `nat`.** Write the counter invariant as
  `if done(..) { 1nat } else { 0nat }`.
- **Verus can stop early.** When `lemma_step`'s `ensures` lacks `k < m * n`, it reports only the
  overflow on `let k = r * n + c;` ("not all errors may have been reported"). Later failures in the
  launch show up once that is fixed.
- **No proof slot at a loop exit, and no counter ranges.** With `loop_isolation(false)` each loop
  knows its own exit (`tx >= 16`) and the outer guards, and nothing more. `done` at `tx >= 16`
  already equals `done` at `ty + 1, 0`, so the carries are automatic. A `done` in row-major order
  of the element `(r, c)` passes every lemma, and the launch then fails with "invariant not satisfied
  at end of loop body" on the `by` and `bx` loops' `inv`.
- **Keep the names and parameter lists of `inv`, `lemma_step` and `lemma_finish`.** The frozen
  launch calls them. Their `requires` must hold at the call, and their `ensures` must give what the
  launch needs next.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take index `k` apart | `lemma_fundamental_div_mod(k, n);` gives `k == n * (k / n) + k % n` | R1 |
| row `k / n` is a row | `lemma_mul_is_commutative(m, n); lemma_multiply_divide_lt(k, n, m);` | R2 |
| decode `r * n + c` | `lemma_fundamental_div_mod_converse(r * n + c, n, r, c);` | R3 |
| `r * n + c < m * n` | `lemma_mul_inequality(r + 1, m, n); lemma_mul_is_distributive_add_other_way(n, r, 1);` | R4 |
| a lemma at every element | `assert forall\|k: int\| R(k) implies Q(k) by { lemma(.., k); }` | R5 |
| "exactly once" for any done set | `forall\|k: int\| 0 <= k < N ==> writes[k] == if D(k) { 1nat } else { 0nat }` in the invariant | R6 |
| a quantified invariant that fires where it is used | `forall\|k: int\| 0 <= k < N && D(k, ..) ==> #[trigger] data[k] == ..` (the indexed term, not `D`) | R8 |
| loops see the requires and outer guards | `#[verifier::loop_isolation(false)]` on the fn | R7 |
| one step adds exactly one element | step lemma: `D(.., t + 1) <==> D(.., t) \|\| (mask && k == idx)` for every `k`, plus `!D(idx, .., t)` | W1 |
| an invariant as a spec fn, at every loop level | `pinv(f.hits(), .., col, 0)` outside, `pinv(f.hits(), .., col, row)` inside | W2 |
| a lemma about the state after a store | `ensures mask ==> I(s.update(i, v), .., t + 1), !mask ==> I(s, .., t + 1)`, called before the store | W2 |
| lexicographic "comes before" | `a1 < b1 \|\| (a1 == b1 && (a2 < b2 \|\| (a2 == b2 && …)))` | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
