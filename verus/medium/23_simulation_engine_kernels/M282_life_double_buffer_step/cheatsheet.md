# M282 · Game of Life step into a second buffer: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or functions **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its view
`v@`, `spec fn`, `proof fn`, arithmetic in spec code on `int`. **New here:** facts about products
(`by (nonlinear_arith)`) for the index `r * w + c` with a variable width `w`; a guarded read with signed
coordinates; writing through a `&mut Vec`; invariants for two nested loops; `assert forall` over computed
indices.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M282` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | on an index: the bound below the Vec's length (R1, R2); on `x - 1`: a signed `x` (R3) |
| precondition not satisfied | a `requires` of the called `fn` is not known at the call; for `v[k]` and `v.set(k, x)` it is `k < v.len()` | the index bound (R2), a missing test (R3), or a missing invariant (R5, W1) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the outer invariant, with the loop's bound in place of its counter (R5) |
| invariant not satisfied before loop | the invariant is false or unknown at the start; for an inner loop, the outer invariant does not give it | add it to the outer loop's invariant |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for the next pass; the line shown says which loop | see which cells it speaks about: the one just written, or earlier ones (W2, R6) |
| assertion failed on an `assert forall` | its body does not prove the claim for an arbitrary value | call a lemma for that value inside the braces (R6) |
| Could not automatically infer triggers for this quantifier | Verus stops before verifying: it finds no term in the `forall` to use as its trigger | `#[trigger]` on the term the goal reads (R6) |
| requires not satisfied | a fact after `requires` in a `by (nonlinear_arith)` assert is not known there | R1 |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code used an `int`, for example `w as int` in a call of a `spec fn` | exec code cannot call a `spec fn`: write an exec fn whose `ensures` is its value (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `old(v)` as `mut_ref_current(old(v))`, `final(v)` as
`mut_ref_future(old(v))`, `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `r as usize` as
`clip(usize, r)`, and unnamed values as `tmp%`. An overflow goal on a `usize` appears twice, for 32 and for
64 bits.

---

## Part 1 · `step`

Statement: `cur` and `next` hold a grid of `h` rows and `w` columns, stored row by row: the cell in row `r`,
column `c` is entry `r * w + c`. `alive(g, w, h, r, c)` is 1 for a live cell of the grid `g` and 0 for a dead
cell or a place outside the grid. `nbrs` adds `alive` over the 8 cells around `(r, c)`, and `life_cell` is the
rule: 1 with exactly 3 live neighbours, or for a live cell with exactly 2, else 0. `step` must write
`life_cell` of `cur` into every entry of `next` and keep its length. `cur` is a `&Vec`, so it cannot change
while `next` is written.

The guide's object is a training diary: `km(s, d)` is the distance run on day `d`, and 0 for a day outside
the diary. Later a diary of whole weeks is one flat `Vec` with day `b` of week `a` at `a * 7 + b`.

### Facts about products

**R1 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal list**, then the **context**. Verus
does not multiply inequalities by itself: from `p < q` it does not conclude `p * n < q * n`. In a
`nonlinear_arith` block it can, but the block sees only the facts `A` written after `requires`. Each of them
is first a goal at that point; then `F` is proved from them, and afterwards `F` is known. Put such an assert
in a small `proof fn`, so that every place that needs the fact can call it. Placeholders: crates of `n`
bottles in a row, crate `p` before crate `q`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * n < q * n);` | ✗ unknown |
| probe `assert(0 <= p * n < q * n) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(0 <= p * n < q * n) by (nonlinear_arith) requires 0 <= p < q, 1 <= n;` | ✗ postcondition `0 <= p * n < q * n` |

The second probe fails because the block does not see the function's own `requires`. In the exercise `F` is
about the whole index, a product plus a column.

**R2 · an index known to be below the length** changes the **context** for all the goals of the exec line
`v[p * n]`: the multiplication must not overflow, and the index must be in range. A `Vec`'s length is a
`usize`, so one fact, "the index is below `v.len()`", pays for both. An index `p * n + b` has a third goal,
the `+`, and the bound on the whole index pays for it too. Placeholders: `v` holds `q` crates of `n` bottles;
the first bottle of crate `p`.

| Experiment | Verifier |
|---|---|
| off R2 `proof { r1_crates(p as int, q as int, n as int); }` | ✗ precondition `v[p * n]` · ✗ overflow `v[p * n]` |
| probe `assert(p * n < v.len());` | ✓ known |

### Reading a neighbour that may not exist

**R3 · a guarded read with a signed position** changes the **context**: after the tests `d < 0` and
`d >= s.len()` have returned, `d` is a real day, so `s[d as usize]` is in range and is `km(s@, d)`. The
position is an `i64` because the day before day 0 is day -1; on a `usize`, `d - 1` underflows. `d as usize`
keeps the value once `0 <= d` is known. Exec code cannot call the spec fn `km`. The exec fn's `ensures`
says that the two agree, and that is all a caller learns. Placeholders: `s: &Vec<u8>` with at most 1000
days, `d: i64`.

| Experiment | Verifier |
|---|---|
| off R3 `if d < 0 { return 0; }` | ✗ precondition `s[d as usize]` · ✗ postcondition `x == km(s@, d as int)` |
| off R3 `if d >= s.len() as i64 { return 0; }` | ✗ precondition `s[d as usize]` · ✗ postcondition `x == km(s@, d as int)` |
| probe `let bad = d - 1;` | ✗ overflow `let bad = d - 1;` · ✘ `0 <= d - 1` |

A grid has four sides, so its read has four tests.

### Writing one entry

**R4 · `v.set(k, x)` through a `&mut Vec`** changes the **context**: entry `k` is `x`, the length and every
other entry are what they were. In `ensures`, `old(v)` is `v` at the start and `final(v)` is `v` at the
return. Placeholders: `v: &mut Vec<u8>`, `k < v.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `v.set(k, x);` | ✗ postcondition `final(v)[k as int] == x` · ✘ `(mut_ref_future(old(v))).view().index(old(k)) == old(x)` |
| probe `assert(forall\|m: int\| k < m < v.len() ==> v[m] == old(v)[m]);` | ✓ known |
| probe `assert(forall\|m: int\| 0 <= m < v.len() ==> v[m] == old(v)[m]);` | ✗ unknown |

The first probe works because the verifier sees `m != k`. That is what has to be known about an index before
"unchanged" follows for it.

### Two nested loops

**R5 · one invariant per loop** changes the **goal list**. The outer invariant covers the finished weeks,
`a < i`. The inner one covers the days of week `i` done so far, `b < j`. When the inner loop ends, `j` is 7,
and the two together are the outer invariant for `i + 1`. The inner loop knows neither the `requires` nor the
outer invariant nor `i < weeks`: restate what it needs. Placeholders: `v` holds `weeks * 7` entries;
return whether every one is at most 42.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|a: int, b: int\| 0 <= a < i && 0 <= b < 7 ==> #[trigger] v[a * 7 + b] <= 42,` | ✗ postcondition `ok ==> forall\|a: int, b: int\| 0 <= a < weeks && 0 <= b < 7 ==> #[trigger] v[a * 7 + b] <= 42` |
| off R5 `v.len() == weeks * 7,` | ✗ overflow `if v[i * 7 + j] > 42 {` · ✘ `i * 7 < 4294967296` |
| off R5 `i < weeks,` | ✗ overflow `if v[i * 7 + j] > 42 {` · ✘ `i * 7 < 4294967296` |
| off R5 `forall\|b: int\| 0 <= b < j ==> #[trigger] v[i * 7 + b] <= 42,` | ✗ invariant maintained `forall\|a: int, b: int\| 0 <= a < i && 0 <= b < 7 ==> #[trigger] v[a * 7 + b] <= 42` |

These loops only read `v`, so the finished weeks need no line in the inner loop: what is known before a loop
about a variable that the loop does not change is known again after it. W2 changes its `Vec`, and there the
line is needed.

### A fact for every index

**R6 · `assert forall|p: int| P implies Q by { … }`** changes the **context**: inside the braces `p` is one
arbitrary value and `P` is known. Prove `Q` for this `p` there, with the lemma calls it needs. Afterwards the
whole `forall` is known. Use it when each value needs its own lemma call. `#[trigger] v[p * n]` marks the
term that makes the verifier use the `forall` later: write the same term as the goal reads. Here it is
required, because Verus finds no trigger in `v[p * n]` by itself (last probe). In the exercise it is
optional: each `forall` there also contains a call of `life_cell`, and without the attribute Verus uses
that call as the trigger. Placeholders: every bottle has a number at most 42, so the first bottle of each
crate has one.

| Experiment | Verifier |
|---|---|
| probe `assert(v[p * n] <= 42);` | ✗ unknown |
| off R6 `r1_crates(p, q, n);` | ✗ assertion `assert forall\|p: int\| 0 <= p < q implies #[trigger] v[p * n] <= 42 by {` |
| probe `assert(forall\|p: int\| 0 <= p < q ==> v[p * n] <= 42);` | ✗ unknown (Verus stops before verifying: "Could not automatically infer triggers for this quantifier") |

The known `forall` is about indices `m` in `0 ..= v.len() - 1`. For `p * n` to be one of them, R1's fact is
needed for this `p`.

### Worked combinations

**W1 · R3 + R4:** from one buffer into a second one. `out[d]` becomes the distance run on the days around day
`d`. Every read is from `s`, which does not change. The loop changes `out`, so inside and after the loop only
the invariant describes it, even its length.

| Experiment | Verifier |
|---|---|
| off W1 `out.len() == s.len(),` | ✗ precondition `out.set(i, x);` · ✗ invariant maintained `forall\|d: int\| 0 <= d < i ==> #[trigger] out[d] == around(s@, d)` · ✗ postcondition `final(out).len() == s.len()` |
| off W1 `forall\|d: int\| 0 <= d < i ==> #[trigger] out[d] == around(s@, d),` | ✗ postcondition `forall\|d: int\| 0 <= d < s.len() ==> #[trigger] final(out)[d] == around(s@, d)` |
| off W1 `out.set(i, x);` | ✗ invariant maintained `forall\|d: int\| 0 <= d < i ==> #[trigger] out[d] == around(s@, d)` |

**W2 · R4 + R5:** fill a table of `weeks` rows of 7 entries. The write at `i * 7 + j` must leave the finished
weeks alone, so they are in the inner invariant too. The verifier proves this without a step, because
`a * 7 + b` with the literal 7 is linear: for `a < i` and `b < 7` it sees that the index is below `i * 7`.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|a: int, b: int\| 0 <= a < i && 0 <= b < 7 ==> #[trigger] t[a * 7 + b] == if a % 2 == 0 { b } else { 0 },` | ✗ invariant maintained `#[trigger] t[a * 7 + b] == if a % 2 == 0 { b } else { 0 }` |
| off W2 `forall\|b: int\| 0 <= b < j ==> #[trigger] t[i * 7 + b] == if i % 2 == 0 { b } else { 0 },` | ✗ invariant maintained `#[trigger] t[a * 7 + b] == if a % 2 == 0 { b } else { 0 }` |
| probe `assert(t[i * 7 + j] == if i % 2 == 0 { j as int } else { 0 });` | ✓ known |
| probe `assert(a * 7 + b < i * 7 + j);` | ✓ known |
| probe `assert(a * n + b < i * n + j);` | ✗ unknown |

The last two probes ask the same question about two widths. The exercise has the second kind, for every cell
written in an earlier row. That is the step W2 does not show.

## Traps

- **"Unchanged" is about indices.** After `next.set(…)` the verifier keeps `next[r * w + c]` only if it knows
  that `r * w + c` is not the index written. For a row above it does not know that by itself (W2, R6).
- **Test the row and the column, not the index.** Column `-1` of row `r` has the index of the last cell of row
  `r - 1`, which is inside the `Vec`. A test on the index alone would count that cell.
- **`i - 1` on a `usize` underflows at row 0.** Convert first: `i as i64`, then subtract (R3).
- **Write the product as `h * w`**, in the order of the `requires`. With `w * h` in the index lemma's
  `ensures`, the overflow error on the index of the read comes back.
- **The helper's `ensures` bounds the sum.** `alive` is 0 or 1, so 8 terms fit in a `u8`. Without the
  `ensures` each term may be 255.
- **The `requires` are forgotten in both loops** (R5): `w`, `h`, `cur.len()`, and `i < h` in the inner one.
- **`next.len()` must be in both invariants** (W1), although `set` never changes it.
- **`life_cell` takes `int`s:** write `w as int`, `h as int`, `i as int`. The bound variables of a `forall`
  are already `int`.
- **A live cell is any nonzero entry of `cur`**, not only 1. `next` gets exactly 0 or 1.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about products | `assert(F) by (nonlinear_arith) requires A;` | R1 |
| the same fact in several places | a `proof fn` with `requires A`, `ensures F`; call it in `proof { … }` | R1, R2 |
| an index without overflow and in range | first the fact "index `< v.len()`", then `v[p * n]` | R2 |
| read a position that may not exist | an `i64` position, a test for each side, then `s[d as usize]` | R3 |
| exec code with a spec fn's value | `fn f(…) -> (x: u8) ensures x == km(…)` | R3 |
| overwrite entry `k` | `v.set(k, x);` | R4 |
| the Vec before / after the call | `old(v)` / `final(v)` in `ensures` | R4 |
| the finished rows | `forall\|a: int, b: int\| 0 <= a < i && 0 <= b < 7 ==> #[trigger] t[a * 7 + b] == …` | R5, W2 |
| the current row so far | `forall\|b: int\| 0 <= b < j ==> #[trigger] t[i * 7 + b] == …` | R5, W2 |
| a `forall` whose cases each need a lemma | `assert forall\|p: int\| P implies Q by { lemma(p); }` | R6 |
| a Vec changed in a loop | `v.len() == …` in the invariant of every loop around the write | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
