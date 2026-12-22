# M283 · Flux-form diffusion conserves mass exactly: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or functions **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `i32`, `Vec` and
its view `v@`, `spec fn`, `proof fn`, arithmetic in spec code on `int`. **New here:** `>>` on signed
integers and `by (bit_vector)`; the neighbour of an index on a ring; a `Vec` that equals a spec fn entry
by entry; induction by a recursive lemma call; telescoping sums, and stating a lemma with what is left
over.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M283` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | on entries: a range for every entry in the invariant (R2); on a shifted value: say what the shift is (R1); on an index: a branch for the end of the ring (R3) |
| precondition not satisfied, at a read `u[j]` | `j < u.len()` is not known there | a branch for the end of the ring (R3) |
| invariant not satisfied at end of loop body, on "every entry pushed so far is right" | the entry just pushed is not known to be what the rule says, or the length of the Vec is not known | compare the pushed value with the rule (R1, R4); an invariant for the length (R4) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | in an exec fn: an invariant (R4); in a lemma: the recursive call (R5), or a stronger statement (R6) |
| no method named `spec_shr` found for struct `vstd::prelude::int` | a difference stands before `>>` in an assert; in spec code it is an `int`, which has no shift | store the difference in an `i32` variable first (R1) |
| recursive function must have a decreases clause | a lemma calls itself without `decreases` | `decreases k` (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `w.len()` as `spec_vec_len(w)`, `w[j]` as `w.view().index(j)`, unnamed values
as `tmp%`, and a parameter `c` of an `ensures` clause as `old(c)`. Index checks appear twice: once for
a 32-bit and once for a 64-bit `usize`.

---

## Part 1 · `diffuse_step`

Statement: from the amounts `u` in the cells of a ring, compute a new `Vec` `v` of the same length with
`v[i] == diffuse(u@, i)` for every cell: the old amount, minus the flux over the edge to the next cell,
plus the flux over the edge from the cell before. A flux is a quarter of a difference, rounded down. All
exec arithmetic is on `i32`, so each `+` and `-` must be shown to fit. `v` must be `wf` again; the
verifier derives that from the clause about `diffuse`, with no help.

The guide's object is a card game at a round table with `n >= 2` seats. `c[i]` is the score of seat `i`,
within `±C_MAX` (the predicate `ok`). The partner of a seat sits two seats further round.

### Rounding down

**R1 · `assert((d >> k) == d / 2^k) by (bit_vector);`** changes the **context**. `/` in spec code
rounds down, and so does exec `>>` on a signed integer. But the verifier gives `d >> 1` no arithmetic
meaning until this assert, which a separate solver for fixed-width integers proves for every `d`. Exec
`/` rounds toward zero: `-1 / 2` is `0` in exec code and `-1` in spec code. Write the assert on a
variable: in spec code `a - b` is an unbounded `int`, which has no `>>`, and a `Vec` entry is rejected too.
Placeholders: `a b: i32`, `d = a - b`, `k = 1`, so `2^k = 2`.

| Experiment | Verifier |
|---|---|
| probe `let bad = d / 2; assert(bad == (a - b) / 2);` | ✗ unknown |
| probe `assert((d >> 1) == d / 2);` | ✗ unknown |
| off R1 `assert((d >> 1) == d / 2) by (bit_vector);` | ✗ postcondition `r == (a - b) / 2` |

### Reading several entries

**R2 · a predicate with a range for every entry, as an invariant** changes the **context** of the loop
body. The function's `requires` are not known inside a loop, so `ok(c@)` is restated, although the loop
never changes `c`. Then every read `c[j]` brings its own range, and the difference of two entries is
known to fit. Placeholders: `c: &Vec<i32>`; `ok(c@)` says `-C_MAX <= c[j] <= C_MAX` for all `j`.

| Experiment | Verifier |
|---|---|
| off R2 `ok(c@),` | ✗ overflow `let d = c[i] - c[i - 1];` · ✘ `tmp% - tmp% < 2147483648` |
| probe `assert(-C_MAX <= d <= C_MAX);` | ✗ unknown |

A difference has twice the range of an entry, which still fits an `i32` here.

### Neighbours on a ring

**R3 · an `if` with one branch per case of the ring** proves the **goal** "this is the spec's index", and
keeps each branch in range: a branch is checked knowing its condition. Without the `if`, the index leaves
`0 .. n - 1` at one end of the ring: the two probes compute each branch without its condition. The
condition is exec code as well, and it is computed for every `i`, before a branch is chosen. So its `n - 2`
must not go below 0, and `2 <= n` is needed (`off R3`). Placeholders: `n i: usize`, the partner two seats
further round.

| Experiment | Verifier |
|---|---|
| off R3 `2 <= n,` | ✗ overflow `if i < n - 2 { i + 2 } else { i - (n - 2) }` · ✘ `0 <= n - 2` |
| probe `let bad = i + 2;` | ✗ overflow `let bad = i + 2;` · ✘ `i + 2 < 4294967296` |
| probe `let bad = i - (n - 2);` | ✗ overflow `let bad = i - (n - 2);` |

The `✘` line of the first probe is about an index near the maximum of `usize`. The exercise's step is 1, in
both directions. In `for i in 0..u.len()` the body knows `i < u.len()`.

### A result that is right entry by entry

**R4 · `w.len() == i` and `forall|j: int| 0 <= j < i ==> w[j] == (rule for j)`** change the **goal
list**: every pass must keep both. The length says where the next push lands, and a push leaves the
earlier entries unchanged. The rule may read any entry of the input, also ones after `i`, because the loop
does not change the input. Placeholders: `w: Vec<bool>`, the rule `c[j] > c[0]`.

| Experiment | Verifier |
|---|---|
| off R4 `w.len() == i,` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == (c[j] > c[0])` · ✗ postcondition `w.len() == c.len()` · ✘ `spec_vec_len(w) == spec_vec_len(old(c))` |
| off R4 `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == (c[j] > c[0]),` | ✗ postcondition `forall\|j: int\| 0 <= j < c.len() ==> #[trigger] w[j] == (c[j] > c[0])` · ✘ `w.view().index(j)` |
| probe `assert(w[i as int] == (c[i as int] > c[0]));` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a new `Vec` with `w[j] == lead(c@, j)`, half the lead of seat `j` over its
partner, rounded down. The rule reads two seats. Placeholders: `c: &Vec<i32>`, the partner's index `p`,
the difference `d`.

| Experiment | Verifier |
|---|---|
| off W1 `ok(c@),` | ✗ overflow `let p = if i < c.len() - 2 { i + 2 } else { i - (c.len() - 2) };` · ✗ overflow `let d = c[i] - c[p];` |
| off W1 `w.len() == i,` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == lead(c@, j)` · ✗ postcondition `w.len() == c.len()` |
| off W1 `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == lead(c@, j),` | ✗ postcondition `forall\|j: int\| 0 <= j < c.len() ==> #[trigger] w[j] == lead(c@, j)` · ✘ `w.view().index(j) == lead(old(c).view(), j)` |
| probe `assert(d / 2 == lead(c@, i as int));` | ✓ known |
| probe `assert((d >> 1) == lead(c@, i as int));` | ✗ unknown |
| off W1 `assert((d >> 1) == d / 2) by (bit_vector);` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == lead(c@, j)` |

The two probes show where the gap is: the verifier follows the index and the difference by itself, and
only the shift needs a step. In an `assert`, `d / 2` is the spec's division. In the exercise the
shifted values are also added, so a missing shift fact shows up as an overflow error there.

---

## Part 2 · `mass_conserved`

Statement: when every entry of `v` is what `diffuse` says, `total(v, n) == total(u, n)` for the ring
of `n` cells. `total(s, k)` adds up the first `k` entries of `s`, by recursion on `k`. The claim is false
for the first `k < n` cells alone: dye flows over the two ends of that stretch.

### Induction

**R5 · a call of the lemma inside its own proof** changes the **context**: it adds the lemma's `ensures`
for `k - 1`, the induction hypothesis. `decreases k` makes the recursion legal, and `if k > 0` keeps
`k - 1` in range. The verifier unfolds `sum(b, k)` by one term by itself, because `sum(b, k)` appears in
the goal. Placeholders: `a b: Seq<int>` with `b[j] == 2 * a[j]`.

| Experiment | Verifier |
|---|---|
| probe `assert(k > 0 ==> sum(b, k) == sum(b, k - 1) + b[k - 1]);` | ✓ known |
| probe `assert(sum(b, k) == 2 * sum(a, k));` | ✗ unknown |
| off R5 `if k > 0 { r5_doubled(a, b, k - 1); }` | ✗ postcondition `sum(b, k) == 2 * sum(a, k)` |

### A sum in which almost everything cancels

**R6 · a lemma about the first `k` terms, with what is left over** changes the **context** of its caller.
On a round trip the climbs add up to 0, but after `k` stretches they do not, so "the sum is 0" has no
induction. What holds for every `k` is `climb(h, k) == h[k] - h[0]`: each height in between is added
once and subtracted once (the sum "telescopes"). This has an easy induction, and for the round trip the
two remaining terms cancel. To find such a statement, write out the first two or three terms and cross
out what cancels. Placeholders: heights `h: Seq<int>`, `0 <= k < h.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `climb(h, k) == h[k] - h[0],` | ✗ postcondition `climb(h, h.len() - 1) == 0` |
| probe `assert(climb(h, k) == 0);` | ✗ unknown |
| off R6 `r6_first_k(h, h.len() - 1);` | ✗ postcondition `climb(h, h.len() - 1) == 0` |

In the first two rows the error is in the caller and in the lemma, in this order: without its `ensures`
the lemma tells the caller nothing.

### Worked combination

**W2 · R5 + R6:** two sums that differ by a leftover. Each day a tank is filled with what was used plus
the change of its level. Over `k` days, `filled` adds up to `used` plus the change from the first level to
the last. Placeholders: `level`, `used`, `filled: Seq<int>`, `level` with one more entry.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|j: int\| 0 <= j < used.len() ==> #[trigger] filled[j] == used[j] + level[j + 1] - level[j],` | ✗ postcondition `sum(filled, k) == sum(used, k) + level[k] - level[0]` |
| off W2 `if k > 0 { w2_tank(level, used, filled, k - 1); }` | ✗ postcondition `sum(filled, k) == sum(used, k) + level[k] - level[0]` |
| probe `assert(sum(filled, k) == sum(used, k));` | ✗ unknown |

In the exercise the cells form a ring, so the two leftover terms have to be named with ring indices, and
they must cancel at `k = n`.

## Traps

- **Exec `/ 4` is not the spec's `/ 4`** on a negative difference. There is then no overflow error, only
  "invariant not satisfied at end of loop body" on the entries (R1).
- **Write a `by (bit_vector)` assert on a variable.** With a plain difference `(x - y) >> 2` Verus stops
  with "no method named `spec_shr` found", because `x - y` is an `int` in spec code. With an entry `u[j]`
  of a `Vec` it stops with "unsupported for bit-vector". A difference of two `i32` variables that is cast
  back, `((x - y) as i32) >> 2`, is accepted (R1).
- **Round each flux, not their difference.** `(left - right) >> 2` is the other textbook form of the
  GOAL. It is a different number, and the entries' invariant fails.
- **`i - 1` underflows at `i == 0`**, although the spec's `pv` is fine there: a `usize` has no `-1` (R3).
- **`forall|i: int| 0 <= i < i ==> …` says nothing.** An `ensures` clause that binds `i`, copied into
  `for i in …`, hides the loop index: no number is below itself, so the invariant always holds and the
  errors are those of a missing invariant. Give the bound variable another name (R4).
- **`requires` are forgotten inside loops** (R2). The loop does not change `u`, but `wf(u@)` must still be
  an invariant.
- **A lemma without its leftover terms is false**, not just hard. Try `k = 1` on paper, with
  `u = [8, 0, 0]` and `v = [4, 2, 2]`.
- **Start the induction at `k = 0`.** The verifier unfolds `total(v, k)` by one step only. In a lemma for
  `k >= 1` the case `k = 1` therefore needs `assert(total(u, 0) == 0 && total(v, 0) == 0);`.
- **A lemma does not see the `requires` of its caller.** The rule for the entries of `v` must stand in
  its own `requires`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| divide a signed difference by 2, rounding down | `let d = a - b; assert((d >> 1) == d / 2) by (bit_vector);` then `d >> 1` | R1 |
| a range for every entry inside a loop | restate the predicate: `invariant ok(c@)` | R2 |
| an index that wraps round | `if i < n - 2 { i + 2 } else { i - (n - 2) }` | R3 |
| "every entry pushed so far is right" | `invariant w.len() == i, forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == …` | R4 |
| induction on `k` | `decreases k` and `if k > 0 { lemma(…, k - 1); }` | R5 |
| a sum of differences | `climb(h, k) == h[k] - h[0]`, for every `k` | R6 |
| a claim that holds only at the end | a lemma for every `k` with the leftover, then call it at the end | R6 |
| two sums that differ by a leftover | `sum(filled, k) == sum(used, k) + level[k] - level[0]` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
