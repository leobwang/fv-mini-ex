# M234 · Split-K partials add up to the full dot: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `int`; recursive spec
fns with `decreases`; induction in a proof fn (E010), which R1 recalls on a range;
`lemma_fundamental_div_mod` (E030, M229 R4) and `lemma_mul_is_distributive_add_other_way`
(M229 R2), which R3 and R2 recall. **New here:** induction over an index range `[lo, hi)`, where
you choose which end moves (R1); a product fact under a `min` clamp (W1); freeing an induction
count that is also a shape parameter, with a helper lemma of your own (W2); and the split-K model:
the K range of one dot product cut into `splits` slices of `chunk = cdiv(K, splits)` elements,
clamped at `K`, one partial per slice, then summed.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M234` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing recursive call (R1), lemma call (R2, R3) or helper call (W2) |
| recursive function must have a decreases clause | a `proof fn` calls itself and has no `decreases`; Verus stops before verifying anything | `decreases e,` between the `ensures` and the body (R1) |
| could not prove termination (on a recursive call) | the `decreases` measure is not smaller at that call, or not `>= 0` | call the lemma on a smaller range, under the `if` that rules out the empty case (R1) |
| precondition not satisfied (on a lemma call) | the callee's `requires` are not known at the call (for a range lemma: its bounds in order) | call the lemma that supplies them first; the error points at the `requires` clause that failed |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |

In the trees Verus writes every parameter as `old(x)`, also for a by-value parameter: `old(r)` is
just `r`.

---

## Part 1 · `lemma_dot_split`

Statement: for `lo <= mid <= hi`, `dot(a, b, lo, hi) == dot(a, b, lo, mid) + dot(a, b, mid, hi)`.
A dot over a range is the dot over its left part plus the dot over its right part. `dot` peels off
its first element: for `lo < hi` it is `a[lo] * b[lo] + dot(a, b, lo + 1, hi)`, and `0` when
`lo >= hi`.

### Induction over a range

**R1 · a recursive proof fn: `decreases e` plus a call on a smaller range** changes the
**goal list** and then the **context**. With `decreases e` (written between the `ensures` and the
body) the lemma may call itself; each call adds the goal that `e` is smaller at the call and still
`>= 0`, and afterwards the call's `ensures` at those arguments (the induction hypothesis) is known.
The verifier unfolds a spec fn like `lit` one level by itself (first probe), never a whole range
(second probe). So a fact about every range is a recursion: unfold one element, then call the
lemma on what is left. Which argument moves follows from the definition: `lit` (like `dot`)
peels off the element at `lo`, so the call moves `lo` up by one. Placeholders:
`lit(px, lo, hi)` = the number of nonzero entries of `px` in `[lo, hi)`, the bound
`lit(px, lo, hi) <= hi - lo`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases hi - lo,` | ✗ termination `proof fn r1_lit_bound(px: Seq<int>, lo: int, hi: int)` |
| probe `assert(lit(px, lo, hi) == (if px[lo] != 0 { 1int } else { 0int }) + lit(px, lo + 1, hi));` | ✓ known |
| probe `assert(lit(px, lo + 1, hi) <= hi - lo - 1);` | ✗ unknown |
| probe `r1_lit_bound(px, lo, hi);` | ✗ termination `r1_lit_bound(px, lo, hi);` |
| off R1 `r1_lit_bound(px, lo + 1, hi);` | ✗ postcondition `lit(px, lo, hi) <= hi - lo` |

The first row is Verus's "recursive function must have a decreases clause": the file is rejected
before anything is verified. The `probe` call on the same range is "could not prove termination".
In the exercise the lemma has three range arguments: decide which one the peeled element moves,
and which ones must stay fixed so that the call's `requires` still hold.

## Part 2 · `lemma_slice_len`

Statement: with `c = cdiv(k, splits)` and slice `s` running from `k_start(s, k, splits) =
min(s * c, k)` to `k_start(s + 1, k, splits)`, the slice never ends before it starts, and it holds
at most `c` elements. Why it holds: `(s + 1) * c == s * c + c` with `c >= 0`, and clamping both ends
at `k` cannot make the gap negative or larger.

### Products of unknowns

**R2 · `lemma_mul_is_distributive_add_other_way(x, y, z);`** (vstd::arithmetic::mul) changes the
**context**: afterwards `(y + z) * x == y * x + z * x` is known. The sum stands on the left of the
product, and `x`, the factor on the right, is the first argument. To the verifier `(r + h) * w`
and `r * w` are two unrelated opaque numbers until this lemma links them. Placeholders:
`r h w: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((r + h) * w == r * w + h * w);` | ✗ unknown |
| off R2 `lemma_mul_is_distributive_add_other_way(w, r, h);` | ✗ postcondition `(r + h) * w == r * w + h * w` |

### Worked combination

**W1 · R2 + min clamping:** two scanlines of pitch `w >= 0`, starting at row `r`, clipped to a
buffer of `len` bytes (`clip(x, len) = min(x, len)`). Their clipped extent from `clip(r * w, len)`
to `clip((r + 2) * w, len)` never runs backwards and holds at most `2 * w` bytes. The verifier
splits the `clip` cases by itself (`if x < len`); the one missing fact is the link between `r * w`
and `(r + 2) * w` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mul_is_distributive_add_other_way(w, r, 2);` | ✗ postcondition `clip((r + 2) * w, len) - clip(r * w, len) <= 2 * w` · ✗ postcondition `clip(r * w, len) <= clip((r + 2) * w, len)` · ✘ `clip(old(r) * old(w), old(len)) <= clip((old(r) + 2) * old(w), old(len))` |

The exercise has the same shape for one slice instead of two rows. `c >= 0` is known by itself
there: `cdiv`'s numerator is `>= 0` when `k >= 0` and `splits >= 1`.

## Part 3 · `split_k`

Statement: for `splits >= 1`, `total(a, b, splits, splits) == dot(a, b, 0, K)` with `K = a.len()`.
Summing the partials of all `splits` slices gives the full dot. This is what makes split-K correct:
each split (a CUTLASS threadblock with its own `k` tile offset, or a Triton program with its own
`pid_k`) computes one partial, and the reduction adds them. The model counts `chunk` in elements;
CUTLASS rounds it up to whole K-tiles of depth `kK` (the model is the case `kK = 1`).

### Freeing the count

**W2 · R1 when the count is also a shape parameter.** `total(a, b, j, splits)` adds the first `j`
partials; the goal uses `splits` for both `j` and the slice shape. A recursive call at
`splits - 1` would change every slice, so the induction hypothesis would be about other slices.
The fix is a helper lemma of your own, outside the spec regions, with the count free and the shape
fixed. Prove it by recursion on the count (R1), then call it once at the count you need. In the
guide, `diag(px, j, n)` counts the lit pixels among the first `j` diagonal pixels of an `n x n`
framebuffer (pixel `(i, i)` is `px[i * n + i]`). The goal `diag(px, n, n) <= n` cannot recurse on
`n`, and the helper `diag(px, j, n) <= j` recurses on `j` alone.

| Experiment | Verifier |
|---|---|
| off W2 `w2_diag_prefix(px, j - 1, n);` | ✗ postcondition `diag(px, j, n) <= j` |
| off W2 `w2_diag_prefix(px, n, n);` | ✗ postcondition `diag(px, n, n) <= n` |

The exercise's helper is longer: its `ensures` relates the first `j` partials to a dot range that
ends where slice `j` starts, and its recursive step glues one more slice on with Part 1, whose
`requires` needs Part 2.

### The last slice ends at K

**R3 · `lemma_fundamental_div_mod(a, d);`** (vstd::arithmetic::div_mod, requires `d != 0`) changes
the **context**: afterwards `a == d * (a / d) + a % d` is known. For a divisor that is a variable,
the verifier knows only `0 <= a % d < d` by itself (first probe). Together with the identity, that
bound says `d * (a / d)` is more than `a - d`: a quotient times its divisor falls short of the
numerator by less than one divisor. To bound `d * q` for a quotient `q`, call the lemma at `q`'s
own numerator and divisor. Placeholders: `a d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= a % d < d);` | ✓ known |
| probe `assert(a - d < d * (a / d));` | ✗ unknown |
| off R3 `lemma_fundamental_div_mod(a, d);` | ✗ postcondition `a - d < d * (a / d)` |

## Traps

- **`dot` unfolds one element, never a range** (R1). Without the recursive call in Part 1 the
  error is "postcondition not satisfied", even though the equation is true.
- **`decreases` goes outside the frozen region**: between `// END SPEC` and the `{` of the body.
  Without it Verus stops with "recursive function must have a decreases clause" and verifies
  nothing.
- **`split_k` cannot recurse on `splits`** (W2). The count and the slice width share that
  variable; a helper with a free count `j` and a fixed `splits` can.
- **`lemma_dot_split` needs its three bounds in order.** In the helper, calling it before the
  slice is known to be well ordered gives "precondition not satisfied" on the call. Part 2 gives
  that order.
- **Argument order in the distributive lemma.** `lemma_mul_is_distributive_add_other_way(x, y, z)`
  is about `(y + z) * x`: the common factor comes first (R2). In `k_start` the slice index is on
  the left of the product (`s * cdiv(k, splits)`).
- **Division by a variable is not automatic** (R3). `splits * cdiv(K, splits) >= K` is true, but
  the verifier needs the division identity to see it.
- **Trailing slices are empty, not out of range.** Once `s * chunk >= K`, `k_start` clamps both ends
  to `K` and the partial is `dot(a, b, K, K) == 0`, which unfolds by itself. With K = 9 and
  splits = 4: chunk = 3 and slices `[0,3) [3,6) [6,9) [9,9)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every range `[lo, hi)` | recursive `proof fn` with `decreases hi - lo,` and, under `if lo < hi`, a call at `lo + 1` | R1 |
| split `(y + z) * x` | `lemma_mul_is_distributive_add_other_way(x, y, z);` gives `y * x + z * x` | R2 |
| a gap between two clamped products | the distributive lemma; the `min` cases split by themselves | W1 |
| `d * (a / d) > a - d` for a variable `d` | `lemma_fundamental_div_mod(a, d);` (needs `d != 0`) | R3 |
| a goal `f(n, n)` with `n` both the count and the shape | a helper `f(j, n)` for every `j >= 0`, by recursion on `j`, then the helper at `j = n` | W2 |
| slice `s` of `splits` over `[0, K)` | `[min(s * chunk, K), min((s + 1) * chunk, K))`, `chunk = cdiv(K, splits) = (K + splits - 1) / splits` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
