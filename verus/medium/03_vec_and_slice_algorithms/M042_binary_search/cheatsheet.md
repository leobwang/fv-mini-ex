# M042 · Binary search: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Option` and `match`, `spec fn`, `proof fn`.
**New here:** `decreases` on a `while` loop, a window `[lo, hi)` with ruled-out regions, restating
a quantified `requires` (sortedness) in the invariant, the overflow-safe midpoint.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M042` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| loop must have a decreases clause | a `while` loop has no termination measure; Verus stops before proving anything | add `decreases e` after the invariants (R1) |
| decreases not satisfied at end of loop | one pass does not make the measure smaller, or it may go below 0 | pick a measure every branch shrinks (`hi - lo`) |
| postcondition not satisfied (`failed this postcondition`, with `at this exit` on a `return`) | at that exit the verifier cannot prove the `ensures`; with `match r` it is the arm for the value returned there | an invariant that supplies the missing fact (R2) |
| precondition not satisfied, `failed precondition` in `std_specs/vec.rs` | `v[i]` needs `i < v.len()`, which is not known | a bound in the invariant: `hi <= v.len()` (R2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a missing fact in the invariant, often a restated `requires` (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | the midpoint `lo + (hi - lo) / 2` (R4), or a bound |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met | a spec-side `v[i]` whose index is not known to be in range: information, not an error | nothing, unless an error comes with it |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(x)` is parameter `x` at the start of the function (here the same as `x`, since nothing is
mutated).

---

## Part 1 · `binary_search`

Statement: `v` is sorted (`v[i] <= v[j]` whenever `i < j`). Return `Some(i)` with `i < v.len()` and
`v[i] == key`, or `None` when no entry of `v` equals `key`.

### The loop must end

**R1 · `decreases e` on a `while` loop** changes the **goal list**: every pass must make `e`
smaller and keep it `>= 0`, so the loop ends. A `while` loop without one is rejected before any
proof starts. The measure may shrink by different amounts on different passes (in the guide `x`
halves; in a window search either `lo` grows or `hi` drops, and `hi - lo` shrinks both ways).
Placeholders: `n: u64`, the halving `x: u64`, a step counter `steps`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases x,` | ✗ termination `while x > 0` |
| probe `assert(x == 0);` | ✓ known |

### The window and what lies outside it

**R2 · a window `[lo, hi)` with ruled-out regions** changes the **goal list**. The invariant says
where the window lies, `lo <= hi <= v.len()`, so `v[lo]` and `v[hi - 1]` are valid indices while
`lo < hi`. It also says what is known outside the window: every index left of `lo`, and every index
from `hi` on, has been ruled out (`forall|i: int| 0 <= i < lo ==> …`,
`forall|i: int| hi <= i < v.len() ==> …`). When the loop stops, `lo == hi`, and the two regions
together cover all of `v`: that is the "not found" arm of a `match r` postcondition. An early
`return Some(…)` inside the loop is checked against the `Some` arm right there. Placeholders:
`v: &Vec<u64>`, "ruled out" = even; the window shrinks from both ends.

| Experiment | Verifier |
|---|---|
| off R2 `lo <= hi <= v.len(),` | ✗ postcondition `return Some(lo);` · ✗ precondition `if v[lo] % 2 == 1 {` · ✗ precondition `v[hi - 1]` · ✘ `i < spec_vec_len(old(v))` |
| off R2 `forall\|i: int\| 0 <= i < lo ==> v[i] % 2 == 0,` | ✗ postcondition `None => forall\|i: int\| 0 <= i < v.len() ==> v[i] % 2 == 0,` · ✘ `old(v).view().index(i) % 2 == 0` |
| off R2 `forall\|i: int\| hi <= i < v.len() ==> v[i] % 2 == 0,` | ✗ postcondition `None => forall\|i: int\| 0 <= i < v.len() ==> v[i] % 2 == 0,` · ✘ `old(v).view().index(i) % 2 == 0` |
| probe `assert(lo == hi);` | ✓ known |

Without the bounds the verifier no longer knows `lo < v.len()`: the reads `v[lo]` and `v[hi - 1]`
fail, and so does `i < v.len()` in the `Some` arm at `return Some(lo)`. Without either region the
`None` at the end fails, and the `✘` names the element it cannot rule out.

### Sortedness carries one comparison to a range

**R3 · a quantified `requires` restated in the invariant** changes the **context** inside the loop.
Loops do not see the function's `requires` (loop isolation, as in ANNOTATION_EFFECTS.md), so a fact
the loop needs is copied into the invariant, where it holds trivially at the start. For a sorted
`Vec` that fact does real work: from one comparison `v[m] < key` and `v[i] <= v[m]` for `i < m`, it
gives `v[i] < key` for every `i <= m` without reading them. That is how a loop can rule out many
entries at once. Placeholders: a sorted `v: &Vec<u64>`, a `key`; the loop skips two entries per
pass after looking only at the second.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|a: int, b: int\| 0 <= a < b < v.len() ==> v[a] <= v[b],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] < key,` |
| probe `assert(v[i as int] < key);` | ✓ known |
| probe `assert(v[i + 2] < key);` | ✗ unknown |

`v[i]` was never read, yet it is known to be below `key`: sortedness and the loop guard
`v[i + 1] < key` give it. `v[i + 2]` is past the entry compared, so nothing is known about it.

### The midpoint

**R4 · the midpoint `lo + (hi - lo) / 2`** changes the **goal**: exec `lo + hi` on `usize` must stay
below `2^64` (or `2^32`: Verus checks both sizes of `usize`), which nothing guarantees. `hi - lo`
cannot underflow when `lo <= hi`, and the midpoint lies in `[lo, hi)` only when the window is not
empty, `lo < hi`; in a `while lo < hi` loop the guard gives it. Placeholders: `v: &Vec<u64>`,
`lo hi: usize` with `hi <= v.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `lo < hi,` | ✗ overflow `let mid = lo + (hi - lo) / 2;` · ✗ precondition `v[mid]` · ✗ postcondition `exists\|k: int\| lo <= k < hi && x == v[k],` |
| probe `let bad = (lo + hi) / 2;` | ✗ overflow `let bad = (lo + hi) / 2;` · ✘ `lo + hi < 4294967296` · ✘ `lo + hi < 18446744073709551616` |
| probe `assert(lo <= mid < hi);` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R4:** the smallest `x` with `3 * x >= t` (given `t <= 3 * n`), by bisection on
numbers instead of a `Vec`. The answer lies in `[lo, hi]`: `3 * hi >= t` says `hi` is big enough,
and `lo == 0 || 3 * (lo - 1) < t` says everything left of `lo` is too small (R2's two regions, here
as one fact each). Each pass halves the window at the midpoint (R4), keeping `hi = mid` or moving
`lo = mid + 1`, so `hi - lo` shrinks (R1). At `lo == hi` the two facts meet.

| Experiment | Verifier |
|---|---|
| off W1 `3 * hi >= t,` | ✗ postcondition `3 * x >= t,` · ✘ `3 * x >= old(t)` |
| off W1 `lo == 0 \|\| 3 * (lo - 1) < t,` | ✗ postcondition `x == 0 \|\| 3 * (x - 1) < t,` · ✘ `3 * (x - 1) < old(t)` |
| off W1 `decreases hi - lo,` | ✗ termination `while lo < hi` |

The exercise is W1's bisection on a sorted `Vec`: the two regions become the R2 foralls over
indices, sortedness restated (R3) lets one comparison at `v[mid]` rule out a whole half, and an
equal `v[mid]` returns early.

## Traps

- **Loops do not see `requires`** (R3). Restate sortedness in the invariant; without it the region
  invariants are "not satisfied at end of loop body", although they are true.
- **`(lo + hi) / 2` can overflow `usize`** and Verus rejects it (R4). Write `lo + (hi - lo) / 2`.
- **`hi` is exclusive.** After `v[mid] > key` the new window is `hi = mid` (index `mid` is ruled
  out by the right region `hi <= i`); after `v[mid] < key` it is `lo = mid + 1`. `lo = mid` can
  loop forever: "decreases not satisfied at end of loop". `hi = mid - 1` underflows at `mid == 0`
  and breaks `lo <= hi`.
- **A `while` loop needs `decreases`** (R1): without it Verus reports "loop must have a decreases
  clause" and verifies nothing else.
- **Spec code indexes with `int`.** For a `usize` `i`, `v[i]` in an `ensures` or `assert` is a
  type error ("mismatched types"): write `v[i as int]`. The invariants quantify over `i: int`, so
  they need no cast.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `while` loop that ends | `while lo < hi invariant … decreases hi - lo, { … }` | R1 |
| a window and where it lies | `invariant lo <= hi <= v.len(),` | R2 |
| what lies left / right of the window | `forall\|i: int\| 0 <= i < lo ==> …`, `forall\|i: int\| hi <= i < v.len() ==> …` | R2 |
| "not found" at the end | the two regions at `lo == hi` cover `v` | R2 |
| sortedness inside the loop | restate the `requires` forall in the invariant | R3 |
| a midpoint that cannot overflow | `let mid = lo + (hi - lo) / 2;` | R4 |
| bisection, end to end | W1 | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
