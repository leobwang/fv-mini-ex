# M043 · Lower bound in a sorted slice: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u32`/`u64`/`usize`, `Vec` and its view `v@`, `spec fn`, and M042's window `[lo, hi)`
with ruled-out regions. **New here:** a read-only slice parameter `&[u64]` (R1) and the
partition point (R3): a window loop with no early exit whose two regions pin the result from both
sides. Restating a `requires` fact in the invariant is M042's R3; only giving it a name (`sorted`)
is new (R2). R4 (midpoint) and R5 (`decreases`) repeat M042's R4 and R1 on this window.

`tools/guide_sync.py --verify FILE` (or `--folder PATH`) verifies a scratch copy; `tools/check-file`
rejects copies. Otherwise the SKELETON's checkpoint experiments edit `problem.rs` in place.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M043` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | a region invariant (R3), or no early return |
| precondition not met: index in bounds for this access | a slice read `s[i]` where `i < s.len()` is not known | the window bounds `lo <= hi <= s.len()` in the invariant (R1, R3), or `lo < hi` for the midpoint (R4) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | restate `sorted(s@)` (R2), or fix the update of `lo`/`hi` |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | `lo + (hi - lo) / 2` (R4) |
| loop must have a decreases clause | a `while` loop has no `decreases`; Verus stops before verifying anything | `decreases hi - lo,` (R5) |
| decreases not satisfied at end of loop | some pass does not shrink the measure (`lo = mid` on a one-index window) | `lo = mid + 1` (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (pointing into `slice.rs`) | a spec-code `s[i]` whose range condition is not known there. Not an error: it is printed only beside a real error in the same function | fix the real errors; the note goes with them |

In the trees Verus writes a parameter as `old(…)`: `old(s)`, `old(key)`. That is its value on
entry; `s` is a shared reference `&[u64]`, which the function cannot change, so `old(s)` is just
`s`. `s[k]` is written `old(s).view().index(k)`. `s.len()` is written
`old(s).len%returns_clause_autospec()` in a postcondition tree and `length(s)` in an index-bounds
tree. A chained comparison is unfolded through `let tmp%% = … in` bindings: each `tmp%%` is a new
name, bound in order to the operands, so
`let tmp%% = r in let tmp%% = i in let tmp%% = old(s).len%returns_clause_autospec() in tmp%% <= tmp%% && tmp%% < tmp%%`
reads `r <= i && i < s.len()`. In an index-bounds tree, `tmp%` is the index being checked.

---

## Part 1 · `lower_bound`

Statement: `sorted(t)` says `t[i] <= t[j]` whenever `i < j`. Given a sorted slice `s` and a `key`,
return `r <= s.len()` with every entry left of `r` below `key` and every entry from `r` on at least
`key`. That is the first index whose entry is `>= key` (with duplicates of `key`, the first of
them), `s.len()` when every entry is smaller, and `0` for an empty slice. Both sides are pinned,
so exactly one `r` is right.

### Reading a slice

**R1 · a slice parameter `s: &[bool]` and a read `s[i]`** change the **goal**, then the
**context**. The read adds the goal `i < s.len()`, reported as "precondition not met: index in
bounds for this access"; afterwards the value read is `s@[i]`. In spec code `s.len()` is
`s@.len()` and `s[k]` (with `k: int`) is `s@[k]`, so a `usize` index is written `s@[i as int]` or
`s[i as int]`. A `&[T]` cannot be written to, so nothing about `s` changes in a loop.
Placeholders: `s: &[bool]`, `i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `i < s.len(),` | ✗ precondition `s[i]` · ✘ `tmp% < (length(s))` |
| probe `assert(s@.len() == s.len());` | ✓ known |
| probe `let c = s[i + 1];` | ✗ precondition `let c = s[i + 1];` · ✘ `tmp% < (length(s))` |

### A named predicate inside a loop

**R2 · `latched(s@)` restated in the invariant** changes the **context** inside the loop. A
`requires` is known at the start of the function, but not inside a loop (loop isolation). The
loop needs the predicate to carry one read to a neighbour: `!s[i + 1]` gives `!s[i]`, because an
on flag at `i` would force `s[i + 1]` on. `latched` is a non-recursive spec fn, so wherever
`latched(s@)` is known its `forall` is known too: no unfolding step. Placeholders: the guide's
`latched(t)` (once a flag is on, every later flag is on), `s: &[bool]`.

| Experiment | Verifier |
|---|---|
| off R2 `latched(s@),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> !s[k],` |
| probe `assert(!s[i as int]);` | ✓ known |
| probe `assert(!s[i + 2]);` | ✗ unknown |

In the exercise the predicate is `sorted(s@)`: from `s[mid] < key` it gives `s[k] < key` for every
`k` up to `mid`, and from `key <= s[mid]` it gives `key <= s[k]` for every `k` from `mid` on.

### The partition point

**R3 · two decided regions that meet** change the **goal list**. A window `[lo, hi)` holds the
indices not decided yet. The invariant says what is known outside it: every index left of `lo` is
on one side of the split, every index from `hi` on is on the other. There is no early exit: each
pass decides at least one index, and when `lo == hi` the regions meet, so `lo` is the split, pinned
from both sides. Placeholders: `s: &[bool]` with `latched(s@)`; the split is the first on flag. Here the
window shrinks by one index per pass: an off flag at `lo` joins the left region; an on flag at `lo`
means (by `latched`) that the flag at `hi - 1` is on, and that one joins the right region.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|k: int\| 0 <= k < lo ==> !s[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < r ==> !s[k],` · ✘ `!(old(s).view().index(k))` |
| off R3 `forall\|k: int\| hi <= k < s.len() ==> s[k],` | ✗ postcondition `forall\|k: int\| r <= k < s.len() ==> s[k],` · ✘ `old(s).view().index(k)` |
| probe `assert(lo == hi);` | ✓ known |

`lo == hi` comes from `lo <= hi` in the invariant and the negated guard `!(lo < hi)`.

### Halving the window

**R4 · the midpoint `lo + (hi - lo) / 2`** changes the **goal**: exec `lo + hi` on `usize` must
stay below `2^64` (or `2^32`), which nothing guarantees. `hi - lo` needs `lo <= hi`. The
midpoint lies in `[lo, hi)`, so `s[mid]` is in bounds, only when `lo < hi`. In a loop the guard
gives it. Placeholders: `s: &[bool]`, `lo hi: usize` with
`hi <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `lo < hi,` | ✗ overflow `let mid = lo + (hi - lo) / 2;` · ✗ precondition `s[mid]` · ✗ postcondition `exists\|k: int\| lo <= k < hi && b == s[k],` · ✘ `tmp% < (length(s))` |
| probe `let bad = (lo + hi) / 2;` | ✗ overflow `let bad = (lo + hi) / 2;` · ✘ `lo + hi < 4294967296` · ✘ `lo + hi < 18446744073709551616` |
| probe `assert(lo <= mid < hi);` | ✓ known |

The two `✘` lines for `lo + hi` are Verus checking both possible sizes of `usize`.

**R5 · `decreases hi - lo` on a halving window** changes the **goal list**: every pass must make
`hi - lo` smaller. `hi = mid` does, because `mid < hi`; `lo = mid + 1` does, because `mid >= lo`.
`lo = mid` does not: on a window of one index `mid == lo`, and nothing moves. Without the clause
Verus reports "loop must have a decreases clause" and verifies nothing else; with `lo = mid` it
reports "decreases not satisfied at end of loop". Placeholders: `a b: usize`, a window that keeps
or drops `mid` by an arbitrary rule (`mid % 3 == 0`).

| Experiment | Verifier |
|---|---|
| off R5 `decreases hi - lo,` | ✗ termination `while lo < hi` |
| probe `lo = mid;` | ✗ termination `while lo < hi` |

### Worked combination

**W1 · R3 + R4 + R5:** the fewest crates `x` in `0..n` that fit `t` items, where
`fits(x, t)` is `3 * x >= t`, found by bisection as a partition point: every `x` left of `r` does
not fit, every `x` from `r` on fits, and `r == n` when none of `0..n` fits. The window halves at its
midpoint (R4); a fitting `mid` joins the right region (`hi = mid`), a non-fitting one moves `lo`
past it (R5). No predicate needs restating: `3 * x` grows with `x` by plain arithmetic, which the
verifier knows inside the loop.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|x: int\| 0 <= x < lo ==> !fits(x, t as int),` | ✗ postcondition `forall\|x: int\| 0 <= x < r ==> !fits(x, t as int),` · ✘ `!(fits(x, old(t)))` |
| off W1 `forall\|x: int\| hi <= x < n ==> fits(x, t as int),` | ✗ postcondition `forall\|x: int\| r <= x < n ==> fits(x, t as int),` · ✘ `fits(x, old(t))` |
| off W1 `decreases hi - lo,` | ✗ termination `while lo < hi` |

The exercise is W1 on the slice: the regions read `s[i] < key` and `key <= s[i]` (R1), and the
step from one comparison at `mid` to a whole half needs `sorted(s@)`, restated as in R2.

## Traps

- **No early exit.** `if s[mid] == key { return mid; }` fails "postcondition not satisfied" on the
  second `ensures` at that `return`: an equal entry further left may come first. Only `lo == hi`
  pins `r` from both sides (R3).
- **Loops do not see `requires`** (R2). Restate `sorted(s@)` in the invariant; without it both
  region invariants are "not satisfied at end of loop body", although they are true.
- **`hi` is exclusive.** When `key <= s[mid]`, `mid` joins the right region: `hi = mid`. When
  `s[mid] < key`, `lo = mid + 1`. `lo = mid` gives "decreases not satisfied at end of loop" (R5);
  `hi = mid - 1` gives "possible arithmetic underflow/overflow" on `mid - 1` (at `mid == 0`) and
  "invariant not satisfied at end of loop body" on `lo <= hi`. Verus notes that not all errors
  in the loop may have been reported: with `--multiple-errors 10` it adds "decreases not
  satisfied at end of loop" and the right-region invariant, because `mid` leaves the window
  without being decided.
- **`(lo + hi) / 2` can overflow `usize`** (R4). Write `lo + (hi - lo) / 2`.
- **Spec code indexes with `int`.** The invariants quantify over `i: int`, so `s[i]` needs no cast
  there; a `usize` index in an `assert` is `s[mid as int]`.
- **A linear scan also meets the spec.** The GOAL asks for the bisection, which is what the
  exercise teaches; a later hard problem (lower bound on a probe budget) enforces it.
- **"recommendation not met" notes** may appear next to a real error (a spec `s[i]` whose bound is
  not known there). They are not extra errors.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a slice entry | `s[i]` with `i < s.len()` known; in spec code `s[i as int]` | R1 |
| a `requires` predicate inside the loop | restate it: `invariant sorted(s@),` | R2 |
| a window and where it lies | `invariant lo <= hi <= s.len(),` | R3 |
| the decided regions | `forall\|i: int\| 0 <= i < lo ==> …`, `forall\|i: int\| hi <= i < s.len() ==> …` | R3 |
| the result at the end | `lo` (at `lo == hi` the regions meet) | R3 |
| a midpoint that cannot overflow | `let mid = lo + (hi - lo) / 2;` | R4 |
| a halving loop that ends | `decreases hi - lo,` with `hi = mid` / `lo = mid + 1` | R5 |
| a partition point by bisection, end to end | W1 | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
