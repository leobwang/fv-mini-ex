# H058 · 0/1 knapsack in one array: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; the M037 constructs (`Vec::new`/`push`, `for`
loops, loop isolation, overflow obligations, widening) and the H057 ones (a lemma call in a proof
block as an overflow bound, a `forall` about an input `Vec` restated in a loop invariant).
**New here:** a bound lemma whose second recursive call sits in a branch, a `&mut Vec` parameter
with `old(t)`/`final(t)`, in-place writes with `t.set(k, x)`, a descending `while` loop with
`decreases`, the split (done / untouched) invariant of an in-place pass, one `Vec` carried through
a loop by `&mut` calls, `vec![x; n]`.

**The 0/1 knapsack problem.** Item `i` has weight `w[i]` and value `v[i]`; each item is taken at
most once ("0/1"), and the total weight may not exceed the capacity. `knap(w, v, i, c)` in the
spec is the recurrence over the first `i` items and capacity `c`: item `i - 1` is left out
(`knap(.., i - 1, c)`) or, if it fits, taken (`knap(.., i - 1, c - w[i - 1]) + v[i - 1]`), whichever
is larger. The DP table has one entry per pair `(i, c)`; **row `i`** is
`knap(.., i, 0), …, knap(.., i, cap)`. The exercise keeps only one row, in one `Vec` `dp`, and
turns row `i` into row `i + 1` in place.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H058` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call or an `assert` that supplies the missing fact |
| postcondition not satisfied, in a recursive `proof fn` | the induction hypothesis is missing at some smaller argument | call the lemma itself there (R1) |
| could not prove termination (a recursive call) | the call's argument is not smaller by the `decreases` measure | call it at a smaller `i` (R1) |
| loop must have a decreases clause | an exec `while` loop has no termination measure | add `decreases c` (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant: often the untouched part of a split (R4), or a restated fact about an input |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values, or the invariant at the start cursor |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound from a lemma call, with the lemma's `requires` restated in the invariant |
| precondition not satisfied | a call's `requires` (or `t[k]`'s `k < t.len()`) is not known there | restate the fact in the loop invariant, or keep the length and cursor bounds (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

Plain `./check verus H058` prints the last 25 lines of the output and only the message and location
of each earlier error; when you try a checkpoint, run `./check -v verus H058` (or `tools/check-file`
on the file) to see each error with its source lines and ✔/✘ tree.
A "note: recommendation not met" under an index is a hint (the index is not known to be in range
there), not an extra error.

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a
`&mut` parameter `t`, `mut_ref_current(old(t))` is `old(t)` (on entry) and
`mut_ref_future(old(t))` is `final(t)` (on exit); `old(x)` of a plain parameter is just `x`.

---

## Part 1 · `lemma_knap_le`

Statement (milestone): `knap(w, v, i, c) <= i * 1_000_000_000` for `0 <= i <= v.len()` when
`w.len() == v.len()` and every `v[j] <= 1_000_000_000`. (Without `w.len() == v.len()` the lemma
still verifies, but a failing run adds "note: recommendation not met" on `w[i - 1]`.) The exec code needs it: `dp[c - wi] + vi` is a `u64` addition, and only
this bound (at most `10^6 * 10^9 + 10^9`, far below `2^64`) shows it cannot overflow.

### A bound by induction on one argument

**R1 · a `proof fn` with `decreases i` that calls itself at `i - 1`** changes the **context**: each
call adds the lemma's `ensures` at the smaller argument (the induction hypothesis there). Verus
unfolds a recursive spec fn **one level** by itself, so `lane(s, i, k)` is known in terms of
`lane(s, i - 1, k)` and, when `k >= 1`, `lane(s, i - 1, k - 1)`; nothing is known about those two
until the lemma is called at them. So the second call goes in the branch where the definition
mentions it. The bound `i * 1000` is a variable times a literal, which is linear, so no
nonlinear arithmetic is needed. The `requires` matter too: `s[i - 1]` is bounded only when `i - 1`
is an index of `s`. Placeholders: the guide's `lane(s, i, k)`, entries of `s` at most `1000`.

| Experiment | Verifier |
|---|---|
| off R1 `0 <= i <= s.len(),` | ✗ postcondition `lane(s, i, k) <= i * 1000` |
| probe `assert(lane(s, i - 1, k) <= (i - 1) * 1000);` | ✗ unknown |
| off R1 `r1_lane_le(s, i - 1, k);` | ✗ postcondition `lane(s, i, k) <= i * 1000` |
| off R1 `r1_lane_le(s, i - 1, k - 1);` | ✗ postcondition `lane(s, i, k) <= i * 1000` |
| probe `r1_lane_le(s, i, k - 1);` | ✗ termination `r1_lane_le(s, i, k - 1);` |

The probe before the calls is the hypothesis at `i - 1` (unknown until the call). The last probe
calls the lemma at the same `i`: "could not prove termination". `knap`'s second recursive call is
at `c - w[i - 1]`, in the branch `w[i - 1] <= c`; the lemma's second call goes in the same branch.

## Part 2 · `item_pass`

Statement (milestone): `dp` holds row `i` on entry (`old(dp)[k] == knap(w@, v@, i, k)` for every
`k <= cap`) and row `i + 1` on exit, with the same length `cap + 1`.

### A `&mut Vec` and an in-place write

**R2 · a `&mut Vec` parameter and `t.set(k, x)`.** In the contract `old(t)` is `t` on entry and
`final(t)` is `t` on exit; in the body, `t` is its current value, which at the start is `old(t)`.
`set` changes the **context**: afterwards `t@` is the old `t@` with entry `k` replaced by `x`. So
`t[k] == x`, the length is unchanged, and every other entry is unchanged; no extra step is needed
for those. Placeholders: `t: &mut Vec<u64>`, an index `k < old(t).len()`, a value `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(t[k as int] == old(t)[k as int]);` | ✓ known |
| off R2 `t.set(k, x);` | ✗ postcondition `final(t)[k as int] == x` · ✘ `(mut_ref_future(old(t))).view().index(old(k)) == old(x)` |
| probe `assert(t@ =~= old(t)@.update(k as int, x));` | ✓ known |

Without the write only the clause about entry `k` fails: the length and the other entries were
never changed.

### A descending loop

**R3 · `while c > lo { c = c - 1; … }` with `decreases c`** changes the **goal list**. Every exec
loop must terminate; `decreases c` adds the goal that `c` drops on each pass and stays `>= 0`
(`c` is a `usize`, so it does). After the loop the verifier knows the invariant and the negated
guard `c <= lo`. Decrementing **first** in the body, from a start one above the top index, makes
the body work on entry `c` with `c` already in range. Placeholders: `n, lo: usize` with
`lo <= n`.

| Experiment | Verifier |
|---|---|
| off R3 `lo <= c,` | ✗ postcondition `c == lo` |
| off R3 `decreases c,` | ✗ termination `while c > lo` |
| probe `assert(c <= lo);` | ✓ known |

### The split invariant of an in-place pass

**R4 · a done part and an untouched part** change the **goal list**. A cursor `c` walks down. The
**done** part says entries `c ..` already hold the new values; the **untouched** part says
entries `.. c` still hold the old ones. The body reads an entry **below** the cursor (the
untouched part says what it is), then writes entry `c`, which moves from the untouched part to
the done part. Without the untouched part the verifier knows nothing about the entry it reads.
Placeholders: `t: &mut Vec<u64>` of length `n >= 1`, shifted up by one place (entry `k` becomes
the old entry `k - 1`; entry 0 stays).

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| c <= k < n ==> t[k] == old(t)[k - 1],` | ✗ postcondition `forall\|k: int\| 1 <= k < old(t).len() ==> final(t)[k] == old(t)[k - 1]` |
| off R4 `forall\|k: int\| 0 <= k < c ==> t[k] == old(t)[k],` | ✗ invariant maintained `forall\|k: int\| c <= k < n ==> t[k] == old(t)[k - 1]` · ✗ postcondition `final(t)[0] == old(t)[0]` |
| probe `assert(t[c - 1] == old(t)[c - 1]);` | ✓ known |

The shift must also descend: going up, entry `k - 1` would already be overwritten when entry `k`
reads it.

### Worked combination

**W1 · R1 + R3 + R4:** one in-place pass of `lane`, row `i` in, row `i + 1` out. The cursor goes
down from `n` to 1 (`lane` at column 0 does not change). Entry `c` needs row `i` at `c` (the
entry itself) and at `c - 1`, which is below the cursor, so the untouched part says it is still
row `i`. The inputs' facts are restated (loop isolation), `si == s[i as int]` says what the read
before the loop stands for, and R1's bound at `(i, c - 1)` in a proof block makes the `+` safe.

| Experiment | Verifier |
|---|---|
| off W1 `i < s.len() <= 1000,` | ✗ precondition `proof { r1_lane_le(s@, i as int, c - 1); }` · ✗ overflow `let take = t[c - 1] + si as u64;` |
| off W1 `forall\|j: int\| 0 <= j < s.len() ==> s[j] <= 1000,` | ✗ precondition `proof { r1_lane_le(s@, i as int, c - 1); }` |
| off W1 `si == s[i as int],` | ✗ invariant maintained `forall\|k: int\| c <= k < n ==> t[k] == lane(s@, i + 1, k)` |
| off W1 `forall\|k: int\| c <= k < n ==> t[k] == lane(s@, i + 1, k),` | ✗ postcondition `forall\|k: int\| 0 <= k < old(t).len() ==> final(t)[k] == lane(s@, i + 1, k)` |
| off W1 `forall\|k: int\| 0 <= k < c ==> t[k] == lane(s@, i as int, k),` | ✗ overflow `let take = t[c - 1] + si as u64;` · ✗ invariant maintained `forall\|k: int\| c <= k < n ==> t[k] == lane(s@, i + 1, k)` · ✗ postcondition `forall\|k: int\| 0 <= k < old(t).len() ==> final(t)[k] == lane(s@, i + 1, k)` |
| probe `assert(t[c - 1] == lane(s@, i + 1, c - 1));` | ✗ unknown |
| off W1 `proof { r1_lane_le(s@, i as int, c - 1); }` | ✗ overflow `let take = t[c - 1] + si as u64;` · ✘ `tmp% + clip(u64, si) < 18446744073709551616` |
| probe `assert(t[c as int] == lane(s@, i + 1, c as int));` | ✓ known |

The `✗ unknown` probe is the reason the pass descends: the entry it reads is row `i`, not row
`i + 1`. An ascending pass would read a row-`i + 1` entry there, which may already include item
`i`, and take the item twice. `item_pass` is the same shape with a cursor that stops at `wi`
instead of 1 (entries below `wi` keep row `i`, since item `i` does not fit) and a read at
`c - wi` instead of `c - 1`. Those entries need no step: at the exit `c <= wi`, the untouched
part covers every `k < c`, and Verus unfolds `knap` one level there, sees `w[i] > k`, and gets
`knap(.., i + 1, k) == knap(.., i, k)` by itself (as W1 gets entry 0).

## Part 3 · `knapsack`

Statement: return `knap(w@, v@, w.len(), cap)`, with `n, cap <= 1_000_000` and every value at most
`1_000_000_000`, keeping one `Vec<u64>` of length `cap + 1`. The `ensures` checks only the result:
keeping one row is the lesson, and a fresh `Vec` per item would verify too.

### One Vec carried through a loop

**R5 · `vec![0; n]`, then `step(&mut t, i)` in a loop** changes the **goal list**. `vec![0; n]` is
`n` zeros, and the verifier knows every entry. The loop invariant says "`t` is level `i`" (its
length and every entry). At the call it is the `requires`, with `old(t)` read as the current
`t`; the call's `ensures`, with `final(t)` read as the new `t`, is the invariant for `i + 1`.
After the loop `i` is the upper bound, so `t` is the last level. Placeholders: the helper
`bump(t, h)` (every entry `h` in, every entry `h + 1` out), `m < 1000` levels.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| 0 <= k < n ==> t[k] == 0);` | ✓ known |
| off R5 `t.len() == n,` | ✗ precondition `bump(&mut t, i);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < n ==> t[k] == i` · ✗ postcondition `t.len() == n` |
| off R5 `forall\|k: int\| 0 <= k < n ==> t[k] == i,` | ✗ precondition `bump(&mut t, i);` · ✗ postcondition `forall\|k: int\| 0 <= k < n ==> t[k] == m` |

Without the length, the entries invariant covers `k < n` while `bump` asks about
`k < old(t).len()`: the two ranges are not known to be the same.

`knapsack` is R5 with `item_pass` as the step: `dp = vec![0; cap + 1]` is row 0 (`knap` at `i = 0`
is 0), the loop runs `i` over `0..w.len()`, and the invariant also restates the four `requires`,
which `item_pass` needs.

## Traps

- **The inner loop must descend.** `dp[c - wi]` must still be row `i` when it is read. Ascending,
  it would already be row `i + 1`, which is the unbounded knapsack (each item any number of
  times): for one item `w = [1]`, `v = [5]`, `cap = 2` it returns 10, while `knap` is 5.
- **`requires` are forgotten inside loops.** Each loop restates what its body uses. The loop in
  `item_pass` restates `i < w.len() == v.len() <= 1_000_000` (a chain of three comparisons) and
  `v`'s bound for the lemma call, and `wi == w[i as int]`, `vi == v[i as int]` for what the reads
  before the loop stand for. Without `i < w.len()`, failing runs also print "note:
  recommendation not met" on `w[i as int]`: a hint, not an error. The loop
  in `knapsack` restates the four `requires`, which the `item_pass` call needs.
- **`dp[c - wi] + vi` is an exec addition on `u64`.** Only `lemma_knap_le` at `(i, c - wi)` bounds
  it; `i < 10^6` makes `i * 10^9 + 10^9` fit.
- **Start the cursor at `cap + 1` and decrement first.** Then the body works on entry `c` with
  `c <= cap`, and the loop stops with `c <= wi`. If `wi > cap` the body never runs, and row `i + 1`
  is row `i` everywhere, as `knap` says.
- **`wi == 0` is fine:** `dp[c - 0]` is entry `c` itself, still row `i` when it is read.
- **`c - wi` cannot underflow:** the guard gave `c > wi` before the decrement, so `c >= wi` after.
- **`nat`/`int` in the spec:** `knap` takes `int` arguments; pass `i as int` and
  `(c - wi) as int` from exec code. `i + 1` in spec code is already an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bound by induction on `i` | `proof fn l(.., i: int, ..) requires 0 <= i <= s.len(), … ensures f(i) <= i * K decreases i, { if i > 0 { l(i - 1, ..); if fits { l(i - 1, ..); } } }` | R1 |
| a `&mut Vec` contract | `requires old(t).len() == n, … ensures final(t).len() == n, forall\|k: int\| … final(t)[k] == …` | R2 |
| write one entry in place | `t.set(k, x);` | R2 |
| a loop from the top down | `let mut c = n; while c > lo invariant … decreases c, { c = c - 1; … }` | R3 |
| the in-place pass invariant | `forall\|k: int\| c <= k < n ==> t[k] == new(k)`, `forall\|k: int\| 0 <= k < c ==> t[k] == old(k)` | R4 |
| a row of zeros | `let mut t: Vec<u64> = vec![0; n];` | R5 |
| one Vec through a loop of `&mut` calls | `for i in 0..m invariant t.len() == n, forall\|k: int\| … t[k] == level(i, k) { step(&mut t, i); }` | R5 |
| `+` on a recursively defined entry | `proof { bound_lemma(..); }` before the addition | W1 |
| exec max matching a spec max | `if p >= q { p } else { q }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
