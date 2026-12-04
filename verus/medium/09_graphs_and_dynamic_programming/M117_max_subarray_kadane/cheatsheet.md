# M117 · Maximum subarray sum (Kadane): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants
and `decreases`, `i8`/`i32`/`i64`, `Vec` and its view `v@`, `spec fn`, `proof fn`. From M037:
recursive spec fns on `Seq` that peel off the last element, the `drop_last` `=~=` unfold, loop
isolation, and overflow bounds `t <= i * K`. **New here:** ghost witness variables
(`let ghost mut`, `proof { … }`) for an `exists` postcondition; a signed running value bounded on
both sides; `assert forall … implies … by { … }` to unfold a spec fn at every start index; and a
`while` loop where a `for` loop fails.

**The DP of this problem.** The spec states the real optimum, not a recurrence: some slice
`a[x..k)` (that is `a@.subrange(x, k)`, with `0 <= x <= k <= a.len()`) sums to `r`, and no slice
sums to more. Kadane's algorithm reaches it in one pass with two values: `cur`, the best sum of a
slice that ends at the current index, and `best`, the best sum so far. The empty slice sums to 0
and counts, so both start at 0 and never go below it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M117` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that supplies the missing fact; for an `exists` clause, an invariant that names the witness (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R3, or a ghost update R1), or a stronger invariant |
| loop invariant not satisfied … `failed this invariant` … at this loop exit | in a `for` loop, at the exit the invariant is not known | if its `forall` has a trigger that mentions `i`, use a `while` loop (Traps) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | both ends of the bound in the invariant (R2), and the restated `requires` |
| assertion failed, on an `assert forall … by {` line | the block did not prove the body for an arbitrary `x` | the missing step inside the block (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and
`e as i32` as `clip(i32, e)`; `tmp%` is an operand already computed. `old(v)` is `v` at the start
of the function.

---

## Part 1 · `max_subarray`

Statement: given `a: &Vec<i32>` with `a.len() <= 0x7FFF_FFFF`, return `r: i64` such that some slice
`a[x..k)` has `sum(a@.subrange(x, k)) == r` and every slice has `sum(a@.subrange(x, k)) <= r`.
`sum` peels off the last element, like `net` in the guide. The empty slice is allowed, so `r >= 0`.
Every slice sum lies between `-2^31 * len` and `(2^31 - 1) * len`, inside `i64` because
`len < 2^31`. The `exists` clause rules out returning a too-large number, and the `forall` clause
rules out returning `0` or the sum of all of `a`.

### Ghost witnesses

**R1 · `let ghost mut w: int = 0;` with `proof { w = e; }`** changes the **context**: `w` is a
spec-only variable that remembers where the current answer came from. An invariant such as
`v[w] == m` ties the answer to the witness. The verifier never searches for the witness of an
`exists` goal: it proves `exists|k| … v[k] == m` only because the invariant puts the term `v[w]`
in the context. An exec line cannot assign `w` (`proof { }` only). Placeholders: `v: &Vec<i8>`, the
largest entry `m`, its index `w`.

| Experiment | Verifier |
|---|---|
| off R1 `proof { w = i as int; }` | ✗ invariant maintained `v[w] == m,` |
| probe `assert(exists\|k: int\| 0 <= k < v.len() && v[k] == m);` | ✓ known |

In the exercise there are three: `c`, where `cur`'s slice starts (reset to `i + 1` whenever `cur`
is reset to 0), and `lo`, `hi`, the slice of `best` (copied from `c` and `i + 1` whenever `best`
takes `cur`'s value).

### A running value reset at 0

**R2 · `0 <= t` and `t <= i * K` in the invariant** change the **goal list**. A running value that
is reset to 0 whenever it would drop to 0 or below stays in `0 ..= i * K`, where `K` is the
largest entry. The upper end keeps `t + v[i]` from overflowing; the lower end keeps it from
underflowing, since a signed entry can be negative (an `i8` can be `-128`). Both are linear, so the
verifier keeps them with no help. Placeholders: `v: &Vec<i8>` with `v.len() <= 1000`, `t: i32`,
`K = 127`.

| Experiment | Verifier |
|---|---|
| off R2 `0 <= t,` | ✗ overflow `let s = t + v[i] as i32;` · ✗ postcondition `0 <= t <= v.len() * 127` · ✘ `-2147483648 <= tmp% + clip(i32, tmp%)` |
| off R2 `t <= i * 127,` | ✗ overflow `let s = t + v[i] as i32;` · ✗ postcondition `0 <= t <= v.len() * 127` · ✘ `tmp% + clip(i32, tmp%) < 2147483648` |

In the exercise `K = 0x7FFF_FFFF` and `i < 2^31`, so `(i + 1) * K < 2^62`; restate
`a.len() <= 0x7FFF_FFFF` in the invariant (loop isolation), or the bound has nothing to stand on.

### Unfolding at every start

**R3 · `assert forall|x: int| R(x) implies Q(x) by { … }`** changes the **context**. The block
proves `Q(x)` for an arbitrary `x`, with `R(x)` known, and afterwards `Q(x)` is known for every
such `x`. Here `Q(x)` unfolds `net` one element on the slice `d[x..k+1)`, whatever its start `x`:
inside the block is M037's `drop_last` `=~=` step, written once for all starts. The `#[trigger]`
on `net(d.subrange(x, k + 1))` says which terms later bring the fact out. Placeholders:
`d: Seq<i8>`, `k` with `0 <= k < d.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(net(d.subrange(0, k + 1)) == net(d.subrange(0, k)) + d[k]);` | ✗ unknown |
| off R3 `assert(d.subrange(x, k + 1).drop_last() =~= d.subrange(x, k));` | ✗ assertion `assert forall\|x: int\| 0 <= x <= k implies #[trigger] net(d.subrange(x, k + 1)) == net(d.subrange(x, k)) + d[k] by {` |

The probe sits above the `assert forall`: before it, not even the start `x = 0` unfolds. The
exercise needs the `assert forall` because `cur`'s invariant speaks about every slice `a[x..i)`.

### Worked combinations

**W1 · R1 + R2 + M037's unfold:** the best prefix of `d: &Vec<i8>`, its net change `m` and its end
`w` as a ghost witness. The running total `t` can go below 0 here, so its bound has two sides,
`-128 * i <= t <= 127 * i`. Invariants: `t` is the net of `d[0..i)`; `m` is the net of `d[0..w)`;
no prefix `d[0..k)` with `k <= i` beats `m`. The new prefix `d[0..i+1)` is compared with `m` in the
body, and when it wins, `w` moves to `i + 1`.

| Experiment | Verifier |
|---|---|
| off W1 `0 <= w <= i && m == net(d@.subrange(0, w)),` | ✗ postcondition `exists\|k: int\| 0 <= k <= d.len() && net(#[trigger] d@.subrange(0, k)) == m` |
| off W1 `forall\|k: int\| 0 <= k <= i ==> net(#[trigger] d@.subrange(0, k)) <= m,` | ✗ postcondition `forall\|k: int\| 0 <= k <= d.len() ==> net(#[trigger] d@.subrange(0, k)) <= m` · ✘ `net(old(d).view().subrange(0, k)) <= m` |
| off W1 `proof { w = i + 1; }` | ✗ invariant maintained `0 <= w <= i && m == net(d@.subrange(0, w))` |

`best` in the exercise works the same way, with a slice `a[lo..hi)` in place of a prefix, and two
quantified indices `x <= k <= i` in place of one.

**W2 · R2 + R3 in a loop:** with no negative entries, the net of every slice that ends at `i` is at
most the running total `t`. The invariant quantifies over the start `x`,
`forall|x: int| 0 <= x <= i ==> net(#[trigger] v@.subrange(x, i as int)) <= t`, so each pass
unfolds `net` at every start at once (R3). The new start `x == i + 1` is the empty slice, whose net
is 0, and `0 <= t` covers it. The trigger mentions `i`, so the loop is a `while` loop (Traps).

| Experiment | Verifier |
|---|---|
| off W2 `forall\|x: int\| 0 <= x <= i ==> net(#[trigger] v@.subrange(x, i as int)) <= t,` | ✗ postcondition `forall\|x: int\| 0 <= x <= v.len() ==> net(#[trigger] v@.subrange(x, v.len() as int)) <= t` |
| off W2 `assert(v@.subrange(x, i + 1).drop_last() =~= v@.subrange(x, i as int));` | ✗ assertion `assert forall\|x: int\| 0 <= x <= i implies #[trigger] net(v@.subrange(x, i + 1)) == net(v@.subrange(x, i as int)) + v[i as int] by {` |

`cur` in the exercise has W2's invariant, with a reset: when `cur + a[i]` is not positive, `cur`
becomes 0, the sum of the empty slice `a[i+1..i+1)`, and every slice ending at `i + 1` is still at
most `cur` because each of them is at most `cur + a[i] <= 0`.

## Traps

- **A `for` loop fails here.** In `for i in lo..hi`, a `forall` invariant whose trigger mentions
  `i` (`sum(#[trigger] a@.subrange(x, i as int))`) is not usable: with the exercise's invariants,
  Verus reports "loop invariant not satisfied … at this loop exit" on `cur`'s `forall` invariant
  and "invariant not satisfied at end of loop body" on `cur`'s and `best`'s, although the proof is
  right. A
  trigger that does not mention `i` (`v[k]`, as in R1) is fine. Write
  `let mut i: usize = 0; while i < a.len()` with `0 <= i <= a.len()` in the invariant,
  `decreases a.len() - i` and `i = i + 1;` at the end of the body.
- **`requires` are forgotten inside loops.** Restate `a.len() <= 0x7FFF_FFFF`, or the bound on
  `cur` cannot keep `cur + a[i]` inside `i64`.
- **Signed values need both ends of the bound** (R2): `cur <= i * 0x7FFF_FFFF` alone still allows
  an underflow at `cur + a[i]`.
- **Widen before adding:** `cur + a[i] as i64`. `cur + a[i]` mixes `i64` and `i32`: rustc rejects
  it ("cannot add `i32` to `i64`").
- **Reset the witness with the value.** When `cur` is reset to 0, its slice becomes the empty slice
  `a[i+1..i+1)`, so `c` moves to `i + 1` (R1). Forgetting it breaks only `cur`'s sum invariant.
- **`sum` does not unfold by itself** on `a@.subrange(x, i + 1)`, and one `=~=` for one start is not
  enough: `cur`'s invariant needs every start, so wrap the step in `assert forall … implies … by`
  (R3). Write `implies`, not `==>`, there.
- **`subrange` takes `int`.** `i + 1` on a `usize` is already an `int` in spec code, but a bare `i`
  is a `usize`: write `a@.subrange(x, i as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a spec-only witness index | `let ghost mut c: int = 0;` … `proof { c = i + 1; }` | R1 |
| prove `exists\|x, k\| … sum(a@.subrange(x, k)) == r` | an invariant `best == sum(a@.subrange(lo, hi))` that names the witness | R1, W1 |
| a running value reset at 0 cannot overflow | `invariant 0 <= cur <= i * 0x7FFF_FFFF` (both ends) | R2 |
| unfold a last-element spec fn at every start | `assert forall\|x: int\| 0 <= x <= i implies #[trigger] f(s.subrange(x, i + 1)) == … by { assert(s.subrange(x, i + 1).drop_last() =~= s.subrange(x, i as int)); }` | R3 |
| "no slice ending at `i` beats `cur`" | `forall\|x: int\| 0 <= x <= i ==> sum(#[trigger] a@.subrange(x, i as int)) <= cur` | W2 |
| "no slice so far beats `best`" | `forall\|x: int, k: int\| 0 <= x <= k <= i ==> sum(#[trigger] a@.subrange(x, k)) <= best` | W1 |
| a loop whose invariant's trigger mentions `i` | `while i < n invariant 0 <= i <= n, … decreases n - i { …; i = i + 1; }` | W2 |
| exec max with 0 | `if t > 0 { cur = t; } else { cur = 0; }` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
