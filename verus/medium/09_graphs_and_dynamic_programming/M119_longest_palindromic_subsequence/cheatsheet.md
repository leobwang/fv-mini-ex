# M119 · Longest palindromic subsequence (interval DP): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, recursive spec fns;
loop isolation and "every entry pushed so far is right" (M037); a loop inside a loop that restates
the outer loop's invariant (M116).
**New here:** a DP table filled by **window length** (interval DP) instead of by prefix; a row of
constants from `vec![x; n]`; keeping only the two rows before the current one and rotating them;
the outer loop's own range restated in the inner loop; a bound carried inside the row invariant in
place of an induction lemma.

**The table.** A window is a start `i` and a length `len`: the bytes `a[i], …, a[i+len-1]`. Row
`len` of the table holds `lps_spec(a@, i, len)` for every start `i` whose window fits, so it has
`n - len + 1` entries (`n = a.len()`). The recurrence for a window of length `len` reads the window
two shorter (row `len - 2`, start `i + 1`) and the two windows one shorter (row `len - 1`, starts
`i + 1` and `i`). So rows are computed in order of length, and only the last two are kept.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M119` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the row invariant that supplies it (R2) |
| invariant not satisfied before loop, on an inner-loop invariant | the outer loop's invariant does not give it at the inner loop's start | the outer invariant it is restated from (R2) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | a missing bound (R4), `cur.len() == i`, or a rotated row whose invariant was dropped (R2) |
| possible arithmetic underflow/overflow, on `prev2[i + 1] + 2` | nothing bounds the row entry | the bound inside the row invariant (R4) |
| possible arithmetic underflow/overflow, on `i + len - 1` | `len >= 1` is not known in the inner loop | restate the outer range `2 <= len <= n` (R3) |
| precondition not satisfied, at `a[i]` | the index may be past the end of `a` | restate `n == a.len()` and the outer range (R3) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M119` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M119`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`; a
parameter `p` appears as `old(p)`, and `tmp%` is a value computed just before (here `prev[i + 1]`).

---

## Part 1 · `lps`

Statement: for a byte string `a` with `a.len() <= 10_000`, return `lps_spec(a@, 0, a.len())`, the
length of the longest palindromic subsequence of the whole string (a subsequence keeps some
bytes in order; a palindrome reads the same backwards). `lps_spec(a, i, len)` is the frozen
interval recurrence: `0` for `len <= 0`, `1` for `len == 1`, `lps_spec(a, i + 1, len - 2) + 2` when
`a[i] == a[i + len - 1]`, else `larger` (the max) of `lps_spec(a, i + 1, len - 1)` and
`lps_spec(a, i, len - 1)`. It `decreases len`. The postcondition is an `==`, so a wrong value for
any string fails; that the recurrence really is the longest palindromic subsequence is stated in
words only.

### Rows of constants

**R1 · `vec![x; n]`** changes the **context**: a `Vec` of length `n` whose every entry is `x`, with
no loop. The base rows of an interval table are constants (row 0 is all `0`, row 1 all `1`).
`Vec::new()` in its place is empty, and only a push loop would bring it to that length (the first
probe). The base cases of a recursive spec fn unfold by themselves, so "every entry is `ups(d@, x, 0)`"
verifies with no step. Placeholders: `d: &Vec<u8>`, the row `w: Vec<u64>`, the guide's interval
recurrence `ups(d, i, len)` (how many mirror pairs of the window rise).

| Experiment | Verifier |
|---|---|
| probe `let w: Vec<u64> = Vec::new();` | ✗ postcondition `w.len() == d.len() + 1,` · ✘ `spec_vec_len(w) == spec_vec_len(old(d)) + 1` |
| probe `assert(w[0] == 0);` | ✓ known |
| probe `assert(ups(d@, 3, 1) == 0);` | ✓ known |

### Two rows that roll

**R2 · two rolling values** change the **goal list**: the invariant describes both kept values,
shifted by the loop variable (`x` is the value at `k - 2`, `y` the value at `k - 1`). The body
computes the new value from them and rotates, `x = y; y = z;`, so at `k + 1` the invariant holds
again. Without the invariant on `x`, nothing is known about it. In the exercise the two values are
whole rows, `prev2` and `prev1`, and the invariant gives each one's length and entries.
Placeholders: `n: usize`, the values `x y: u32`, `stairs(k)` (ways to climb `k` stairs by 1 or
2, mod 1000).

| Experiment | Verifier |
|---|---|
| off R2 `x == stairs(k - 2),` | ✗ overflow `let z = (x + y) % 1000;` · ✗ invariant maintained `y == stairs(k - 1),` · ✘ `x + y < 4294967296` |
| probe `assert(z == stairs(k as int));` | ✓ known |

The probe shows the recurrence unfolding one level by itself: no `=~=` or other step is needed to
see that the new value is the next one. The exercise's `lps_spec` unfolds the same way.

### The outer loop's range

**R3 · loop isolation in a nested loop** changes the **context** of the inner loop: what the outer
`for len in a..b` knows about `len` (`a <= len < b`) is forgotten inside the inner loop, like the
outer invariant (M116). An index such as `d[i + len - 1]` needs it: `d[i]` needs `len >= 1` (so that
`i < n - len + 1` gives `i < n`), and `i + len - 1` needs it not to underflow. Restate it, with
`n == d.len()`. Placeholders: `d: &Vec<u8>`, `n = d.len()`, the window length `len`.

| Experiment | Verifier |
|---|---|
| off R3 `n == d.len(),` | ✗ precondition `let first = d[i];` · ✗ precondition `let last = d[i + len - 1];` |
| off R3 `1 <= len <= n,` | ✗ precondition `let first = d[i];` · ✗ overflow `let last = d[i + len - 1];` |
| probe `assert(i + len <= n);` | ✓ known |

The probe shows what the restated range buys: the whole window fits in `d`.

### A bound instead of a lemma

**R4 · a bound carried in the invariant** changes the **goal list**. `reach(k) <= k` is true for
`k >= 0`, but only an induction proves it, so the verifier does not know it (the probe). Instead the loop proves
the bound as it goes: `x <= k - 2` and `y <= k - 1` are invariants, each kept by one pass. Then
`x + 2` cannot overflow. The bound is in terms of `k`, a `usize`, so it needs no cap in `requires`.
The two bounds hold each other up: after the rotation `x` is the old `y`, and the new `y` is
`x + 2` or the old `y`. Placeholders: `n: usize`, `x y: u64`, `reach(k)` (a score that grows by 2
at every multiple of 3).

| Experiment | Verifier |
|---|---|
| probe `assert(reach(n as int) <= n);` | ✗ unknown |
| off R4 `x <= k - 2,` | ✗ invariant maintained `y <= k - 1,` |
| off R4 `y <= k - 1,` | ✗ invariant maintained `x <= k - 2,` |

In the exercise the bound sits inside each row's `forall`, next to the value:
`… == lps_spec(a@, x, len - 2) && prev2[x] <= len - 2`. A window of length `len` has a palindromic
subsequence of length at most `len`, and that is what keeps `prev2[i + 1] + 2` in range.

### Worked combinations

**W1 · R3 + R4 + M037's push loop:** row `len` of the `ups` table from row `len - 2`. The inner
loop restates the outer range `2 <= len <= n` (R3) and the previous row's invariant, value and
bound together (R4). It builds `cur` by push, with `cur.len() == i` and "every entry pushed so far
is right and at most `len`".

| Experiment | Verifier |
|---|---|
| off W1 `2 <= len <= n,` | ✗ precondition `if d[i] < d[i + len - 1] {` |
| off W1 `forall\|x: int\| 0 <= x < n - len + 3 ==> #[trigger] prev[x] == ups(d@, x, len - 2) && prev[x] <= len - 2,` | ✗ overflow `cur.push(prev[i + 1] + 1);` · ✗ invariant maintained `cur[x] == ups(d@, x, len as int) && cur[x] <= len` · ✘ `tmp% + 1 < 18446744073709551616` |
| off W1 `forall\|x: int\| 0 <= x < i ==> #[trigger] cur[x] == ups(d@, x, len as int) && cur[x] <= len,` | ✗ postcondition `cur[x] == ups(d@, x, len as int) && cur[x] <= len` · ✘ `cur.view().index(x) == ups(old(d).view(), x, old(len))` · ✘ `cur.view().index(x) <= old(len)` |
| probe `assert(ups(d@, i as int, len as int) >= ups(d@, i + 1, len - 2));` | ✓ known |

The probe shows the interval recurrence unfolding one level by itself, at the window `(i, len)`,
once `2 <= len` is known. Without the range, here only `d[i]` is reported; in the exercise both
`a[i]` and the overflow on `i + len - 1` are. Either way the fix is the same: restate the range.

**W2 · R1 + R2 + W1:** `ups` of the whole of `d`. Rows 0 and 1 are constants (R1). One loop over
the window length keeps the rows `len - 2` and `len - 1` (R2), calls W1 for row `len`, and
rotates. After the loop `len` is `n + 1`, so `prev1` is row `n`, with one entry.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|x: int\| 0 <= x < n - len + 2 ==> #[trigger] prev1[x] == ups(d@, x, len - 1) && prev1[x] <= len - 1,` | ✗ invariant maintained `prev2[x] == ups(d@, x, len - 2) && prev2[x] <= len - 2,` · ✗ postcondition `t == ups(d@, 0, d.len() as int),` |
| probe `assert(prev1.len() == 1);` | ✓ known |

Without `prev1`'s invariant the rotation `prev2 = prev1` leaves `prev2` unknown, so its invariant
fails at the end of the body, and the answer `prev1[0]` is unknown at the return.

The exercise is W2 with W1's loop written inline: its inner loop reads two rows (`prev2` when the
end bytes match, `prev1` twice otherwise, with an exec max `if p >= q { p } else { q }`), so the
inner loop restates both rows' invariants.

## Traps

- **Fill by length, not by start.** Row `len` reads rows `len - 1` and `len - 2`; a loop over the
  start `i` first would read windows not computed yet.
- **`n == 0`.** Then `2..n + 1` is the empty range `2..1`, where `len == 2` is not known at entry,
  and the row-length invariants are "not satisfied before loop" (row 1 would also be empty, with no
  `prev1[0]` to return). Return `0` first.
- **The inner loop forgets the outer range** (R3). Without `2 <= len <= n` in its invariant,
  `a[i]` has "precondition not satisfied" and `i + len - 1` may underflow. `2 <= len` is also what
  lets `lps_spec(a@, i, len)` unfold to its last two cases.
- **`prev2[i + 1] + 2` needs a bound** (R4). `lps_spec(…) <= len` needs induction; carry
  `prev2[x] <= len - 2` in the row invariant instead, and `cur[x] <= len` for the row being built,
  or the outer invariant fails after the rotation.
- **Row lengths shift with `len`.** At the top of the outer loop, `prev2` has `n - len + 3` entries
  and `prev1` has `n - len + 2`; the new row has `n - len + 1`.
- **The error list for one missing fact can vary.** Without the restated range, W1 reports only
  the precondition at `d[i]`, while the exercise reports `a[i]` and `i + len - 1` both. Fix the
  first error and re-run; do not read the absence of an error as a known fact.
- **`len as int` in `lps_spec(a@, x, len as int)`.** `len - 1` is already an `int` in spec code,
  but a bare `len` is a `usize`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a row of constants | `let mut prev2: Vec<u64> = vec![0; n + 1];` | R1 |
| keep the two previous rows | `invariant prev2.len() == n - len + 3, prev1.len() == n - len + 2, (each row's forall)` | R2 |
| rotate the rows | `prev2 = prev1; prev1 = cur;` | R2 W2 |
| a recurrence's next value | nothing: `f(k)` unfolds one level by itself | R2 |
| the outer `for`'s range in the inner loop | restate `2 <= len <= n` (and `n == a.len()`) | R3 |
| a bound that needs induction | carry it in the invariant: `… && prev2[x] <= len - 2` | R4 |
| a row entry right and bounded | `forall\|x: int\| 0 <= x < … ==> #[trigger] row[x] == f(x, len) && row[x] <= len` | R4 W1 |
| build the next row | `cur.len() == i` and `forall\|x: int\| 0 <= x < i ==> #[trigger] cur[x] == …` (M037) | W1 |
| the window's last index, in exec code | `a[i + len - 1]`, with `1 <= len` known | R3 |
| max in exec code | `if p >= q { p } else { q }` (no `std::cmp::max`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
