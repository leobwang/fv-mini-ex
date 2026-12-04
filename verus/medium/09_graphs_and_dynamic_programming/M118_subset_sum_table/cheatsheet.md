# M118 · Subset-sum table: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `vec![x; n]`, `spec fn`,
recursive spec fns. From earlier problems: `v.set(i, x)` (E025), `&&` as a guard for the
arithmetic on its right (E020), loop isolation and "every entry pushed so far is right" (M037),
the nested views `t[x]@`, `t[x][k]` and invariants over every row (`forall|x|`) and every entry
(`forall|x, k|`) (M109), a loop inside a loop is isolated too (M110, M116). R1, R2 and R4 below
repeat these briefly, on this problem's objects. **New here:** a table built by pushing whole
finished rows onto it (M109 pushed into rows that were already there), so its invariants cover
the rows pushed so far; borrowing the previous row with `&t[i]` and restating, in the row loop,
what that borrow and the outer invariant said about it (R3); a DP spec that recurses on the row
index.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M118` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that carries the missing fact to the end of the loop |
| invariant not satisfied before loop | the invariant is false at the start; for an inner loop, often a fact the outer loop's invariant should have supplied | fix the start values, or add the fact to the outer invariant |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for the next index | a missing restated fact (R3), or a stronger invariant |
| precondition not satisfied (pointing into `std_specs/vec.rs`) | a read `v[i]` (or `v.set(i, x)`) where `i < v.len()` is not known | the row's length in the invariant (R2, R3) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | a guard before it (R4), or a bound restated in the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: recommendation not met | an index in spec code (`t[x][k]`) whose bounds are not known; information only, printed beside a real error | nothing; fix the real error |

In the trees Verus writes `t[x].len()` as `spec_vec_len(t.view().index(x))` and `t[x][k]` as
`t.view().index(x).view().index(k)`; `old(m)` is the parameter `m` as passed in.

---

## Part 1 · `subset_sum_table`

Statement: `ss(w, i, s)` says that some subset of the first `i` weights sums to exactly `s`, by the
frozen recurrence `ss(w, 0, s) = (s == 0)`, `ss(w, i, s) = ss(w, i-1, s) || (w[i-1] <= s &&
ss(w, i-1, s - w[i-1]))`. Return the whole table `t`: `w.len() + 1` rows of length `s_max + 1`, with
`t[x][k] == ss(w@, x, k)`.

### Row 0

**R1 · `vec![x; n]` and `r.set(j, y)`** (repeat of E025's `set`) change the **context**: `vec!` gives a row of length `n`
with every entry `x`, and `set` changes entry `j` only (it needs `j < r.len()`). Together they build
a row that is `x` everywhere except one entry, like row 0 of a DP table. `par(0, k)` unfolds by
itself to `k == 0`. Placeholders: `n: usize` with `1 <= n`, the row `r: Vec<bool>`.

| Experiment | Verifier |
|---|---|
| probe `assert(r[0]);` | ✗ unknown |
| off R1 `r.set(0, true);` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> #[trigger] r[k] == par(0, k),` · ✘ `r.view().index(k) == par(0, k)` |

Before the `set`, the probe fails: `vec![false; n]` makes `r[0]` false, and the verifier knows it.

### A table of whole rows

**R2 · `t: Vec<Vec<u64>>` built by `t.push(row)`** changes the **goal list**. The row and entry
invariants are M109's; what is new is that each row is finished before it is pushed. In spec code `t[x][k]`
reads entry `k` of row `x` (it is `t@[x]@[k]`), and `t[x].len()` is row `x`'s length. The loop that
pushes rows keeps two invariants beside `t.len() == i`: every row so far has the right length
(trigger `t[x].len()`), and every entry so far is right, a
`forall` over two indices with trigger `t[x][k]`. `t.push(row)` adds `row` as `t[i]` and leaves
the earlier rows unchanged, so both are kept. Placeholders: `n m: usize`, the rule `t[x][k] == x`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|x: int\| 0 <= x < i ==> #[trigger] t[x].len() == m,` | ✗ postcondition `forall\|x: int\| 0 <= x < n ==> #[trigger] t[x].len() == m,` · ✘ `spec_vec_len(t.view().index(x)) == old(m)` |
| off R2 `forall\|x: int, k: int\| 0 <= x < i && 0 <= k < m ==> #[trigger] t[x][k] == x,` | ✗ postcondition `forall\|x: int, k: int\| 0 <= x < n && 0 <= k < m ==> #[trigger] t[x][k] == x,` · ✘ `t.view().index(x).view().index(k) == x` |
| probe `assert(t[i as int].len() == m);` | ✓ known |

In the exercise the table starts with row 0 already pushed, so the invariants say `t.len() == i + 1`
and cover rows `x <= i`.

### Reading the previous row

**R3 · `let prev = &t[i];` and loop isolation** change the **context**. The borrow needs
`i < t.len()` and copies nothing; afterwards `prev@ == t[i]@` is known. A loop that reads `prev`
forgets that link and every other fact from before it (loop isolation), so what its body needs
about `prev` goes into its invariant. After the loop the link is known again, since neither `t`
nor `prev` changed. In the exercise the row loop sits inside the outer loop and forgets the outer
invariant too: `prev`'s length and entries (row `i` of the table) and `wi == w[i as int]` are
restated in it. Placeholders: `t: &Vec<Vec<u32>>`, a row index `i` and its length `m`.

| Experiment | Verifier |
|---|---|
| probe `assert(prev.len() == m);` | ✓ known |
| off R3 `prev.len() == m,` | ✗ precondition `r.push(prev[s] as u64 + 1);` |
| probe `assert(prev@ == t[i as int]@);` | ✗ unknown |

The first probe is before the loop, where `requires` and the borrow are known. The last probe is
inside the loop body, where they are not.

### Guarding a read

**R4 · `A && B` in exec code** (repeat of E020) changes the **context** of `B`: `B` is evaluated, and its goals are
checked, knowing `A`. `s >= 1 && prev[s - 1]` never computes `s - 1` at `s == 0`; the other order
does. Placeholders: `prev: &Vec<bool>`, `s < prev.len()`.

| Experiment | Verifier |
|---|---|
| probe `let bad = prev[s - 1] && s >= 1;` | ✗ overflow `let bad = prev[s - 1] && s >= 1;` · ✘ `0 <= s - 1` |

In the exercise the guard is `wi <= s && prev[s - wi]`.

### Worked combinations

**W1 · R3 + R4:** the next row of `par` from the previous one. The row loop restates what it reads
about `prev` (R3), guards the read of `prev[s - 1]` (R4), and keeps "every entry pushed so far is
right". `par(i + 1, s)` unfolds one level by itself, to `par(i, s)` and `par(i, s - 1)`, so no
step is needed for the recurrence.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < prev.len() ==> #[trigger] prev[k] == par(i as int, k),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < s ==> #[trigger] r[k] == par(i + 1, k),` |
| off W1 `forall\|k: int\| 0 <= k < s ==> #[trigger] r[k] == par(i + 1, k),` | ✗ postcondition `forall\|k: int\| 0 <= k < prev.len() ==> #[trigger] r[k] == par(i + 1, k),` · ✘ `r.view().index(k) == par(old(i) + 1, k)` |
| probe `assert(r[s as int] == par(i + 1, s as int));` | ✓ known |

The exercise puts W1 inside R2's loop: row `i + 1` is W1's `r` with `ss` for `par` and
"item `i` left out, or put in" for the XOR, and the outer loop pushes it onto the table.

## Traps

- **The row loop forgets the outer invariant** (R3). Row `i`'s entries, its length and `wi` are
  known in the outer body, but not inside the row loop: restate them there, or the reads of `prev`
  fail their bounds and the row entries "invariant not satisfied at end of loop body".
- **`s - wi` underflows unless it is guarded** (R4). Write `wi <= s && prev[s - wi]`, guard first.
- **The table has one row more than `w`.** Push row 0 before the loop, so the invariant is
  `t.len() == i + 1` and covers rows `x <= i`.
- **`s_max + 1` is computed inside the outer loop**, which does not know the `requires`: restate
  `s_max <= 100_000` there, or the `+ 1` is a possible overflow.
- **Without the row-length invariant**, the row loop's restated `prev.len()` is "not satisfied
  before loop": the outer invariant must supply it.
- **Bound variables.** Name the `forall` variables `x` (row) and `k` (entry), never the loop
  variables `i` and `s`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a row that is false except entry 0 | `let mut r = vec![false; n]; r.set(0, true);` | R1 |
| read entry k of row x in spec code | `t[x][k]` (that is `t@[x]@[k]`) | R2 |
| "every row so far has length L" | `forall\|x: int\| 0 <= x <= i ==> #[trigger] t[x].len() == L` | R2 |
| "every entry so far is right" | `forall\|x: int, k: int\| 0 <= x <= i && 0 <= k < L ==> #[trigger] t[x][k] == …` | R2 |
| read the previous row without copying | `let prev = &t[i];` | R3 |
| facts about `prev` inside a loop | restate them in the loop's invariant | R3 |
| read `prev[s - d]` only when `d <= s` | `d <= s && prev[s - d]` | R4 |
| build the next row from the previous one | W1's loop | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
