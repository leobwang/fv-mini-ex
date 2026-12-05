# M161 · Search a two-level B+-tree of fan-out 3: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants and
`decreases`, `u32`/`u64`/`usize`, tuples, `Vec` and its view `v@`, `spec fn`, `forall`/`exists`,
`assert forall … implies … by { }`, `Option` with `r matches Some(v)` and `r is None`. Loop isolation
(M037 R3, M157 R4) and E117's separator convention.
**New here:** routing with a `while` loop over sorted separators, a reference into a nested `Vec`
(`&t.leaves[c]`) and restating it and the routing facts in a loop, a "not found so far" invariant,
and restating a goal on the term a `forall` is triggered on.

**The tree (frozen in the exercise).** A B+-tree keeps its (key, value) pairs only in its leaves.
An internal node holds **separator** keys that route a search to one child. `Tree2` has one internal
node, the root, over 1 to 3 leaves (**fan-out** 3: at most 3 children). `seps` holds the separators,
and `leaves[i]` is leaf `i`, a `Vec` of `(key, value)` pairs, at most 3 per leaf.
`in_child(seps, i, k)` says leaf `i` covers key `k`: `seps[i - 1] <= k` (skipped for `i == 0`) and
`k < seps[i]` (skipped for the last leaf, `i == seps.len()`). The ranges are half-open, so a key
equal to a separator belongs to the leaf on its right (E117's convention). `wf(t)`:
`seps.len() == leaves.len() - 1`, the separators strictly increase, each leaf's keys strictly
increase, and every key of leaf `i` is covered by leaf `i`. `in_tree(t, k, v)`: some leaf holds the
pair `(k, v)`.

```
             root:   seps[0]   seps[1]
                    /        |        \
 leaf 0: k < seps[0]   leaf 1: seps[0] <= k < seps[1]   leaf 2: seps[1] <= k
```

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M161` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied (at `v[c]` or `&t.leaves[c]`, pointing into `std_specs/vec.rs`) | the index is not known to be in range there | a bound in the invariant (R1) |
| invariant not satisfied before loop | the invariant is not known to hold at the start | a fact before the loop that implies it (here the routing loop's invariants R1 and R2, and its `<=` test) |
| postcondition not satisfied, at a `return` inside a loop | the body forgot a fact from before the loop that the `ensures` needs | restate it in the invariant (R3) |
| postcondition not satisfied, at the end, on a "nowhere" clause (`forall\|v\| !in(…)`) | a `forall` in the context that would rule the pair out is triggered on a term the goal never writes | an `assert forall` that writes that term (R5) |
| assertion failed (at an `assert forall`) | the instance for an arbitrary `i, j` does not follow | a fact missing from the invariants (R4) |
| note: recommendation not met (at `t.leaves[c as int]` in spec code) | not an error by itself: a spec index not known to be in range | it goes away with the real error's fix |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and
`s.rows[i][j]` as `s.rows.view().index(i).view().index(j)`. `old(s)` is the parameter `s` as passed in.

---

## Part 1 · `search`

Statement: given `wf(t)`, return a pair `(c, r)`. `c` is the leaf the search descends to: it is in
range (`c < t.leaves.len()`) and covers `k` (`in_child(t.seps@, c as int, k)`). `r` is `Some(v)`
only for a pair `(k, v)` in the tree (`in_tree(t, k, v)`), and `None` only when no leaf holds the key
`k` (`forall|v: u64| !in_tree(t, k, v)`). Only leaf `c` is read, as in a real B+-tree, where each
lookup reads one leaf page; `wf` already rules out the other leaves.

### Routing over the separators

**R1 · `while c < v.len() && v[c] <= x` with `invariant c <= v.len()`** changes the **context** after
the loop: the verifier knows the invariant and that the condition is false, so `c == v.len()` or
`x < v[c]`. `&&` reads `v[c]` only when `c < v.len()`, so the read is in bounds. The test is `<=`: a
value equal to `x` is passed, so `x` lands to its right, which is the separator convention. Without
the invariant, the false condition gives only `c >= v.len()` or `x < v[c]`. In the exercise this
loop counts the separators at or below `k`, and `c` is the leaf to search. Placeholders:
`v: &Vec<u32>` (cut-offs), `x: u32`, the counter `c: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `c <= v.len(),` | ✗ postcondition `c <= v.len(),` · ✗ postcondition `c == v.len() \|\| x < v[c as int],` · ✘ `c <= spec_vec_len(old(v))` |
| probe `assert(c < v.len() ==> v[c as int] != x);` | ✓ known |

The probe shows the convention: the value `c` stopped at is never equal to `x`.

**R2 · `invariant forall|a: int| 0 <= a < c ==> v[a] <= x`** changes the **goal list**: "every value
passed so far is at or below `x`". The body passes `v[c]` only when `v[c] <= x`, so one pass keeps
it. With R1's exit fact this is `in_child(seps, c, k)` in the exercise: `seps[c - 1] <= k` from R2,
`k < seps[c]` from R1. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|a: int\| 0 <= a < c ==> v[a] <= x,` | ✗ postcondition `forall\|a: int\| 0 <= a < c ==> v[a] <= x,` |

### Scanning one leaf

**R3 · `let row = &s.rows[i];`** changes the **context**: `row == s.rows[i as int]` is known, so
`row[j]` is `s.rows[i][j]`. In spec code `s.rows[i][j]` means `s.rows@[i]@[j]`, the entry `j` of row
`i`. Inside a loop body that fact is forgotten, like any fact about a local from before the loop,
so restate `row == s.rows[i as int]` (with `as int`, since `i` is a `usize`) when the body needs it:
here for the `return` inside the loop. After the loop it is known again, because only the body is
cut off from what came before. In the exercise the body's `return (c, Some(leaf[j].1))` needs
`leaf == t.leaves[c as int]` for `in_tree`, and the routing facts `c < t.leaves.len()` and
`in_child(t.seps@, c as int, k)` for the returned `c`, so all three are restated (W2 restates a row
index and its band the same way). Placeholders: `s: &Shelf`, a shelf of rows of `(item id, count)` pairs, and
`i < s.rows.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `row == s.rows[i as int],` | ✗ postcondition `r matches Some(j) ==> j < s.rows[i as int].len() && s.rows[i as int][j as int].1 == 0,` · ✘ `j < spec_vec_len(old(s).rows.view().index(old(i)))` · ✘ `old(s).rows.view().index(old(i)).view().index(j).1 == 0` |

**R4 · `invariant forall|jj: int| 0 <= jj < j ==> row[jj].0 != x`** changes the **goal list**: "no
entry scanned so far has key `x`". A pass that does not return has `row[j].0 != x`, so one pass keeps
the invariant, and at `j = row.len()` it says `x` is nowhere in the row. Placeholders:
`row: &Vec<(u32, u32)>`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|jj: int\| 0 <= jj < j ==> row[jj].0 != x,` | ✗ postcondition `!found ==> forall\|j: int\| 0 <= j < row.len() ==> row[j].0 != x,` |
| probe `assert(row[j as int].0 != x);` | ✓ known |

The probe sits after the `if … { return true; }`: on that path the branch was not taken.

### Ruling out every leaf for `None`

**R5 · `assert forall|i: int, j: int| A implies s.rows[i][j].0 != x by {}`** changes the **context**.
`tidy`'s `forall` (row `i` holds only ids `10 * i <= id < 10 * i + 10`) is triggered on the id
`s.rows[i][j].0`. `stocked(s, x, n)` says some row holds the pair `(x, n)`: an `exists|i, j|` over
`s.rows[i][j] == (x, n)`. The goal "no pair `(x, n)` anywhere", `forall|n| !stocked(s, x, n)`, mentions only
whole pairs `s.rows[i][j] == (x, n)`, never their `.0`, so `tidy` is never used. Restating the goal
on the id, even with an empty body, writes the trigger term for an arbitrary `i, j`: `tidy` fires,
linear arithmetic finishes, and the original goal follows. In the exercise `wf`'s range `forall` is
triggered on the key `t.leaves[i][j].0` and `in_tree` mentions only pairs, so the same one statement
(over all leaves, `implies t.leaves[i][j].0 != k`) closes the `None` case. Placeholders: `s` with
`tidy(s)`, `x >= 10 * s.rows.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `assert forall\|i: int, j: int\| 0 <= i < s.rows.len() && 0 <= j < s.rows[i].len() implies s.rows[i][j].0 != x by {}` | ✗ postcondition `forall\|n: u32\| !stocked(s, x, n),` |

### Worked combinations

**W1 · R1 + R2 on rising cut-offs:** `c` counts the cut-offs at or below `x`. Everything before `c`
is at or below `x` (R2). Everything from `c` on is above `x`: `v[c]` by R1's exit fact, the rest by
`rising` (the values strictly increase). `rising` is a `requires`, and it is known after the loop
without restating. In the exercise this is why no leaf other than `c` covers `k`.

| Experiment | Verifier |
|---|---|
| off W1 `c <= v.len(),` | ✗ postcondition `c <= v.len(),` · ✘ `c <= spec_vec_len(old(v))` |
| off W1 `forall\|a: int\| 0 <= a < c ==> v[a] <= x,` | ✗ postcondition `forall\|a: int\| 0 <= a < c ==> v[a] <= x,` · ✘ `old(v).view().index(a) <= old(x)` |

**W2 · R3 + R4 + R5 on a tidy shelf:** `x` can only be in row `i = x / 10`. Scan that row,
restating the row index, its band `10 * i <= x < 10 * i + 10` and the row (R3), and recording what
was scanned (R4). Return the row read together with the count, as the exercise returns the leaf
read. The `Some` witness needs no step: `stocked`'s `exists` is triggered on `s.rows[i][j]`, and
the read `row[j]` writes that term. If `x` is not there, one `assert forall` on the id (R5) rules
out every row: row `x / 10` by the scan invariant, the others by `tidy`.

| Experiment | Verifier |
|---|---|
| off W2 `i < s.rows.len(),` | ✗ postcondition `r.0 < s.rows.len(),` · ✗ postcondition `r.1 matches Some(n) ==> stocked(s, x, n),` · ✘ `r.0 < spec_vec_len(old(s).rows)` |
| off W2 `10 * i <= x < 10 * i + 10,` | ✗ postcondition `10 * r.0 <= x < 10 * r.0 + 10,` |
| off W2 `row == s.rows[i as int],` | ✗ postcondition `r.1 matches Some(n) ==> stocked(s, x, n),` · ✘ `stocked(old(s), old(x), n)` |
| off W2 `forall\|jj: int\| 0 <= jj < j ==> row[jj].0 != x,` | ✗ assertion `assert forall\|a: int, j: int\| 0 <= a < s.rows.len() && 0 <= j < s.rows[a].len() implies s.rows[a][j].0 != x by {}` |
| off W2 `assert forall\|a: int, j: int\| 0 <= a < s.rows.len() && 0 <= j < s.rows[a].len() implies s.rows[a][j].0 != x by {}` | ✗ postcondition `r.1 is None ==> forall\|n: u32\| !stocked(s, x, n),` · ✘ `!(stocked(old(s), old(x), n))` |

Without `i < s.rows.len()` Verus also prints "note: recommendation not met" at `s.rows[i as int]`
in a later invariant. The exercise is W1's routing loop followed by W2's scan and `assert forall`.

## Traps

- **`<=` in the routing test.** `t.seps[c] <= k` passes a separator equal to `k`, so `k` goes to the
  right leaf. With `<` the search stops at the leaf to the left, and `in_child(t.seps@, c as int, k)`
  is "not satisfied before loop" when the scan loop starts.
- **The scan body forgets `leaf` and the routing facts** (R3). The `return (c, Some(…))` inside the
  loop needs `leaf == t.leaves[c as int]`, `c < t.leaves.len()` and `in_child(t.seps@, c as int, k)`.
  The code after the loop does not: `wf(t)` and the routing facts are known again there.
- **`wf`'s range `forall` does not fire on the `None` goal** (R5). The goal mentions pairs
  `t.leaves[i][j]`, the trigger is the key `t.leaves[i][j].0`. One `assert forall` with an empty body
  fixes it.
- **Spec indexes are `int`.** `t.leaves[c as int]` and `leaf[j as int]` need the cast, since `c` and
  `j` are `usize`. Bound variables of a `forall` are already `int`: `t.seps[a]`, `leaf[jj]`.
- **The witness for `Some` is automatic here** (as in W2), because the value returned is the `v` of
  the `ensures`, and the read `leaf[j]` writes in_tree's trigger term `t.leaves[c][j]`. No assert is
  needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| count the sorted separators at or below `k` | `while c < v.len() && v[c] <= k invariant c <= v.len(), … decreases v.len() - c` | R1 |
| after the loop: `c` stopped at a value above `k`, or at the end | nothing: the invariant `c <= v.len()` and the false condition give it | R1 |
| "every separator passed is at or below `k`" | `invariant forall\|a: int\| 0 <= a < c ==> v[a] <= k` (`a` is already `int`) | R2 |
| a reference to leaf `c`, used in a loop body | `let leaf = &t.leaves[c];` and `invariant leaf == t.leaves[c as int]` (`c` is `usize`, so `as int`) | R3 |
| the routing facts, used in a loop body | `invariant c < t.leaves.len(), in_child(t.seps@, c as int, k)` (`as int` on `c`; `<` with `len()` needs none) | R3 |
| "no key scanned so far is `k`" | `invariant forall\|jj: int\| 0 <= jj < j ==> leaf[jj].0 != k` (`jj` is already `int`) | R4 |
| fire a `forall` triggered on a field the goal does not mention | `assert forall\|i: int, j: int\| … implies t.leaves[i][j].0 != k by { }` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
