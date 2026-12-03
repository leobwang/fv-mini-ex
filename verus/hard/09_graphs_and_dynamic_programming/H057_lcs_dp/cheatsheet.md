# H057 · LCS length by DP: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; and the M037 constructs: `Vec::new`/`push`, `for`
loops, loop isolation, overflow obligations. **New here:** induction over two arguments
(`decreases i + j`), a row built from index 1 that reads back its own last entry, a `forall` about
an input `Vec`'s entries restated next to its length, lemma calls in exec code as overflow bounds,
rolling rows (`row = step(&row, i)`).

A **longest common subsequence** (LCS) of two sequences is a longest sequence that can be obtained
from each of them by deleting elements. `lcs(a, b, i, j)` in the spec is its length for the
prefixes `a[..i]` and `b[..j]`. The DP table has one entry per pair `(i, j)`; **row `i`** is the
entries `lcs(a, b, i, 0), …, lcs(a, b, i, b.len())`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H057` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call or an `assert` that supplies the missing fact |
| postcondition not satisfied, in a recursive `proof fn` | the induction hypothesis is missing at some smaller argument pair | call the lemma itself at that pair (R1) |
| could not prove termination | a recursive call's arguments are not smaller by the `decreases` measure | call it on a pair with a smaller `i + j` (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for the next index | a step in the body, or a stronger invariant (R2, R3) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values (push the first entry before the loop), or the invariant at the start index |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound from a lemma call (R4), or from the invariant |
| precondition not satisfied | a call's `requires` (or `v[i]`'s `i < v.len()`) is not known there | restate the fact in the loop invariant (R3), or keep the length invariant (R2, R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and
`(i - 1) as nat` as `clip(nat, i - 1)`; `old(v)` is `v` at the start of the function.

---

## Part 1 · `lemma_lcs_le`

Statement (milestone): `lcs(a, b, i, j) <= i`. The exec code needs it: `prev[j - 1] + 1` is a
`u64` addition, and only this bound shows it cannot overflow.

### Induction over two arguments

**R1 · a `proof fn` with `decreases i + j` that calls itself on smaller pairs** changes the
**context**: each recursive call adds the lemma's `ensures` at the smaller pair (the induction
hypothesis there), and adds one goal, that the pair is smaller by `i + j`. Verus unfolds a
recursive spec fn **one level** by itself, so `stairs(i, j)` is known in terms of `stairs(i - 1, j)`
and `stairs(i, j - 1)`; but nothing is known about those two until the lemma is called at them.
A bound needs the hypothesis at **every** pair the one-level unfolding mentions. Subtraction on
`nat` gives an `int`: write `(i - 1) as nat` to pass it back. Placeholders: the guide's
`stairs(i, j)` (from the entry above and the entry to the left, plus one), the bound
`stairs(i, j) <= i + j`.

| Experiment | Verifier |
|---|---|
| probe `assert(stairs(i, j) == top(stairs((i - 1) as nat, j), stairs(i, (j - 1) as nat)) + 1);` | ✓ known |
| probe `assert(stairs((i - 1) as nat, j) <= i - 1 + j);` | ✗ unknown |
| off R1 `r1_stairs_le((i - 1) as nat, j);` | ✗ postcondition `stairs(i, j) <= i + j` |
| off R1 `r1_stairs_le(i, (j - 1) as nat);` | ✗ postcondition `stairs(i, j) <= i + j` |
| probe `r1_stairs_le((i - 1) as nat, j + 1);` | ✗ termination `r1_stairs_le((i - 1) as nat, j + 1);` |

The first probe is the one-level unfolding (known); the second is the hypothesis at a smaller pair
(unknown until the call). The last probe calls the lemma at `(i - 1, j + 1)`, whose `i + j` is not
smaller: "could not prove termination". `lcs` mentions three smaller pairs, so
`lemma_lcs_le` needs three calls.

## Part 2 · `next_row`

Statement (milestone): from `prev`, row `i - 1` of the table (`prev[j] == lcs(a@, b@, i - 1, j)`),
build `cur`, row `i` (`cur[j] == lcs(a@, b@, i, j)`), both of length `b.len() + 1`.

### Building a row from index 1

**R2 · `w.len() == j` and "every entry so far" with a pre-pushed first entry** change the **goal
list**. The first entry is pushed before the loop, so the loop runs `j` from 1 and both
invariants hold at the start. `w.len() == j` says where the next push lands and makes `w[j - 1]`
a legal index; the entries invariant says what `w[j - 1]` is when the body reads it back.
Placeholders: `n: usize` with `n < 1000`, the rule `w[k] == k`, each entry computed as the last one
plus 1.

| Experiment | Verifier |
|---|---|
| off R2 `w.len() == j,` | ✗ precondition `let last = w[j - 1];` · ✗ invariant maintained `forall\|k: int\| 0 <= k < j ==> w[k] == k` · ✗ postcondition `w.len() == n + 1` |
| off R2 `forall\|k: int\| 0 <= k < j ==> w[k] == k,` | ✗ overflow `w.push(last + 1);` · ✗ postcondition `forall\|k: int\| 0 <= k <= n ==> w[k] == k` · ✘ `last + 1 < 18446744073709551616` |

Without the entries invariant, nothing is known about `last`, so even `last + 1` might overflow.

### A `forall` about an input row inside a loop

**R3 · an input `Vec`'s `forall` restated next to its length** changes the **context** inside the
loop. Loop isolation (M037) applies to quantified facts too: the `requires`' `forall` over `p`'s
entries is not known in the body, and neither is `p.len()`. Restate both in the invariant: the
length makes `p[j]` legal, the `forall` says what `p[j]` is. Both hold trivially before the loop
(`p` never changes) and are kept by every pass. Placeholders: `p: &Vec<u64>` with `p.len() == n` and every
entry `<= 9`.

| Experiment | Verifier |
|---|---|
| off R3 `p.len() == n,` | ✗ precondition `x = p[j];` |
| off R3 `forall\|k: int\| 0 <= k < n ==> p[k] <= 9,` | ✗ invariant maintained `x <= 9` |

### A lemma as an overflow bound

**R4 · `proof { lemma(args); }` in an exec fn** changes the **context**: the lemma's `ensures` at
those arguments become known for the exec code after the block. Called with a bound lemma, it
discharges the overflow goal of a `+ 1` on a value the spec defines recursively. Placeholders:
`x: u64` with `x == stairs(i, j)` for `i, j: u32`, and R1's lemma.

| Experiment | Verifier |
|---|---|
| probe `assert(x <= i + j);` | ✗ unknown |
| off R4 `proof { r1_stairs_le(i as nat, j as nat); }` | ✗ overflow `x + 1` · ✘ `x + 1 < 18446744073709551616` |

### Worked combination

**W1 · R2 + R3 + R4:** row `i` of `stairs` from row `i - 1`. The entry above is `prev[j]`, the
entry to the left is `cur[j - 1]`, the one just pushed (R2). `prev`'s facts and the bounds are
restated in the invariant (R3). R1's lemma at both pairs, in a proof block (R4), makes `+ 1` safe.
The exec `if up >= left { up } else { left }` is the spec `top(up, left)` with no extra step.

| Experiment | Verifier |
|---|---|
| off W1 `1 <= i <= 1000, 1 <= prev.len() <= 1000,` | ✗ overflow `cur.push(big + 1);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < j ==> cur[k] == stairs(i as nat, k as nat)` · ✘ `big + 1 < 18446744073709551616` |
| off W1 `forall\|k: int\| 0 <= k < prev.len() ==> prev[k] == stairs((i - 1) as nat, k as nat),` | ✗ overflow `cur.push(big + 1);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < j ==> cur[k] == stairs(i as nat, k as nat)` · ✘ `big + 1 < 18446744073709551616` |
| off W1 `cur.len() == j,` | ✗ precondition `let left = cur[j - 1];` · ✗ invariant maintained `forall\|k: int\| 0 <= k < j ==> cur[k] == stairs(i as nat, k as nat)` · ✗ postcondition `cur.len() == prev.len()` |
| off W1 `forall\|k: int\| 0 <= k < j ==> cur[k] == stairs(i as nat, k as nat),` | ✗ overflow `cur.push(big + 1);` · ✗ postcondition `forall\|k: int\| 0 <= k < prev.len() ==> cur[k] == stairs(i as nat, k as nat)` · ✘ `big + 1 < 18446744073709551616` |
| probe `assert(big == top(up as nat, left as nat));` | ✓ known |
| off W1 `r1_stairs_le((i - 1) as nat, j as nat);` | ✗ overflow `cur.push(big + 1);` · ✘ `big + 1 < 18446744073709551616` |
| off W1 `r1_stairs_le(i as nat, (j - 1) as nat);` | ✗ overflow `cur.push(big + 1);` · ✘ `big + 1 < 18446744073709551616` |

`next_row` is the same shape with `lcs`'s three cases: column 0, a match (`prev[j - 1] + 1`, one
lemma call at the pair that entry stands for) and no match (the larger of `prev[j]` and
`cur[j - 1]`, no `+ 1`, so no lemma).

## Part 3 · `lcs_len`

Statement: return `lcs(a@, b@, a.len(), b.len())` for `a.len(), b.len() <= 1_000_000`, keeping one
row of the table at a time.

### Rolling rows

**R5 · `row = step(&row, i);` in a loop over `i` from 1** changes the **goal list**: the invariant says
"`row` is row `i - 1`" (its length and every entry). That invariant is the call's `requires`, and
the call's `ensures` is the invariant for `i + 1`, so the whole old `Vec` is replaced and nothing
about it needs to be kept. After the loop `i` is `m + 1`, so `row` is row `m`. Placeholders:
`start` (row 0, all zeros), the helper `raise(r, i)` (row `i - 1` in, row `i` out, every entry `i`).

| Experiment | Verifier |
|---|---|
| off R5 `row.len() == start.len(),` | ✗ precondition `row = raise(&row, i);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < start.len() ==> row[k] == i - 1` · ✗ postcondition `forall\|k: int\| 0 <= k < start.len() ==> row[k] == m` · ✘ `row.view().index(k) == i - 1` |
| off R5 `forall\|k: int\| 0 <= k < start.len() ==> row[k] == i - 1,` | ✗ precondition `row = raise(&row, i);` · ✗ postcondition `forall\|k: int\| 0 <= k < start.len() ==> row[k] == m` · ✘ `row.view().index(k) == i - 1` |

Without the length, the entries invariant covers `k < start.len()` while `raise` asks about
`k < r.len()`: the two ranges are not known to be the same.

`lcs_len` combines R2 and R5: row 0 is `b.len() + 1` zeros pushed by a loop with R2's two
invariants (no first entry before the loop this time, so the loop starts at 0), then R5's loop
with `next_row` as `step`, and the answer `prev[b.len()]`.

## Traps

- **`requires` are forgotten inside loops** (R3). In `next_row`'s loop restate `1 <= i <= a.len()`,
  `prev.len() == b.len() + 1` and `prev`'s whole `forall`.
- **`prev[j - 1] + 1` is an exec addition on `u64`.** It needs `lcs(.., i - 1, j - 1) <= i - 1`,
  which only `lemma_lcs_le` gives (R4). `i - 1 < a.len()`, and a `usize` fits in `u64`, so that is
  enough: the `1_000_000` bounds are not needed for it.
- **The induction needs all three calls.** `lcs` unfolds to three smaller pairs; leave one out and
  the bound is "postcondition not satisfied" (R1).
- **Subtraction on `nat` is an `int`.** `lcs(a, b, i - 1, j)` does not type-check ("mismatched types"); write
  `(i - 1) as nat`. In exec code `i - 1` on `usize` is checked for underflow: keep `1 <= i` in the
  invariant.
- **Row 0 and column 0 are 0**, and the spec says so (`i == 0 || j == 0`). Push column 0 before
  the inner loop and run it from `j = 1`, so `cur.len() == j` holds at the start.
- **After the outer loop `i` is `a.len() + 1`.** The invariant at that `i` talks about row `a.len()`:
  the answer is `prev[b.len()]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over two arguments | `proof fn l(i: nat, j: nat) ensures … decreases i + j, { if i > 0 && j > 0 { l((i - 1) as nat, j); … } }` | R1 |
| the hypothesis at a smaller pair | call the lemma there, once per pair the definition mentions | R1 |
| a row whose first entry is fixed | `w.push(0); for j in 1..n + 1 invariant w.len() == j, forall\|k: int\| 0 <= k < j ==> w[k] == … { … }` | R2 |
| read the entry just pushed | `w[j - 1]`, known from R2's two invariants | R2 |
| a `forall` about an input `Vec` inside a loop | restate it in the invariant, next to the `Vec`'s length | R3 |
| `x + 1` cannot overflow, `x` defined recursively | `proof { bound_lemma(..); }` before the addition | R4 |
| replace a whole row each pass | `for i in 1..m + 1 invariant row.len() == n, forall\|k: int\| … row[k] == val(i - 1, k) { row = step(&row, i); }` | R5 |
| exec max matching a spec max | `if p >= q { p } else { q }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
