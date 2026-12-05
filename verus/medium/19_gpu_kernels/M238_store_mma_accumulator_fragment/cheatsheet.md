# M238 · Store the mma accumulator fragment: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`Vec` and `v@`, `&mut` parameters with `old`/`final`, `spec fn`, a `mod` with private fields; loop
isolation (M037 R3); the mma accumulator layout `crow`/`ccol` and its inverse (E138); and M230:
calls on the write-counting buffer `Buf` (`store` updates `data()[i]` and adds one to
`writes()[i]`), the done/untouched split of a counter, and restating the outer guard in an inner
loop. **New here:** an index map's inverse as spec fns, checked with probes (R1); a counter
invariant written through that inverse, for a loop that does not write in index order (R2);
choosing a quantifier's trigger with `#![trigger …]` (R3); indexing a `Vec<Vec<…>>` (R4); and
values tied to the counter, with a lexicographic "comes earlier" for nested loops (W1).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M238` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body | one pass of the body, started from the invariant and the guard, does not give the invariant back | a missing invariant line the body relies on (the inner loop's own counter, say), the right trigger (R3), or a formula that is true for the real order (R2) |
| invariant not satisfied before loop | the invariant is false, or not known, at the loop's start | for an inner loop: the outer invariant lacks the fact (restate it there too) |
| postcondition not satisfied | the invariants at the loop's exit do not give that `ensures` clause | an invariant that covers every element at the exit: the counter formula (R2), the values (W1) |
| precondition not satisfied (on the store line) | `store`'s `requires` or an index bound is not known: `out.wf()`, the index below `data().len()`, `l < frag.len()` or `i < frag[l].len()` | restate out's shape, frag's shape (R4) and the outer guard in the inner invariant |
| possible arithmetic underflow/overflow | an exec `+` or `*` on `usize` may overflow, because the variable's range is not known | the bound that limits it, here the outer guard `l < 32` restated in the inner invariant |
| assertion failed (on a probe) | the fact is not known there | check the formula; with literal divisors a true layout fact verifies by itself (R1) |
| error[E0283]: type annotations needed | `if … { 1 } else { 0 }` compared with a `nat` counter: the literals have no type | write `{ 1nat } else { 0nat }` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |

In the trees Verus writes every parameter as `old(x)`, `final(out)` as
`mut_ref_future(old(out))`, and an exec value cut to `usize` as `clip(usize, …)`.

---

## Part 1 · `store_c_fragment`

Statement: a warp of 32 lanes holds the 16 x 8 accumulator tile of `mma.m16n8k16`: register `i`
of lane `l` holds element `(crow(l, i), ccol(l, i))`, and its value is `frag[l][i]`. The frozen
kernel body stores the tile row-major into `out` (element `(r, c)` at `r * 8 + c`), lane by lane
and in each lane register by register. Prove that afterwards each register's value sits at its
element, and that each of the 128 elements was written exactly once. You add the two loops'
invariants, plus spec fns of your own. The stored set after `(l, i)` is not a prefix of
`0 .. 127`, so M230's split at the current index does not work.

### Who wrote element k

**R1 · an inverse index map as spec fns.** With literal divisors, the **context** already holds
every fact about `/` and `%` that a layout needs, in both directions: the verifier proves
`at(step_of(k)) == k` and `step_of(at(i)) == i` by itself. So the inverse needs no proof, only
the right formula, and a probe checks it. To find the formula, read the map's digits backwards:
`at(i) = (i % 2) * 4 + i / 2` puts `i % 2` in the row and `i / 2` in the column, so from pixel
`k` the row `k / 4` and the column `k % 4` give the two digits back. Placeholders: a 2 x 4 frame
painted column by column, step `i` paints pixel `at(i)`; `step_of(k) = (k % 4) * 2 + k / 4`.

| Experiment | Verifier |
|---|---|
| probe `assert(at(step_of(k)) == k);` | ✓ known |
| probe `assert(step_of(at(i)) == i);` | ✓ known |
| probe `assert(0 <= step_of(k) < 8);` | ✓ known |
| probe `assert(at(k / 2 + (k % 2) * 4) == k);` | ✗ unknown |

The last probe is a wrong guess (it applies the forward map's formula to `k`): a wrong inverse
fails as plainly as a missing proof would.

### A counter for a loop that does not write in index order

**R2 · `hits()[k] == if done(k, i) { 1nat } else { 0nat }` for every `k`** adds one invariant to
the **goal list**: kept by every pass, and at the exit it gives "every count is 1". When a loop
writes in a scrambled order, the set it has written is not `0 .. i - 1`, so M230's split (done
below `i`, untouched from `i` on) is false. Describe each element by the step that writes it
instead: with R1's inverse, `done(k, i) = step_of(k) < i`. One formula covers both halves, and
the pass that writes `at(i)` turns exactly that element's `0` into `1`. Placeholders: the 2 x 4
frame, `done(k, i)`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|k: int\| 0 <= k < 8 ==> f.hits()[k] == if done(k, i as int) { 1nat } else { 0nat },` | ✗ postcondition `forall\|k: int\| 0 <= k < 8 ==> final(f).hits()[k] == 1,` |
| probe `forall\|k: int\| 0 <= k < i ==> f.hits()[k] == 1,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> f.hits()[k] == 1,` |

The probe is M230's done half: step 1 paints pixel 4, not pixel 1, so it is not kept.

### Which term fires a forall

**R3 · `#![trigger f.px()[k]]`** changes which terms instantiate a `forall` in the **context**.
A `forall` fact is used only at terms that match its trigger. For
`0 <= k < 8 && done(k, i) ==> f.px()[k] == src[step_of(k)]` Verus picks `done(k, i)`, a term that
contains the loop position. The goal at the end of a pass mentions `done(k, i + 1)`, which never
matches `done(k, i)`, so the old invariant is never used. The buffer read `f.px()[k]` is in the
goal and, through `paint`'s update, in the old state too, so with that trigger the old invariant
fires. Placeholders: the 2 x 4 frame, `src: &Vec<u32>` of length 8.

| Experiment | Verifier |
|---|---|
| off R3 `#![trigger f.px()[k]]` | ✗ invariant maintained `0 <= k < 8 && done(k, i as int) ==> f.px()[k] == src[step_of(k)],` · ✗ postcondition `forall\|k: int\| 0 <= k < 8 ==> final(f).px()[k] == src[step_of(k)],` |

### Rows of a Vec of Vecs

**R4 · `m[r][c]` on a `Vec<Vec<u32>>`** adds two index goals to the **goal list**:
`r < m.len()` and `c < m[r].len()`. The second is about each row, so the `requires` state it as
a `forall` with the trigger `m[j]` (the row read), and inside a loop that `forall` is restated
like any other `requires` (loop isolation). Placeholders: `m` with 3 rows of 2 entries.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j2: int\| 0 <= j2 < 3 ==> (#[trigger] m[j2]).len() == 2,` | ✗ precondition `w.push(m[j][1]);` |
| probe `assert(m[j as int].len() == 2);` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R4, nested, with the values tied to the counter:** a 4 x 4 tile painted column
by column, column `c` outer and row `r` inner; pixel `(r, c)`, at `r * 4 + c`, gets `src[c][r]`.
The pair that paints pixel `k` is `(col_of(k), row_of(k)) = (k % 4, k / 4)` (R1). With two loops
"already painted" is lexicographic: `earlier(k, c, r)` says that `k`'s column is before `c`, or
it is column `c` and `k`'s row is before `r`. Both loops keep the counter through `earlier`
(R2). The values need no `earlier`: wherever the counter says 1, the pixel holds `src` at its
pair. That line does not mention the loop position, so it is the same in both loops, and its
default trigger is fine (R3's form, conditioned on `earlier`, works too, with the trigger). The
inner loop restates `src`'s shape (R4) and the outer guard `c < 4` (M230 R4). At the inner exit
`r >= 4`, and since every row is below 4, `earlier(k, c, r)` is `earlier(k, c + 1, 0)`.

| Experiment | Verifier |
|---|---|
| off W1 `c < 4,` | ✗ overflow `f.paint(r * 4 + c, src[c][r]);` · ✗ precondition `f.paint(r * 4 + c, src[c][r]);` · ✘ `clip(usize, r * 4) + c < 4294967296` |
| off W1 `forall\|j: int\| 0 <= j < 4 ==> (#[trigger] src[j]).len() == 4,` | ✗ precondition `f.paint(r * 4 + c, src[c][r]);` |
| off W1 `forall\|k: int\| 0 <= k < 16 ==> f.hits()[k] == if earlier(k, c as int, r as int) { 1nat } else { 0nat },` | ✗ invariant maintained `forall\|k: int\| 0 <= k < 16 ==> f.hits()[k] == if earlier(k, c as int, 0) { 1nat } else { 0nat },` |
| off W1 `forall\|k: int\| 0 <= k < 16 && f.hits()[k] == 1 ==> f.px()[k] == src[col_of(k)][row_of(k)],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < 16 && f.hits()[k] == 1 ==> f.px()[k] == src[col_of(k)][row_of(k)],` |

Without the inner counter or the inner values line, the inner loop forgets what it did, and the
outer loop's line is what fails. The exercise is W1 with a harder inverse: the element index
`k` splits into a row and a column first, and each of those into two digits of the owner, as
in E138.

## Traps

- **The stored set is not a prefix.** M230's split at the current element is false here; with
  it, the inner done half and the outer untouched half are "not satisfied at end of loop body".
  Use one counter formula through the owner (R2).
- **The trigger of a "comes before" forall.** If the values are conditioned on "the owner comes
  before (l, i)" rather than on the counter, Verus's default trigger is that predicate, which
  contains the loop position, and the values invariant is not kept (R3). Add
  `#![trigger out.data()[k]]`, or tie the values to the counter (W1).
- **The inner loop sees only its own invariant** (loop isolation). It restates frag's shape (R4),
  out's shape and the outer guard `l < 32`. Without the guard, `r * 8 + c` may overflow and is
  not known to be below 128 ("possible arithmetic underflow/overflow" and "precondition not
  satisfied" on the store line).
- **`{ 1 } else { 0 }` does not type-check** against the `nat` counter: Verus stops with
  error[E0283] "type annotations needed". Write `{ 1nat } else { 0nat }`.
- **No `i <= 4` or `l <= 32` is needed.** At an exit the guard is false, and "before" at a
  position past the end already covers every owner, since registers are below 4 and lanes below
  32.
- **The gaps take invariant clauses only.** `store` is banned outside the frozen regions (the
  card's BANNED line): the frozen body's stores are the only ones, so the ensures can come only
  from invariants about that lane-major loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the step that wrote element `k` | an inverse spec fn, digits read backwards; check it with `assert(at(step_of(k)) == k);` | R1 |
| a counter when the write order is not a prefix | `forall\|k: int\| 0 <= k < n ==> f.hits()[k] == if done(k, i as int) { 1nat } else { 0nat }` | R2 |
| a `forall` the next pass must reuse | `forall\|k: int\| #![trigger f.px()[k]] …`: the buffer read, not a predicate of the loop position | R3 |
| index a `Vec<Vec<…>>` inside a loop | restate `forall\|j: int\| 0 <= j < R ==> (#[trigger] m[j]).len() == C` | R4 |
| "already written" for two nested loops | `col_of(k) < c \|\| (col_of(k) == c && row_of(k) < r)`, in a spec fn | W1 |
| values, once the counter is known | `forall\|k: int\| 0 <= k < n && f.hits()[k] == 1 ==> f.px()[k] == …`, the same line in both loops | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
