# M230 · vectorAdd launch writes each output once: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants
and `decreases`, `Vec` and its view `v@`, `&mut` parameters with `old(x)` and `final(x)`, `spec fn`,
a `mod` whose struct fields are private; loop isolation (a loop does not see the function's
`requires`, M037 R3); the launch model of M229: thread `t` of block `b` has global index
`gid(b, t, bd) = b * bd + t`, and `cdiv(n, bd) = (n + bd - 1) / bd` blocks cover `n` elements.
**New here:** a buffer known only through one method's contracts (closed accessors `data()` and
`writes()`, open `wf()`) (R1, R2); "exactly once" as a ghost write counter with a done / untouched
split (R3); nested loops, where the inner loop restates what it needs, outer guard included (R4);
a quantified `requires` restated in a loop, written so Verus can pick its trigger (R5); a masked
tail (W1).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), the errors listed, or `✗ other:` and the message when Verus stops before verifying |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M230` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows after the loops does not imply that clause | an invariant that carries the missing fact to the end (R3) |
| invariant not satisfied before loop | the invariant is false where the loop starts; for an outer invariant this is often reported at the inner loop's start, because the inner loop restates it | fix the start value, or check that the outer list really has the fact the inner one restates |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | the fact the body's step needs: the untouched half (R3), the bound of a `while` counter (W2, Traps) |
| precondition not satisfied (on `c.store(…)` / `f.paint(…)`) | the method's `requires` are not known at the call | carry `wf()` and the length in the invariant (R2) |
| possible arithmetic underflow/overflow | an exec `+ *` may leave its type's range | restate the bound it needs in the inner invariant (R4, R5) |
| Could not automatically infer triggers for this quantifier | Verus stops before verifying: no term of the `forall` can serve as its trigger | write a range `lo <= e <= hi` as `lo <= e && e <= hi` (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `final(f)` as `mut_ref_future(old(f))`, `f` inside a body as
`mut_ref_current(…)`, a call argument as `tmp%`, and `v[k]` as `v.view().index(k)`. Every
parameter appears as `old(x)`, also a by-value one.

---

## Part 1 · `vector_add_launch`

Statement: `g = cdiv(n, 128)` blocks of 128 threads run in program order, block `blk` then thread
`t`. Thread `(blk, t)` computes `i = blk * 128 + t` and, if `i < n`, stores `a[i] + b[i]` into
element `i` of `c`. Every store goes through `Buf::store`, which also adds one to the ghost counter
`c.writes()[i]`. Prove that afterwards every `c.data()[k] == a[k] + b[k]` and every
`c.writes()[k] == 1` for `k < n`. The kernel body is frozen; you write only the two invariant lists.
Why it holds: thread `(blk, t)` writes only element `blk * 128 + t`; each element below `n` has
exactly one such thread (M229); so each counter goes from 0 to 1 when its thread runs and is never
touched again. Exactly once, together with threads that read only `a` and `b` and never `c`, is
the informal reason a GPU may run the threads in any order or in parallel with the same result;
this problem proves the counts, not that reduction. Why `blk * 128 + t` never overflows:
`blk < g` and `128 * g <= n + 127`, and `128 * g` is a multiple of 128 while `n <= usize::MAX`,
whose successor (2^32 or 2^64) is a multiple of 128 too, so `128 * g <= usize::MAX + 1`. Division
by the literal 128 is linear, so the verifier finds this by itself, provided the inner loop knows
`blk < g` and `g`'s relation to `n`.

### The buffer and its store

**R1 · a call `f.paint(i, v)` on a `&mut` struct** changes the **context**: afterwards the
method's `ensures` is all that is known about `f`. Entry `i` of `px()` and `hits()` changed (a
`Seq` update), every other entry kept its old value, and `ok()` still holds. Nothing else: `px()`
and `hits()` are closed, so their bodies are hidden outside the module. In the exercise, `store`
plays this role for `c`, with `data()`, `writes()` and `wf()`. Placeholders: the guide's `Frame`
(`px()` pixel values, `hits()` ghost paint counters, `ok()` the open well-formedness),
`f: &mut Frame` with four pixels and `hits()[2] == 0`.

| Experiment | Verifier |
|---|---|
| off R1 `f.paint(2, 7);` | ✗ postcondition `final(f).px()[2] == 7` · ✗ postcondition `final(f).hits()[2] == 2` · ✘ `(mut_ref_future(old(f))).px().index(2) == 7` |
| probe `assert(f.hits()[1] == old(f).hits()[1]);` | ✓ known |
| probe `assert(f.hits()[1] == 0);` | ✗ unknown |

The second probe fails: nothing in the `requires` says what pixel 1's counter was, and `paint`
says only that it did not change.

**R2 · `f.ok()` and `f.px().len() == n` in the invariant** change the **goal list**: they are the
method's `requires`, and a loop sees `f` only through its invariant. Carry them, and every pass
can call `paint`. `px()` is closed, so its length is not tied to any `Vec`'s length: it has to be
in the invariant by name. Placeholders: `f: &mut Frame` with `n` pixels, painted 9 one by one.

| Experiment | Verifier |
|---|---|
| off R2 `f.ok(),` | ✗ precondition `f.paint(i, 9);` · ✘ `(mut_ref_current(tmp%)).ok()` |
| off R2 `f.px().len() == n,` | ✗ precondition `f.paint(i, 9);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> f.px()[k] == 9,` · ✘ `tmp% < (mut_ref_current(tmp%)).px().len()` |

### Exactly once

**R3 · a split of the counters at the loop position** changes the **goal list**:
`forall|k: int| 0 <= k < i ==> f.hits()[k] == 1` (done) and
`forall|k: int| i <= k < n ==> f.hits()[k] == 0` (untouched). The done half carries the result to
the end. The untouched half is what makes the next `paint`'s count `0 + 1 == 1`; without it the
count at `i` is "its old value plus one" for an old value nobody knows. Placeholders:
`f: &mut Frame` with `n` pixels, all counters 0 at the start.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|k: int\| 0 <= k < i ==> f.hits()[k] == 1,` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> final(f).hits()[k] == 1` |
| off R3 `forall\|k: int\| i <= k < n ==> f.hits()[k] == 0,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> f.hits()[k] == 1` |

### Two loops, one inside the other

**R4 · restating in the inner invariant** changes the **context** of the inner loop. Loop
isolation holds between nested loops too: the inner loop sees neither the function's `requires`,
nor the outer invariant, nor what the outer loop knows about its own variable. What its body
needs, it restates, including that fact: `r < rows` here, from the range of `for r in 0..rows`;
`blk < g` in the exercise, from the guard of `while blk < g`. The guide's loops are `for` loops
(the exercise's `while` loops are frozen); loop isolation works the same way for both.
Placeholders: `rows <= 1000`, a counter `s` that counts `rows * 4` passes.

| Experiment | Verifier |
|---|---|
| off R4 `rows <= 1000,` | ✗ overflow `s = s + 1;` · ✘ `s + 1 < 18446744073709551616` |
| off R4 `r < rows,` | ✗ overflow `s = s + 1;` · ✘ `s + 1 < 4294967296` |

Without `r < rows`, `s == r * 4 + col` no longer bounds `s`: the inner loop does not know
that `r` is a row that exists. The two `✘` lines in each tree are Verus checking both sizes of
`usize`.

**R5 · a quantified `requires`, restated** changes the **context** inside the loop. Here it is the
range of each sum `p[k] + q[k]` of two `i16` audio streams, which the body's `p[i] + q[i]` needs.
Write the range as two comparisons joined by `&&`: in the chained form
`lo <= p[k] + q[k] <= hi` Verus finds no trigger, and it stops before verifying with "Could not
automatically infer triggers for this quantifier" (the probe). Placeholders: `p q: &Vec<i16>` of
equal length.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < p.len() ==> -32768 <= p[k] + q[k] && p[k] + q[k] <= 32767,` | ✗ overflow `w.push(p[i] + q[i]);` · ✘ `tmp% + tmp% < 32768` |
| probe `forall\|k: int\| 0 <= k < p.len() ==> -32768 <= p[k] + q[k] <= 32767,` | ✗ other: Could not automatically infer triggers for this quantifier (Verus stops before verifying) |

### Worked combinations

**W1 · R2 + R3 with a mask:** a loop over `0..cap` with `cap >= n` paints only the pixels below
`n`; the last passes are masked off by `if i < n`. Both halves of the split stop at `n`: past `n`
there are no pixels, and `hits()` says nothing there. The probe is the done half without the
`k < n` bound: it claims counts past `n`, where the masked passes paint nothing.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < n && k < i ==> f.hits()[k] == 1,` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> final(f).hits()[k] == 1` |
| off W1 `forall\|k: int\| i <= k < n ==> f.hits()[k] == 0,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < n && k < i ==> f.hits()[k] == 1` |
| probe `forall\|k: int\| 0 <= k < i ==> f.hits()[k] == 1,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> f.hits()[k] == 1,` |

**W2 · R2 + R3 + R4:** a frame of `rows x 8` pixels painted row by row; pixel `(r, col)` is
`r * 8 + col`. The outer split point is the first pixel of row `r`, `r * 8`; the inner one is the
current pixel, `r * 8 + col`. The inner loop restates `r < rows` (R4). At its exit `col == 8`,
and `r * 8 + 8` is the next row's first pixel, which is what the outer invariant needs at
`r + 1`. A `for` loop knows its own range (`0 <= col <= 8` in the invariant), so `col <= 8` need
not be written here. A `while` loop knows only its invariant: in the exercise, `t <= 128` is a
clause you write, or the outer untouched half fails at the end of the outer body (SKELETON
checkpoint). The third row is R3 again, one level down: without the inner untouched half, the
inner done half and the outer untouched half both fail.

| Experiment | Verifier |
|---|---|
| off W2 `r < rows,` | ✗ overflow `f.paint(r * 8 + col, 1);` · ✗ precondition `f.paint(r * 8 + col, 1);` · ✘ `r * 8 < 18446744073709551616` |
| off W2 `forall\|k: int\| 0 <= k < r * 8 + col ==> f.hits()[k] == 1,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < r * 8 ==> f.hits()[k] == 1,` |
| off W2 `forall\|k: int\| r * 8 + col <= k < rows * 8 ==> f.hits()[k] == 0,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < r * 8 + col ==> f.hits()[k] == 1,` · ✗ invariant maintained `forall\|k: int\| r * 8 <= k < rows * 8 ==> f.hits()[k] == 0,` |

The exercise combines the two: W2's two-level split, with W1's mask (`i < n`) cutting both halves
at `n`, plus the value half (`c.data()[k] == a[k] + b[k]`) next to the counter half.

## Traps

- **Only invariant clauses go in the two gaps.** `decreases`, `while`, `loop`, `return` and
  `verifier` are BANNED outside the spec regions. Verus requires a `decreases` on every `while`
  ("loop must have a decreases clause"), so without that word a gap cannot close the frozen loop
  header and add code of its own; the frozen `decreases` lines come after the gaps.
- **The inner loop forgets the outer guard** (R4). Without `blk < g` in the inner invariant, the
  frozen line `let i = blk * 128 + t;` may overflow as far as the verifier knows.
- **`blk * 128 + t` fits in `usize` only because of `g == cdiv(n, 128)`**, restated in both
  lists. No bound on `n` is needed: `128 * g` is at most `usize::MAX + 1` (see the Statement).
- **The mask cuts both halves at `n`** (W1). The last block is partly masked off (`i >= n`): a
  done half `k < blk * 128` without `k < n` claims elements that do not exist.
- **The untouched half is what gives exactly once** (R3). Without "from the current index up to
  `n` every count is 0", the store's count is "old + 1" for an unknown old value.
- **`t <= 128`, not `t < 128`, and you must write it.** A `while` loop knows only its invariant
  (unlike the guide's `for` loops, W2). The invariant must also hold when the inner loop exits,
  with `t == 128`; the outer list then needs `blk * 128 + 128 == (blk + 1) * 128`, which is
  linear.
- **Write a range as two comparisons** (R5). The chained `lo <= x <= hi` inside a `forall` over
  `a[k] + b[k]` gives "Could not automatically infer triggers for this quantifier".
- **`data()` and `writes()` are closed.** Their lengths and values are known only through `wf()`,
  the `requires` and `store`'s `ensures`; keep `c.wf()` and `c.data().len() == n` in both lists
  (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what a `&mut` method call leaves known | its `ensures`, nothing more (closed accessors hide the body) | R1 |
| call the method in every pass | `invariant f.ok(), f.px().len() == n,` | R2 |
| "each element changed exactly once" | `forall\|k: int\| 0 <= k < i ==> f.hits()[k] == 1, forall\|k: int\| i <= k < n ==> f.hits()[k] == 0,` | R3 |
| inner loop needs an outer fact | restate it in the inner invariant, the outer loop's range or guard included (`r < rows`) | R4 |
| a quantified range in an invariant | `forall\|k: int\| … ==> lo <= p[k] + q[k] && p[k] + q[k] <= hi` | R5 |
| masked tail `if i < n` | cut both halves at `n`: `0 <= k < n && k < i`, `i <= k < n` | W1 |
| row by row | outer split at `r * 8`, inner at `r * 8 + col`; a `while` counter also needs `col <= 8` | W2 |
| thread `t` of block `b` | `gid(b, t, bd) = b * bd + t`; blocks launched `cdiv(n, bd) = (n + bd - 1) / bd` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
