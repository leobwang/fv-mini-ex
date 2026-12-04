# M074 · A page-range iterator for for-loops: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). The guide's objects are two iterators of its own:
**Ticks** (counts down `left - 1, …, 0`) and **Span** (yields `lo, …, hi - 1`), each with an
`impl IteratorSpecImpl`. **R1** is **r1_skip_one**, **R2** is **Ticks**'s `next`, **R3** is
**r3_count**, **W1** is **Span**'s `next` and **W2** is **w2_collect**. Toggle a step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `Seq`; E093 (`for x in it: v.iter()` with `it.index@`); M061 (a
trait's method contracts inherited by its impls); M073 (vstd's contract for `next`, `remaining()`,
`decrease()`, from the caller's side). **New here:** a user type that is a std `Iterator`, with
its Verus spec in `impl IteratorSpecImpl` (`remaining`, `decrease`, `peek`, …); implementing
`next` to meet vstd's contract with no `requires`; a `for` loop over your own type, with
`it.index@`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M074` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at `std_specs/iter.rs` (vstd's `next`) and at your `next`'s body, `at the end of the function body` | your `next` breaks vstd's contract: it returned the wrong item, did not drop the head of `remaining()`, or returned `Some` when `remaining()` was empty | make the guard exactly "`remaining()` is not empty" and return the item before advancing (R1, R2) |
| possible arithmetic underflow/overflow inside `next` | `next` has no `requires`, so a field operation can leave its type's range for some field values | test the fields first, in the guard (R2, W1) |
| found a cyclic self-reference in a definition | `next`'s body calls `IteratorSpec::remaining`, whose meaning depends on the `impl Iterator` being defined | state facts on the fields; `remaining()` is for specs outside `next` |
| postcondition not satisfied on a client's own `ensures` | the facts from the calls (R1) or the loop's invariants (R3) do not give that clause | the missing call, or the invariant that carries the fact |
| invariant not satisfied at end of loop body | invariant + the body's facts do not give the invariant at `it.index@ + 1` | the invariant that pins down what changed (the length, W2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `mut_ref_current(self)` is `self` now, `mut_ref_current(old(self))` is `old(self)`
and `mut_ref_future(old(self))` is `final(self)`. `%return` is the value `next` returned.
`v.len()` is `spec_vec_len(v)` and `v[k]` is `v.view().index(k)`.

---

## Part 1 · `next`

Statement: `Pages { cur, end }` yields the addresses `cur, cur + 4096, …` (page-sized steps from
`cur`), one for each whole 4096-byte page left below `end`. The frozen `impl IteratorSpecImpl for
Pages` says so: `remaining()` is `Seq::new(npages(cur, end), |i| (cur + 4096 * i) as u64)`, where
`npages(cur, end) = (end - cur) / 4096` if `cur <= end` and `0` otherwise (the `as u64`, which you
see in the ✘ trees, never wraps: for `i < npages`, `cur + 4096 * i < end`); `decrease()` is `Some(npages(cur, end))`; `peek(i)` is the `i`-th
item of the same sequence. Write the body of `next` so that it meets vstd's contract for
`Iterator::next` for every value of the fields.

### The contract of `next`

**R1 · `impl IteratorSpecImpl`** changes the **context** after every call of `next()` on the type:
vstd's contract for `Iterator::next`, stated over the spec fns, holds. If `remaining()` is not
empty, the call returns `Some(remaining()[0])` and the new `remaining()` is the old one's
`drop_first()`; otherwise it returns `None` and `remaining()` does not change. (With
`obeys_prophetic_iter_laws()` true, that is all of it; `decrease()` must also go down when an item
is returned.) The same contract is the **goal list** of the type's own `next`: Verus proves it
"at the end of the function body", although nothing is written above that `fn`. Placeholders:
`t: Ticks` starting at `left == 2`, which yields `1`, then `0`, then `None`.

| Experiment | Verifier |
|---|---|
| off R1 `t.next();` | ✗ postcondition `r == Some(0u32),` · ✘ `r.0 =~= 0` |
| probe `let z = t.next(); assert(z is None);` | ✓ known |

### A total `next`

**R2 · `next` with no `requires`** changes the **context** at its start: vstd's contract has no
`requires`, so nothing is known about the fields, and `next` must work for all of them. A guard on
the fields does two jobs: it is exactly "`remaining()` is empty" (so the `None` branch is right),
and on the other side it makes every exec operation safe. For `Ticks`, `left == 0` is both.
Past the guard, that the `Seq::new` for the new fields is the old one's `drop_first` (R1's goal)
is seen by itself: no `=~=`. Placeholders: `Ticks { left: u32 }`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.left > 0);` | ✗ unknown |
| off R2 `if self.left == 0 { return None; }` | ✗ overflow `self.left = self.left - 1;` · ✘ `0 <= (mut_ref_current(self)).left - 1` |

With the guard gone, `left == 0` makes `left - 1` underflow. The overflow error is the only one:
the verifier does not go on along a path where an exec operation already failed.

### Worked combination

**W1 · R1 + R2** with a `remaining()` length that has two branches: `Span { lo, hi }` has
`hi - lo` items if `lo <= hi` and none otherwise, like `npages`. The first guard rules out
`lo > hi`, so `hi - lo` cannot underflow; the second is "no item left"; past both, `lo < hi`, so
`lo + 1` cannot overflow. Then: keep `lo`, advance it, return the kept value.

| Experiment | Verifier |
|---|---|
| off W1 `if self.lo > self.hi { return None; }` | ✗ overflow `if self.hi - self.lo == 0 { return None; }` · ✘ `0 <= (mut_ref_current(self)).hi - (mut_ref_current(self)).lo` |

The exercise's `next` is the same with a step of 4096 instead of 1: "a whole page of room" is the
second test, and it also makes `cur + 4096` safe. Write the two tests as one guard.

## Part 2 · `collect_pages`

Statement: for `start % 4096 == 0` and `start <= end`, return the `(end - start) / 4096` page
addresses `start, start + 4096, …`, each a multiple of 4096, collected with
`for p in it: (Pages { cur: start, end })`.

### A for loop over your own iterator

**R3 · `for x in it: (e)`** with a user iterator `e` changes the **goal list** as a `for` over a
range does: the invariant at the start, kept by one pass, and the code after the loop. `it.index@`
is the number of passes so far (ghost; spec code only). The **context** gains, by themselves: in
the body, `it.index@ < ` the length of `e`'s `remaining()`, and `x` is the item
`peek(it.index@)` gives; after the loop, `it.index@ ==` that length. No `decreases`:
`decrease()` is `Some`. A struct literal after `in it:` needs parentheses. Placeholders:
`Ticks { left: n }`, which yields `n - 1, …, 0`, and a counter `c: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `c == it.index@,` | ✗ overflow `c = c + 1;` · ✗ postcondition `c == n,` · ✘ `c + 1 < 4294967296` |
| probe `assert(t == n - 1 - it.index@);` | ✓ known |
| probe `assert(it.index@ < n);` | ✓ known |

Without the invariant the verifier no longer knows `c <= n`, so `c + 1` might overflow, and after
the loop `c` is unknown.

### Worked combination

**W2 · R3 + "every entry pushed so far is right"**: collect a `Span { lo: a, hi: b }` into a `Vec`.
Both invariants use the ghost position: `w.len() == it.index@` says where the next push lands and,
after the loop, gives `w.len() == b - a`; the `forall` over `0 <= k < it.index@` gives the
entries.

| Experiment | Verifier |
|---|---|
| off W2 `w.len() == it.index@,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < it.index@ ==> w[k] == a + k,` · ✗ postcondition `w.len() == b - a,` · ✗ postcondition `forall\|k: int\| 0 <= k < w.len() ==> w[k] == a + k,` · ✘ `spec_vec_len(w) == old(b) - old(a)` |
| off W2 `forall\|k: int\| 0 <= k < it.index@ ==> w[k] == a + k,` | ✗ postcondition `forall\|k: int\| 0 <= k < w.len() ==> w[k] == a + k,` · ✘ `w.view().index(k) == old(a) + k` |

The exercise's loop is W2 over `Pages`; its entries are page addresses, and the
`r[i] % 4096 == 0` half of the ensures follows from `requires start % 4096 == 0` after the loop,
with no help.

## Traps

- **`next` has no `requires`** (R2). `cur > end` is a legal value of `Pages`, so `end - cur`
  underflows unless `cur <= end` is tested first, in the same guard.
- **`cur + 4096 <= end` as the guard overflows** on the addition itself. Test the room as a
  difference, `end - cur >= 4096`, after `cur <= end`.
- **Return the item before advancing** (R1). `Some(self.cur)` after the step returns the second
  address, and vstd's postcondition fails with `✘ %return.0 =~= …remaining().index(0)`.
- **A postcondition failure in `next` points into vstd** (`std_specs/iter.rs`), at its contract,
  plus "at the end of the function body" in your file. Your impl restates nothing.
- **Don't call `IteratorSpec::remaining(self)` in `next`'s body**, even in a `proof` block: "found
  a cyclic self-reference in a definition". (Calling `.remaining()` with only `IteratorSpecImpl`
  imported is a different error: "cannot use trait `…IteratorSpecImpl` directly; use
  `…IteratorSpec` instead".) Reason on the fields.
- **`for p in it: Pages { cur: start, end }` does not parse** ("struct literals are not allowed
  here"). Write `(Pages { cur: start, end })`.
- **`p` is a `u64`, not a reference.** `Pages`'s `Item` is `u64`, so push `p` itself (with
  `v.iter()` in E093 the item was `&u64`, read as `*x`).
- **`it` exists only inside the loop.** `it.index@` in exec code is "cannot perform operation with
  mode spec", and `it` after the loop is rustc's E0425. After the loop, use the invariants.
- **Don't add `decreases` or `it.index@ <= …` to the loop.** `decrease()` gives termination, and
  `it.index@` stays within the length by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what a call of `next()` gives | `Some(remaining()[0])` and `remaining()` loses its head; or `None` when it is empty | R1 |
| a total `next` | `if <fields say remaining() is empty> { None } else { … }`, every operation safe in both branches | R2 |
| a guard over a two-branch length | first rule out the branch where a subtraction underflows, then test the room | W1 |
| step and return | `let x = self.f; self.f = self.f + step; Some(x)` | R1, W1 |
| loop over your own iterator | `for x in it: (S { … }) invariant … { … }` | R3 |
| the current item and position | known by themselves: `x` is `peek(it.index@)`'s item, `it.index@ <` the length | R3 |
| after the loop | `it.index@ ==` the length of `remaining()` at the start, through an invariant | R3 |
| build a `Vec` in the loop | `invariant w.len() == it.index@, forall\|k: int\| 0 <= k < it.index@ ==> w[k] == …` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
