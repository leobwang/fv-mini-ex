# E054 · Middle of a slice: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`/`usize`, `Vec` and its view `v@`,
`Seq::subrange`. **New here:** slices `&[T]` and their view `s@`, the sub-slice `&s[a..b]`, and
`v.as_slice()`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E054` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the slice returned does not have the view the `ensures` names | the right bounds in `&s[a..b]` (R1) |
| precondition not satisfied, pointing at `&s[a..b]` | the verifier cannot show `a <= b <= s.len()` | a `requires` that gives the bound, or a smaller range (R1) |
| possible arithmetic underflow/overflow on `s.len() - 1` | exec `usize` subtraction may go below 0 | a `requires` such as `s.len() >= 1` (W1) |

A failed postcondition about a slice shows no ✔/✘ tree: `note: diagnostics via expansion` repeats
the clause as the verifier sees it, e.g. `r.view() =~= old(s).view().subrange(1, …)`, followed by
`datatype is opaque here`. `r.view()` is `r@`, and `old(s)` is the parameter `s` as it was passed
in. A failed precondition on `&s[a..b]` shows `s.index_req(…)`: the indexing's own precondition.

---

## Part 1 · `interior`

Statement: given a slice `s: &[u64]` with at least two elements, return the slice `r` of the
elements of `s` at indices `1 <= i < s.len() - 1`, as a piece of `s`:
`r@ == s@.subrange(1, s@.len() - 1)`.

### Sub-slices

**R1 · the sub-slice `&s[a..b]`** changes the **context** and the **goal list**. It borrows the
elements of `s` at indices `a <= i < b` without copying them, and afterwards its view is known:
`(&s[a..b])@ == s@.subrange(a, b)`, so its length is `b - a` and its entry `i` is `s[a + i]`. In
exchange the indexing adds the goal `a <= b <= s.len()`: a range past the end or backwards is a
failed precondition. Placeholders: `s: &[u64]` with `s.len() >= 3`; the result `p` starts as all of
`s`, and the step narrows it to the first two elements.

| Experiment | Verifier |
|---|---|
| probe `let bad = &s[2..5];` | ✗ precondition `&s[2..5]` |
| probe `let bad = &s[2..1];` | ✗ precondition `&s[2..1]` |
| off R1 `p = &s[0..2];` | ✗ postcondition `p@ == s@.subrange(0, 2),` |
| probe `assert(p.len() == 2);` | ✓ known |
| probe `assert(p[1] == s[1]);` | ✓ known |

`&s[2..5]` fails because `s` may have only 3 elements; `&s[2..1]` fails for every `s`.

### Worked combinations

**W1 · R1 on a Vec:** `v.as_slice()` borrows the whole `Vec` as a slice with the same view `v@`,
and a slice can be sliced again (R1). The entry returns the first half of `v`. Two things in it
recur in the exercise: in spec code, `v.len() / 2` is a `usize` and `subrange` takes `int`, so
write `(v.len() / 2) as int`; in exec code `v.len() - 1` is a `usize` subtraction that needs `v`
non-empty.

| Experiment | Verifier |
|---|---|
| probe `assert(p@ == v@);` | ✓ known |
| probe `let bad = v.len() - 1;` | ✗ overflow `let bad = v.len() - 1;` · ✘ `0 <= tmp% - 1` |
| off W1 `p = &p[0..p.len() / 2];` | ✗ postcondition `p@ == v@.subrange(0, (v.len() / 2) as int),` |

The exercise is R1 once, with the bounds from its `ensures`: the `requires` makes `s.len() - 1`
safe in exec code and gives `1 <= s.len() - 1 <= s.len()`.

## Traps

- **The upper bound is exclusive.** `&s[a..b]` stops before index `b`, like `subrange(a, b)`.
  "Without the last element" is `b = s.len() - 1`, not `s.len() - 2`.
- **`s.len() - 1` in exec code is a `usize` subtraction**, checked for underflow (W1). Here the
  `requires s.len() >= 2` covers it. In spec code (`ensures`) `s@.len() - 1` is an `int` and never
  underflows.
- **`v@.subrange(0, v@.len() / 2)` is a type error**: `v@.len() / 2` is a `nat` and
  `v.len() / 2` a `usize`, while `subrange` takes `int`. Write `(v.len() / 2) as int` (W1).
  `s@.len() - 1` is already an `int`, since subtraction in spec code gives an `int`.
- **Other routes verify too.** `use vstd::slice::slice_subrange;` then `slice_subrange(s, 1,
  s.len() - 1)` has the same spec, and so does splitting twice with `s.split_at(k)`. All of them
  are sub-slicing; `&s[a..b]` is the short one. The checker cannot force one over the others.
- **A view forgets the place.** `r@` lists the elements of `r`, not their addresses. On `[1, 1, 3]` the
  pieces `&s[0..1]` and `&s[1..2]` have the same view `[1]`, so an `ensures` about `r@` cannot tell
  them apart. Check the two bounds yourself.
- **`s.to_vec()` is not supported** at this Verus version ("is not supported"); to copy a slice
  into a `Vec`, use `vstd::slice::slice_to_vec(s)`. The exercise needs no copy: the result
  borrows from `s`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the elements of `s` at indices `a <= i < b`, no copy | `&s[a..b]` (needs `a <= b <= s.len()`) | R1 |
| what the verifier knows about it | `(&s[a..b])@ == s@.subrange(a, b)` | R1 |
| a whole `Vec` as a slice | `v.as_slice()` (view `v@`) | W1 |
| a `usize` bound inside `subrange` | `(v.len() / 2) as int` | W1 |
| the same sub-slice by a function | `use vstd::slice::slice_subrange;` then `slice_subrange(s, a, b)` | |
| copy a slice into a `Vec` | `vstd::slice::slice_to_vec(s)` (not `s.to_vec()`) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
