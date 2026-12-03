# M039 · Remove a value in place: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u64`, `Vec` and its view `v@`, `push`, `spec fn`, `proof fn`, and `old(v)`/`final(v)` for a `&mut`
parameter. **New here:** writing into a `&mut [u64]` slice, the slice's length across a loop, a
trailing write index, the unread-suffix invariant, and a sequence-valued spec fn unfolded on a
growing prefix.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M039` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact (R6 after a loop) |
| precondition not met: index in bounds for this access | a slice read `s[i]` or write `s[i] = y` where `i < s.len()` is not known | the length in the invariant (R2), or a bound on the index (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `r + 1` | a step in the body (R5), or a stronger invariant (R4) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `r = 0` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |
| note: recommendation not met (pointing into `seq.rs` or `slice.rs`) | a spec-code use such as `subrange(0, w)` or `s[k]` whose range condition is not known there. Not an error: it is printed only beside a real error in the same function | fix the real errors; the note goes with them (after R2 or R3, for example) |

In the trees Verus writes `old(s)` as `mut_ref_current(old(s))` and `final(s)` as
`mut_ref_future(old(s))`; the current `s` in the body is `mut_ref_current(s)`. `s[k]` is
`….view().index(k)`, `s.len()` is `length(…)`, and `tmp%` is the index being checked.

---

## Part 1 · `compact`

Statement: remove every `x` from the slice `s` in place. The kept elements move to the front in
their order, and the function returns their number `w`, so that `final(s)@.subrange(0, w)` is
`remove_all(old(s)@, x)`. The spec fn `remove_all(t, x)` peels off the last element of `t` and
keeps it unless it is `x`. The cells from `w` on may hold anything: this is a stable `retain`
that does not truncate. A slice cannot grow or shrink, so the length clause comes for free outside
loops.

### Writing into a slice

**R1 · `s[i] = y` on a `&mut [u64]`** changes the **context**: `s@` becomes `s@.update(i, y)`. So
`s[i] == y`, every other entry keeps its value, and the length stays. It first adds the goal
`i < s.len()` ("index in bounds"). Placeholders: `s` with `s.len() == 3`.

| Experiment | Verifier |
|---|---|
| off R1 `s[1] = 7;` | ✗ postcondition `final(s)[1] == 7` · ✘ `(mut_ref_future(old(s))).view().index(1) == 7` |
| probe `assert(s@ =~= old(s)@.update(1, 7));` | ✓ known |
| probe `s[3] = 0;` | ✗ precondition `s[3] = 0;` · ✘ `tmp% < (length((mut_ref_current(s))))` |

### The loop over the slice

**R2 · `s.len() == old(s).len()` in the invariant** changes the **context** inside and after the
loop. A loop that writes into `s` forgets everything about `s`, its length included, even though a
slice's length cannot change. With the invariant, `for i in 0..s.len()` gives `i < s.len()` in the
body, so `s[i]` is in bounds. Placeholders: the loop zeroes `s`.

| Experiment | Verifier |
|---|---|
| off R2 `s.len() == old(s).len(),` | ✗ precondition `s[i] = 0;` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| probe `assert(i < s.len());` | ✓ known |

**R3 · a trailing write index, `w <= r`** changes the **goal list**: one more invariant to keep.
The loop's `r` reads every entry once and `w` moves on only when an entry is kept. `w <= r` pays
for itself: in the body `w <= r < s.len()`, so `s[w] = y` is in bounds, and after the loop
`w <= s.len()`. Placeholders: entries above 100 move to the front.

| Experiment | Verifier |
|---|---|
| off R3 `w <= r,` | ✗ precondition `s[w] = y;` · ✗ postcondition `w <= old(s).len()` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| probe `assert(w < s.len());` | ✓ known |

**R4 · the unread suffix, `forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k]`**, changes the
**goal list**. It uses `old(s)` in a loop invariant (`old(s)` is `s` at the start of the function,
not of the loop). The loop reads `s[r]` after writing below `r`. Without the suffix the verifier
does not know that the value read is `old(s)[r]`, and the invariant about the done part is not
kept. Placeholders: `s` shifted left by one.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| r <= k < s.len() ==> s[k] == old(s)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < r - 1 ==> s[k] == old(s)[k + 1]` |
| probe `assert(s[r as int] == old(s)[r as int]);` | ✓ known |

### Unfolding the spec function

**R5 · `assert(t.subrange(0, k + 1).drop_last() =~= t.subrange(0, k));`** changes the
**context**. A recursive spec fn on sequences (`evens` in the guide, `remove_all` in the exercise)
peels off the last element. Unfolding it on `t.subrange(0, k + 1)` needs "the longer prefix without
its last element is the shorter prefix". That equality is needed inside `evens(…)`'s argument,
where the verifier never tries to prove it. Stating it in an `assert` makes it a goal, which is
proved element by element, and then a known fact, and the unfolding works. Written directly in the
`assert`, `==` is proved the same way at this pin; `=~=` says so explicitly.
Placeholders: `t: Seq<u64>`, `k: int` with `0 <= k < t.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(t.subrange(0, k + 1).drop_last() =~= t.subrange(0, k));` | ✗ postcondition `evens(t.subrange(0, k + 1)) == if t[k] % 2 == 0 {` |

**R6 · `assert(t.subrange(0, t.len() as int) =~= t);`** changes the **context**: the prefix of full
length is `t` itself. A loop invariant about the read prefix ends at the whole range, and a spec fn
applied to it is not seen to equal the spec fn of `t` without this step. Placeholders:
`t: Seq<u64>`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(t.subrange(0, t.len() as int) =~= t);` | ✗ postcondition `evens(t.subrange(0, t.len() as int)) == evens(t)` |

### Worked combinations

**W1 · R2 + R3 + R4:** keep the entries at even positions, moved to the front in place. The write
index is exactly `w == (r + 1) / 2` here, so it trails `r` as in R3. Invariant: the length (R2),
the done part `[0, w)`, and the unread suffix `[r, s.len())` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `s.len() == old(s).len(),` | ✗ precondition `let y = s[r];` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| off W1 `w == (r + 1) / 2,` | ✗ precondition `s[w] = y;` · ✗ invariant maintained `forall\|k: int\| r <= k < s.len() ==> s[k] == old(s)[k]` · ✗ postcondition `w <= old(s).len()` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| off W1 `forall\|k: int\| 0 <= k < w ==> s[k] == old(s)[2 * k],` | ✗ postcondition `forall\|k: int\| 0 <= k < w ==> final(s)[k] == old(s)[2 * k]` · ✘ `(mut_ref_future(old(s))).view().index(k) == (mut_ref_current(old(s))).view().index(2 * k)` |
| off W1 `forall\|k: int\| r <= k < s.len() ==> s[k] == old(s)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < w ==> s[k] == old(s)[2 * k]` |

Without the done part, the loop still verifies but the postcondition about `final(s)` has nothing
to stand on. Without the unread suffix, it is the done part that cannot be kept.

**W2 · R5 + R6:** collect the even elements of a slice `v` into a new `Vec`, `out@ == evens(v@)`.
Invariant: `out@` is `evens` of the read prefix `v@.subrange(0, i)`. An `==` between two sequences
written in the invariant itself is proved element by element, so `out.push(..)` keeps it with no
extra step.
Body: unfold `evens` one element (R5). After the loop: the read prefix is all of `v` (R6).

| Experiment | Verifier |
|---|---|
| off W2 `out@ == evens(v@.subrange(0, i as int)),` | ✗ postcondition `out@ == evens(v@)` |
| off W2 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `out@ == evens(v@.subrange(0, i as int))` |
| probe `assert(out@ == evens(v@));` | ✗ assertion `assert(out@ == evens(v@));` |
| off W2 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `out@ == evens(v@)` |

The exercise combines the two: an in-place loop with a trailing write index like W1's, and an
invariant like W2's that says what has been written, as a spec fn of what has been read. Here the
written part is not a separate `Vec`: it is a prefix of the slice being read.

## Traps

- **A loop forgets the slice's length** (R2), although a slice can never change it. Without
  `s.len() == old(s).len()` every `s[r]` and `s[w] = y` loses its "index in bounds".
- **`slice::swap` and `Vec::swap` are not supported** at this pin. This exercise needs no swap:
  `s[w] = y` copies the kept element down, and the old value at `w` was already read.
- **The read must come from the unread part.** `s[r]` is `old(s)[r]` only because writes trail the
  reads (`w <= r`, R3) and the unread suffix is in the invariant (R4).
- **`remove_all` does not unfold by itself** on `old(s)@.subrange(0, r + 1)` (R5). Without the
  step the written-prefix invariant is "not satisfied at end of loop body", even though it is true.
- **After the loop the invariant speaks about `old(s)@.subrange(0, old(s).len())`**, not `old(s)@`
  (R6): the third postcondition fails until the two are made equal with `=~=`.
- **No step is needed after `s[w] = y; w = w + 1;`**: an `==` between sequences written in the
  invariant itself is proved element by element. A step is needed only where the equality sits
  inside a spec fn's argument (R5, R6).
- **`subrange` takes `int`.** Write `s@.subrange(0, w as int)`; `r + 1` on a `usize` is already an
  `int` in spec code.
- **The cells from `w` on are unspecified.** Do not try to clear them: nothing in the spec asks
  for it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| write into a slice | `s[w] = y;` (needs `w < s.len()`) | R1 |
| a loop over a `&mut` slice | `for r in 0..s.len() invariant s.len() == old(s).len(), … { … }` | R2 |
| a write index that trails the read index | `invariant w <= r` | R3 |
| the entries not read yet are unchanged | `invariant forall\|k: int\| r <= k < s.len() ==> s[k] == old(s)[k]` | R4 |
| unfold a last-element spec fn one step | `assert(t.subrange(0, k + 1).drop_last() =~= t.subrange(0, k));` | R5 |
| the full prefix is the sequence | `assert(t.subrange(0, t.len() as int) =~= t);` | R6 |
| "the written part is the spec of the read prefix" | `invariant out@ == f(v@.subrange(0, i as int))` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
