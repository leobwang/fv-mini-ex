# H019 · Quicksort on a slice: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
`u64`, `usize`, slices and their view `s@`, `spec fn`, `proof fn`, `assert forall … implies … by
{ }`, `old(s)`/`final(s)` for a `&mut` parameter, and writing into a slice with `s[i] = x`
(E084, M039).
**New here:** a hand-written swap that keeps the multiset, two `&mut` pieces from `split_at_mut`,
the multiset of glued pieces, carrying a bound from a sequence to a rearrangement of it, ghost
snapshots, and an exec fn that recurses on pieces of its slice.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H019` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | a lemma call or an `==` assert in the proof block (R3, R4, R5), or a stronger invariant |
| precondition not satisfied | a call's `requires` is not known there (`partition(s)` needs `s.len() > 0`, a lemma needs its `requires`) | an early return, or the fact the `requires` asks for |
| precondition not met: index in bounds for this access | a slice read `s[i]` or write `s[i] = y` where `i < s.len()` is not known | the length invariant, or `w <= r` |
| invariant not satisfied at end of loop body | invariant + one pass of the body do not give the invariant again | a `broadcast use` in the body (R1), or a stronger invariant |
| assertion failed | the asserted fact is not known there (in an `assert forall`, at its conclusion) | the step that supplies it (R5) |
| could not prove termination | at a recursive call: the piece is not known to be shorter than `s` on entry | a base case for the slices the split does not shrink (R6), or a length `ensures` on the fn that changed `s` |
| possible arithmetic underflow/overflow | an exec `-` may leave `usize`'s range (`s.len() - 1` when `s.len() > 0` is not known) | the fact that makes it safe: here the length invariant |
| Could not automatically infer triggers for this quantifier | a `forall` whose body has no usable trigger term, such as `lo <= a[k] <= hi` (a chained comparison) | write `lo <= a[k] && a[k] <= hi`, as the milestone does |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (pointing into `seq.rs` or `slice.rs`) | a spec-code use such as `s[k]` or `t[p as int]` whose range condition is not known there. Not an error: it is printed only beside a real error in the same function | fix the real errors; the note goes with them |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus H019` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus H019`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `old(s)` as `mut_ref_current(old(s))` and `final(s)` as
`mut_ref_future(old(s))`; the current `s` in the body is `mut_ref_current(s)`. `s[k]` is
`….view().index(k)`, `s.len()` is `length(…)`, and `tmp%` is the index being checked. A failed
`==` between multisets is printed as `=~=`, followed by `datatype is opaque here` (not a separate
error).

---

## Part 1 · `quicksort`

Statement: sort the slice `s` in place, so that `sorted(final(s)@)` (every entry is `<=` every
later one) and `final(s)@.to_multiset() == old(s)@.to_multiset()` (the same elements, each as
often as before). The algorithm is quicksort: partition around the last entry (Lomuto), then sort
the two sides recursively through `split_at_mut`. The frozen `decreases old(s).len()` is the
recursion measure. Three milestones carry the work: `partition`, `lemma_bound_by_multiset` (a
bound survives a rearrangement) and `lemma_multiset_concat3` (the multiset of three glued pieces).

### Swapping inside a slice

**R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: vstd's
facts about `to_multiset` become known. One of them says that `s@.update(i, a)` has the multiset of
`s@` with `s@[i]` taken out and `a` put in, so a hand-written swap (`let t = s[w]; s[w] = s[r];
s[r] = t;`) keeps the multiset. Without the group, nothing at all is known about `to_multiset`,
not even its size. A `broadcast use` in a fn body reaches neither the body of a later loop nor the
code after a loop it sits in: put the line in the loop body, and again after the loop if the code
there swaps. A `broadcast use` at module level (outside every fn, right after `verus! {`) is the
alternative: it reaches every fn body and loop in the file, and then the in-fn lines are not
needed. Placeholders: a loop that moves the first reading to the end by swapping neighbours.

| Experiment | Verifier |
|---|---|
| probe `assert(s@.to_multiset().len() == s.len());` | ✗ unknown |
| off R1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ invariant maintained `s@.to_multiset() == old(s)@.to_multiset(),` |

The probe sits above the `broadcast use` line, where the group is not yet in use.

### Splitting a slice

**R2 · `let (left, right) = s.split_at_mut(m);`** changes the **context**: `left` and `right` are
two `&mut` slices with `left@ == s@.subrange(0, m)` and `right@ == s@.subrange(m, s.len())`. They
do not overlap, so both can be written, or passed to a fn that takes `&mut [u64]`, and every write
lands in `s`: `right[0]` is `s[m]`. Afterwards `s@ == left@ + right@` with the new contents. In
the exercise a second split, `let (mid, right) = rest.split_at_mut(1);`, adds
`rest@ == mid@ + right@`. A fact about `left@ + mid@ + right@` groups the pieces differently, and
it reaches `s@` only after you assert the equality (R4). Placeholders: `s` with `s.len() == 4`,
split at 2.

| Experiment | Verifier |
|---|---|
| probe `assert(right.len() == 2);` | ✓ known |
| off R2 `right[0] = 2;` | ✗ postcondition `final(s)[2] == 2` · ✘ `(mut_ref_future(old(s))).view().index(2) == 2` |
| probe `assert(s@ == left@ + right@);` | ✓ known |

### Multisets of glued pieces

**R3 · `vstd::seq_lib::lemma_multiset_commutative(a, b);`** changes the **context**: afterwards
`(a + b).to_multiset() == a.to_multiset().add(b.to_multiset())` is known, for exactly this `a` and
this `b`. The broadcast group of R1 says nothing about `+`. A sequence glued from three pieces
needs one call per `+`: on `(a + m, b)`, then on `(a, m)`. Placeholders: `a + b` against `b + a`,
one call each; the verifier then sees that the two `add`s are the same bag.

| Experiment | Verifier |
|---|---|
| off R3 `vstd::seq_lib::lemma_multiset_commutative(a, b);` | ✗ postcondition `(a + b).to_multiset() == (b + a).to_multiset()` |
| off R3 `vstd::seq_lib::lemma_multiset_commutative(b, a);` | ✗ postcondition `(a + b).to_multiset() == (b + a).to_multiset()` |

**R4 · `assert(t == u + v);`** changes the **context**. An `==` between sequences written directly
in an `assert` is proved element by element, and afterwards it is known; a fact about
`(u + v).to_multiset()` then applies to `t.to_multiset()`. Without the assert the verifier never
compares `t` with `u + v`, because the equality is needed inside `to_multiset(..)`'s argument.
The exercise needs it twice: for the snapshot taken after partition (`t` against the three
snapshots of the pieces) and for the final `s@` against the three sorted pieces (R2's split gives
only the two-piece facts). Placeholders: `t` cut at `k` into `t.subrange(0, k)` and
`t.subrange(k, t.len())`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.to_multiset() == (t.subrange(0, k) + t.subrange(k, t.len() as int)).to_multiset());` | ✗ unknown |
| off R4 `assert(t == t.subrange(0, k) + t.subrange(k, t.len() as int));` | ✗ postcondition `t.to_multiset() == t.subrange(0, k).to_multiset()` |

The probe sits above the step: R3's fact about the glued pieces is known, but it is not tied to
`t` yet.

### Moving a bound through a multiset

**R5 · `assert(b.to_multiset().count(b[k]) > 0);`** changes the **context**. It mentions the term
on which vstd's fact `s.contains(x) <==> s.to_multiset().count(x) > 0` (in R1's group) is
triggered. From it the verifier goes `b.contains(b[k])` → `b`'s count → `a`'s count (the two
multisets are equal) → `a.contains(b[k])`, that is, some `a[i] == b[k]`, where `a`'s property
holds. So a property of every entry moves from `a` to any rearrangement `b` of `a`. Inside an
`assert forall|k: int| … implies P(b[k]) by { … }` this proves `P` at every `k`. The group from
R1 must be in use too: both lines are steps. Placeholders: "every reading is even"
(`all_even`); in the exercise the property is a range `lo <= e && e <= hi`.

| Experiment | Verifier |
|---|---|
| off R5 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ assertion `assert(b.to_multiset().count(b[k]) > 0);` · ✗ assertion `implies b[k] % 2 == 0` |
| probe `assert(a.contains(b[k]));` | ✗ unknown |
| off R5 `assert(b.to_multiset().count(b[k]) > 0);` | ✗ assertion `implies b[k] % 2 == 0` |

The probe sits above the step: without the count term nothing starts the chain.

### Recursion on the pieces

**R6 · `decreases old(s).len()`** on a recursive fn over `&mut [u64]` changes the **goal list**:
each recursive call adds the goal that its slice is shorter than `s` was on entry ("could not
prove termination" otherwise). A piece of `split_at_mut(m)` is shorter only when the other piece
is not empty, so base cases must catch every slice the split would not shrink. In the exercise the
pieces are `[0, p)` and `(p, n)`, both shorter than `n` because the pivot cell is cut out, so no
termination step is needed there, even for `n == 1`. The only base case is `s.len() == 0`, and it
is there for `partition`'s `requires`. The
length must still be known: `partition`'s `final(s).len() == old(s).len()` is what makes both
pieces shorter. Placeholders: clamp every reading to at most 100, splitting at the middle.

| Experiment | Verifier |
|---|---|
| off R6 `if s.len() == 0 { return; }` | ✗ termination `r6_clamp(left);` · ✗ termination `r6_clamp(right);` |

### Worked combinations

**W1 · R1 + region invariants:** move the even readings to the front by swaps and return their
number `w`. A read index `r` and a trailing write index `w`. Invariant: the length; `w <= r`;
`[0, w)` even and `[w, r)` odd (two regions); and the multiset (R1, with the `broadcast use` in the
body). There is no pivot cell and no swap after the loop: the exercise's partition adds both.

| Experiment | Verifier |
|---|---|
| off W1 `s.len() == old(s).len(),` | ✗ precondition `if s[r] % 2 == 0 {` · ✗ postcondition `old(s).len() == final(s).len()` · ✗ postcondition `w <= final(s).len()` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| off W1 `w <= r,` | ✗ precondition `let t = s[w];` · ✗ invariant maintained `forall\|k: int\| 0 <= k < w ==> s[k] % 2 == 0` · ✗ postcondition `w <= final(s).len()` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| off W1 `forall\|k: int\| 0 <= k < w ==> s[k] % 2 == 0,` | ✗ postcondition `forall\|k: int\| 0 <= k < w ==> final(s)[k] % 2 == 0` · ✘ `(mut_ref_future(old(s))).view().index(k) % 2 == 0` |
| off W1 `forall\|k: int\| w <= k < r ==> s[k] % 2 == 1,` | ✗ postcondition `forall\|k: int\| w <= k < final(s).len() ==> final(s)[k] % 2 == 1` · ✘ `(mut_ref_future(old(s))).view().index(k) % 2 == 1` |
| off W1 `s@.to_multiset() == old(s)@.to_multiset(),` | ✗ postcondition `old(s)@.to_multiset() == final(s)@.to_multiset()` · ✘ `(mut_ref_current(old(s))).view().to_multiset() =~= (mut_ref_future(old(s))).view().to_multiset()` |
| off W1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ invariant maintained `s@.to_multiset() == old(s)@.to_multiset(),` |

When the swap has `w == r` it writes a cell with its own value: no special case is needed.

**W2 · R2 + R3 + R4 + R5, with ghost snapshots:** evens to the front (W1), then rearrange each side
(R1's loop), and show that the multiset is kept and the front is still all even. `let ghost t =
s@;` names the contents at that point, for proof code only; `left0` and `right0` name the two
sides before the calls change them, and after the calls `left@` and `right@` are the new contents.
A call `f(left)` makes known only `f`'s `ensures` about `left`, so "the front is even" is lost and
comes back through the multiset (R5). Proof: carry `all_even` from `left0` to `left@` (R5); glue
the snapshots (R4); take the multiset of each glued pair (R3). Here `s@ == left@ + right@` is known
from the split (the probe), so it needs no assert; with three pieces it does (R4).

| Experiment | Verifier |
|---|---|
| off W2 `r5_even_transfer(left0, left@);` | ✗ postcondition `all_even(final(s)@.subrange(0, w as int))` · ✘ `all_even((mut_ref_future(old(s))).view().subrange(0, w))` |
| off W2 `assert(t == left0 + right0);` | ✗ postcondition `old(s)@.to_multiset() == final(s)@.to_multiset()` · ✘ `(mut_ref_current(old(s))).view().to_multiset() =~= (mut_ref_future(old(s))).view().to_multiset()` |
| off W2 `vstd::seq_lib::lemma_multiset_commutative(left0, right0);` | ✗ postcondition `old(s)@.to_multiset() == final(s)@.to_multiset()` · ✘ `(mut_ref_current(old(s))).view().to_multiset() =~= (mut_ref_future(old(s))).view().to_multiset()` |
| off W2 `vstd::seq_lib::lemma_multiset_commutative(left@, right@);` | ✗ postcondition `old(s)@.to_multiset() == final(s)@.to_multiset()` · ✘ `(mut_ref_current(old(s))).view().to_multiset() =~= (mut_ref_future(old(s))).view().to_multiset()` |
| probe `assert(left@ + right@ == s@);` | ✓ known |

The exercise puts these together. `partition` is W1's loop around a pivot: entries `<= pivot` go
to the front, the last cell keeps the pivot until a final swap puts it between the two regions.
`quicksort` is W2's shape with three pieces (left, the pivot cell, right) and recursive calls
instead of a helper, and with a range `[lo, hi]` instead of "even" for the bound.

## Traps

- **`s.swap(i, j)` is not supported** at this pin ("`core::slice::impl&%0::swap` is not
  supported"). Swap by hand: `let t = s[w]; s[w] = s[r]; s[r] = t;`.
- **`broadcast use` stays where it is put** (R1). The line in partition's loop body reaches
  neither a later loop nor the swap after the loop: that swap needs its own line, or the multiset
  ensures fails. One line at module level, right after `verus! {`, reaches everything instead.
- **A loop that writes `s` forgets its length**, even though a slice cannot change it. Without
  `s.len() == old(s).len()` the reads lose "index in bounds", and `s.len() - 1` after the loop
  becomes a possible underflow.
- **A loop forgets every other local too.** Inside a loop only its invariants and its `for`
  range are known: facts from before the loop are lost, even `requires` facts and `let k = 7;`.
  If you cache the length (`let n = s.len(); for r in 0..n - 1`), `n == s.len()` is lost, and
  `if s[r] <= pivot` fails with "precondition not met: index in bounds for this access" (plus
  "invariant not satisfied at end of loop body" on the pivot-cell invariant) until you add
  `n == s.len()` to the invariants. `r < n - 1` needs no invariant: the range gives it.
- **The pivot cell.** Lomuto reads `0 .. s.len() - 1` and never touches the last cell, but the
  verifier does not know that unless the invariant says the last cell still holds `pivot`.
  Without it, partition's two bound ensures fail.
- **A recursive call forgets everything not in its `ensures`.** After `quicksort(left)` the
  verifier knows that `left@` is sorted with the multiset of `left0`, not that its entries are
  `<= pivot`. The bound comes back through the multiset (R5).
- **`sorted` of the whole needs no lemma.** Once both pieces are sorted and their entries lie in
  `[0, x]` and `[x + 1, u64::MAX]`, the verifier proves `sorted(final(s)@)` by comparing the
  pieces itself. The work is the two bound transfers.
- **Equalities inside `to_multiset(..)` must be asserted** (R4): `t == left0 + mid@ + right0` and
  `s@ == left@ + mid@ + right@`. The split gives `s@ == left@ + rest@` and `rest@ == mid@ +
  right@`; the three-piece form groups the pieces differently and is a new fact.
- **Termination needs the lengths.** partition's `final(s).len() == old(s).len()` is what makes
  both pieces shorter than `s`: without it, "could not prove termination" at both recursive calls.
- **Chained comparisons in a `forall`.** `forall|k: int| … ==> lo <= a[k] <= hi` is rejected with
  "Could not automatically infer triggers"; write `lo <= a[k] && a[k] <= hi`.
- **Spec arithmetic is `int`.** `x + 1` with `x: u64` is already an `int` in spec code, and the
  upper bound is `u64::MAX as int`; neither can overflow.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| swap two entries of a slice | `let t = s[w]; s[w] = s[r]; s[r] = t;` | R1 |
| facts about `to_multiset` (update, count, contains) | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` in the loop body (and after the loop), or once at module level | R1 |
| two `&mut` pieces of a slice | `let (left, right) = s.split_at_mut(m);` (`left@ == s@.subrange(0, m)`) | R2 |
| the multiset of a glued pair | `vstd::seq_lib::lemma_multiset_commutative(a, b);` (one call per `+`) | R3 |
| tie a sequence to its pieces inside `to_multiset(..)` | `assert(t == a + m + b);` | R4 |
| a bound survives a rearrangement | `assert forall\|k: int\| 0 <= k < b.len() implies P(b[k]) by { assert(b.to_multiset().count(b[k]) > 0); }` | R5 |
| recursion on a piece of `s` | `decreases old(s).len()`; base cases for every length the split does not shrink | R6 |
| region invariants for a swap loop | `w <= r`, `forall\|k: int\| 0 <= k < w ==> …`, `forall\|k: int\| w <= k < r ==> …` | W1 |
| name a value before a call changes it | `let ghost left0 = left@;` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
