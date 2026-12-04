# M054 · Epoch-stamped array with O(1) clear: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the guide item marked **Rn** there:
Shelf's `wf` for R1 (its users are `r1_both` and the other Shelf methods), function **rn_…** for
the others. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and `impl` blocks,
`u32`/`u64`/`usize` and overflow checks, `Vec` with `v@`, `v[i]`, `Vec::set` and `push`,
`spec fn`, `Seq`, `&mut self` with `old(self)`/`final(self)`; `impl View` and `self@` (E088).
Writing an invariant that is strong enough for the methods and weak enough for the constructor
(E090). **New here:** a struct invariant as an ordinary `spec fn` that the methods require and
give back (no `#[verifier::type_invariant]`), a view that filters each cell through a test
(`Seq::new(n, |i| if … { … } else { 0 })`), and a forall bound that makes one scalar step change
every cell of the view at once.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M054` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing write (R5), or a stronger invariant (R1, R6) |
| postcondition not satisfied on `r.well_formed()` in `new` | the invariant is false for the value you build (too strong, or the stub's `false`) | weaken the invariant, or build other fields (R1, R3) |
| precondition not satisfied, pointing into `std_specs/vec.rs` or `pervasive.rs` (tree `i < tmp%.view().len()`) | a `v[i]` read or a `v.set(i, x)` whose index is not known to be below `v.len()` | a length conjunct in the invariant (R1), or the `requires` on `self@.len()` (R4) |
| precondition not satisfied at a call `s.m(..)` | the callee's `requires` (often `old(self).wf()`) is not known there | an `ensures final(self).wf()` on the method called before (R2) |
| postcondition not satisfied on `final(self).stamp@ == old(self).stamp@` (or `vals@`) in `clear` | the body changed a Vec that `clear` must leave alone | change only `epoch` (Part 5) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant (R1), or a `requires` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a tree line `x.view() =~= …` followed by `datatype is opaque here` | a failed `==` between two `Seq`s, compared entry by entry; the tree cannot split it further | find the entry that differs: a missing write, or a cell the filter reads differently (R4, R5, R6) |

In the trees Verus writes `old(self)` of a `&mut self` method as `mut_ref_current(old(self))`, and
`final(self)` as `mut_ref_future(old(self))`; `v.len()` is `spec_vec_len(v)` and `v[k]` is
`v.view().index(k)`.

---

## Part 1 · `well_formed`

Statement: `EpochArray` has three private fields: `vals: Vec<u64>`, `stamp: Vec<u64>` and the
scalar `epoch: u64`. Its frozen view `a@` has `vals.len()` cells; cell `i` reads `vals[i]` when
`stamp[i] == epoch` (written in the current epoch), and `0` otherwise (stale). `epoch_left()` is
`u64::MAX - epoch`. You write the body of the struct invariant `well_formed`, an ordinary
`spec fn`: `get` requires it, `set` and `clear` require it of `old(self)` and ensure it of
`final(self)`, and `new` ensures it.

### Writing the invariant

**R1 · the body of `spec fn wf(&self) -> bool`** is a choice, written one conjunct per line with
`&&&`. It changes the **context** of every method that requires it, and it is a **goal** wherever
it is ensured. Too weak, and a method that needs a fact fails; too strong (the stub's `false`), and
the constructor fails. Each conjunct is there because some method uses it. Placeholders: `Shelf`
with `pages: Vec<u32>` (page count of each book) and `lent: Vec<bool>` (out on loan), view: each
book's page count, or `0` if it is lent; `wf`: the two Vecs have the same length, and no book has
more than 5000 pages.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.lent.len() == self.pages.len()` | ✗ precondition `if self.lent[i] { 0 } else { self.pages[i] }` · ✗ precondition `self.lent.set(i, true);` · ✗ postcondition `final(self)@ == old(self)@.update(i as int, 0),` · ✗ precondition `self.lent.set(i, false);` · ✗ postcondition `final(self)@ == old(self)@.update(i as int, old(self).pages[i as int]),` · ✗ postcondition `final(self)@ == old(self)@.update(i as int, p),` |
| off R1 `&&& forall\|k: int\| 0 <= k < self.pages.len() ==> self.pages[k] <= 5000` | ✗ overflow `self.r4_shown(i) + self.r4_shown(j)` · ✘ `tmp% + tmp% < 4294967296` |
| probe `&&& false` | ✗ postcondition `r.wf(),` · ✘ `r.wf()` |

The length conjunct is used by every method that reads or writes `lent[i]` for an `i` below
`pages.len()` (the view's length): `r4_shown`, `r2_lend`, `r5_return`, `w1_put_back`. The forall
bound is used by `r1_both`, which adds two cells in `u32`. `false` fails only in `r3_new`, the one
place that builds a `Shelf`.

### Threading the invariant through the methods

**R2 · `requires old(self).wf()` and `ensures final(self).wf()`** on a `&mut self` method. The
`requires` changes the **context**: at the start, `wf` of the old value is known. The `ensures`
adds a **goal**: `wf` of the new value at the return. A caller knows `wf` of the new value only
from that `ensures`, so without it the next call's `requires` fails. In the exercise these lines
are frozen; what they mean for you is that every method may assume your invariant and must give it
back. Placeholders: `Shelf`; `r2_lend` lends book `i` (its cell reads `0` afterwards), and
`r2_lend_two` calls it twice.

| Experiment | Verifier |
|---|---|
| off R2 `old(self).wf(),` | ✗ postcondition `final(self).wf(),` · ✗ postcondition `final(self)@ == old(self)@.update(i as int, 0),` · ✗ precondition `self.lent.set(i, true);` |
| off R2 `final(self).wf(),` | ✗ precondition `s.r2_lend(1);` · ✘ `(mut_ref_current(tmp%)).wf()` |

Without the `requires`, nothing is known about the old fields: not that `i` is a valid index of
`lent`, and not that `wf` still holds after the write.

## Part 2 · `new`

Statement: `new(n)` returns an array of `n` cells that all read `0`, with `well_formed` and
`epoch_left() == u64::MAX` (so `epoch` starts at 0).

### Building the Vecs

**R3 · `vec![x; n]`** changes the **context**: a `Vec` of length `n` whose every entry is `x`. A
struct literal built from such Vecs has a view that the verifier works out entry by entry, and an
`ensures` written as `==` between two `Seq`s is proved entry by entry, with no assert (here every
entry of `Seq::new(n, |k| 0)` is `0`). Placeholders: `Shelf`; `r3_new(n)` builds `n` books of `0`
pages, none lent.

| Experiment | Verifier |
|---|---|
| probe `let pages = vec![7u32; n];` | ✗ postcondition `r@ == Seq::new(n as nat, \|k: int\| 0u32),` |
| probe `let lent: Vec<bool> = Vec::new();` | ✗ postcondition `r.wf(),` · ✘ `spec_vec_len(r.lent) == spec_vec_len(r.pages)` |
| probe `assert(lent@ == Seq::new(n as nat, \|k: int\| false));` | ✓ known |

The first two probes shadow a Vec with a wrong one: books of 7 pages break the view, and an empty
`lent` breaks the length conjunct (R1).

## Part 3 · `get`

Statement: `get(i)` requires `well_formed` and `i < a@.len()`, and returns cell `i` as the view
reads it: `r == a@[i]`.

### Reading a filtered view

**R4 · a view `Seq::new(n, |i: int| if c(i) { a[i] } else { 0 })`** changes the **context**
wherever `self@` appears: `self@.len() == n`, and `self@[i]` is the `if`-expression. So the code
must make the same test, and a `requires i < self@.len()` is a bound by the field that gives the
view its length. (There is no `mod` here, so the closed view's body is known in every method.) Placeholders: `Shelf`;
`r4_shown(i)` returns what a reader finds at place `i`.

| Experiment | Verifier |
|---|---|
| off R4 `i < self@.len(),` | ✗ precondition `if self.lent[i] { 0 } else { self.pages[i] }` · ✗ postcondition `r == self@[i as int],` |
| probe `assert(self@[i as int] == self.pages[i as int]);` | ✗ unknown |
| probe `return self.pages[i];` | ✗ postcondition `r == self@[i as int],` |

The probes sit above the `if`. A cell is not the field: a lent book still has its page count in
`pages`, but reads `0`.

## Part 4 · `set`

Statement: `set(i, x)` with `i < a@.len()` makes cell `i` read `x` and leaves the other cells and
`epoch_left()` unchanged: `final(self)@ == old(self)@.update(i, x)`.

### Writing a field behind the view

**R5 · `self.f.set(i, x)`** on a field that the view reads changes the **context**: `self.f@` is
the old one with entry `i` replaced, so the view changes at the cells that read `f[i]` and nowhere
else. The `ensures final(self)@ == old(self)@.update(..)` is then proved entry by entry, with no
assert. In a struct without a `#[verifier::type_invariant]`, `self.f.set(..)` and `self.f[i] = x`
are both allowed. Placeholders: `Shelf`; `r5_return(i)` brings book `i` back.

| Experiment | Verifier |
|---|---|
| off R5 `self.lent.set(i, false);` | ✗ postcondition `final(self)@ == old(self)@.update(i as int, old(self).pages[i as int]),` |

### Worked combination

**W1 · R2 + R5:** put book `i` back with a new page count `p <= 5000`. Two fields change at entry
`i`, each with its own `set`; the view changes at entry `i` only, and `wf` comes back because the
new page count obeys the bound.

| Experiment | Verifier |
|---|---|
| off W1 `self.pages.set(i, p);` | ✗ postcondition `final(self)@ == old(self)@.update(i as int, p),` |
| off W1 `self.lent.set(i, false);` | ✗ postcondition `final(self)@ == old(self)@.update(i as int, p),` |

The exercise's `set` is W1 with a stamp in place of the lent flag: the cell must read the new
value, so its stamp must pass the view's test.

## Part 5 · `clear`

Statement: `clear()` requires `well_formed` and `epoch_left() > 0`. It makes every cell read `0`,
keeps the length, and uses up one epoch: `epoch_left()` drops by one. Its frozen `ensures` also
says `final(self).vals@ == old(self).vals@` and `final(self).stamp@ == old(self).stamp@`: the
verifier checks that their contents are unchanged. It does not check the running time (a clear
that copies both Vecs still verifies); leaving the Vecs alone is what makes the clear O(1).

### A bound between every entry and one scalar

**R6 · a forall bound `forall k: tickets[k] < next`** in the invariant changes the **context**
where the invariant is required: `next`, and every number above it, differs from every entry. So a
number past the bound is fresh without looking at the entries, and moving the scalar past the
bound changes the answer of a test for every entry at once. Placeholders: `Deli` with
`tickets: Vec<u32>` (numbers handed out) and `next: u32` (the number on the next ticket), `wf`:
every ticket is below `next`; `r6_fresh` returns a number no ticket has.

| Experiment | Verifier |
|---|---|
| off R6 `self.wf(),` | ✗ postcondition `forall\|k: int\| 0 <= k < self.tickets.len() ==> self.tickets[k] != r,` |
| probe `assert(forall\|k: int\| 0 <= k < self.tickets.len() ==> self.tickets[k] != self.next + 1);` | ✓ known |
| probe `assert(forall\|k: int\| 0 <= k < self.tickets.len() ==> self.tickets[k] != self.next - 1);` | ✗ unknown |

The last probe shows the edge: a number below the bound may well be a ticket.

### Worked combination

**W2 · R2 + R6:** hand out the next ticket: push `next`, then move `next` up by one. The new entry
is `next` itself, which is not below `next`, so `wf` comes back only after the step. The
`requires next < u32::MAX` rules out the overflow.

| Experiment | Verifier |
|---|---|
| off W2 `self.next = self.next + 1;` | ✗ postcondition `final(self).wf(),` · ✘ `(mut_ref_future(old(self))).wf()` |

In the exercise, `clear` may not touch `vals` or `stamp`. So the fact that no stamp equals the
next epoch must already be in the invariant, the way `wf` here already says that no ticket equals
`next`.

## Traps

- **The invariant decides everything here.** With the right `well_formed`, each method body is one
  or two lines and needs no assert. With the stub's `false`, only `new` fails (every `requires`
  gives anything), so fill `well_formed` first.
- **Too weak or too strong: read where it fails** (R1). A missing conjunct fails in the method that
  needs it: without the lengths, `get` and `set` index `stamp` out of bounds; without the stamp
  bound, only `clear` fails, because moving `epoch` could make an old stamp equal the new epoch and
  bring a stale value back. A bound that is too strict (every stamp *below* `epoch`) fails in `new`
  (stamps 0, epoch 0) and in `set` (which stamps with `epoch` itself).
- **A cell is not the field** (R4). `vals[i]` of a stale cell still holds an old value; `get` must
  make the view's test. After `clear`, `vals` is unchanged and the cells read `0` only through the
  test.
- **Both Vecs change in `set`** (W1). Writing only `vals[i]` leaves a stale cell reading `0`;
  writing only `stamp[i]` revives the old value.
- **`clear` must not touch the cells.** The frozen `ensures` keeps `vals@` and `stamp@`, so a
  loop that zeroes the cells, or `self.stamp = vec![0u64; self.stamp.len()]`, fails on
  `final(self).stamp@ == old(self).stamp@` (or the `vals@` clause). The `requires
  epoch_left() > 0` is what keeps a step of `epoch` from overflowing.
- **`new`'s stamps must pass the test and the bound.** Stamps of `1` with `epoch` 0 still read `0`,
  but break the stamp bound.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a struct invariant you choose | `spec fn wf(&self) -> bool { &&& … &&& … }` | R1 |
| a bound between every entry and one scalar | `&&& forall\|k: int\| 0 <= k < self.tickets.len() ==> self.tickets[k] < self.next` | R6 |
| assume it, then give it back | `requires old(self).wf()` / `ensures final(self).wf()` | R2 |
| `n` copies of `x` | `vec![x; n]` | R3 |
| a view that filters each cell | `Seq::new(n, \|i: int\| if c(i) { a[i] } else { 0 })` | R4 |
| read a filtered cell | the view's `if`, in exec code: `if self.lent[i] { 0 } else { self.pages[i] }` | R4 |
| change one cell of the view | `self.f.set(i, x);` on each field the cell reads | R5, W1 |
| a value no entry can equal | one past the bound: `self.next + 1` is fresh when every ticket is `< next` | R6, W2 |
| prove `final(self)@ == old(self)@.update(..)` | nothing: `==` between Seqs in an `ensures` is checked entry by entry | R3, R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
