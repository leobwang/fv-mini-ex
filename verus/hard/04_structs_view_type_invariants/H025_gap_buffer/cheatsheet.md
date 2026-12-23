# H025 · Gap buffer text editor: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the guide item marked **Rn** there:
function **rn_…** (R2 also has `r2_rack`, the contrast). Toggle its step, save, and watch the same
errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and
`v@`, `Seq` `subrange` and `+`, `&mut` parameters with `old(v)`/`final(v)`; Rust modules with
private fields; `impl View` and `self@` (E087); `use_type_invariant(self)` and
`use_type_invariant(&*self)` (E088); field assignments that re-check the invariant, and a client
outside the module that sees only contracts (M051); `vec![x; n]`, the `no_unwind` error for a
`&mut` call on a field, and an IndexMut write into a cell that `inv` constrains (M052; R1 and
`r2_rack` recap them). **New here:** IndexMut writes into a field whose cells `inv` leaves free;
the order of two coupled field assignments; replacing a `Vec` field; what is known after a
`&mut self` call; copy loops with a frame invariant and an offset index.

**Notation.** `s[i..j)` is the run of cells `i, …, j - 1` of `s`, in Verus `s@.subrange(i, j)`;
`+` on two `Seq`s is concatenation. A **gap buffer** stores text in one `Vec<u8>` `buf` with a hole,
the **gap**, at the **cursor**: `buf[0..gs)` is the text before the cursor, `buf[ge..buf.len())` the
text after it, and the gap cells `buf[gs..ge)` hold nothing that counts. The view is
`(text, cursor)` with `text == buf[0..gs) + buf[ge..buf.len())` and `cursor == gs`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H025` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| value may fail to meet its declared type invariant after assignment | after this one field assignment `self.f = e`, `inv` of the whole struct is not known; the ✘ marks the conjunct | assign the fields in the other order (R3, R7), or `use_type_invariant(&*self)` first |
| value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to `vstd::std_specs::vec::vec_index_mut`) | an IndexMut write `self.v[i] = x`: `inv` is checked right after the `vec_index_mut` call that produces the `&mut` to the cell, before `x` is stored | ask for `inv` first (R2). If `inv` constrains that cell, the write cannot work in place (`r2_rack`) |
| this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind | a `&mut` method call on a field, such as `self.buf.push(x)` or `self.buf.set(i, x)`: not allowed on a field of a struct with a type invariant. Verus stops before verifying anything | build a new `Vec` and assign it to the field (R7); for one cell, an IndexMut write (R2) |
| constructed value may fail to meet its declared type invariant | a struct literal whose fields are not known to satisfy `inv` (the tree shows the literal as `tmp%`) | change the fields (R1) |
| this type is not a datatype | `use_type_invariant(self)` with `self: &mut S` | `use_type_invariant(&*self)` |
| precondition not satisfied | an index `v[i]` not known to be `< v.len()`, or a callee's `requires` not known | `use_type_invariant` for the bounds (R2, R8), or restate the `requires` in a loop invariant (R4) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave `usize` (two ✘ lines: Verus checks 32- and 64-bit `usize`) | a bound from `inv` (R8) or from a length invariant (R6) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what is known at the end does not give that clause | the missing write or assignment, or the missing loop invariant (R4, R5) |
| `s =~= t` ✘ in the tree under a `==` between two `Seq`s | Verus compared the two sequences element by element and could not match them | a missing write, or a missing pointwise invariant |
| note: recommendation not met (under a failed postcondition) | information only: an index in that clause is not known to be in range while the clause is false | fix the failed clause; the note goes with it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the value of `self` at the start of a `&mut self` method as
`mut_ref_current(self)` and its final value as `mut_ref_future(…)`, `v.len()` as `spec_vec_len(v)`
and `v[k]` as `v.view().index(k)`. `clip(nat, e)` is the cast `e as nat` of an `int` `e`, and `tmp%`
is any temporary value Verus made for an argument or a literal (for example the arguments of a
milestone call, or the `buf` that an IndexMut write `self.buf[s] = c` borrows).

`./check verus H025` prints the last 25 lines of Verus's output; an error that starts above
them is listed by its message and location, so its ✔/✘ tree can be missing (the closing "aborting
due to N previous errors" counts them all). `./check -v verus H025`, which
`tools/check-file` runs on `problem.rs`, prints all of it.

---

## Part 1 · `new`

Statement: `new(cap)` returns an empty text with the cursor at 0, `capacity() == cap` and
`gap_len() == cap`: the whole of `buf` is gap. The struct, its view, `inv`, `capacity()` and
`gap_len()` are given.

### A fresh Vec and a literal

**R1 · `vec![x; n]`** changes the **context**: a `Vec` of length `n` with every entry `x`. A write
`v[i] = y` into a local `Vec` adds the goal `i < v.len()`; afterwards `v@` is the old `v@` with entry
`i` replaced. A struct literal adds the goal `inv` of the new value, proved from its fields alone.
Inside the module the closed view's body is known, so `r@` is computed from the literal's fields,
and a `==` between two `Seq`s in an `ensures` is proved element by element (no `=~=` needed).
Placeholders: `Shelf` with private fields `books: Vec<u8>` (a plank of slots, one colour code per
book) and bookends `a`, `b`, `inv` `a <= b <= books.len()`, view `books[a..b)`, the row of books
between the bookends.

| Experiment | Verifier |
|---|---|
| probe `assert(v.len() == n && v[n - 1] == 0);` | ✓ known |
| off R1 `v[0] = 9;` | ✗ postcondition `r@ == seq![9u8]` |
| probe `let bad = Shelf { books: Vec::new(), a: 0, b: 1 };` | ✗ unknown: constructed value may fail to meet its declared type invariant, on the conjunct b <= books.len() |

The exercise's `new` is one literal: `cap` zeros, with the gap from `0` to `cap`.

## Part 2 · `move_left`

Statement: the text stays the same and the cursor moves one byte left; at cursor `0` nothing
changes. The byte before the cursor, `buf[gs - 1]`, crosses the gap into its last cell,
`buf[ge - 1]`, and both gap ends move one cell left.

### Writing into a cell of a field

**R2 · an IndexMut write `self.books[i] = x`** into a field changes the **context**: afterwards
`self.books@` is the old one with entry `i` replaced, and the view changes with it. The write adds
two goals: `i < self.books.len()`, and `inv` of `self`, checked right after the `vec_index_mut`
call that produces the `&mut` to the cell, **before** `x` is stored. Both need the bounds that `inv` gives, so ask for it first. The shelf's
`inv` says nothing about the colours, so the second goal holds whatever `x` is. `Rack`, whose `inv`
says every peg holds a number below 10, is the contrast: there the same kind of write fails even
for `5`, because the check runs before the store. Placeholders: `Shelf`; `r2_repaint_first`
recolours the first book of the row; `Rack` with `pegs: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| probe `self.books[i] = c;` | ✗ unknown: value may fail to meet its declared type invariant after mutation (checked at the end of `vec_index_mut`), and precondition not satisfied on the index |
| off R2 `self.books[i] = c;` | ✗ postcondition `final(self)@ == old(self)@.update(0, c)` |
| probe `self.pegs[0] = 5;` | ✗ unknown: value may fail to meet its declared type invariant after mutation (checked at the end of `vec_index_mut`), although 5 < 10 |

The first probe sits above the `use_type_invariant` line: nothing bounds `a`, `b` or the plank
there.

### Two coupled fields: the order of the assignments

**R3 · two field assignments** change the **goal list**: each one re-checks `inv` right after it,
with the other field still old (M051). When `inv` ties the two fields together (`a <= b`), only one
order is valid after each line. To move both bookends one slot left, move `a` first: with `a == b`,
moving `b` first leaves `b < a` for one line. Placeholders: `Shelf`; `r3_slide_left`, a private fn,
which may name the fields in its contract.

| Experiment | Verifier |
|---|---|
| probe `self.b = nb;` | ✗ unknown: value may fail to meet its declared type invariant after assignment, on the conjunct a <= b |
| off R3 `self.b = nb;` | ✗ postcondition `final(self).b == old(self).b - 1` · ✘ `(mut_ref_future(old(self))).b == (mut_ref_current(old(self))).b - 1` |

The probe moves `b` first (the later lines then set both again). Only `b`'s line is a step: without
`a`'s line, `b`'s assignment itself breaks `a <= b` when `a == b`.

### Worked combination

**W1 · R2 + R3 + R1's `Seq` equality:** turn the row of books by one. The last book (at `b - 1`)
is stood just left of bookend `a`, then both bookends slide one slot left (`a` first). The
`ensures` is a `Seq` equality, `final(self)@ == seq![old(self)@.last()] + old(self)@.drop_last()`,
which Verus proves element by element from the write and the two assignments.

| Experiment | Verifier |
|---|---|
| off W1 `self.books[i] = c;` | ✗ postcondition `final(self)@ == seq![old(self)@.last()] + old(self)@.drop_last()` |
| off W1 `self.b = self.b - 1;` | ✗ postcondition `final(self)@ == seq![old(self)@.last()] + old(self)@.drop_last()` |

`move_left` has the same shape, with the view outside the two positions instead of between them:
the text keeps the same bytes, so its `ensures` needs no step of its own.

## Part 3 · `move_right`

Statement: the mirror image of `move_left`. The byte after the cursor, `buf[ge]`, crosses the gap
into its first cell, `buf[gs]`, and both gap ends move one cell right; at the end of the text
nothing changes. It uses R2 and R3 again: ask first, write, then the order that keeps `gs <= ge`
when the gap is empty.

## Part 4 · `grow` and its two milestones

Statement: `grow(extra)` keeps the view, and makes the capacity and the gap `extra` cells larger.
`buf` cannot grow in place: `self.buf.push(..)` on a field of a type-invariant struct stops Verus
with "this function call takes a &mut ref of a field of a datatype with a user-defined type
invariant; thus, this function should be marked no_unwind" (M052). So the milestones build a longer `Vec`: `copy_front` copies the text before the gap into a
fresh `Vec` of the new length, and `copy_back` copies the text after the gap to the new end, `extra`
cells further right. Then `grow` swaps the new `Vec` in.

### Filling a fresh Vec

**R4 · a loop that fills a fresh `Vec`** changes the **goal list** through three kinds of
invariant. (1) The `requires` the body needs, restated: inside a loop the function's `requires` are
not known (loop isolation). (2) The length of the `Vec` it writes: a `Vec` the loop changes is
described only by the invariant, even its length. (3) "Every cell written so far is right", the
part that turns into the `ensures` at the end. Placeholders: `src: &Vec<u8>`, `k`, `n`;
`r4_halves` halves the first `k` cells of `src` into a fresh `Vec` of `n` zeros.

| Experiment | Verifier |
|---|---|
| off R4 `k <= src.len(),` | ✗ precondition `dst[i] = src[i] / 2;` |
| off R4 `dst.len() == n,` | ✗ precondition `dst[i] = src[i] / 2;` · ✗ postcondition `dst.len() == n` |
| off R4 `forall\|j: int\| 0 <= j < i ==> dst[j] == src[j] / 2,` | ✗ postcondition `forall\|i: int\| 0 <= i < k ==> dst[i] == src[i] / 2` · ✘ `dst.view().index(i) == old(src).view().index(i) / 2` |

### The cells a loop leaves alone

**R5 · a frame invariant** `forall|k: int| 0 <= k < lo ==> v[k] == old(v)[k]` changes the **goal
list** of a loop that writes into a `&mut` `Vec` parameter: it carries the untouched cells to the
end. `old(v)` is `v` at the start of the **function**, not of the loop. A `subrange` equality in
the `ensures` then follows from the pointwise facts by itself. Placeholders: `v: &mut Vec<u8>`,
`lo`; `r5_zero_from` sets every cell from `lo` on to `0`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < lo ==> v[k] == old(v)[k],` | ✗ postcondition `final(v)@.subrange(0, lo as int) == old(v)@.subrange(0, lo as int)` · ✘ `(mut_ref_future(old(v))).view().subrange(0, old(lo)) =~= (mut_ref_current(old(v))).view().subrange(0, old(lo))` |
| probe `assert(v@.subrange(0, lo as int) == old(v)@.subrange(0, lo as int));` | ✓ known |

### Writing at an offset

**R6 · a write at an offset, `w[j + d] = x`,** changes the **goal list**: an overflow goal for the
`usize` sum `j + d`, and the index goal `j + d < w.len()`. Both follow from `w.len() == src.len() + d`
in the invariant, because `w.len()` is itself a `usize`. Placeholders: `w: &mut Vec<u8>`,
`src: &Vec<u8>`, `d`; `r6_halves_shifted` halves `src` into `w`, `d` cells further right.

| Experiment | Verifier |
|---|---|
| off R6 `w.len() == src.len() + d,` | ✗ overflow `w[j + d] = src[j] / 2;` · ✗ precondition `w[j + d] = src[j] / 2;` · ✗ postcondition `final(w).len() == old(w).len()` · ✘ `j + d < 18446744073709551616` |
| probe `assert(j + d < w.len());` | ✓ known |

### Replacing a Vec field

**R7 · assigning a whole `Vec` field, `self.books = w;`,** is one more field assignment and changes
the **goal list** the same way: `inv` is re-checked right after it, with the old `a` and `b`. So put
in the longer `Vec` first, and only then move a position onto its new cells. Placeholders: `Shelf`;
`r7_new_plank` puts up an empty plank of `2n + 1` slots and moves both bookends to its right end.

| Experiment | Verifier |
|---|---|
| probe `self.b = n;` | ✗ unknown: value may fail to meet its declared type invariant after assignment, on the conjunct b <= books.len() |
| off R7 `self.a = n;` | ✗ postcondition `final(self)@ == Seq::<u8>::empty()` · ✘ `(mut_ref_future(old(self))).view() =~= empty()` |

The probe moves bookend `b` past the end of the old, shorter plank.

### Worked combination

**W2 · R4 + R5 + R6:** a fresh `Vec` of `d + k` zeros, the first `k` cells of `src` halved into it
(R4, by calling `r4_halves`), then the same `k` cells halved again `d` cells further right (R6),
the first part kept by a frame (R5). The two milestones are this pair of loops with copying
instead of halving, and the second one writes into a `&mut` parameter, so its frame says
`old(nb)`.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|i: int\| 0 <= i < k ==> out[i] == src[i] / 2,` | ✗ postcondition `forall\|i: int\| 0 <= i < k ==> out[i] == src[i] / 2` · ✘ `out.view().index(i) == old(src).view().index(i) / 2` |

In `grow` itself: ask for `inv`, call the two milestones with the new capacity and `d = extra`,
then assign `buf` before `ge` (R7).

## Part 5 · `insert`

Statement: `c` goes in at the cursor and the cursor moves past it. When the gap is empty, `insert`
first calls `grow`. The `requires`, text length below `usize::MAX / 2`, makes doubling safe: with
an empty gap, `capacity()` is the text length.

### What is known after a `&mut self` call

**R8 · a call that takes `&mut self`** changes the **context**: afterwards, what is known about the
new value is the callee's `ensures`. What `use_type_invariant` gave before the call was about the
old value. When the `ensures` do not pin the fields, ask for `inv` again. Placeholders: `Shelf`;
`r8_clear` moves `a` onto `b` and promises only that the plank keeps its length.

| Experiment | Verifier |
|---|---|
| probe `assert(self.a <= self.b);` | ✗ unknown |
| off R8 `proof { use_type_invariant(&*self); }` | ✗ postcondition `r <= old(self).books.len()` · ✗ overflow `self.b - self.a` |

The probe sits right after the call, below a first `use_type_invariant`. In `insert`, `grow`'s
`ensures` (the view, `capacity()`, `gap_len()`) do pin `gs < ge <= buf.len()`, so the write after
the call verifies without a second ask; asking again is never wrong.

## Part 6 · `delete_before`

Statement: at cursor `0`, return `None` and change nothing. Otherwise return `Some` of the byte
before the cursor and remove it. Removing it is one assignment: `gs` moves one cell left, and that
cell becomes a gap cell, whose content does not count (R2's `inv`-first, then one assignment as in
R3).

## Traps

- **The invariant is not assumed until you ask** (E088): every method starts with
  `proof { use_type_invariant(&*self); }`. `use_type_invariant(self)` on a `&mut self` stops Verus
  with "this type is not a datatype".
- **Ask before you assign or write.** Without the bounds, an IndexMut write fails twice: on the
  index, and on the `inv` check at the end of `vec_index_mut` (R2).
- **Every field assignment is checked on its own** (R3, R7). With an empty gap (`gs == ge`), moving
  the gap left needs `gs` first, moving it right needs `ge` first. In `grow`, the longer `buf`
  goes in before the larger `ge`.
- **How a type invariant constrains mutation** (pinned Verus): a plain field assignment is allowed
  and re-checks `inv` right after it. An IndexMut write `self.v[i] = x` is checked at the end of
  `vec_index_mut`, before `x` is stored, so it verifies only where `inv` does not constrain cell
  `i`. Here `inv` is about positions only, so writes into `buf` are fine; `Rack` shows the
  opposite. A `&mut` call on a field (`self.buf.push(x)`, `self.buf.set(i, x)`) is rejected
  outright with the `no_unwind` error ("this function call takes a &mut ref of a field of a
  datatype with a user-defined type invariant …"), which is why `grow` builds a new `Vec` and
  assigns it.
- **After a `&mut self` call you know its `ensures`, not `inv`** (R8).
- **A loop sees only its invariant** (R4): restate the `requires` it needs and the length of every
  `Vec` it writes. A loop that writes into a `&mut` parameter also needs a frame for the cells it
  does not touch (R5).
- **`j + d` can overflow `usize`** (R6): an invariant `nb.len() == b.len() + d` rules it out.
- **`==` between `Seq`s needs no `=~=` here.** Written directly in an `ensures` (or an `assert`),
  it is proved element by element. A `✘ … =~= …` line in the tree means some cell really differs.
- **Overflow-safe comparisons** (E087): test first, then subtract (`if self.gs > 0 { … self.gs - 1 … }`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fresh `Vec` of `n` copies of `x` | `let mut v = vec![x; n];` | R1 |
| use the invariant of `&mut self` | `proof { use_type_invariant(&*self); }` | R2 |
| write one cell of a `Vec` field | `self.v[i] = x;` (ask for `inv` first; `inv` must not constrain cell `i`) | R2 |
| move two tied positions down | the smaller one first (`a`, then `b`) | R3 |
| move two tied positions up | the larger one first | R3 |
| fill a fresh `Vec` in a loop | `invariant <requires restated>, v.len() == n, forall\|k: int\| 0 <= k < i ==> v[k] == …` | R4 |
| keep the cells a loop does not write | `invariant forall\|k: int\| 0 <= k < lo ==> v[k] == old(v)[k]` | R5 |
| write at an offset without overflow | `invariant w.len() == src.len() + d` | R6 |
| replace a `Vec` field by a longer one | `self.v = w;` before moving a position onto the new cells | R7 |
| facts after a `&mut self` call | its `ensures`; otherwise `use_type_invariant(&*self)` again | R8 |
| prove `s == t` for two `Seq`s | write it in the `ensures`: proved element by element | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
