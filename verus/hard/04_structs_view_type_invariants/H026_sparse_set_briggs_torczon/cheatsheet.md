# H026 · Sparse set (Briggs-Torczon): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **Wn**
is **wn_…**. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `Vec` and `v@`, `Seq` and `Set`,
`spec fn`, `proof fn`, `proof { }` blocks, `assert forall … implies … by { }`, `&mut self` with
`old(self)`/`final(self)`; Rust modules (`mod m { pub … }`, private fields); `impl View` and `self@`
(E088); `use_type_invariant(self)` and `use_type_invariant(&*self)`, and the re-check of `inv` after
each field assignment (E089); a literal checked against `inv` (E090); taking a `Vec` out of a
type-invariant struct with `std::mem::swap` and putting it back (M052). **New here:** a type
invariant that leaves some cells unconstrained (garbage), and which IndexMut writes that makes
legal; swap-and-rebuild of the whole struct when two fields are tied; a `Set` view built with
`to_set`, with its size (`unique_seq_to_set`), pigeonhole (`lemma_len_subset`,
`Set::<usize>::range`), witnesses for `contains` (`choose`), and `lemma_push_to_set_commute`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H026` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to `vstd::std_specs::vec::vec_index_mut`) | an IndexMut write `self.v[i] = e` into a cell that `inv` constrains at that moment; the check runs before `e` is stored | show the cell is unconstrained (R5), lower the count below it first (R4), or take the struct apart and rebuild it (R7) |
| value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to `core::mem::swap`) | `std::mem::swap(&mut self.f, &mut v)` left a value that breaks `inv`, such as an empty Vec while `n > 0` | swap the whole struct instead (R7) |
| value may fail to meet its declared type invariant after assignment | after this field assignment, `inv` of the whole struct (the other fields as they are now) is not known; the ✘ marks the conjunct | `use_type_invariant(&*self)` first, or write the other fields first (W2) |
| constructed value may fail to meet its declared type invariant | a struct literal, also `*self = S { .. }`, whose fields are not known to satisfy `inv` | a lemma that gives `inv` of the new fields |
| this type is not a datatype | `use_type_invariant(self)` with `self: &mut S`; Verus stops before verifying | `use_type_invariant(&*self)` |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a lemma call or an `assert` that supplies the missing fact |
| assertion failed (on an `assert forall`) | for an arbitrary bound variable, the block did not prove the body | a witness assert inside the block (R3, R5) |
| precondition not satisfied | a callee's `requires` (for `v[i]`: `i < v.len()`) is not known | `use_type_invariant`, or a lemma that gives the bound (lemma_room) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range | a bound from a lemma (lemma_room gives `n < dense.len()`) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, the value
of `self` at the start of a `&mut self` method as `mut_ref_current(self)` and at the end as
`mut_ref_future(self)`, and `S.contains(x)` as `S.to_iset().contains(x)`.

---

## Part 1 · `lemma_len`

Statement: under `linked(d, s, n)`, the set of the live entries `d.subrange(0, n).to_set()` has
exactly `n` elements. The live entries have no duplicates, because `s` undoes `d` on them:
`d[i] == d[j]` gives `i == s[d[i]] == s[d[j]] == j`. Verus finds that by itself (R1's probe is the
same situation); what it does not do by itself is compare a set's size with a sequence's length.

### Size of a duplicate-free sequence's set

**R1 · `t.unique_seq_to_set();`** changes the **context**. It requires `t.no_duplicates()` (every
two positions hold different values) and gives `t.to_set().len() == t.len()`. Without it, no set
size is ever related to a sequence length. Placeholders: `t: Seq<u32>`, a queue of ticket numbers
in which the ticket at position `i` lies in `[10i, 10i + 9]`: `t[i] / 10 == i`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.no_duplicates());` | ✓ known |
| off R1 `t.unique_seq_to_set();` | ✗ postcondition `t.to_set().len() == t.len()` |

`no_duplicates` follows without help because `t[i] / 10 == i` is a left inverse: equal entries give
equal positions. `linked` gives the same kind of left inverse for the live slots, `s[d[i]] == i`.

## Part 2 · `lemma_room`

Statement: under `linked(d, s, n)`, a non-member `x < d.len()` means `n < d.len()`: the members
plus `x` are `n + 1` different numbers below `d.len()`. insert needs it for the index `dense[n]` and
for `n + 1`.

### Pigeonhole

**R2 · `lemma_len_subset(a, b);`** changes the **context**: it requires `a.subset_of(b)` and gives
`a.len() <= b.len()`. `Set::<usize>::range(lo, hi)` is the set of `usize` values `v` with
`lo <= v < hi`; its membership and its size `hi - lo` are known by default. Its signature is
`Set::<A>::range(lo: A, hi: A) -> Set<A>`: the bounds have the element type, so for a `Set<usize>`
both are `usize` (a literal such as `30` is inferred). A `nat` such as `d.len()` must be cast,
`d.len() as usize`, which is exact when `d.len() <= usize::MAX` (lemma_room's requires). Passing it
bare is rejected before verification with E0308 "expected `usize`, found `nat`", and
`Set::<int>::range(0, d.len() as int)` builds a `Set<int>`, which `lemma_len_subset` cannot compare
with a `Set<usize>` (E0308 "expected `Set<usize>`, found `Set<int>`"). A pigeonhole argument is
then one call: a set whose elements all lie in `[0, hi)` has at most `hi` elements.
Placeholders: `taken: Set<usize>`, the taken seats of a bus with seats 0 to 29, and a free seat
`x < 30`.

| Experiment | Verifier |
|---|---|
| probe `assert(Set::<usize>::range(0, 30).len() == 30);` | ✓ known |
| probe `assert(taken.insert(x).len() == taken.len() + 1);` | ✓ known |
| off R2 `lemma_len_subset(taken.insert(x), Set::<usize>::range(0, 30));` | ✗ postcondition `taken.len() < 30` |

The second probe shows that inserting a non-member adds one to the size by default. In the exercise
the subset fact also needs no proof: Verus gets every live entry's bound `d[i] < s.len()` from
`linked`.

## Part 3 · `lemma_member`

Statement: under `linked(d, s, n)` and `x < s.len()`, `x` is a member exactly when
`s[x] < n && d[s[x]] == x`. This is why `contains` is O(1) although `sparse` holds garbage: a
garbage `s[x]` either points past the live slots or at a slot holding another number.

### Witnesses for `contains`

**R3 · `assert(t.subrange(0, m)[k] == y);` and `choose`** change the **context**.
`S.to_set().contains(y)` is `S.contains(y)`, an `exists`: some position `k` with `S[k] == y`. The
verifier does not search for `k`. To prove `contains` about a subrange, write the witness as an
entry of that very subrange; an entry of `t` itself (`t[k]`) does not trigger the facts about
`t.subrange(0, m).to_set()`. To use a known `contains`,
`let k = choose|k: int| 0 <= k < m && #[trigger] t.subrange(0, m)[k] == y;` names a position that
holds `y`, and an assert at the matching entry of the other subrange proves the goal.
Placeholders: `t: Seq<u32>`, `m: int`, `k: int`, `y: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(t.subrange(0, m)[k] == t[k]);` | ✗ postcondition `t.subrange(0, m).to_set().contains(t[k])` |
| off R3 `assert(t.subrange(1, m + 1)[k - 1] == y);` | ✗ postcondition `t.subrange(1, m + 1).to_set().contains(y) \|\| t[0] == y` |

The second experiment is in `r3_choose`: `y` sits at position `k` of `t[0..m)`, so it sits at
position `k - 1` of `t[1..m+1)`, unless `k == 0`. In lemma_member, only the direction from
`s[x] < n && d[s[x]] == x` to membership needs the witness `s[x]`; the other direction Verus proves
alone from `linked`.

## Part 4 · `lemma_swap_remove`

Statement: `x` is a member at slot `j = s[x] < n`, and `last = d[n - 1]`. Move `last` into slot
`j` (`d.update(j, last)`, the Seq `d` with entry `j` replaced) and point `s[last]` at `j`. Then
`linked` holds for the new Seqs with `n - 1` live slots, and the new live set is the old one without
`x`. Verus proves the `linked` half alone; the set equality needs witnesses in both directions.

### Worked combination

**W1 · R3 twice, inside `assert forall|z| A(z) <==> B(z) by { … }`:** a set equality between two
`to_set`s is proved element by element. Inside the block, one `if` per direction: on the side known
to hold `z`, `choose` its position; on the other side, assert `z` at the matching position. Here:
replacing entry `j` of a duplicate-free Seq by a new number `y` removes `t[j]` from the set and adds
`y`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(t.update(j, y)[k] == z);` | ✗ assertion `assert forall\|z: u32\| t.update(j, y).contains(z) <==> t.to_set().remove(t[j]).insert(y).contains(z) by {` · ✘ `t.update(j, y).contains(z)` |
| off W1 `assert(t.update(j, y)[j] == y);` | ✗ assertion `assert forall\|z: u32\| t.update(j, y).contains(z) <==> t.to_set().remove(t[j]).insert(y).contains(z) by {` · ✘ `t.update(j, y).contains(z)` |

In w1_replace the direction from the updated Seq needs no witness; in lemma_swap_remove both
directions do, and the position moves when it is `j` (on the new side) or `n - 1` (on the old side).
The `assert forall` alone proves the `ensures`: an `==` between sets written in an `ensures` is
proved element by element.

## Part 5 · `new`

Statement: `new(u)` returns an empty set over the universe `0..u-1`. One literal with two Vecs of
`u` zeros (`vec![0usize; u]`) and `n = 0`: the literal's `inv` holds with no live slot, and the view
of an empty subrange is the empty set without help. No entry is new here.

## Part 6 · `len`

Statement: `len()` returns `self@.len()`, the number of members. Ask for `inv` (E089), call
lemma_len on the fields (`self.dense@`, `self.sparse@`, `self.n as int`), return `n`. Without the
`use_type_invariant` line the lemma's `requires` (`linked`) is not known.

## Part 7 · `contains`

Statement: for `x < universe()`, `contains(x)` returns `self@.contains(x)`. Ask for `inv`, call
lemma_member, read `k = sparse[x]` (garbage is fine), and return `k < n && dense[k] == x`. The
bound comes first: `&&` evaluates `dense[k]` only when `k < n` is known, so the index is in bounds.

## Part 8 · `insert`

Statement: for `x < universe()`, `insert(x)` makes the view `old@.insert(x)` (unchanged if `x` was a
member) and keeps `universe()`. It writes two cells in place, `dense[n]` and `sparse[x]`, then
counts `x` as live.

### Writing a cell that `inv` does not constrain

**R4 · an IndexMut write `self.v[i] = e;`** on a `Vec` field of a type-invariant struct adds a
**goal**, checked at the end of the call to `vec_index_mut`, **before** `e` is stored: `inv` of the
struct with cell `i` holding any value. So the write verifies exactly when `inv` does not constrain
cell `i` at that moment. A slot past the live ones (`book[n]`, `dense[n]`) is unconstrained. A
live slot is constrained even when the new value is fine, but it stops being live when you lower
the count below it first; the assignment that restores the count then re-checks `inv` once, with
the new value in place (E089). Placeholders: `Desk` with private fields `book: Vec<usize>`,
`due: Vec<u32>`, `n: usize`; `inv`: `n <= book.len()`, and every book on loan (`book[i]`, `i < n`)
has an id below `due.len()` and a due day `due[book[i]] > 0`. `r4_reshelve` replaces the last book
on loan, slot `n - 1`, with a book `b` that has a due day.

| Experiment | Verifier |
|---|---|
| probe `self.book[n - 1] = b;` | ✗ unknown: value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to vstd::std_specs::vec::vec_index_mut) |
| off R4 `self.n = n;` | ✗ postcondition `final(self).n == old(self).n` |

The probe sits above `self.n = n - 1;`: slot `n - 1` is live at that write, and it is refused
although `b` would leave a valid `Desk`, because the check comes before the store. Commenting out
`self.n = n - 1;` gives the same error on the write below it. Without the step, the count stays
one lower, so the only failure is the `ensures` about `n`: the write itself was legal.

**R5 · `assert forall|i: int| 0 <= i < n implies self.book[i] != b by { … }`** changes the
**context**. `due[b]` is constrained exactly when some live slot holds `b`. After this assert no
live slot does, so R4's goal for `self.due[b] = d;` holds. When the fact you start from is about a
subrange's `to_set` (as `!self@.contains(x)` is in insert), name the subrange entry at `i` inside the
block. Placeholders: `Desk`, a book `b` that is not on loan, a day `d`.

| Experiment | Verifier |
|---|---|
| probe `self.due[b] = d;` | ✗ unknown: value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to vstd::std_specs::vec::vec_index_mut), ✘ on the due-day conjunct |
| off R5 `assert(self.book@.subrange(0, self.n as int)[i] == self.book[i]);` | ✗ assertion `assert forall\|i: int\| 0 <= i < self.n implies self.book[i] != b by {` |

The probe sits above the `assert forall`. In insert, the same assert makes `sparse[x]`
unconstrained: `sparse[d[i]] == i` is asked only for the live slots, and none holds `x`.

### The new view

**R6 · `s.lemma_push_to_set_commute(y);`** changes the **context**: afterwards
`s.push(y).to_set() == s.to_set().insert(y)`. For a longer prefix, first say that it is the
shorter one pushed with the next entry: `assert(t.subrange(0, m + 1) =~= t.subrange(0, m).push(t[m]));`.
Placeholders: `t: Seq<u32>`, `m: int` with `0 <= m < t.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(t.subrange(0, m + 1) =~= t.subrange(0, m).push(t[m]));` | ✗ postcondition `t.subrange(0, m + 1).to_set() == t.subrange(0, m).to_set().insert(t[m])` |
| off R6 `t.subrange(0, m).lemma_push_to_set_commute(t[m]);` | ✗ postcondition `t.subrange(0, m + 1).to_set() == t.subrange(0, m).to_set().insert(t[m])` |

In insert, `n + 1` is the new count and `old(self).dense@` the old Vec, so the assert compares the
new live subrange with the old one pushed with `x`.

### Worked combination

**W2 · R4 + R5:** lend book `b` with due day `d`, all in place. R5's assert makes `due[b]`
unconstrained, `book[n]` is past the live slots (R4), and `self.n = n + 1;` re-checks `inv` with
slot `n` live (E089's re-check after assignment). The order matters: counting first (the first
probe) makes slot `n` live while it still holds a leftover. The second probe stores a due day of `0`:
the write itself is legal (`b` is not on loan yet), and the count after it is refused, because it
makes `b` a book on loan without a due day.

| Experiment | Verifier |
|---|---|
| off W2 `assert(self.book@.subrange(0, n as int)[i] == self.book[i]);` | ✗ assertion `assert forall\|i: int\| 0 <= i < n implies self.book[i] != b by {` |
| probe `self.n = n + 1;` | ✗ unknown: value may fail to meet its declared type invariant after assignment, on that line, and the vec_index_mut error on `self.due[b] = d;` |
| probe `self.due[b] = 0;` | ✗ unknown: value may fail to meet its declared type invariant after assignment, on `self.n = n + 1;`, ✘ on the due-day conjunct |

insert is W2 with `dense`/`sparse` for `book`/`due`, after lemma_room has given the room for slot
`n`, and with R6 for the view.

## Part 9 · `remove`

Statement: for `x < universe()`, `remove(x)` makes the view `old@.remove(x)` (unchanged if `x` was
not a member) and keeps `universe()`. The last live entry moves into `x`'s slot `j`. That write hits
a constrained cell (slot `j` is live), so the direct write `self.dense[j] = last;` is refused,
whatever you assert first. Two routes work. In place (R4): lower the count to `j` first, so that
slot `j` is not live and no live slot holds `last`, write `dense[j]` and `sparse[last]`, then set
`n = n - 1`, which re-checks `inv` once. Or take the whole struct apart and rebuild it (R7), which
the SKELETON follows.

remove needs no lemma_member call. lemma_swap_remove requires `s[x] < n && d[s[x]] == x`, and
contains only promises `r == self@.contains(x)`; but the direction "member ==> pointer" of
lemma_member is automatic (Part 3), so the member fact plus `inv` gives both requires. This holds
only if `inv` was asked for (`use_type_invariant(&*self)`) before the swap; after the swap `self`
is the placeholder. If you are unsure, the call `lemma_member(dense@, sparse@, n as int, x)` before
lemma_swap_remove is harmless: the solution verifies with it too.

### Taking the whole struct apart

**R7 · `std::mem::swap(self, &mut tmp);`, `let S { .. } = tmp;`, `*self = S { .. };`** changes the
**goal list**: the fields become plain locals with no invariant, and the one literal at the end
adds the goal `inv` of its fields, checked once. When `inv` ties two fields together, taking out
one field with `std::mem::swap(&mut self.f, &mut v)` (M052's move) is refused: `inv` is checked at
the end of that call too, with the swapped-in empty Vec. Without the rebuild, `self` keeps the
placeholder. Placeholders: `Desk`; `r7_swap_slots` exchanges two books on loan.

| Experiment | Verifier |
|---|---|
| probe `let mut v: Vec<usize> = Vec::new(); std::mem::swap(&mut self.book, &mut v);` | ✗ unknown: value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to core::mem::swap), ✘ on n <= book.len() |
| probe `let t = self.book[i]; self.book[i] = t;` | ✗ unknown: value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to vstd::std_specs::vec::vec_index_mut) |
| off R7 `*self = Desk { book, due, n };` | ✗ postcondition `final(self).n == old(self).n` · ✗ postcondition `final(self).book@ == old(self).book@.update(i as int, old(self).book[j as int]).update(j as int, old(self).book[i as int])` · ✘ `(mut_ref_future(old(self))).n == (mut_ref_current(old(self))).n` |

The second probe writes a live slot's own book back into it: the Vec does not change at all, and
the write is still refused (R4), unless the count is lowered below the slot first (R4's route,
which also works here). In remove, lemma_swap_remove's first `ensures` is exactly `inv` of the
rebuilt literal (Verus would find it alone), and its second gives the view.

## Part 10 · `clear`

Statement: `clear()` empties the set and keeps `universe()`. Set `n = 0`: every cell becomes garbage
at once, and nothing is cleared. The assignment re-checks `inv`, including `dense.len() ==
sparse.len()`, a conjunct about fields the line does not touch, so ask for `inv` first (E089).

## Traps

- **The invariant is not assumed until you ask** (E089). Every method that reads or writes the
  fields starts with `use_type_invariant(self)`, or `use_type_invariant(&*self)` in a `&mut self`
  method; `use_type_invariant(self)` there stops Verus with "this type is not a datatype".
- **Ask before you assign.** `self.n = 0;` alone fails in clear, on the length conjunct, although
  it only shrinks the live part.
- **IndexMut is checked before the store** (R4). `self.dense[n] = x` and `self.sparse[x] = n` pass
  only because neither cell is constrained when it is written: slot `n` is not live, and no live
  slot holds `x` (R5). `self.dense[j] = last` in remove writes a live slot and is refused, whatever
  you assert first, unless the count is lowered to `j` before it (R4) or the struct is taken apart
  (R7).
- **Order of the writes in insert:** `dense[n]`, `sparse[x]`, then `n`. Counting first makes the
  next writes hit constrained cells.
- **No `&mut` field calls.** `self.dense.set(j, v)` or `push` on a field is rejected outright (not
  marked no_unwind); `std::mem::swap(&mut self.dense, …)` is checked like a write, and an empty
  `dense` breaks the length conjunct. Swap the whole struct (R7).
- **Garbage is fine to read.** contains reads `sparse[x]` for any `x < universe()`; test `k < n`
  before reading `dense[k]` (`&&` checks the right side knowing the left).
- **A witness must be an entry of the very Seq the set is built from** (R3): `d.subrange(0, n)[k]`,
  not `d[k]`.
- **Set sizes need lemmas** (R1, R2): `unique_seq_to_set` for the size of the member set,
  `lemma_len_subset` for pigeonhole.
- **`usize` bounds come from a lemma.** `n + 1` in insert and the index `dense[n]` need
  `n < dense.len()`, which only lemma_room gives.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| size of a duplicate-free Seq's set | `t.unique_seq_to_set();` (requires `t.no_duplicates()`) | R1 |
| pigeonhole | `lemma_len_subset(a, Set::<usize>::range(0, hi));` (`hi: usize`, a nat cast with `as usize`; `use vstd::set_lib::lemma_len_subset;`) | R2 |
| prove `t.subrange(a, b).to_set().contains(y)` | `assert(t.subrange(a, b)[k] == y);` | R3 |
| use a known `contains` | `let k = choose\|k: int\| 0 <= k < m && #[trigger] t.subrange(0, m)[k] == y;` | R3 |
| write a cell past the live slots | `self.v[n] = e;` (after `use_type_invariant(&*self)`) | R4 |
| write a live slot in place | `self.n = i; self.v[i] = e; self.n = n;` (lower the count, write, restore) | R4 |
| write a cell that no live slot points at | `assert forall\|i: int\| 0 <= i < n implies self.v[i] != b by { … }` first | R5 |
| set of a prefix one longer | `assert(t.subrange(0, m + 1) =~= t.subrange(0, m).push(t[m]));` then `t.subrange(0, m).lemma_push_to_set_commute(t[m]);` | R6 |
| change constrained cells of tied fields | `std::mem::swap(self, &mut tmp); let S { mut a, mut b, n } = tmp; … *self = S { a, b, n };` | R7 |
| equality of two sets | `assert forall\|z\| A.contains(z) <==> B.contains(z) by { if … { choose …; assert(…); } }` | W1 |
| add a live slot in place | the two writes (R4, R5), then the count field | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
