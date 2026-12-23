# M256 · O(1) scheduler priority bitmap: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `Vec`, its view `v@`,
`push` and `set`, `spec fn`, `&mut` parameters and `&mut self` methods with `old`/`final` and a
`wf`-style predicate (E114), `forall` with `#[trigger]`, `by (bit_vector)` with `requires`, and the
vstd spec of `x.trailing_zeros()` (E107). **New here:** mutating one row of a `Vec<Vec<_>>` in place
(`rows[i].push(x)`, `rows[i].remove(0)`), a per-bit `forall` for a word with one bit set or
cleared, naming a struct field before `by (bit_vector)`, a trigger term that brings a struct
predicate's `forall` into play, and `assert forall … implies … by { … }` over an `int` range.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M256` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>`
(it prints every error in full; plain `./check` prints the last 25 lines and only the message and
location of each earlier error).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).well_formed()`, tree `bit((mut_ref_future(old(self))).bitmap, p) == (spec_vec_len(…) > 0) ✘` | at some bit position the new word and the new queue disagree | the per-bit `forall` that relates the new word to the old one (R2), or a missing (or unconditional) clear |
| bitvector assertion not satisfied (with arch-size set to 32 bits), then the same with 64 bits | the bit-vector solver could not prove the fact from the assert's own `requires`; Verus checks it for both `usize` sizes, so it is reported twice | add `requires r == …` saying what the word is |
| unsupported for bit-vector: expression conversion UnaryOpr(Field(… field: "bitmap" …)) | a struct field appears inside `by (bit_vector)`; Verus stops before verifying anything | name the value first, `let b0 = self.bitmap;` (W1) |
| possible bit shift underflow/overflow (tree `k < 32 ✘`) | an exec `<<` by an amount that may reach the width | a bound in `requires`, or a test before the shift (R2) |
| precondition not satisfied, pointing into `std_specs/vec.rs` (tree `0 < spec_vec_len(…)`) | `rows[i]` with `i` out of range, or `remove(0)` on a row not known to be nonempty | the bound (R1), or the fact that the row is nonempty (R4, R5) |
| assertion failed on an `assert forall … implies … by {` line | the block did not prove the conclusion for an arbitrary `q` | assert the trigger term inside the block (R3) |
| postcondition not satisfied, `at this exit` at a `return` and `at the end of the function body` | the clause fails at both exits: one error per exit | a fact proved before the exits split (R3) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing |

In the `well_formed()` tree, `p` is `well_formed`'s own bound variable (its `forall|p: u64|`), not
`enqueue`'s parameter `p` or `pick_next`'s local `p`: the tree does not say at which position the
word and the queues disagree.

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` as
`mut_ref_current(old(self))`, `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and
every parameter as `old(…)`.

---

## Part 1 · `enqueue`

Statement: `well_formed()` holds and `p < 64`. Append `t` to queue `p`, change no other queue, and
keep `well_formed()`: 64 queues, and bit `q` of `bitmap` is 1 exactly when queue `q` is nonempty,
for every `q < 64`.

### One row of a nested Vec

**R1 · `rows[i].push(x)` on a `Vec<Vec<u32>>`** changes the **context**. `rows[i]` adds the goal
`i < rows.len()`. Afterwards the outer view is the old one with entry `i` replaced: row `i` is the
old row `i` with `x` appended, the number of rows is the same, and every other row is unchanged.
The last two facts come with the push and need no step. Placeholders: `shelves: &mut Vec<Vec<u32>>`
(rows of item codes), a row `i: usize`, an item `x: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `i < old(shelves).len(),` | ✗ precondition `shelves[i].push(x);` |
| off R1 `shelves[i].push(x);` | ✗ postcondition `final(shelves)[i as int]@ == old(shelves)[i as int]@.push(x),` |
| probe `assert(shelves.len() == old(shelves).len());` | ✓ known |
| probe `assert(forall\|j: int\| 0 <= j < shelves.len() && j != i ==> shelves[j]@ == old(shelves)[j]@);` | ✓ known |

### One bit of a word

**R2 · a per-bit `forall` `by (bit_vector)` for a word with one bit changed** changes the
**context**. For `r = w | (1u32 << k)`, the assert
`forall|j| j < 32 ==> (bit32(r, j) == (j == k || bit32(w, j)))` makes "bit `j` of `r` is bit `j`
of `w`, except bit `k`, which is 1" known for every `j` at once. Clearing is the same with
`r = w & !(1u32 << k)` and `(j != k && bit32(w, j))` (W2). The ordinary solver knows nothing about
`|`, `&` or `<<`, even for one bit. The exec shift adds its own goal, `k < 32`. Placeholders:
`w k: u32`, the guide's `bit32` (the exercise's `bit` on `u64`).

| Experiment | Verifier |
|---|---|
| off R2 `k < 32,` | ✗ overflow `let r = w \| (1u32 << k);` · ✘ `k < 32` |
| probe `assert(bit32(r, k));` | ✗ unknown |
| off R2 `assert(forall\|j: u32\| j < 32 ==> (#[trigger] bit32(r, j) == (j == k \|\| bit32(w, j)))) by (bit_vector) requires r == w \| (1u32 << k);` | ✗ postcondition `forall\|j: u32\| j < 32 ==> (#[trigger] bit32(r, j) <==> (j == k \|\| bit32(w, j))),` |

In the bit-vector solver a shift by 32 or more gives 0, so this `forall` holds even without
`k < 32` in its `requires`; the bound is needed only by the exec shift.

### Worked combination

**W1 · R2 on a struct:** park a car in bay `k` of a car park whose word `taken` has bit `k`
set exactly when bay `k` holds a car (`ok()`). Name the word in a local, `let w = self.taken;`,
before the bit-vector assert; set the bay, build `r` with bit `k` set, prove R2's `forall`, store
`r`. Writing `self.taken` inside the bit-vector assert is rejected: `by (bit_vector)` reads plain
variables only. Where the `let` goes otherwise does not matter: `set` does not touch `taken`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|j: u32\| j < 32 ==> (#[trigger] bit32(r, j) == (j == k as u32 \|\| bit32(self.taken, j)))) by (bit_vector) requires r == self.taken \| (1u32 << k as u32);` | ✗ unknown |
| off W1 `assert(forall\|j: u32\| j < 32 ==> (#[trigger] bit32(r, j) == (j == k as u32 \|\| bit32(w, j)))) by (bit_vector) requires r == w \| (1u32 << k as u32);` | ✗ postcondition `final(self).ok(),` · ✘ `bit32((mut_ref_future(old(self))).taken, k) == !((mut_ref_future(old(self))).bays.view().index(k) == 0)` |

The probe fails before verification: "unsupported for bit-vector: expression conversion
UnaryOpr(Field(… field: "taken" …))". The exercise's `enqueue` is W1 with R1's push instead of
`set`.

## Part 2 · `pick_next`

Statement: `well_formed()` holds. If every queue is empty, return `None` and change nothing.
Otherwise return `Some((p, t))`: queue `p` was nonempty, every queue below `p` was empty, `t` was
the front of queue `p`, queue `p` is now the rest, every other queue is unchanged, and
`well_formed()` still holds.

### Below the lowest set bit

**R3 · `assert forall|q: int| 0 <= q < k implies P(q) by { … }`** changes the **context**. Inside
the block `q` is an arbitrary `int` with `0 <= q < k`, and the block must prove `P(q)`; afterwards
the `forall` is known. Here the block asserts that bit `q` of the word is 0, which `trailing_zeros`
gives. That term, `bit32(w, q as u32)`, is the trigger of `ok()`'s `forall`, which then says bay
`q` is free. At `k == 32` (an empty word) the same fact says every bay is free, so one assert
serves both the "found" and the "empty" case. Placeholders: `park: &Park` with `park.ok()`,
`k = park.taken.trailing_zeros()`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|q: int\| 0 <= q < k ==> park.bays[q] == 0);` | ✗ unknown |
| off R3 `assert(!bit32(w, q as u32));` | ✗ assertion `assert forall\|q: int\| 0 <= q < k implies park.bays[q] == 0 by {` |
| probe `assert(k == 32 ==> forall\|q: int\| 0 <= q < 32 ==> park.bays[q] == 0);` | ✓ known |

### The lowest set bit itself

**R4 · `assert(bit32(w, k));`** changes the **context** by naming a trigger term. The spec of
`trailing_zeros` speaks about the raw term `(w >> k) & 1`, which does not mention `bit32`, so
`ok()`'s `forall` (triggered on `bit32(self.taken, k)`) is never used at `k`. The assert is
proved by unfolding `bit32`; afterwards the term exists, the `forall` fires, and bay `k` is known
to hold a car. Placeholders: `park: &Park` with `park.ok()` and `park.taken != 0`.

| Experiment | Verifier |
|---|---|
| probe `assert((w >> k) & 1 == 1);` | ✓ known |
| probe `assert(park.bays[k as int] != 0);` | ✗ unknown |
| off R4 `assert(bit32(w, k));` | ✗ postcondition `park.bays[k as int] != 0,` · ✘ `!(old(park).bays.view().index(k) == 0)` |

### Taking the front of a row

**R5 · `rows[i].remove(0)`** changes the **goal list**, then the **context**. It adds the goal that
row `i` is nonempty. Afterwards the returned value is the old front `old row[0]`, and row `i` is
the old row without its front; the verifier equates that with `subrange(1, len)` by itself. The
other rows are unchanged, as in R1. Placeholders: `shelves`, a row `i` known to be nonempty.

| Experiment | Verifier |
|---|---|
| off R5 `old(shelves)[i as int].len() > 0,` | ✗ precondition `let x = shelves[i].remove(0);` |
| probe `assert(shelves[i as int].len() == old(shelves)[i as int].len() - 1);` | ✓ known |

### Worked combination

**W2 · R4 + R3 + R2:** the car nearest the gate leaves. `trailing_zeros` of the named word finds
its bay `k`; R4's assert gives "bay `k` holds a car", R3's `assert forall` gives "every bay below
`k` is free"; then the bay is set to 0 and bit `k` cleared with R2's `forall` for `& !`.

| Experiment | Verifier |
|---|---|
| off W2 `assert(bit32(w, k));` | ✗ postcondition `old(self).bays[k as int] != 0,` |
| off W2 `assert(!bit32(w, q as u32));` | ✗ assertion `assert forall\|q: int\| 0 <= q < k implies self.bays[q] == 0 by {` |
| off W2 `assert(forall\|j: u32\| j < 32 ==> (#[trigger] bit32(r, j) == (j != k && bit32(w, j)))) by (bit_vector) requires r == w & !(1u32 << k);` | ✗ postcondition `final(self).ok(),` |

A bay holds one car, so W2 always clears the bit. A queue holds many tasks: the exercise clears
bit `p` only when `remove(0)` has left queue `p` empty, and it puts R3's assert before the
`p == 64` test so that one fact serves both exits.

## Traps

- **Clear the bit only when the queue empties.** After `remove(0)` queue `p` may still hold tasks;
  clearing bit `p` then breaks `well_formed()` ("postcondition not satisfied" on
  `final(self).well_formed()`), and so does never clearing it.
- **`by (bit_vector)` cannot read a struct field.** `requires b == self.bitmap | …` is rejected
  with "unsupported for bit-vector" before anything is verified. Name the word in a local,
  `let b0 = self.bitmap;`, before the bit-vector assert, and store the new word at the end.
  `push` does not touch `bitmap`, so in `enqueue` the `let` may come before or after it.
- **`trailing_zeros` facts are about raw shifts, not about `bit` or the queues** (R4). Without
  `assert(bit(b0, p as u64))`, `remove(0)` has an unproved precondition.
- **Two exits, one fact.** `p == 64` means the bitmap is 0. "Every queue below `p` is empty",
  proved before the test, is the `None` clause at `p == 64` and the minimality clause otherwise;
  without it the `match` clause fails at both exits.
- **Indices change type.** `p` is a `usize`, `bit` takes `u64`, the spec indexes queues with `int`:
  write `bit(b0, p as u64)`, `self.queues[q]` with `q: int`, and `q as u64` inside the block.
- **A shift needs its amount below the width.** `1u64 << p as u64` is fine because `p < 64`
  (from `requires` in `enqueue`, from `p != 64` and `p <= 64` in `pick_next`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append to one row of a `Vec<Vec<_>>` | `rows[i].push(x);` (other rows unchanged for free) | R1 |
| take the front of one row | `let x = rows[i].remove(0);` (needs the row nonempty) | R5 |
| a word with bit `k` set | `let r = w \| (1u64 << k as u64);` | R2 |
| a word with bit `k` cleared | `let r = w & !(1u64 << k as u64);` | R2 |
| every bit of the new word, at once | `assert(forall\|j: u64\| j < 64 ==> (#[trigger] bit(r, j) == …)) by (bit_vector) requires r == …;` | R2 |
| a struct field in a bit-vector fact | `let w = self.field;` first, then use `w` | W1 |
| the lowest set bit and what lies below it | `let k = w.trailing_zeros();` (`k == 64` iff `w == 0`) | R3 R4 |
| use a predicate's `forall` at bit `k` | `assert(bit(w, k));` | R4 |
| "every entry below `k` is …" over `int` | `assert forall\|q: int\| 0 <= q < k implies … by { assert(!bit(w, q as u64)); }` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
