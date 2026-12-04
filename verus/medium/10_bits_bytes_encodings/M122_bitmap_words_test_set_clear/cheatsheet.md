# M122 · Bitmap over words: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `assert`, `spec fn`, `Vec` and `v@`, `&mut`
parameters with `old`/`final`, `u32`/`u64`, spec arithmetic on `int`, and
`assert(F) by (bit_vector) requires A;` with a `forall` over the bit index (E107, M121).
**New here:** splitting a bit index into word `i / 64` and offset `i % 64`, the offset as a shift
amount, a bit test spelled as the spec's own body, one `bit_vector` assert about a changed word,
and `Vec::set` under a view built with `Seq::new`.

**Symbols.** `bit(x, i)` is `(x >> i) & 1 == 1`: bit `i` of the word `x`, where bit 0 is the least
significant bit (the topic-wide numbering). The bitmap held in `w: Vec<u64>` has `w.len() * 64` bits;
bitmap bit `i` is bit `i % 64` of word `w[i / 64]`. `bits_view(w@)` is that bitmap as a `Seq<bool>`,
and `s.update(i, b)` is `s` with entry `i` replaced by `b`. `&`, `|`, `^`, `!` are bitwise and, or,
exclusive or, complement. The guide's `bit32` and `flags` are the same definitions on 32-bit words.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M122` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied on `w[i / 64]` (pointing into `std_specs/vec.rs`) | the word index is not known to be below `w.len()` | the bound `i < w.len() * 64` must be known there (R1) |
| possible bit shift underflow/overflow (tree: `clip(u64, i) < 64 ✘` for a shift by `i as u64`) | an exec `x >> k` or `x << k` whose amount is not known to be below the bit width | shift by the offset `(i % 64) as u64`, not by `i` (R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the formula from the assert's own `requires`: the `let` definition or `k < 64` is missing | add the missing `requires` line (R4) |
| postcondition not satisfied, tree `bits_view((mut_ref_future(old(w))).view()) =~= bits_view((mut_ref_current(old(w))).view()).update(old(i), true) ✘` (`false` in `clear_bit`) and `datatype is opaque here` | the two views were compared entry by entry and some entry is not known: no fact about the bits of the new word, or the word was not written back | the `bit_vector` assert of R4, and `w.set` (R5) |
| postcondition not satisfied, tree `bits_view(old(w).view()).index(old(i)) ✘` | in `test_bit`, the result is not tied to bit `i` of the bitmap | return the word's bit `k`, spelled as `bit`'s body (R3) |
| `type annotations needed` at `requires` | a `requires` keyword with no hypothesis after it (the only line was commented out) | delete the keyword too, or keep one hypothesis |

In the trees Verus writes `final(w)@` as `(mut_ref_future(old(w))).view()`, `old(w)@` as
`(mut_ref_current(old(w))).view()` (in a `&mut` function) or `old(w).view()` (in `test_bit`), a
parameter `i` as `old(i)`, a cast `i as u64` as `clip(u64, i)` and `(n % 32) as u32` as
`clip(u32, n % 32)`, and `s[i]` as `s.index(i)`.

---

## Part 1 · `test_bit`

Statement: for `i < w.len() * 64`, return bitmap bit `i`, that is `bit(w[i / 64], (i % 64) as u64)`.

### Word and offset

**R1 · `n / 32` and `n % 32` by a literal** change the **context**: the verifier knows
`n == 32 * (n / 32) + n % 32` and `0 <= n % 32 < 32`. So `n < v.len() * 32` gives
`n / 32 < v.len()`, which is the goal that the read `v[n / 32]` adds. Nothing needs proving by hand.
Placeholders: `v: &Vec<u32>`, `n: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `n < v.len() * 32,` | ✗ precondition `v[n / 32]` |
| probe `assert(n == 32 * (n / 32) + n % 32);` | ✓ known |
| probe `assert(n / 32 < v.len());` | ✓ known |

In the exercise the literal is 64, and the bound is the `requires i < w.len() * 64`.

**R2 · the offset `(n % 32) as u32` as a shift amount** changes the **goal list**: an exec shift by
`k` adds the goal `k < 32`, and `% 32` by a literal gives exactly that. A narrowing cast keeps a
value that fits, so `k == n % 32` is known as well, which is what ties `k` to the spec's
`(n % 32) as u32`. A shift by `n as u32` has no bound at all. Placeholders: `x: u32`, `n: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(k < 32);` | ✗ unknown |
| off R2 `k = (n % 32) as u32;` | ✗ overflow `x >> k` · ✗ postcondition `r == x >> ((n % 32) as u32),` · ✘ `k < 32` |
| probe `assert(k == n % 32);` | ✓ known |

The first probe stands while `k` is still `n as u32`; the last one after the step. In the exercise
`k = (i % 64) as u64`. Casting first, `(i as u64) % 64`, also verifies there, since a `usize` always
fits in a `u64`.

### Reading one bit

**R3 · the spelling of a bit test** changes the **goal**. Spelled exactly as `bit32`'s body,
`(x >> k) & 1 == 1`, the goal `r == bit32(x, k)` unfolds to the very term the code computed and
holds with no proof. Any other spelling, such as the mask test `x & (1u32 << k) != 0` (in Rust `&`
binds tighter than `!=`), is a different term to the ordinary solver: it needs a `bit_vector` assert
whose `requires` restates the `let`. Placeholders: `x k: u32` with `k < 32`.

| Experiment | Verifier |
|---|---|
| probe `let same = (x >> k) & 1 == 1; assert(same == bit32(x, k));` | ✓ known |
| probe `assert(r == bit32(x, k));` | ✗ unknown |
| probe `assert(r == bit32(x, k)) by (bit_vector);` | ✗ assertion `assert(r == bit32(x, k)) by (bit_vector);` |
| off R3 `assert(r == bit32(x, k)) by (bit_vector) requires r == (x & (1u32 << k) != 0);` | ✗ postcondition `r == bit32(x, k),` · ✘ `bit32(old(x), old(k))` |

The third probe has no `requires`: to the bit-vector solver `r` is then any `bool`. `k < 32` is not
needed in this assert: for `k >= 32` both `1u32 << k` and `x >> k` are 0 in the bit-vector solver,
so both sides are false.

### Worked combination

**W1 · R1 + R2 + R3:** read flag `n` of a packed flag table with a mask test. The `bit_vector`
assert ties the mask test to `bit32` (R3); the `ensures`, about the view `flags`, then follows from
the definition of `flags` with `n` split into word and offset (R1, R2).

| Experiment | Verifier |
|---|---|
| off W1 `assert(r == bit32(x, k)) by (bit_vector) requires r == (x & (1u32 << k) != 0);` | ✗ postcondition `r == flags(v@)[n as int],` · ✘ `flags(old(v).view()).index(old(n))` |

The exercise's `test_bit` is W1 with `bit`'s own spelling (R3), so it needs no assert at all.

## Part 2 · `set_bit`

Statement: for `i < w.len() * 64`, set bitmap bit `i` to true, keep every other bit and keep the
number of words: `bits_view` of the new `w` equals `bits_view` of the old `w` updated at `i`.

### The changed word

**R4 · one `bit_vector` assert about a changed word** changes the **context**: it states the
changed bit and, under a `forall`, every other bit, joined with `&&`. Afterwards the ordinary solver
knows both. In the guide the change is a toggle, `y = x ^ (1u32 << k)`. The `requires` restate the
`let` and `k < 32`: for `k >= 32` the bit-vector value of `1u32 << k` is 0, and then bit `k` does not
change. In spec code `|`, `^`, `<<`, `&`, `!` on a `u32` stay `u32` (only `-`, `+`, `*` become `int`),
so the `let` is restated exactly as written. Placeholders: `x k: u32` with `k < 32`.

| Experiment | Verifier |
|---|---|
| probe `assert(bit32(y, k) != bit32(x, k));` | ✗ unknown |
| off R4 `y == x ^ (1u32 << k),` | ✗ assertion `assert(bit32(y, k) != bit32(x, k) && forall` |
| off R4 `k < 32,` | ✗ assertion `assert(bit32(y, k) != bit32(x, k) && forall` |

For `set_bit` the formula is `bit(y, k) && forall|j: u64| j < 64 && j != k ==> bit(y, j) == bit(x, j)`
with `y == x | (1u64 << k)` and `k < 64` in the `requires`: two lines, both needed.

### Writing the word back

**R5 · `v.set(k, x)` under a view built with `Seq::new`** changes the **context**: afterwards `v@`
is the old `v@` with entry `k` replaced by `x`, the same length, every other entry unchanged. A
view such as `flags(v@)` then has the same entries as before in every other word, with no proof:
entry `n` reads word `n / 32`, and that word did not change. An `==` between two views written in
an `ensures` is proved entry by entry, as `=~=` would be. Placeholders: `v: &mut Vec<u32>`,
`k: usize`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R5 `v.set(k, x);` | ✗ postcondition `n / 32 == k ==> flags(final(v)@)[n] == bit32(x, (n % 32) as u32),` · ✘ `flags((mut_ref_future(old(v))).view()).index(n) == bit32(old(x), clip(u32, n % 32))` |

Without the `set`, `v` is unchanged: the "every other word" `ensures` still holds, and only the
one about word `k` fails.

### Worked combination

**W2 · R1 + R2 + R4 + R5:** toggle flag `n` of a packed flag table. Word index and offset (R1, R2),
one `bit_vector` assert about the new word (R4), then write it back (R5). The view equality in the
`ensures` follows entry by entry: other words from R5, the other bits of word `n / 32` from the
`forall`, and bit `n % 32` from the first conjunct.

| Experiment | Verifier |
|---|---|
| probe `assert(bit32(y, k) != bit32(x, k)) by (bit_vector) requires y == x ^ (1u32 << k), k < 32;` | ✓ known |
| off W2 `assert(bit32(y, k) != bit32(x, k) && forall\|j: u32\| j < 32 && j != k ==> bit32(y, j) == bit32(x, j)) by (bit_vector) requires y == x ^ (1u32 << k), k < 32;` | ✗ postcondition `flags(final(v)@) == flags(old(v)@).update(n as int, !flags(old(v)@)[n as int]),` · ✘ `flags((mut_ref_future(old(v))).view()) =~= flags((mut_ref_current(old(v))).view()).update(old(n),` |

The probe proves the changed bit alone; it verifies, but the postcondition still fails without the
`forall` about the other bits. `set_bit` is W2 with `|` instead of `^`.

## Part 3 · `clear_bit`

Statement: as `set_bit`, with bitmap bit `i` set to false.

The shape of Part 2 again (R1, R2, R4, R5), with `y = x & !(1u64 << k)`: and with the complement of
the one-bit mask clears bit `k` and keeps the others. The `bit_vector` assert is
`!bit(y, k) && forall|j: u64| j < 64 && j != k ==> bit(y, j) == bit(x, j)`, and this time its
`requires` needs only the definition of `y`: for `k >= 64` bit `k` of any word is 0 in the
bit-vector solver, so `!bit(y, k)` holds anyway. A `k < 64` line does no harm. Removing the only
hypothesis also removes the `requires` keyword (a bare `requires ;` does not compile: "type
annotations needed"); then the assert fails with "bitvector assertion not satisfied".

## Traps

- **The bit-vector solver sees only its own `requires`** (R4). Restate the `let` that defines the
  new word, and `k < 64` in `set_bit`, even though `k < 64` is known in the function.
- **Shift by the offset, not the index.** `w[i / 64] >> (i as u64)` gives "possible bit shift
  underflow/overflow": only `i % 64` is known to be below 64 (R2).
- **Spell the test as `bit`'s body.** `(word >> k) & 1 == 1` needs no proof; `word & (1u64 << k) != 0`
  needs a `bit_vector` assert (R3).
- **Both halves of the word fact are needed.** The changed bit alone (the W2 probe) leaves the
  other 63 bits of the word unknown, and the view equality fails.
- **Write the word back.** `let y = …;` changes a copy; without `w.set(wi, y)` the bitmap is
  unchanged and the `ensures` fails (R5).
- **No `=~=` and no `assert forall` needed.** An `==` between two `Seq`s written in the `ensures` is
  already proved entry by entry; the other words come from `Vec::set`, the other bits of the word
  from the `forall`.
- **A `requires` keyword needs at least one hypothesis.** Commenting out the only line leaves
  "type annotations needed".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the word holding bitmap bit `i` | `w[i / 64]`, in bounds from `i < w.len() * 64` | R1 |
| the offset inside the word, as a shift amount | `let k = (i % 64) as u64;` (known `< 64`) | R2 |
| bit `k` of a word, no proof | `(x >> k) & 1 == 1` | R3 |
| a mask test tied to `bit` | `assert(r == bit(x, k)) by (bit_vector) requires r == (x & (1u64 << k) != 0);` | R3 |
| set / clear / toggle bit `k` | `x \| (1u64 << k)` / `x & !(1u64 << k)` / `x ^ (1u64 << k)` | R4 |
| the facts about the new word | `assert(bit(y, k) && forall\|j: u64\| j < 64 && j != k ==> bit(y, j) == bit(x, j)) by (bit_vector) requires y == …, k < 64, ;` | R4 |
| write the word back | `w.set(wi, y);` | R5 |
| equality of two views | `==` in the `ensures`: proved entry by entry, no `=~=` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
