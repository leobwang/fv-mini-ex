# H069 · Table-driven CRC-32: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`,
`Vec` and `v@`, slices and `s@`, `spec fn`, `proof fn`, lemma calls in `proof { … }`. From earlier
problems: unfolding a last-element spec fn on a prefix with `=~=` and the "every entry pushed so far
is right" invariant (M037); the CRC-32 spec and the remaining-work invariant for a front-peeled
spec fn (M131); `by (bit_vector)` with `requires`, `sub` and masks (M121). **New here:** what
bit_vector unfolds by itself (non-recursive spec fns, and recursive ones at a literal count),
induction whose hypothesis is taken at stepped arguments, shifts by a variable amount inside
bit_vector, hiding a term from bit_vector with a `let`, splitting a word at a variable-width mask,
and a table lookup at a masked index.

Words used below. **GF(2)** is arithmetic on single bits, where addition is xor. A map `f` on
32-bit words is **linear over GF(2)** when `f(a ^ b) == f(a) ^ f(b)` for all words: one CRC step
is, so k steps are too. That is why a table works: split the register into its low k bits `lo` and
the rest `hi`, run the steps on each part separately, and xor. The `hi` part has zeros where the
steps look (bit 0, k times), so it only shifts: `crc_bits(hi, k) == hi >> k == c >> k`. The `lo`
part has only `2^k` possible values, so its result is read from a table. zlib uses k = 8.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H069` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call (R2, W1) or bit fact (R1, R4) that supplies the missing fact |
| bitvector assertion not satisfied | the `by (bit_vector)` assert is false for some 32-bit words, given only its own `requires` | add the `let`, branch condition or `requires` fact it needs to its `requires` (R3, R5) |
| assertion failed | a plain `assert` that the ordinary solver cannot prove; for xor, shifts and masks, it never can | prove it `by (bit_vector)` (R1, R4) |
| precondition not satisfied, pointing at `t[idx as usize]` (tree: `clip(usize, idx) < t.view().len()`) | the index is not known to be below the length: either the bound on the masked index is missing (`idx < 16` in the guide, `idx < 256` in the exercise; R6) or `t.len()` is not known inside the loop (W3) | a bit_vector bound on the masked index, and the length restated in the invariant |
| invariant not satisfied at end of loop body | invariant + guard, then the body, do not give the invariant again | the lemma call, the `=~=` unfold, or the restated table facts (W3) |
| (no answer for a long time) on a bit_vector assert | it mentions a recursive spec fn at a variable count, such as `crc_bits(c, k)`; bit_vector tries to unfold it without end | hide the term with a `let` (R4), or prove the fact by induction (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `x` as `old(x)`, `x as u32` as `clip(u32, x)`, `v.len()` as
`spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.

---

## Part 1 · `lemma_table_step`

Statement: for every table width `k < 32` and every register `c`,
`crc_bits(c, k) == crc_bits(c & sub(1u32 << k, 1), k) ^ (c >> k)`: k steps from `c` are k steps
from the low k bits of `c`, xor `c` shifted down by k. `sub(1u32 << k, 1)` is the mask with ones in
bits `0 .. k-1`. The requires `k < 32` only keeps `k` to real table widths (a `2^32`-entry table is
not one); the shifts do not need it. Spec code has no shift check, so `1u32 << k` is allowed at
`k == 32`, and bit_vector takes it to be 0 (R5); the lemma still holds there.

### What bit_vector unfolds by itself

**R1 · `assert(F) by (bit_vector);` about a non-recursive spec fn** changes the **goal**: the
bit-vector solver puts in the body of `rot`, its `if` included, and proves `F` for every pair of
32-bit words. The ordinary solver knows nothing about `^ & >> |`, so plain `assert(F);` fails. A
recursive spec fn at a **literal** count is unfolded too: `rot_n(a ^ b, 4)` becomes four nested
`rot`s. Placeholders: `a b: u32`, the guide's `rot` (rotate right by one).

| Experiment | Verifier |
|---|---|
| probe `assert(rot(a ^ b) == rot(a) ^ rot(b));` | ✗ unknown |
| probe `assert(rot_n(a ^ b, 4) == rot_n(a, 4) ^ rot_n(b, 4)) by (bit_vector);` | ✓ known |
| off R1 `assert(rot(a ^ b) == rot(a) ^ rot(b)) by (bit_vector);` | ✗ postcondition `rot(a ^ b) == rot(a) ^ rot(b)` |

The exercise's milestone `lemma_step_xor` is R1 for `crc_step`. The literal-count unfolding does
not help `lemma_table_step` itself, whose count `k` is a variable: measured on this machine, an
assert by (bit_vector) that mentions `crc_bits(c, k)` gave no answer within 400 s.

### Induction at the stepped arguments

**R2 · a call of the lemma itself** changes the **context**: it adds the lemma's `ensures` at the
call's arguments, the induction hypothesis. A front-peeled spec fn (`rot_n`, `crc_bits`) unfolds
`f(x, m)` to `f(step(x), m - 1)`, so the hypothesis must be taken at the **stepped** word and
`m - 1`. `decreases m` makes Verus check `m - 1 < m` at the call. For `m == 0` the one-level
unfolding alone proves the ensures. Placeholders: `x: u32`, counts `m n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_compose(rot(x), (m - 1) as nat, n);` | ✗ postcondition `rot_n(x, m + n) == rot_n(rot_n(x, m), n)` |

### Shifts by a variable amount

**R3 · a bit_vector assert with `requires`, one line per fact,** changes the **goal**: the
bit-vector solver sees only its own `requires`, not a `let`'s value, not the branch condition, not
the fn's `requires`. A shift by a variable amount `k`, and `sub(k, 1)` (`k - 1` computed in `u32`),
are fine inside it. Each restated line is needed: without `0 < k`, `sub(k, 1)` wraps to `2^32 - 1`
at `k == 0` and the fact is false there. Even `x >> 0 == x` is unknown to the ordinary solver.
Placeholders: `x k: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `y == x >> 1,` | ✗ assertion `assert(y >> sub(k, 1) == x >> k) by (bit_vector)` |
| off R3 `0 < k,` | ✗ assertion `assert(y >> sub(k, 1) == x >> k) by (bit_vector)` |
| probe `assert(x >> 0u32 == x);` | ✗ unknown |
| off R3 `assert(x >> 0u32 == x) by (bit_vector);` | ✗ postcondition `k == 0 ==> x >> k == x` · ✘ `old(x) >> old(k) == old(x)` |

The milestone `lemma_high_shift` uses R3 twice: in the `k > 0` branch, one assert about
`c1 = c >> 1` with three requires (the `let`, `0 < k`, and the lemma's mask hypothesis), and for
`k == 0`, `c >> 0 == c`.

### Xor algebra, and hiding a term from bit_vector

**R4 · `let p = e;` and then a bit_vector assert about `p`** changes what the bit-vector solver
**sees**: `p` is a plain 32-bit variable there, whatever `e` is. So "xor commutes", which the
ordinary solver does not know, can be proved about a term bit_vector could not unfold (`rot_n` at a
variable count). Outside, the ordinary solver knows `p == e` and carries the fact back to `e`.
Placeholders: `x: u32`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(p ^ x == x ^ p);` | ✗ unknown |
| off R4 `assert(p ^ x == x ^ p) by (bit_vector);` | ✗ postcondition `rot_n(x, k) ^ x == x ^ rot_n(x, k)` |

In the exercise R4 is optional. With `lo` first in the split and in the call,
`lemma_bits_xor(lo, hi, k)`, the calls give `crc_bits(lo, k) ^ (c >> k)`, the ensures' order, and no
swap is needed. With `hi` first they give `(c >> k) ^ crc_bits(lo, k)`, and the R4 swap closes it.

### Splitting at a variable-width mask

**R5 · `lo = x & sub(1u32 << k, 1)` and `hi = x & !sub(1u32 << k, 1)`** split `x` into its low k
bits and the rest. One bit_vector assert states what the proof needs about the two parts; its
requires are the two definitions (R3), and here no bound on `k` is needed: in bit_vector a shift by
32 or more gives 0, and the split is still right. In spec code `(1u32 << k) - 1` is an `int`, which
`&` does not take, so the `- 1` is written `sub(…, 1)`. Placeholders: `x k: u32`; the guide joins
the parts with `|`, the exercise with `^` (for parts with no common bit they agree).

| Experiment | Verifier |
|---|---|
| off R5 `lo == x & sub(1u32 << k, 1),` | ✗ assertion `assert(hi \| lo == x && hi & lo == 0) by (bit_vector)` |
| off R5 `hi == x & !sub(1u32 << k, 1),` | ✗ assertion `assert(hi \| lo == x && hi & lo == 0) by (bit_vector)` |

### Worked combination

**W1 · R1 + R2, with `|` instead of `^`:** k rotations distribute over or,
`rot_n(a | b, k) == rot_n(a, k) | rot_n(b, k)`. The one-step fact is R1, as a lemma `w1_rot_or`.
The k-step fact is induction (R2) with the hypothesis at the rotated words `rot(a)`, `rot(b)` and
`k - 1`, the arguments the front unfolding produces.

| Experiment | Verifier |
|---|---|
| off W1 `w1_rot_or(a, b);` | ✗ postcondition `rot_n(a \| b, k) == rot_n(a, k) \| rot_n(b, k)` |
| off W1 `w1_rot_n_or(rot(a), rot(b), (k - 1) as nat);` | ✗ postcondition `rot_n(a \| b, k) == rot_n(a, k) \| rot_n(b, k)` |

The exercise puts the pieces together as: `lemma_step_xor` (R1), `lemma_bits_xor` (W1's shape with
`crc_step` and `^`), `lemma_high_shift` (R2 with R3's facts), then in `lemma_table_step` the split
(R5) as `c == lo ^ hi`, and the two milestone calls at `lo, hi` and `hi` (with `hi, lo`, add the R4
swap).

## Part 2 · `make_table`

Statement: return a `Vec<u32>` `t` of 256 entries with `t[i] == crc_bits(i, 8)`: the result of
8 CRC steps from the byte value `i`.

### Worked combination

**W2 · a table built with nested loops:** a 16-entry table `t[i] == rot_n(i, 4)`. The outer loop
pushes one entry per pass and keeps M037's "every entry so far is right" with the length. The
inner loop computes `rot_n(n, 4)` with M131's remaining-work invariant, mirroring `rot`'s `if` in
exec code. The inner loop modifies neither `t` nor `n`, so after it the outer facts about them are
known again, with nothing restated.

| Experiment | Verifier |
|---|---|
| off W2 `t.len() == n,` | ✗ invariant maintained `forall\|i: int\| 0 <= i < n ==> t[i] == rot_n(i as u32, 4)` · ✗ postcondition `t.len() == 16` · ✘ `spec_vec_len(t) == 16` |
| off W2 `forall\|i: int\| 0 <= i < n ==> t[i] == rot_n(i as u32, 4),` | ✗ postcondition `forall\|i: int\| 0 <= i < 16 ==> t[i] == rot_n(i as u32, 4)` · ✘ `t.view().index(i) == rot_n(clip(u32, i), 4)` |
| off W2 `rot_n(c, (4 - k) as nat) == rot_n(n, 4),` | ✗ invariant maintained `forall\|i: int\| 0 <= i < n ==> t[i] == rot_n(i as u32, 4)` |

Without the inner invariant, the error lands on the outer one: after the inner loop nothing is
known about `c`, so the pushed entry is not known to be right.

## Part 3 · `crc32_table`

Statement: given a table `t` with `t[i] == crc_bits(i, 8)` for `i < 256`, return `crc32(data@)`
with one lookup per byte.

### A lookup at a masked index

**R6 · `let idx = x & 0xF;` then `assert(idx < 16) by (bit_vector) requires idx == x & 0xF;`**
changes the **context**: `idx < 16` becomes known, but only bit_vector can show it. It discharges
the index goal of `t[idx as usize]`, and it lets the `requires`' forall fire at `i = idx` (its
trigger `t[i]` matches the read, and `(idx as usize) as u32 == idx` is known once `idx < 16`), which
gives the entry's value. Placeholders: a table `t: &Vec<u32>` of 16 entries `rot_n(i, 4)`, a word
`x: u32`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(idx < 16) by (bit_vector) requires idx == x & 0xF;` | ✗ postcondition `r == rot_n(x & 0xF, 4)` · ✗ precondition `t[idx as usize]` |
| probe `assert(t[idx as int] == rot_n(idx, 4));` | ✓ known |

The exercise needs two more facts from the same assert, to tie `lemma_table_step(x, 8)` to the
code: the lemma's mask `sub(1u32 << 8u32, 1)` is the code's `0xFF`, and `x >> 8 == c >> 8` (the byte
`b` touches only the low 8 bits of `x = c ^ b`).

### Worked combination

**W3 · R6 in a loop over a slice:** `fold4(s)` (the xor of `rot_n(b & 0xF, 4)` over the bytes `b`
of `s`) with one lookup per byte. Inside the loop the fn's `requires` about `t` are not known (loop
isolation), so both are restated in the invariant. The body unfolds `fold4` one byte with M037's
`=~=` step, and the prefix becomes `s@` after the loop.

| Experiment | Verifier |
|---|---|
| off W3 `t.len() == 16,` | ✗ precondition `t[idx as usize]` |
| off W3 `forall\|i: int\| 0 <= i < 16 ==> t[i] == rot_n(i as u32, 4),` | ✗ invariant maintained `h == fold4(s@.subrange(0, j as int))` |
| off W3 `assert(idx < 16) by (bit_vector) requires idx == b & 0xF;` | ✗ precondition `t[idx as usize]` · ✗ invariant maintained `h == fold4(s@.subrange(0, j as int))` |

The exercise is W3's loop with M131's `crc_raw` invariant in place of `fold4`'s, and with
`lemma_table_step(x, 8)` called in the body to say that the lookup plus the shift is one
`crc_byte`.

## Traps

- **`lemma_table_step` is for a variable `k`.** bit_vector unfolds `crc_bits` only at a literal
  count (R1). An assert by (bit_vector) that mentions `crc_bits(c, k)` with the variable `k` gave
  no answer within 400 s here: stop the run, and prove the fact by induction (R2) instead.
- **Take the induction hypothesis at the stepped words.** `crc_bits(a ^ b, k)` unfolds to
  `crc_bits(crc_step(a ^ b), k - 1)`; after `lemma_step_xor` that is about `crc_step(a)` and
  `crc_step(b)`, so the recursive call goes there (W1).
- **bit_vector sees only its own `requires`** (R3). Restate every `let` (`c1`, `lo`, `hi`, `x`,
  `idx`), the branch condition `0 < k`, and the lemma's mask hypothesis.
- **`sub(k, 1)` wraps at `k == 0`,** so the `k > 0` branch must restate `0 < k`; the `k == 0` branch
  needs `c >> 0 == c`, which only bit_vector knows.
- **Xor does not commute for the ordinary solver.** Write the split and the linearity call in the
  ensures' order (`lo` first). Otherwise name the `crc_bits` term with a `let` and swap with a
  one-line bit_vector assert (R4); writing `crc_bits(lo, k)` inside the assert instead runs into
  the first trap.
- **`(1u32 << k) - 1` in spec code is an `int`;** write the mask as `sub(1u32 << k, 1)` (R5).
- **A masked index needs its bound by bit_vector** (R6), or `t[idx as usize]` gives "precondition
  not satisfied".
- **The table's `requires` are forgotten inside the byte loop.** Restate `t.len() == 256` and the
  forall in the invariant (W3).
- **The inner loop of `make_table` needs the remaining-work invariant** (M131),
  `crc_bits(c, (8 - k) as nat) == crc_bits(n, 8)`. The done-work form `c == crc_bits(n, k as nat)`
  is true but not kept by a pass.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a non-recursive spec fn on words | `assert(f(a ^ b) == f(a) ^ f(b)) by (bit_vector);` | R1 |
| induction over a front-peeled spec fn | `if k > 0 { lemma(step(a), step(b), (k - 1) as nat); }` with `decreases k` | R2, W1 |
| a shift by a variable amount | `assert(y >> sub(k, 1) == x >> k) by (bit_vector) requires y == x >> 1, 0 < k;` | R3 |
| `x >> 0 == x` | `assert(x >> 0u32 == x) by (bit_vector);` | R3 |
| swap the sides of an xor around a spec fn term | `let p = f(x, k); assert(p ^ q == q ^ p) by (bit_vector);` | R4 |
| low k bits / the rest | `x & sub(1u32 << k, 1)` / `x & !sub(1u32 << k, 1)` | R5 |
| a table entry at a masked index | `let idx = x & 0xFF; assert(idx < 256) by (bit_vector) requires idx == x & 0xFF; t[idx as usize]` | R6 |
| build a table entry by entry | outer `invariant t.len() == n, forall\|i: int\| 0 <= i < n ==> t[i] == f(i)`, inner remaining work | W2 |
| use a table inside a loop | restate `t.len()` and the entries' forall in the invariant | W3 |
| one table-driven CRC step | `c = t[((c ^ b as u32) & 0xFF) as usize] ^ (c >> 8)`, with `lemma_table_step(c ^ b as u32, 8)` | Part 3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
