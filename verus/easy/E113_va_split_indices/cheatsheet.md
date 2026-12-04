# E113 · Split a virtual address: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u16`/`u32`/`u64`, `spec fn`, `assert`,
tuples; `by (bit_vector)` (E029). **New here:** the page-table indices of an x86-64 virtual
address, extracting a field with a shift and then a mask, a spec fn named inside a bit-vector
assert, and the assert's `requires` naming `let`-bound values.

- **x86-64 4-level paging (this topic).** The MMU translates a virtual address `va` by walking four
  tables of 512 eight-byte entries each: the PML4 (level 4), the PDPT (level 3, page-directory
  pointer table), the PD (level 2, page directory) and the PT (level 1, page table). Each level
  uses 9 bits of `va` as its index (512 = 2^9 entries), and the low 12 bits are the byte offset
  in a 4 KiB (2^12-byte) page:

  | bits of `va` | 63..48 | 47..39 | 38..30 | 29..21 | 20..12 | 11..0 |
  |---|---|---|---|---|---|---|
  | meaning | unused by the walk | `l4i` | `l3i` | `l2i` | `l1i` | `offset` |

- **Arithmetic definitions.** The spec reads the fields with division and remainder by powers of
  two: `l4i(va) = (va / 2^39) % 512`, …, `l1i(va) = (va / 2^12) % 512`, `offset(va) = va % 4096`
  (`/` is floor division). Dividing by `2^k` drops the low `k` bits; `% 512` keeps the next 9.
  Every later problem of this topic uses the same five spec fns.
- **Shifts and masks.** A kernel computes the same fields with `>>` and `&`: `va >> 39` drops the
  low 39 bits, and `& 0x1ff` keeps the low 9 bits of the result (`0x1ff = 2^9 - 1`, nine one-bits).
  So `(va >> 39) & 0x1ff` is `l4i(va)`, and `va & 0xfff` (`0xfff = 2^12 - 1`) is `offset(va)`.
  `>>` binds tighter than `&`, but write the parentheses anyway.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E113` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r.0 == l4i(va)` and `r.1 == l3i(va)`, with a ✘ tree for `r.0` … `r.3` | the verifier knows nothing about the values of `>>` and `&` | one `by (bit_vector)` assert that proves all five (R1) |
| note: function body check: not all errors may have been reported | Verus stopped after the first two failed clauses; the others fail too | the same assert fixes them all |
| bitvector assertion not satisfied | the solver could not prove the fact from the assert's own `requires`: a field is not named there, so to the solver it is an arbitrary `u64` | add `field == (va >> k) & m` for it (R2) |
| assertion failed | the asserted fact is not known there (a probe outside `by (bit_vector)`) | the bit-vector assert |

---

## Part 1 · `split_va`

Statement: given `va: u64`, return `(l4i(va), l3i(va), l2i(va), l1i(va), offset(va))` as five
`u64`, computed with `>>` and `&`. `/` and `%` are banned (with `checked_div`, `checked_rem` and
their `_euclid` forms).

### A bit-vector fact that names a spec fn

**R1 · `assert(F) by (bit_vector);`** changes the **goal**: the bit-vector solver proves `F` about
fixed-width values, where `>>`, `&` and `+ - * / %` mean exactly what the machine does. Outside it,
`>>` and `&` have no arithmetic meaning. `F` may call a spec fn such as `join`: the solver
unfolds its body, so `join(...)` in the guide, and `l4i(va)` with its `/` and `%` in the exercise,
are fine inside. Afterwards `F` is known, so the postcondition follows. Placeholders: `w: u16`, the
guide's `join(hi, lo) = hi * 2^8 + lo`.

| Experiment | Verifier |
|---|---|
| probe `assert(w == join(w >> 8, w & 0xff));` | ✗ unknown |
| off R1 `proof { assert(w == join(w >> 8, w & 0xff)) by (bit_vector); }` | ✗ postcondition `w == join(r.0, r.1),` |

The probe is the same fact without `by (bit_vector)`: the ordinary solver cannot prove it.

### Naming the fields

**R2 · a `requires` on the bit-vector assert** changes the **goal list**. The solver sees nothing
but `F` and the assert's own `requires`: not the `let` lines above it, not the function's
`requires`. To it a `let`-bound name is an arbitrary value until a `requires` line says what it is.
Each such line is first a goal where the assert stands (the `let` proves it there), then a fact for
the solver. Placeholders: `hi = w >> 8`, `lo = w & 0xff`.

| Experiment | Verifier |
|---|---|
| probe `assert(lo < 0x100);` | ✗ unknown |
| off R2 `hi == w >> 8,` | ✗ assertion `assert(w == join(hi, lo) && lo < 0x100) by (bit_vector)` |
| off R2 `lo == w & 0xff,` | ✗ assertion `assert(w == join(hi, lo) && lo < 0x100) by (bit_vector)` |

Both failures are "bitvector assertion not satisfied". The probe shows that even the bound of a
mask is unknown outside the solver.

### Worked combinations

**W1 · R1 + R2:** split a 32-bit i386 address (2-level paging) into its directory index
`d = va >> 22`, its table index `t = (va >> 12) & 0x3ff` (a shift, then the 10-bit mask) and its
offset `o = va & 0xfff`. One bit-vector assert proves `t < 2^10`, `o < 2^12` and
`va == join3(d, t, o)`; its `requires` names each field.

| Experiment | Verifier |
|---|---|
| probe `assert(va == join3(d, t, o));` | ✗ unknown |
| off W1 `d == va >> 22,` | ✗ assertion `assert(t < 0x400 && o < 0x1000 && va == join3(d, t, o)) by (bit_vector)` |
| off W1 `t == (va >> 12) & 0x3ff,` | ✗ assertion `assert(t < 0x400 && o < 0x1000 && va == join3(d, t, o)) by (bit_vector)` |
| off W1 `o == va & 0xfff,` | ✗ assertion `assert(t < 0x400 && o < 0x1000 && va == join3(d, t, o)) by (bit_vector)` |

The exercise is W1 on a 64-bit address with four 9-bit indices. Its assert is a conjunction of
`field == spec fn of va`, one per field, instead of the recombination `va == join3(…)`.

## Traps

- **`>>` and `&` mean nothing outside `by (bit_vector)`** (R1). Without the assert, every index
  postcondition fails although the code is right.
- **The bit-vector solver sees only its own `requires`** (R2). It does not see the `let` lines:
  restate `l4 == (va >> 39) & 0x1ff` and the others there, one line per field. Alternatively write
  the shift-and-mask expressions themselves into the assert and return them.
- **`/` and `%` are banned in your code**, because `((va / 0x80_0000_0000) % 512, …)` is the
  spec's own formula and verifies with no proof. Naming `l4i(va)` inside the assert is allowed:
  the `/` and `%` are in the frozen spec fn, and the solver unfolds it (R1).
- **Literals need no suffix.** In `(va >> 39) & 0x1ff` the literals take `va`'s type `u64`, also
  inside the assert.
- **Bits 63..48 are ignored.** No requires on `va` is needed: every field is a remainder (`% 512`,
  `% 4096`), so the top bits never reach it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| 9 bits starting at bit `k` | `(va >> k) & 0x1ff` | |
| the low 12 bits | `va & 0xfff` | |
| a shift/mask fact, naming a spec fn | `assert(w == join(w >> 8, w & 0xff)) by (bit_vector);` | R1 |
| the same for `let`-bound fields | `assert(F) by (bit_vector) requires hi == w >> 8, lo == w & 0xff;` | R2 |
| all fields at once | one assert: `l4 == l4i(va) && … && off == offset(va)`, one `requires` line per field | R1 R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
