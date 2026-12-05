# M205 · HBM address map with XOR channel hashing: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `proof { }`
blocks inside exec code, `u32`/`u64`, structs with `pub` fields, the bit operators `>>`, `<<`, `&`,
`|`, `^`. E129 (*Same cache line by XOR*) met `by (bit_vector)` and its blindness to `let`.
**New here:** `by (bit_vector)` on struct-valued spec fns, unpacking a struct variable into locals
for the bit-vector solver, field-by-field struct equality, sums cast back to `u64` inside a
bit-vector formula, and a two-sided bijection (encode after decode, decode after encode).

Symbols: bit 0 is the least significant bit, and bits `[i, j)` are bits `i` to `j - 1`. `x >> s`
shifts right (divides by `2^s`, rounded down), `x << s` shifts left, `x & m` keeps the bits set in
`m` (`& 31` keeps the low 5 bits), `x | y` sets the bits set in either, and `x ^ y` (XOR) sets the
bits where `x` and `y` differ. In the exercise a `DramCoord` is the DRAM location of a byte: `row`
(14 bits), `bg` (bank group, 2), `bank` (2), `ch` (physical channel, 4), `pc` (pseudo-channel, half
of a channel, 1), `col` (which 32-byte column of the row, 5; a bank must first open a row, copying it into its
row buffer, before any column of it is read) and `byte` (5). The channel field is
address bits `[11,15)`; the controller XORs it with the low 4 row bits to get `ch`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M205` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with a tree `c.row == …(old(a)).row ✔ … c.ch == … ✘` | `==` between structs is checked field by field; the `✘` fields are the ones not proved | a bit-vector fact for those fields (R1) |
| postcondition not satisfied, on a fact about `>>`, `&`, `^`, `<<` | the ordinary solver knows nothing about bit operators | `assert(F) by (bit_vector)` (R1, R2) |
| assertion failed, on a plain `assert` of a bit fact | the same, inside an assert | add `by (bit_vector)` |
| bitvector assertion not satisfied | the fact is false for some values of its variables, as the bit-vector solver sees them: it does not see `let`s or the fn's `requires` | write `let`-bound names out (R1); restate the needed facts in the assert's `requires` (R3, R5) |
| unsupported for bit-vector: expression conversion UnaryOpr(Field(… | a field of a struct **variable** (`c.row`) inside a bit-vector formula. The run stops before verification | unpack the fields into locals (R4) |
| unsupported for bit-vector: expression conversion Ctor(… | `==` between two structs inside a bit-vector formula | compare field by field with `&&` (R4) |

In the trees Verus writes a parameter `a` as `old(a)`, and hex literals in decimal (`0x4000` as `16384`).

---

## Part 1 · `decode`

Statement: the exec code is given and frozen. It computes six fields exactly as `decode_spec`
writes them, and the channel as `(h >> 11) & 15` with `h = a ^ (a >> 8)`: shifting by 8 puts row
bit `19 + i` on top of channel-field bit `11 + i`, so one XOR of the whole address hashes all four
bits at once. You write only the inside of the `proof { }` block.

### A bit-vector fact about a struct result

**R1 · `assert(F) by (bit_vector);` in a proof block** changes the **context**, and
`ensures c == S` on a struct result is a **goal** checked field by field. The ordinary solver knows
nothing about `>>` and `&`. Fields written exactly as in `S` match by themselves; a field computed
another way needs a bit-vector fact linking the two formulas. That solver sees only its own formula,
so a `let`-bound name (`q`) is an unknown there: write it out (`p >> 5`). Placeholders: the guide's
RGB565 pixel `p: u32`, `unpack(p)` (fields `r`, `g`, `b`), and `q = p >> 5`.

| Experiment | Verifier |
|---|---|
| probe `assert((q >> 6) & 31 == (p >> 11) & 31) by (bit_vector);` | ✗ assertion `assert((q >> 6) & 31 == (p >> 11) & 31) by (bit_vector);` |
| off R1 `assert(((p >> 5) >> 6) & 31 == (p >> 11) & 31) by (bit_vector);` | ✗ postcondition `c == unpack(p),` · ✘ `c.r == unpack(old(p)).r` |

The probe's failure is "bitvector assertion not satisfied": for the solver, `q` is any `u32`.

## Part 2 · `encode_decode`

Statement: for an address `a < 2^33`, the fields of `decode_spec(a)` are in range, and
`encode_spec(decode_spec(a)) == a`: no address bit is lost or moved. Encoding XORs the channel with
the low row bits again, which undoes the hash, because `(x ^ y) ^ y == x`.

### Struct-valued spec fns inside bit_vector

**R2 · `by (bit_vector)` unfolds struct-valued spec fns.** It changes the **goal**: the bit-vector
solver proves it, and it unfolds `unpack` (which builds an `Rgb`) and `fits` (which takes it apart)
by itself, as long as every struct is built and taken apart inside the formula. The ordinary
solver also unfolds them, but stops at the bit arithmetic. Placeholders: `p: u32`,
`fits(c) = c.r < 32 && c.g < 64 && c.b < 32`.

| Experiment | Verifier |
|---|---|
| probe `assert(fits(unpack(p)));` | ✗ assertion `assert(fits(unpack(p)));` · ✘ `unpack(p).r < 32` |
| off R2 `assert(fits(unpack(p))) by (bit_vector);` | ✗ postcondition `fits(unpack(p)),` · ✘ `unpack(old(p)).r < 32` |

### Restating the requires

**R3 · `assert(F) by (bit_vector) requires A;`** changes the **goal**: `F` is proved from `A`
alone. The function's `requires` and earlier facts are not visible. A fact that fails for some
value of the machine type needs its premise in `A`: `pack` keeps only 16 bits, so
`pack(unpack(p)) == p` needs `p < 2^16`. Each `A` is first a goal at that point. Placeholders:
`p: u32` with `p < 0x1_0000`.

| Experiment | Verifier |
|---|---|
| probe `assert(pack(unpack(p)) == p) by (bit_vector);` | ✗ assertion `assert(pack(unpack(p)) == p) by (bit_vector);` |
| off R3 `assert(pack(unpack(p)) == p) by (bit_vector) requires p < 0x1_0000;` | ✗ postcondition `pack(unpack(p)) == p,` |

`in_range(decode_spec(a))` alone needs no premise (the masks bound every field); the round trip
does, since `encode_spec` keeps only 33 bits.

## Part 3 · `decode_encode`

Statement: for in-range fields `c`, `decode_spec(encode_spec(c)) == c`. With Part 2, decoding is a
bijection between addresses below `2^33` and in-range coordinates: every byte of the stack has
exactly one DRAM location, and every location holds exactly one byte.

### Unpacking a struct variable

**R4 · `let (r, g, b) = (c.r, c.g, c.b);` and a bit-vector assert about the locals** change the
**context**. The bit-vector solver rejects a field of a struct variable (`c.r`) and `==` between
two structs: both stop the run before verification. So copy the fields into locals, build the
struct from them inside the formula (`Rgb { r, g, b }`), and compare field by field with `&&`. A
`let d = …;` inside the formula is part of the formula, so it is allowed. Restate the bounds on the
locals in `requires` (R3). Afterwards the ordinary solver knows `r == c.r`, `g == c.g`, `b == c.b`
from the `let`, and proves `unpack(pack(c)) == c` field by field. Placeholders: `c: Rgb` with
`fits(c)`.

| Experiment | Verifier |
|---|---|
| probe `assert(unpack(pack(c)).r == c.r) by (bit_vector);` | ✗ unknown (rejected before verification: "unsupported for bit-vector: expression conversion UnaryOpr(Field(…"; nothing else runs) |
| probe `assert(unpack(pack(Rgb { r, g, b })) == Rgb { r, g, b }) by (bit_vector) requires r < 32, g < 64, b < 32;` | ✗ unknown (rejected before verification: "unsupported for bit-vector: expression conversion Ctor(…"; nothing else runs) |
| off R4 `assert({ let d = unpack(pack(Rgb { r, g, b })); d.r == r && d.g == g && d.b == b }) by (bit_vector) requires r < 32, g < 64, b < 32;` | ✗ postcondition `unpack(pack(c)) == c,` · ✘ `unpack(pack(old(c))).r == old(c).r` |

In the exercise the same shape has seven locals, seven conjuncts and seven bounds (the ones in
`in_range`). Leaving one bound out (say `ch < 16`) gives "bitvector assertion not satisfied": with
a 5-bit `ch`, the XOR spills into bit 15, the bank.

## Part 4 · `row_stride_spreads`

Statement: for `a < 2^32` and different `k1, k2 < 16`, the addresses `a + k1 * 2^19` and
`a + k2 * 2^19` (same column, rows `k1` and `k2` further on) decode to different channels. The
bound on `a` only keeps every `a + k * 2^19` inside the stack (below `2^33`). A stream of 16
accesses with stride `2^19` bytes (512 KiB, exactly one DRAM row: for example, reading one
column of a row-major matrix whose rows are 512 KiB apart) therefore spreads over all 16
channels. Without the XOR, `ch` would be the channel field,
bits `[11,15)`, which adding `k * 2^19` never touches: all 16 accesses would queue on one channel.

### Sums and distinctness inside bit_vector

**R5 · `(x + y) as u32` inside a bit-vector formula** is accepted: the solver works modulo `2^32`,
as the cast does, so a frozen spec that writes `(a + k * 0x80000) as u64` can be copied into the
assert unchanged. A conclusion `x != y` needs its premises in `requires` like any other fact (R3),
including the distinctness `k1 != k2`. In the guide, adding `k * 2^11` changes only the red field,
so different `k < 32` give different red values, while green is the same for every `k` (the second
probe: that is the "without the XOR" case). Placeholders: `p, k1, k2: u32` with `k1, k2 < 32`,
`k1 != k2`.

| Experiment | Verifier |
|---|---|
| probe `assert(unpack((p + k1 * 2048) as u32).r != unpack((p + k2 * 2048) as u32).r) by (bit_vector) requires k1 < 32, k2 < 32;` | ✗ assertion `assert(unpack((p + k1 * 2048) as u32).r != unpack((p + k2 * 2048) as u32).r) by (bit_vector) requires k1 < 32, k2 < 32;` |
| probe `assert(unpack((p + k1 * 2048) as u32).g != unpack((p + k2 * 2048) as u32).g) by (bit_vector) requires k1 < 32, k2 < 32, k1 != k2;` | ✗ assertion `assert(unpack((p + k1 * 2048) as u32).g != unpack((p + k2 * 2048) as u32).g) by (bit_vector) requires k1 < 32, k2 < 32, k1 != k2;` |
| off R5 `assert(unpack((p + k1 * 2048) as u32).r != unpack((p + k2 * 2048) as u32).r) by (bit_vector) requires k1 < 32, k2 < 32, k1 != k2;` | ✗ postcondition `unpack((p + k1 * 2048) as u32).r != unpack((p + k2 * 2048) as u32).r,` |

The fact holds even when the sum wraps past `2^32` (the low bits of a wrapped sum are the same), so
`p` needs no bound. In the exercise, likewise, `a < 2^32` need not be restated.

## Traps

- **The bit-vector solver does not see `let`s or the fn's `requires`** (R1, R3). In `decode`, a
  fact about `h` fails: write `a ^ (a >> 8)`. In every proof fn, restate what the fact needs.
- **No `c.row` and no struct `==` inside `by (bit_vector)`** (R4). Both are rejected before
  verification, and the error stops the whole run: no other function is checked until it is fixed.
- **Struct equality is field by field** (R1, R4). The tree under "postcondition not satisfied" marks
  which fields failed; outside bit_vector, seven field equalities give the struct equality.
- **Every bound of `in_range` counts** (R3, R4). Missing `ch < 16` lets the XOR'd channel spill into
  the bank bits, and the round trip is false at width 64.
- **The hole in `decode` is a proof block.** Only ghost code goes inside it, and it cannot change
  what the frozen exec lines compute.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit fact about exec code that uses a `let` | `assert(F) by (bit_vector);` with the `let` written out in `F` | R1 |
| see which struct field failed | the ✔/✘ tree under "postcondition not satisfied" | R1 |
| a fact through struct-valued spec fns | `assert(fits(unpack(p))) by (bit_vector);` (built and taken apart inside `F`) | R2 |
| a fact that needs the fn's `requires` | `assert(F) by (bit_vector) requires p < 0x1_0000;` | R3 |
| fields of a struct variable in a bit fact | `let (r, g, b) = (c.r, c.g, c.b);` then build `Rgb { r, g, b }` inside `F` | R4 |
| struct equality inside bit_vector | one conjunct per field: `{ let d = …; d.r == r && d.g == g && d.b == b }` | R4 |
| a sum in a bit fact | `(p + k * 2048) as u32`, as the spec writes it | R5 |
| a `!=` conclusion | its premises, `k1 != k2` included, in `requires` | R5 |
| try a step of the exercise | copy `problem.rs`, edit, `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
