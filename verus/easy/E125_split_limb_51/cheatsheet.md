# E125 · Split a wide limb at bit 51: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `spec fn`, `assert`, tuples;
`by (bit_vector)` with a `requires` (E050, E108); computing in `u128` (E083). **New here:** splitting
a word with a mask and a shift instead of `%` and `/`, and narrowing casts inside a bit-vector
assert, which need the function's bound restated there.

- **Radix 2^51 (this topic).** curve25519-dalek's `u64` backend stores a number modulo
  p = 2^255 - 19 as five `u64` limbs `l[0..5]` of 51 bits each, with value
  `l[0] + l[1]*2^51 + l[2]*2^102 + l[3]*2^153 + l[4]*2^204`. Products of limbs are summed in `u128`,
  and a carry step splits such a wide value `x` into the low 51 bits (the limb that stays) and
  `x >> 51` (the carry, added to the next limb).
- **Mask.** `2^51 - 1 = 0x7_ffff_ffff_ffff` is 51 one-bits, so `x & 0x7_ffff_ffff_ffff` keeps the
  low 51 bits of `x`: it is `x % 2^51`, and `x >> 51` is `x / 2^51` (floor).
- **Powers of two in specs.** `pow2_51()` is a `#[verifier::inline] spec fn` returning the literal
  `0x8_0000_0000_0000int` (2^51). Inline means every use is the literal itself, so `hi * pow2_51()`
  is a variable times a literal, which the verifier handles linearly, and the bit-vector solver
  reads it as a constant. Never write `2^51` in Verus: `^` is XOR.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E125` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r.0 < pow2_51()` and on `x == r.0 + r.1 * pow2_51()` | the verifier knows nothing about the values of `&`, `>>` or a narrowing cast | one `by (bit_vector)` assert that proves both (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a part is not named there, or the bound on `x` is missing, so the cast to `u64` may drop bits | add `lo == …`, `hi == …` (R1) and `x < …` (R2) to its `requires` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast (`(x >> 51) as u64`) whose value is not known to fit, printed beside a real error; not an error itself | the bit-vector assert that proves the fact you need |

---

## Part 1 · `split51`

Statement: given `x: u128` with `x < 2^115`, return `(lo, hi)` as two `u64` with `lo < 2^51` and
`x == lo + hi * 2^51` over unbounded integers. `%` and `/` are banned.

### Split with a mask and a shift

**R1 · `assert(F) by (bit_vector) requires lo == x & m, hi == x >> k;`** changes the **context**.
Outside `by (bit_vector)` the operators `&` and `>>` have no arithmetic meaning, so after
`let lo = x & 0xff; let hi = x >> 8;` the verifier knows nothing about `lo` or `hi`. The bit-vector
solver knows them exactly, but it sees only the assert's own `requires`, so name `lo` and `hi`
there. Afterwards both facts of the split are known: `lo < 2^8` and `x == lo + hi * 2^8`.
Placeholders: `x: u32`, split at bit 8 with the mask `0xff`.

| Experiment | Verifier |
|---|---|
| probe `assert(lo < 0x100);` | ✗ unknown |
| probe `assert(lo < 0x100 && x == lo + hi * 0x100) by (bit_vector);` | ✗ unknown |
| off R1 `assert(lo < 0x100 && x == lo + hi * 0x100) by (bit_vector) requires lo == x & 0xff, hi == x >> 8;` | ✗ postcondition `r.0 < 0x100,` · ✗ postcondition `x == r.0 + r.1 * 0x100,` · ✘ `r.0 < 256` · ✘ `old(x) == r.0 + r.1 * 256` |

The second probe is the step without its `requires`: "bitvector assertion not satisfied". To the
solver, `lo` and `hi` are then two arbitrary `u32`.

### Casts inside a bit-vector assert

**R2 · a narrowing cast inside `by (bit_vector)`, and the function's bound restated** changes the
**goal list**. Inside the assert, `e as u32` is exact: it keeps the low 32 bits of `e` and drops
the rest. So `(x >> 4) as u32 == x >> 4` holds only when `x >> 4` fits in 32 bits, that is
`x < 2^36`. The function's `requires` says so, but the bit-vector solver does not see it.
Restating the bound in the assert's `requires` adds it as a goal where the assert stands (the
function's `requires` proves it there) and makes it visible to the solver. Placeholders:
`x: u64` with `requires x < 0x10_0000_0000` (2^36), `h = (x >> 4) as u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(h == x >> 4);` | ✗ unknown |
| off R2 `x < 0x10_0000_0000,` | ✗ assertion `assert(h == x >> 4) by (bit_vector)` |

The probe shows the cast outside the solver: its value is unknown until something proves that
`x >> 4` fits.

### Worked combinations

**W1 · R1 + R2:** split a 44-bit address `addr` into its offset in a 4096-byte page (the low 12
bits, a `u16`) and its page number (`addr >> 12`, a `u32`): `off < 2^12` and
`addr == off + page * 2^12`. One bit-vector assert proves both postconditions; its `requires`
names each part (R1) and restates `addr < 2^44` (R2). The inline constant `pow2_12()` is fine
inside the assert.

| Experiment | Verifier |
|---|---|
| probe `assert(addr == off + page * pow2_12());` | ✗ unknown |
| off W1 `off == (addr & 0xfff) as u16,` | ✗ assertion `assert(off < pow2_12() && addr == off + page * pow2_12()) by (bit_vector)` |
| off W1 `page == (addr >> 12) as u32,` | ✗ assertion `assert(off < pow2_12() && addr == off + page * pow2_12()) by (bit_vector)` |
| off W1 `addr < 0x1000_0000_0000,` | ✗ assertion `assert(off < pow2_12() && addr == off + page * pow2_12()) by (bit_vector)` |

Each line of the `requires` is needed: without it the solver treats that part as arbitrary, or
lets the page number's cast drop bits. The exercise is W1 at bit 51, from `u128` to two `u64`.

## Traps

- **`&`, `>>` and narrowing casts mean nothing outside `by (bit_vector)`** (R1). Without the
  assert, both postconditions fail even though the code is right.
- **The bit-vector solver sees only its own `requires`** (R1, R2). It does not see the `let`
  lines above it or the function's `requires`: restate `lo == …`, `hi == …` and `x < …` there.
- **The bound on `x` matters only because of the cast.** If you keep `lo` and `hi` as `u128` in
  the assert (`lo == x & 0x7_ffff_ffff_ffff`, `hi == x >> 51`) and cast at the return, the
  identity holds for every `u128` and needs no bound on `x`. The verifier then gets `hi < 2^64`,
  so that `hi as u64` keeps its value, from `x < 2^115` and the identity by linear arithmetic,
  outside the solver. Either way is fine.
- **The bound `lo < 2^51` is part of the assert.** It is the first postcondition, and in the
  `u128` variant it is also what lets `lo as u64` keep its value.
- **`%` and `/` are banned here** (and `checked_rem`, `checked_div`, which have the same specs);
  dalek's carry chain uses the mask and the shift instead. With them, `x % 0x8_0000_0000_0000` and
  `x / 0x8_0000_0000_0000` (division by a literal) verify with no proof at all.
- **Write powers of two as literals or inline spec fns**, never `2^51` (`^` is XOR).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the low `k` bits of `x` | `x & m` with `m = 2^k - 1` (`0xff`, `0xfff`, `0x7_ffff_ffff_ffff`) | R1 |
| the bits above `k` | `x >> k` | R1 |
| the split identity and the limb bound | `assert(lo < 0x100 && x == lo + hi * 0x100) by (bit_vector) requires lo == x & 0xff, hi == x >> 8;` | R1 |
| a narrowing cast inside the solver | `requires h == (x >> 4) as u32, x < 0x10_0000_0000,`: the cast keeps the low 32 bits only, so restate the bound | R2 |
| a function `requires` inside `by (bit_vector)` | restate it in the assert's `requires` | R2 |
| a power of two in a spec | `#[verifier::inline] spec fn pow2_51() -> int { 0x8_0000_0000_0000int }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
