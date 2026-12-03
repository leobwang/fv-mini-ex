# E050 · Truncating cast: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u16`/`u32`. E029 (*Bit tricks as
arithmetic*): `assert(F) by (bit_vector);` proves a fact about fixed-width integers bit by bit.
E044 (*Narrowing casts*): an exec cast `y as u8` has a known value only when `y` fits in `u8`, so
E044 reduced with `%` first. **New here:** `#[verifier::truncate]` casts that keep the low bits on
purpose, and learning their value with `by (bit_vector) requires …`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E050` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the verifier does not know what the truncating casts produced | a `by (bit_vector)` assert that states the fact, with the casts in its `requires` (R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from its `requires` alone | restate every cast the fact mentions in `requires` (R2) |
| note: recommendation not met: value may be out of range of the target type | a cast without `#[verifier::truncate]` may drop bits; a note, not an error, shown only next to a real failure | add `#[verifier::truncate]` if dropping the high bits is intended (R1), then fix the real failure |

The note under a failed postcondition repeats the clause as the verifier sees it, e.g.
`old(x) == r.0 * 256 + r.1`: `old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `split16`

Statement: for a 16-bit word `x`, return two bytes `(hi, lo)` (both `u8`, so `0..=255`) with
`x == 256 * hi + lo`. Because `lo <= 255`, they are the only such pair: `hi` is `x / 256` (the high
byte) and `lo` is `x % 256` (the low byte). `%` and `/` are banned in your code.

### The cast

**R1 · `#[verifier::truncate] (e as T)`** changes the **context** only a little. The cast keeps the
low bits of `e` that fit in `T`, but the verifier learns just two facts: the result is some `T`, and
it equals `e` when `e` already fits. For a larger `e` the value is unknown, so even "65536 truncates
to 0" is out of reach. The attribute says the truncation is intended. Without it the cast compiles
and verifies the same; the only difference is the "value may be out of range" note next to any
failure. Placeholders: `x: u32` cut to its low 16 bits, `r: u16`.

| Experiment | Verifier |
|---|---|
| off R1 `r = #[verifier::truncate] (x as u16);` | ✗ postcondition `x <= 0xFFFF ==> r == x,` |
| probe `assert(x == 7 ==> r == 7);` | ✓ known |
| probe `assert(x == 65536 ==> r == 0);` | ✗ unknown |

### Learning the value

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **goal**: `F` is proved from `A`
**alone**, by the bit-vector solver, which knows what a truncating cast, `&` and `>>` do to the
bits. Nothing else reaches it, not even the `let` that defined `r`, so that definition is restated
in `requires`. After the assert, `F` is known to the ordinary solver. Placeholders: `x: u32`,
`r: u16` its truncation, `x & 0xFFFF` the low 16 bits of `x` as a mask.

| Experiment | Verifier |
|---|---|
| probe `assert(r == x & 0xFFFF);` | ✗ unknown |
| probe `assert(r == x & 0xFFFF) by (bit_vector);` | ✗ assertion `assert(r == x & 0xFFFF) by (bit_vector);` |
| off R2 `assert(r == x & 0xFFFF) by (bit_vector) requires r == #[verifier::truncate] (x as u16);` | ✗ postcondition `r == x & 0xFFFF,` |

The second probe's message is "bitvector assertion not satisfied": without `requires`, `r` is an
arbitrary `u16` to the bit-vector solver.

### Worked combinations

**W1 · R1 + R2 with arithmetic:** a `u32` is `65536` times its high half plus its low half. The high
half stays a `u32` (`x >> 16`); the low half is a truncating cast to `u16`. The bit-vector solver
proves `*` and `+` facts too (as in E029), and the ordinary solver then reads the fact as an
equation over `int`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(x == 65536 * (x >> 16) + lo) by (bit_vector) requires lo == #[verifier::truncate] (x as u16);` | ✗ postcondition `x == 65536 * (x >> 16) + lo,` |

The exercise does the same with two casts (the high byte is truncated too), so its `requires` lists
both.

## Traps

- **A truncating cast verifies, but its value is unknown** (R1). The stub's natural body
  `((x >> 8) as u8, x as u8)` verifies line by line and then fails the postcondition.
- **The bit-vector solver sees only `requires`** (R2). An assert that mentions `hi` and `lo` needs
  both casts restated; with only one, "bitvector assertion not satisfied".
- **The attribute is not enforced.** Plain `x as u8` behaves exactly like
  `#[verifier::truncate] (x as u8)` and the solution still verifies; the attribute marks the
  truncation as intended and silences the "value may be out of range" note. Write it: topics 10,
  11 and 14 cut bytes out of words this way.
- **An easier route also verifies:** prove `x >> 8 < 256`, `x & 0xff < 256` and
  `x == 256 * (x >> 8) + (x & 0xff)` in one bit-vector assert, then cast the two in-range values
  without truncation. The checker cannot tell the routes apart; the exercise is about the
  truncating one (H3).
- **`%` and `/` are banned** because `(x % 256) as u8`, E044's trick, makes every cast exact and
  needs no bit-vector step. The spec itself states the bytes without them.
- **Exec `>>` has no arithmetic meaning outside `by (bit_vector)`**: the ordinary solver does not
  know that `x >> 8` is `x / 256`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the low byte of `x`, high bits dropped on purpose | `#[verifier::truncate] (x as u8)` | R1 |
| the high byte of a `u16` `x` | `#[verifier::truncate] ((x >> 8) as u8)` | R1 |
| what the verifier knows about `r = trunc(e)` | `r` fits `T`; `r == e` if `e` fits; nothing else | R1 |
| learn a truncated value | `assert(F) by (bit_vector) requires r == #[verifier::truncate] (e as T);` | R2 |
| low bits as a mask | `r == x & 0xFFFF` (by bit_vector) | R2 |
| recombine halves | `x == 65536 * (x >> 16) + lo` (by bit_vector, cast in `requires`) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
