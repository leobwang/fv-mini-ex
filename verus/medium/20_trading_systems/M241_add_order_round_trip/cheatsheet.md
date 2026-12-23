# M241 · Encode/decode identity for Add Order: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u16`/`u32`, `Vec` and its view
`v@`, `Seq` and `seq![..]`, `spec fn`, `proof fn`, `Option`, structs and enums. From M240:
`reveal_with_fuel`, and that `s.subrange(a, b)[k] == s[a + k]` is known. **New here:** `push` on a
`&mut Vec` with `old`/`final`, exec `>>` and `as u8`, `=~=` on a subrange that a spec fn reads
(`t =~= u` is extensional equality of sequences: the same length and the same element at every
index; once proved, `t == u` is known), `by (bit_vector)` in both directions (cut bytes rebuild a number; a number built from bytes gives
them back), lemmas about frozen spec fns.

**The wire format (frozen):** M240's reduced ITCH 5.0 Add Order, 14 bytes, every number big-endian
(most significant byte first). `[a..b)` means bytes `a` to `b - 1`.

| Bytes | Field | Values |
|---|---|---|
| `[0]` | message type | `b'A'` (0x41) |
| `[1..5)` | `order_ref` | u32, the exchange's order reference number |
| `[5]` | `side` | `b'B'` (0x42) Buy, `b'S'` (0x53) Sell |
| `[6..10)` | `shares` | u32, the order size in shares |
| `[10..14)` | `price` | u32, a whole number of price units (in real ITCH one unit is $0.0001) |

`spec_decode(s)` reads each u32 field as `be` of its 4 bytes, where `be(s)` is the number the bytes
spell in base 256: `be(s) == be(s.drop_last()) * 256 + s.last()`, and `be` of no bytes is 0.
`spec_encode(m)` writes each u32 `x` as the 4 bytes `(x >> 24u32) as u8`, `(x >> 16u32) as u8`,
`(x >> 8u32) as u8`, `x as u8`. `x >> k` shifts `x` right by `k` bits, which is `x / 2^k` rounded
down, and `e as u8` keeps the low 8 bits of `e`, which is `e mod 256`. So the two directions are
written in different languages: `be` is arithmetic, `spec_encode` is bit operations.
`by (bit_vector)` is the bridge.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M241` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, tree `A =~= B` then `datatype is opaque here`, no `✘` line | two sequences were compared element by element and some element differs or is not known; the tree cannot split a sequence | compare your bytes with the spec's, one by one: their order, the side byte, each shift amount (R1, W1), or a lemma call that is missing (W3) |
| postcondition not satisfied, `✘ spec_decode(spec_encode(old(m))).0.shares =~= old(m).shares` | the variant and the other fields are proved; this field's `be(..)` was not connected to the number | the field's `=~=` on its subrange (R2), fuel for `be` (R3), the bit_vector fact (R4) |
| postcondition not satisfied on `be(..) == x`, and the tree is that clause alone | `be` did not unfold to the 4 bytes, or the bytes were not tied to `x` | `reveal_with_fuel(be, 5)` (R3) and the bit_vector assert (R4) |
| bitvector assertion not satisfied | `F` does not follow from the `requires` of the `by (bit_vector)` alone (or it is false at that width) | put the fact `F` needs into its `requires` (R5) |
| requires not satisfied, pointing at the `requires` of a `by (bit_vector)` | the fact you hand to the bit-vector solver is not known at that point | the step that makes it known, usually the fuel (R3) |
| unsupported for bit-vector: expression conversion UnaryOpr(Field … / Call(Fun(… "Seq" :: "index" … | `by (bit_vector)` reads only plain integer variables, not a field `r.level` or an element `t[0]` | name it first: `let x = r.level;`, `let (b0, b1) = (t[0], t[1]);` (W2, W3) |
| note: recommendation not met: value may be out of range of the target type | information about an `as u8`/`as u32` cast (exec or spec code), shown next to a real error; not an error itself, and the cast it points at is usually correct | nothing; fix the error it accompanies, and do not add the `#[verifier::truncate]` it suggests |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `A =~= B` is an equality that the verifier checks extensionally: for sequences, the
same length and the same element at every index. In the trees `old(x)` is the parameter `x` as
passed. For a `&mut` parameter,
`mut_ref_current(old(out))` is `old(out)` and `mut_ref_future(old(out))` is `final(out)`;
`.view()` is `@` and `.add(t)` is `+ t`. `clip(u8, e)` is `e as u8`, and `x >> 8` is printed without
its suffix. The equality of two `Option`s prints as `=~=`: first the variant (`is None`, `is Some`),
then the payload `.0` field by field (`.0.price`).

---

## Part 1 · `encode_add_order`

Statement: append the 14 bytes `spec_encode(*m)` to `out`, keeping what `out` held before:
`final(out)@ == old(out)@ + spec_encode(*m)`.

### Appending bytes

**R1 · `out.push(b)` on a `&mut Vec<u8>`** changes the **context**: `out@` becomes the previous
`out@` with `b` appended. In the `ensures`, `old(out)` is `out` as passed and `final(out)` is `out`
at the return (a bare `out` there is rejected). An `ensures` `final(out)@ == old(out)@ + seq![..]`
is compared element by element by itself, so pushing the same bytes, written the same way, in the
same order, proves it. Exec `x >> 8u16` and `x as u8` mean the same as in spec code, so a byte
pushed as `(x >> 8u16) as u8` matches a spec byte written that way. A byte written another way,
such as `(x & 0xffu16) as u8`, is the same number but not a known fact (second probe).
Placeholders: `x: u16`, `out: &mut Vec<u8>`, 2 bytes (14 in the exercise).

| Experiment | Verifier |
|---|---|
| off R1 `out.push(x as u8);` | ✗ postcondition `final(out)@ == old(out)@ + seq![(x >> 8u16) as u8, x as u8]` |
| probe `assert(out@ =~= old(out)@.push((x >> 8u16) as u8).push(x as u8));` | ✓ known |
| probe `assert((x & 0xffu16) as u8 == x as u8);` | ✗ assertion `assert((x & 0xffu16) as u8 == x as u8);` |

### Worked combination

**W1 · R1:** write a `Reading` (a status byte `b'Y'`/`b'N'`, then a big-endian `u16` level) after
the bytes already in `out`. Each push mirrors one byte of `spec_put`; the status byte comes from an
exec `if`.

| Experiment | Verifier |
|---|---|
| off W1 `out.push(if r.ok { b'Y' } else { b'N' });` | ✗ postcondition `final(out)@ == old(out)@ + spec_put(*r)` |

The exercise is W1 with 14 bytes: the type byte, three u32 fields of 4 bytes each, and the side byte
from an exec `match m.side { Side::Buy => b'B', Side::Sell => b'S' }`. A helper that pushes the 4
bytes of one u32 (its `ensures` like R1's, with 4 bytes) keeps it short; it goes below the
function, outside BEGIN/END SPEC.

## Part 2 · `decode_encode`

Statement: `spec_decode(spec_encode(m)) == Some(m)`. The type and side checks and the side field are
proved by themselves. Each u32 field is a goal of its own, such as
`be(spec_encode(m).subrange(1, 5)) as u32 == m.order_ref`.

### Naming the bytes a spec fn reads

**R2 · `assert(t.subrange(a, b) =~= u);`** changes the **context**: `t.subrange(a, b) == u` becomes
known. The verifier knows each element of a subrange (`subrange(a, b)[k] == t[a + k]`, the probe),
and an `==` between sequences written in an `assert` or `ensures` is compared element by element.
But when the subrange is the argument of a spec fn, as in `dec(t.subrange(1, 4))`, the goal is
about `dec`'s value, and nothing makes the verifier compare the elements. `=~=` asks for that
first; afterwards `dec(t.subrange(1, 4))` and `dec(u)` are the same call. Placeholders: the digits
`x y z: u8` after a first byte `9`, the 3-digit `dec` (4 bytes and `be` in the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert(seq![9u8, x, y, z].subrange(1, 4)[0] == x);` | ✓ known |
| off R2 `assert(seq![9u8, x, y, z].subrange(1, 4) =~= seq![x, y, z]);` | ✗ postcondition `dec(seq![9u8, x, y, z].subrange(1, 4)) == dec(seq![x, y, z])` |

### Unfolding the fold to the bytes

**R3 · `reveal_with_fuel(f, k);`** changes the **context**: from this line on, the recursive spec fn
`f` unfolds up to `k` levels instead of 1. `dec` of 3 digits is 3 levels above `dec` of no digits,
and the value of that last one (0) is one more unfolding: fuel 4. With the default fuel the
verifier knows only the first level (the probe). Placeholders: `s: Seq<u8>` of length 3 (`be` of
4 bytes in the exercise, so fuel 5; fuel 4 fails).

| Experiment | Verifier |
|---|---|
| probe `assert(dec(s) == dec(s.drop_last()) * 10 + s[2]);` | ✓ known |
| off R3 `reveal_with_fuel(dec, 4);` | ✗ postcondition `dec(s) == s[0] * 100 + s[1] * 10 + s[2]` |

### Cut bytes rebuild the number

**R4 · `assert(F) by (bit_vector);`** changes the **goal**, then the **context**. `>>` and `as u8`
are bit operations: the solver knows no arithmetic fact about them, not even `x as u8 == x % 256`
or `x >> 8 == x / 256` (the probes). The bit-vector solver proves `F` about fixed-width integers,
and afterwards `F` is known. Here `F` says the high byte and the low byte of `x`, widened back to
`u16` and weighted 256 and 1, add up to `x`. Placeholders: `x: u16`, 2 bytes (a `u32` and 4
bytes with weights `0x100_0000`, `0x1_0000`, `0x100`, `1` in the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert(x as u8 == x % 256);` | ✗ unknown |
| probe `assert((x >> 8u16) == x / 256);` | ✗ unknown |
| off R4 `assert(x == ((x >> 8u16) as u8) as u16 * 256 + (x as u8) as u16) by (bit_vector);` | ✗ postcondition `((x >> 8u16) as u8) * 256 + (x as u8) == x` |

### Worked combination

**W2 · R4:** reading what `spec_put` wrote gives the `Reading` back. The status byte and `ok` match
by themselves. The level needs R4's fact. `by (bit_vector)` cannot read the field `r.level`, so it is
named `x` first.

| Experiment | Verifier |
|---|---|
| off W2 `assert(x == ((x >> 8u16) as u8) as u16 * 256 + (x as u8) as u16) by (bit_vector);` | ✗ postcondition `spec_reading(spec_put(r)) == Some(r)` · ✘ `spec_reading(spec_put(old(r))).0.level =~= old(r).level` |

The exercise is W2 with a fold in between: `spec_reading` writes its level as `s[1] * 256 + s[2]`
directly, while `spec_decode` writes `be(s.subrange(1, 5))`. So per field, first say which 4 bytes
`be` reads (R2, against a spec helper for the 4 bytes of a u32), then unfold `be` 4 bytes deep (R3),
then R4's fact for 4 bytes. One helper lemma, `be` of the 4 bytes of `x` is `x`, called on the three
fields, holds the R3 and R4 steps once.

## Part 3 · `encode_decode`

Statement: for a 14-byte `s` with `spec_decode(s) == Some(m)`, `spec_encode(m) == s`. The `ensures`
`==` is compared element by element by itself. Bytes 0 and 5 match by themselves. What is left is
the bytes of each field, such as `(m.order_ref >> 24u32) as u8 == s[1]`, where
`m.order_ref == be(s.subrange(1, 5)) as u32`.

### A number built from bytes gives them back

**R5 · `assert(F) by (bit_vector) requires A;`** changes the **goal list**: `A` becomes a goal at
that point, proved from what is known there. Then `F` is proved from `A` alone. The bit-vector
solver sees nothing else: not the function's `requires`, not earlier facts, which is why the probe
without `requires` fails although `x == b0 * 256 + b1` is a `requires` of the function. So the fact
about `x` that `F` needs goes into `A`. Placeholders: `x: u16`, the bytes `b0 b1: u8`
(4 bytes of a `u32` in the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert((x >> 8u16) as u8 == b0) by (bit_vector);` | ✗ assertion `assert((x >> 8u16) as u8 == b0) by (bit_vector);` |
| off R5 `assert((x >> 8u16) as u8 == b0 && x as u8 == b1) by (bit_vector) requires x == b0 as u16 * 256 + b1 as u16;` | ✗ postcondition `(x >> 8u16) as u8 == b0` · ✗ postcondition `x as u8 == b1` · ✘ `clip(u8, old(x) >> 8) == old(b0)` · ✘ `clip(u8, old(x)) == old(b1)` |

### Worked combination

**W3 · R5:** 3 bytes that read as `r` are exactly `spec_put(r)`. From the `requires`,
`r.level == s[1] * 256 + s[2]`. `by (bit_vector)` cannot read `s[k]` either, so the bytes are named
`b0`, `b1` first, together with `x = r.level`.

| Experiment | Verifier |
|---|---|
| off W3 `assert((x >> 8u16) as u8 == b0 && x as u8 == b1) by (bit_vector) requires x == b0 as u16 * 256 + b1 as u16;` | ✗ postcondition `spec_put(r) == s` |

The exercise is W3 with a fold in between: the `requires` of the bit_vector assert,
`x == b0 as u32 * 0x100_0000 + … + b3 as u32`, is known only after `be` of the 4 bytes is unfolded
(R3). One helper lemma for 4 bytes `t`, the 4 bytes of `be(t) as u32` are `t`, called on the three
subranges of `s`, holds it once. Here no `=~=` is needed: the subrange is the lemma's argument, and
its `ensures` is an `==` of sequences that the final `ensures` uses element by element.

## Traps

- **Write each byte exactly as `spec_encode` does.** `(x & 0xff) as u8` is the same number as
  `x as u8`, but only `by (bit_vector)` knows it (R1). Swapping the side bytes, or the order of two
  pushes, gives a sequence equality with no `✘` line: compare byte by byte.
- **`>>` and `as u8` have no arithmetic meaning without `by (bit_vector)`**, not even
  `x as u8 == x % 256` (R4).
- **`by (bit_vector)` sees only its own `requires`** (R5). A fact from fuel or from the function's
  `requires` must be handed over in the assert's `requires`.
- **`by (bit_vector)` reads no field and no sequence element.** `r.level` and `t[0]` give
  "unsupported for bit-vector"; name them with `let` first.
- **`be` unfolds one level by default** (R3): 4 bytes need `reveal_with_fuel(be, 5)`; fuel 4 is one
  short. Fuel revealed inside a `by { }` block ends with it; revealed in one branch of an `if`, it is
  missing on the path through the other.
- **`=~=` is needed where a spec fn reads a subrange** (R2, in `decode_encode`), not where a
  subrange is passed to your own lemma (in `encode_decode`).
- **`final(out)` and `old(out)`:** a bare `out` in an `ensures` is rejected before verification.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append bytes to a `&mut Vec<u8>` | `out.push((x >> 8u16) as u8); out.push(x as u8);` with `ensures final(out)@ == old(out)@ + seq![..]` | R1 |
| a byte from an enum or a bool, in exec code | `out.push(if r.ok { b'Y' } else { b'N' });` (a `match` for an enum) | W1 |
| a spec fn of a subrange equals the spec fn of a known sequence | `assert(t.subrange(a, b) =~= u);` | R2 |
| unfold a recursive spec fn `k - 1` levels deep | `reveal_with_fuel(f, k);` | R3 |
| cut bytes rebuild the number | `assert(x == ((x >> 8u16) as u8) as u16 * 256 + (x as u8) as u16) by (bit_vector);` | R4 |
| a bit_vector fact about a field | `let x = r.level;` then `assert(…x…) by (bit_vector);` | W2 |
| a number built from bytes gives them back | `assert((x >> 8u16) as u8 == b0 && x as u8 == b1) by (bit_vector) requires x == b0 as u16 * 256 + b1 as u16;` | R5 |
| a bit_vector fact about sequence elements | `let (b0, b1, x) = (s[1], s[2], r.level);` then the R5 assert | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
