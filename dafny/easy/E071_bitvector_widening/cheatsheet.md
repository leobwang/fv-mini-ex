# E071 · Two bytes into a halfword: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, out-parameters, functions with an
`ensures`, `assert`. **New here:** bit-vector types `bv8`/`bv16`, conversions with `as` (wider,
narrower, to `int`), and the operators `<<`, `>>`, `|`, `&`, `^`, `!`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E071` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value computed does not have the number the `ensures` asks for; with bit-vectors, often bits lost to wrapping | widen with `as bv16` before shifting (R1) |
| shift amount must not exceed the width of the result (16) | the right operand of `<<` may be larger than 16; usually a missing parenthesis, so `x << 8 \| y` shifts by `8 \| y` | `(x << 8) \| y` (R2) |
| when converting shift amount to a bit vector, the value to be converted might not fit in bv5 | the same missing parenthesis: a bv16 shift amount is converted to 5 bits, and `8 \| y` may not fit | `(x << 8) \| y` (R2) |
| value to be converted might not fit in bv8 | a narrowing `as bv8` on a value that may be 256 or more | shift or mask first, `(w >> 8) as bv8`, `(w & 0xFF) as bv8` (W1) |
| Function body type mismatch (expected bv16, got bv8) | a resolution error: the body computes a `bv8`, the function returns a `bv16`; Dafny never converts between widths by itself | `as bv16` on each byte (R1) |
| first argument to \| must be of a bitvector type (instead got int) | a resolution error: both operands are untyped literals, so they are `int`s | give one operand a bit-vector type |
| Ambiguous use of &, \|, ^. Use parentheses to disambiguate. | a parse error: `\|`, `&` and `^` have one precedence level and may not be mixed without parentheses | `(x \| y) & 1` or `x \| (y & 1)` |
| Verification out of resource | the proof is too expensive; converting an `int` expression with `*` to a bit-vector is one such case | compute in bit-vectors with `<<` and `\|` |

Resolution errors stop the whole file before anything is verified, so none of them is a probe in
`guide.dfy`; neither are the two shift-amount errors and the narrowing error, whose messages are
none of the kinds the probe rows use.

---

## Part 1 · `Widen`

Statement: `Widen(hi, lo)` is the 16-bit value whose high byte (bits 8 to 15) is `hi` and whose low
byte (bits 0 to 7) is `lo`; as a number it is `256 * hi + lo`. The frozen `High(w)` reads the high
byte back with `>>`, and the frozen test lemma `RoundTrip` checks `High(Widen(hi, lo)) == hi`.

### Bit-vector types and widening

**R1 · `bv8`, `bv16`, `as`, `<<`** A `bvN` value is `N` bits, unsigned, `0` to `2^N - 1`. Its
arithmetic and shifts **wrap**: they keep only the low `N` bits. `x as bv16` for `x: bv8` widens: the
value is kept and the 8 new high bits are zero. `x as int` is the value as an ordinary number; a spec
uses it to say what a bit pattern means. `r << k` moves every bit `k` places up, and changes the
**context**: afterwards the verifier knows the new bits exactly (it reasons about bit-vectors bit by
bit). So widen first, then shift: in `bv8`, `x << 4` loses the top four bits of `x`. `as` binds
tighter than `<<`, so `x as bv16 << 4` is `(x as bv16) << 4`. Placeholders: `x: bv8`, the result
`r: bv16`, `ensures r as int == 16 * (x as int)`.

| Experiment | Verifier |
|---|---|
| probe `assert (x << 4) as int == 16 * (x as int);` | ✗ unknown |
| probe `assert r as int == x as int;` | ✓ known |
| off R1 `r := r << 4;` | ✗ postcondition `ensures r as int == 16 * (x as int)` |
| probe `assert r < 0x1000;` | ✓ known |

The first probe is the wrap: for `x = 0x20` (32), `x << 4` in `bv8` is `0`. After widening the
value is unchanged (second probe), and after the shift it is below `0x1000` (4096), so it fits in
12 bits.

### Bitwise operators

**R2 · `|`, `&`, `^`, `!`, `>>`** `a | b` sets every bit that is set in `a` or in `b`; `a & b` keeps
the bits set in both; `a ^ b` the bits set in exactly one; `!a` flips every bit. `w >> k` moves every
bit `k` places down, and the low `k` bits fall off. When `a` and `b` have no set bit in common,
`a | b == a + b`: that is how two fields are put side by side. Each changes the **context** like an
assignment: the verifier knows the result bit by bit. **Precedence:** the bitwise operators `|`,
`&`, `^` bind tighter than `*`, `+` and the shifts, so write `(a << 8) | b`. Placeholders:
`x: bv8` with `requires x < 16` (only the low four bits may be set), `r: bv8`,
`ensures r as int == x as int + 128`.

| Experiment | Verifier |
|---|---|
| off R2 `r := r \| 0x80;` | ✗ postcondition `ensures r as int == x as int + 128` |
| probe `assert r >> 7 == 1;` | ✓ known |
| probe `assert r & 0x0F == x;` | ✓ known |
| probe `assert (x \| 1) as int == x as int + 1;` | ✗ unknown |
| probe `assert !x == x ^ 0xFF;` | ✓ known |

`0x80` is bit 7 and `x < 16` uses only bits 0 to 3, so `|` adds 128. `x | 1` adds 1 only when bit 0
of `x` is clear, so the fourth probe is unknown (for `x = 1`, `x | 1 == 1`). Flipping all 8 bits is
the same as xor with `0xFF`.

### Worked combinations

**W1 · R1 + R2, the other way round:** split a halfword `w: bv16` into its bytes `hi, lo: bv8` with
`256 * hi + lo == w`. `w >> 8` brings the high byte down; `w & 0xFF` keeps the low byte. Converting to
the narrower `bv8` with `as` is allowed only where the verifier shows the value is below 256
(otherwise "value to be converted might not fit in bv8"); after the shift or the mask it can.

| Experiment | Verifier |
|---|---|
| probe `assert w >> 8 < 256;` | ✓ known |
| off W1 `hi := (w >> 8) as bv8;` | ✗ postcondition `ensures 256 * (hi as int) + lo as int == w as int` |
| off W1 `lo := (w & 0xFF) as bv8;` | ✗ postcondition `ensures 256 * (hi as int) + lo as int == w as int` |

The exercise is W1 backwards: widen each byte to 16 bits (R1), shift `hi` into the high byte (R1),
and put the two side by side with `|` (R2). `High` in the spec is W1's first step.

## Traps

- **Widen before you shift.** `(hi << 8) as bv16` is `0`: the shift happens in `bv8` and wraps.
  Only the postcondition error appears; nothing says "overflow", because bit-vector shifts wrap by
  definition.
- **`|` binds tighter than `<<`** (and than `+` and `*`). `(hi as bv16) << 8 | lo as bv16` means
  `(hi as bv16) << (8 | lo as bv16)`: the two shift-amount errors of *Reading the verifier output*
  plus the postcondition error. Parenthesize every shift that is an operand of `|`, `&` or `^`.
  Mixing `|`, `&` and `^` without parentheses (`x | y & 1`) is a parse error, "Ambiguous use of
  &, |, ^. Use parentheses to disambiguate."
- **No implicit conversion between widths.** `hi << 8 | lo` in a function returning `bv16` is a
  resolution error ("expected bv16, got bv8"), so the stub's placeholder is the literal `0`, which
  takes the type `bv16`.
- **The checker cannot force the bit operations.** `(hi as bv16) * 256 + (lo as bv16)` also verifies,
  and so does `+` in place of `|`: on disjoint bits they agree. The exercise asks for `<<` and `|`
  because the topics (bit fields, packet headers, flags) write them everywhere; the guide's probes and
  H3 show them. The `int` route, `(256 * (hi as int) + lo as int) as bv16`, runs out of resources.
- **`RoundTrip` verifies even with the stub.** Dafny checks each declaration on its own and assumes
  Widen's `ensures` there, so only `Widen` reports the error. RoundTrip is a test of the frozen
  spec, not a hole: leave its body empty.
- **Narrowing needs a proof.** `w as bv8` for `w: bv16` fails ("might not fit in bv8") unless the
  verifier knows `w < 256`; shift or mask first (W1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an 8-bit / 16-bit unsigned value | `x: bv8`, `w: bv16` (wraps modulo `2^8`, `2^16`) | R1 |
| its value as a number | `x as int` | R1 |
| a wider bit-vector, same value | `x as bv16` | R1 |
| a narrower bit-vector (value must fit) | `(w >> 8) as bv8`, `(w & 0xFF) as bv8` | W1 |
| move bits up / down | `r << k`, `w >> k` (bits shifted out are lost) | R1, R2 |
| or / and / xor / not | `a \| b`, `a & b`, `a ^ b`, `!a` | R2 |
| two fields side by side | `(a << 8) \| b` with `b < 256` (disjoint bits: `\|` is `+`) | R2 |
| hex literal | `0x80`, `0xFF` (takes the bit-vector type of its context) | R2 |
| precedence | `as` > `\| & ^` > `* /` > `+ -` > `<< >>`: parenthesize shifts; never mix `\|`, `&`, `^` unparenthesized | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
