# M128 · Base64 group codec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there; R1 also has a helper (`hex_value`) whose own lines are its steps. Toggle a step,
save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, calling a helper `fn`, `spec fn`,
`u8`/`u32`, `Option`, spec arithmetic on `int`. From E109: a narrowing cast `e as u8` (two casts
of equal values are equal), `assert(x >> 6 == x / 64) by (bit_vector);`, and code that mirrors an
`if / else if` spec (which is also why an exec encoder would be easy tier, and is not asked). From
M121: `requires` on a `bit_vector` assert (the bit-vector solver sees only its own `requires`).
**New here:** an `Option` helper with an exact `None` clause and `?` in the caller, packing fields
with `<<` and `|`, the bound that a cast of a masked value needs, and proving
`spec(decode(x)) == x` by stating the spec's arithmetic on the decoded values.

**Symbols.** Base64 (RFC 4648 §4) cuts 3 bytes into 4 **sextets** (6-bit numbers, 0–63) and writes
each as one character of a 64-letter alphabet. `n = b0 * 65536 + b1 * 256 + b2` is the 24-bit
number of the group (bit 0 = least significant); the sextets, most significant first, are
`n / 262144` (bits 18–23), `(n / 4096) % 64`, `(n / 64) % 64`, `n % 64`. `b64_char(v)` is the
character of sextet `v`, `is_b64(c)` says `c` is one of the 64 characters, and `enc_group` is the
whole group. `<<`, `>>` are shifts; `&`, `|` are bitwise and, or; `x & 63` keeps the low 6 bits.
The guide uses Base16 (`hex_char`, `is_hex`, `hex_pair`: two hex digits per byte, RFC 4648 §8)
and `rgb555` (a 15-bit pixel in two bytes, three 5-bit fields).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M128` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `enc_group(t.0, t.1, t.2).0 =~= old(c0) ✘` … in the tree | a tuple `==` is checked component by component; the ✘ ones are not known | the bridge the component needs: the helper's `ensures` (R1) or the `bit_vector` assert (R2, W1) |
| postcondition not satisfied on `r is None <==> …`, pointing at a `let v = f(c)?;` line | at that `?` exit the function returns `None`, and the `None` clause does not follow there | the helper's `ensures` must say exactly when it is `None` (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the formula from the assert's own `requires`: a `let` definition or a field bound is missing | add the missing `requires` line (R2, W1) |
| requires not satisfied (on a line of a `bit_vector` assert's `requires`) | that hypothesis is not known where the assert stands | supply it first, e.g. from a helper's `ensures` (`v < 64`) |
| possible arithmetic underflow/overflow | an exec `+`/`-` on `u8` may leave 0..255 | guard it: in `char_sextet` each `c - 0x41` sits inside its range test |
| assertion failed (a probe `assert(F);`) | `F` is not known at that point | the step the entry teaches |
| note: recommendation not met: value may be out of range of the target type | information about an `as u8` cast, not an error; only the `verification results:: N verified, M errors` line counts | nothing, or a bound (R3) when the value matters |

In the trees Verus writes a parameter `c0` as `old(c0)`, and compares tuples with `=~=`.

---

## Part 1 · `decode_group`

Statement: for ANY four bytes, return `Some((b0, b1, b2))` whose `enc_group` is exactly those four
bytes, or `None` exactly when one of them is not a Base64 character. The `None` clause rules out a
decoder that rejects everything; the `Some` clause rules out a wrong triple. Every four alphabet
characters are the image of exactly one triple, so the answer is unique.

### Exact rejection

**R1 · an `Option` helper and `?`** change the **context** and the **goal list**. The helper's
`ensures` is all the caller knows about its result: the verifier does not look into the body. It
has two kinds of clause: `r matches Some(v) ==> P(v)` says what a `Some` carries, and
`r is None <==> !Q(c)` says exactly when it is `None`. In the caller, `let v = f(c)?;` is a return
point: on `None` the caller returns `None` at once, and its own `ensures` is a goal there. After the
line, the helper returned `Some`, so `Q(c)` and `P(v)` are known. The `None` exits use the `==>`
half of the `<==>`; the final `Some` uses the `<==` half. Placeholders: `hex_value(c: u8) -> (r:
Option<u8>)`, called by `r1_two_digits(c0, c1)` and by W2.

| Experiment | Verifier |
|---|---|
| off R1 `r matches Some(v) ==> hex_char(v) == c,` | ✗ postcondition `r matches Some(t) ==> hex_char(t.0) == c0 && hex_char(t.1) == c1,` · ✗ postcondition `r matches Some(b) ==> hex_pair(b) == (c0, c1),` · ✘ `hex_char(t.0) == old(c0)` · ✘ `hex_pair(b).0 =~= old(c0)` |
| off R1 `r is None <==> !is_hex(c),` | ✗ postcondition `r is None <==> !(is_hex(c0) && is_hex(c1)),` · ✘ `r is None == !(is_hex(old(c0)) && is_hex(old(c1)))` |
| probe `assert(is_hex(c0));` | ✗ unknown |
| probe `assert(is_hex(c0) && v0 < 16);` | ✓ known |

Each `off` row breaks both callers, `r1_two_digits` and W2: a helper's `ensures` is all either of
them knows, however simple its code. The `<==>` row fails at the `?` exits, where the callers
return `None`. The two probes stand before and after the first `?` line: `is_hex(c0)` is unknown
before it and known after it.

### Packing fields into one word

**R2 · packing with `<<` and `|`** changes the **goal**: `(a << 4) | b` equals `a * 16 + b` only when
the bits of `b` stay below bit 4, that is `b < 16`. The ordinary solver knows nothing about `<<`
or `|`; one `bit_vector` assert proves the sum form, from the definition of `w` and the bound on
the **lower** field (M121's rule: it sees nothing else). Placeholders: `a b: u8`, `w: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(w == a * 16 + b);` | ✗ unknown |
| off R2 `w == ((a as u32) << 4) \| (b as u32),` | ✗ assertion `assert(w == a * 16 + b) by (bit_vector)` |
| off R2 `b < 16,` | ✗ assertion `assert(w == a * 16 + b) by (bit_vector)` |

The top field needs no bound when the word is wide enough: a `u8` shifted by 4 (or by 18 in the
exercise) still fits in a `u32`. That is why `decode_group`'s assert has no `v0 < 64` line.

### Casting a masked value

**R3 · a narrowing cast `x as u8` of a masked value** changes the **context** only when `x < 256` is
known; then `x as u8 == x`. The ordinary solver does not know that `w & 0xFF < 256` (`&` means
nothing to it), so the cast's value is unknown until one `bit_vector` assert supplies the bound.
Placeholders: `w: u32`, `b = (w & 0xFF) as u8`, and the goal `b as u32 == w & 0xFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(w & 0xFF < 256);` | ✗ unknown |
| off R3 `assert(w & 0xFF < 256) by (bit_vector);` | ✗ postcondition `b as u32 == w & 0xFF,` |

E109 needed no such bound, because there both sides were casts of equal values. Here, and in the
exercise, the goal does arithmetic on the cast byte: `enc_group` recomputes `b0 * 65536 + b1 * 256
+ b2` from the decoded bytes, so each byte must be known to keep its value.

### Worked combinations

**W1 · R2 + R3:** pack three 5-bit fields `r g b < 32` into `w = (r << 10) | (g << 5) | b` and return
the two bytes `w >> 8` and `w & 0xFF`, with `rgb555(hi, lo) == (r, g, b)`. The postcondition
recomputes `w` from the **bytes** and cuts it with `/` and `%`, so the one `bit_vector` assert states
exactly that, on the code's values: the masked low byte is below 256 (R3), the bytes repack to `w`,
and `w`'s `/` and `%` fields are `r`, `g`, `b`. Its `requires`: the definition of `w` (R2) and a
bound on each **lower** field (`g`, `b`), so that it does not spill into the field above. The green
field straddles the two bytes, as Base64's middle sextets do.

| Experiment | Verifier |
|---|---|
| off W1 `w == ((r as u32) << 10) \| ((g as u32) << 5) \| (b as u32),` | ✗ assertion `assert(w & 0xFF < 256 && (w >> 8) * 256 + (w & 0xFF) == w` |
| off W1 `g < 32,` | ✗ assertion `assert(w & 0xFF < 256 && (w >> 8) * 256 + (w & 0xFF) == w` |
| off W1 `b < 32,` | ✗ assertion `assert(w & 0xFF < 256 && (w >> 8) * 256 + (w & 0xFF) == w` |

Two things need no line. The top field `r` is a `u8` shifted by 10, which fits in a `u32` (R2). The
high byte `w >> 8` needs no bound inside the assert: outside it, the ordinary solver gets
`w >> 8 < 256` from the repack line, `w / 1024 == r` and the function's `requires r < 32`. The
exercise has the same shape: no `v0 < 64` line, no bound on `n >> 16`, and the helper's
`v0 < 64` does the rest.

**W2 · R1 + R2 + W1:** decode two hex characters into one byte. Two `?` lines check the characters
(R1), the digits are packed as `b = (v0 << 4) | v1` (R2), and one `bit_vector` assert says that `b`,
cut the way `hex_pair` cuts it (`b / 16`, `b % 16`), gives the digits back (W1). This is
`decode_group` in miniature: one byte instead of three, 4-bit digits instead of 6-bit sextets.

| Experiment | Verifier |
|---|---|
| off W2 `b == (v0 << 4) \| v1,` | ✗ assertion `assert(b / 16 == v0 && b % 16 == v1) by (bit_vector)` |
| off W2 `v0 < 16,` | ✗ assertion `assert(b / 16 == v0 && b % 16 == v1) by (bit_vector)` |
| off W2 `v1 < 16,` | ✗ assertion `assert(b / 16 == v0 && b % 16 == v1) by (bit_vector)` |

`v0 < 16` is needed here, unlike `v0 < 64` in the exercise, because `b` is a `u8`: `v0 << 4` drops
bits for `v0 >= 16`, while `v0 << 18` in a `u32` drops none. The bounds come from `hex_value`'s
`ensures` (`r matches Some(v) ==> v < 16`); without that clause the assert's `requires` lines fail
with "requires not satisfied". In the exercise the three lower sextet bounds `v1`, `v2`, `v3 < 64`
are needed, each keeping its sextet out of its neighbour's bits.

## Traps

- **State the spec's direction, not the decoder's.** The goal `enc_group(t.0, t.1, t.2) == (c0, …)`
  recomputes `n` from the decoded bytes and cuts it with `/` and `%`. The `bit_vector` assert must
  say that the bytes repack to `n` and that `n`'s `/` and `%` sextets are `v0 … v3`. Without it the
  postcondition fails (a transliteration with `/` and `%` and no assert runs out of resources).
- **A cast of a masked value has an unknown value** until its bound is known (R3):
  `((n >> 8) & 0xFF) as u8` needs `(n >> 8) & 0xFF < 256` inside the assert. The top byte
  `n >> 16` needs no bound of its own: the ordinary solver gets it from the repack line,
  `n / 262144 == v0` and the helper's `v0 < 64` (W1).
- **A helper's `ensures` is all the caller knows** (R1). `char_sextet` must state `v < 64` on
  `Some` (the assert's `requires` need it), `b64_char(v) == c`, and `r is None <==> !is_b64(c)` in
  both directions.
- **The bit-vector solver sees only its own `requires`** (M121): restate the `let` of `n` and the
  three lower sextet bounds, even though the helper's `ensures` already gives them.
- **No padding and no buffers here.** `=` padding, canonical pad bits and whole-buffer length are
  the hard problem's (Base64 with padding).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an inverse map with exact rejection | `-> (r: Option<u8>) ensures r matches Some(v) ==> v < K && spec_char(v) == c, r is None <==> !in_alphabet(c),` | R1 |
| stop at the first bad input | `let v = f(c)?;` (returns `None`; the caller's `ensures` must hold there) | R1 |
| several fields in one word | `((a as u32) << 12) \| ((b as u32) << 6) \| (c as u32)`, each lower field bounded | R2 |
| the sum form of a packed word | `assert(w == a * 4096 + b * 64 + c) by (bit_vector) requires w == …, b < 64, c < 64, ;` | R2 |
| a field back out | `(w >> k) & mask`, equated with `(w / 2^k) % 2^width` by `bit_vector` | E109 |
| a cast byte that keeps its value | prove `(w >> 8) & 0xFF < 256` inside the `bit_vector` assert | R3 |
| `spec(decode(x)) == x` | one `bit_vector` assert of the spec's arithmetic on the decoded values | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
