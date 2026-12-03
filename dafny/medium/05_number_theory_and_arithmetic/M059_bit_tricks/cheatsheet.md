# M059 · Bit tricks: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, functions, `requires`/`ensures`, `assert`, booleans.
**New here:** the type `bv8` (8-bit vectors) and its wrapping arithmetic, two's-complement
negation, the bit operators `&`, `|`, `^`, `!`, and set literals such as `{1, 2, 4, 8}`.

A `bv8` is a byte, written in binary as bits b7 … b0 (b0 is the lowest, worth 1). "The lowest set
bit" of `x` is the lowest position holding a 1 (for `0x68`, binary 0110 1000, it is the bit worth
8). Dafny has **no binary literals**: a binary form such as 0110 1000 in this text is notation
only; in code write hex (`0x68`) or decimal. On a `bv8`, `!x` is the **bitwise complement** (every
bit flipped), not boolean "not". `<`, `<=`, `>`, `>=` on `bv8` compare the bytes as **unsigned**
numbers 0 … 255. Dafny proves `bv8` facts by **bit-blasting**: it reasons about the 8 bits one by
one. So a true `bv8` fact needs no proof steps; the work is finding the right expression.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M059` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | for some byte `x`, the body's value does not satisfy that `ensures`; with `bv8` this is a real counterexample, not a missing hint | try the expression on a few bytes by hand (0, 1, 0xFF, a power of two, `0x68`) and fix it |
| assertion might not hold | the asserted fact is false for some byte | the same: look for the byte where it fails (often 0 or 0xFF, where arithmetic wraps) |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized | the method never assigns its result | assign `r` |

---

## Part 1 · `IsPowerOfTwo`

Statement: return `true` exactly when `x` is one of the eight powers of two 1, 2, 4, …, 128.

**R1 · `x in {1, 2, 4, 8}`** (a set literal) changes the **context** when it is a `requires`: the
verifier reads it as the disjunction `x == 1 || x == 2 || x == 4 || x == 8`, "x has exactly one
set bit, among b0 … b3". For such a single bit `x`, `x - 1` is the mask of all the bits *below* it
(`8 - 1 == 7`, binary 0111); the exercise's last `LowestSetBit` ensures reads that way. Placeholder:
`x: bv8`.

| Experiment | Verifier |
|---|---|
| off R1 `requires x in {1, 2, 4, 8}` | ✗ postcondition `ensures x != 0` · ✗ postcondition `ensures x & 0xF0 == 0` |
| probe `assert x == 1 \|\| x == 2 \|\| x == 4 \|\| x == 8;` | ✓ known |
| probe `assert x < 8;` | ✗ unknown |
| probe `assert x - 1 == 0 \|\| x - 1 == 1 \|\| x - 1 == 3 \|\| x - 1 == 7;` | ✓ known |

**R2 · `bv8` arithmetic wraps modulo 256.** `(0 as bv8) - 1 == 0xFF` and `0xFF + 1 == 0`.
Negation is two's complement: `-x == !x + 1` (`!x` flips every bit). Subtracting 1 flips the
lowest set bit and every 0 below it (`0x68 - 1 == 0x67`: binary 0110 1000 becomes 0110 0111);
adding 1 flips the lowest *clear* bit and every 1
below it. A `requires` that rules out the wrapping value changes the **context**: `x - 1 < x`
(an unsigned comparison) holds for every byte except 0. Placeholder: `x: bv8`.

| Experiment | Verifier |
|---|---|
| off R2 `requires x != 0` | ✗ postcondition `ensures x - 1 < x` |
| probe `assert (0 as bv8) - 1 == 0xFF;` | ✓ known |
| probe `assert -x == !x + 1;` | ✓ known |
| probe `assert x + 1 > x;` | ✗ unknown |

**R3 · `x & m`** keeps the bits set in both `x` and `m`: with a mask `m` it is "`x` restricted to
`m`'s bits". So `x & b == b` says every bit of `b` is set in `x`, and `x & m == 0` says `x` and `m`
share no bit. The assignment changes the **context**: afterwards the verifier knows `y`'s high half
is 0, so `y <= 15` (unsigned). `|` is the dual (the bits set in either). Placeholders: `x y: bv8`.

| Experiment | Verifier |
|---|---|
| off R3 `y := y & 0x0F;` | ✗ postcondition `ensures y & 0xF0 == 0` |
| probe `assert y <= 15;` | ✓ known |
| probe `assert y == x;` | ✗ unknown |
| probe `assert x & x - 1 == x - 1;` | ✓ known |

The last probe is about precedence: in Dafny `&`, `|` and `^` bind *tighter* than `+` and `-`
(unlike C), so `x & x - 1` is `(x & x) - 1`, which is just `x - 1`. Comparisons bind looser than
both, so `x & m == 0` is `(x & m) == 0`.

### Worked combination

**W1 · R1 + R2 + R3:** is `x` a run of ones at the bottom (binary 0…01…1, between 1 and 7 ones)?
`x + 1` turns the trailing ones of `x` into zeros and the 0 above them into a 1 (R2), so
`x & (x + 1) == 0` exactly when nothing of `x` is left above its trailing ones (R3). Two bytes pass
that test but are not in the set (R1): `0`, and `0xFF`, where `x + 1` wraps (R2). Each is ruled
out by its own step.

| Experiment | Verifier |
|---|---|
| probe `assert ok <==> x in {0, 1, 3, 7, 15, 31, 63, 127, 255};` | ✓ known |
| off W1 `ok := ok && x != 0;` | ✗ postcondition `ensures ok <==> x in {1, 3, 7, 15, 31, 63, 127}` |
| off W1 `ok := ok && x != 0xFF;` | ✗ postcondition `ensures ok <==> x in {1, 3, 7, 15, 31, 63, 127}` |

`IsPowerOfTwo` is the same shape with `x - 1` (R2): one `&` test, and one byte to rule out.

## Part 2 · `LowestSetBit`

Statement: return the lowest set bit of `x` as a byte with that single bit set (0 for `x == 0`).
The four ensures say: 0 gives 0; otherwise the result `b` is a single bit (R1), it is set in `x`
(R3), and no bit of `x` below it is set (`b - 1` is the mask of those bits, R1).

It uses R2 (two's complement, `-x == !x + 1`) and R3; see their tables in Part 1.

### Worked combination

**W2 · R1 + R2 + R3:** isolate the lowest *clear* bit of `x` (0 when `x == 0xFF`). `x + 1` sets the
lowest 0 of `x` and clears the ones below it, and keeps the bits above it (R2): so it still shares
those high bits with `x`. Masking with `!x` keeps only bits that were 0 in `x`: the new bit alone
(R3). The result is a single bit (R1), clear in `x`, and every bit below it is set in `x`.

| Experiment | Verifier |
|---|---|
| probe `assert x & b == 0;` | ✗ unknown |
| off W2 `b := b & !x;` | ✗ postcondition `ensures x != 0xFF ==> b in {1, 2, 4, 8, 16, 32, 64, 128}` |

The probe sits before the step: `x + 1` alone still shares the high bits with `x`. The exercise
asks for the lowest *set* bit, so the roles of 0s and 1s are swapped; R2's two's-complement probe
is the bridge.

## Part 3 · `ClearLowestSetBit`

Statement: return `x` with its lowest set bit cleared, i.e. `x ^ LowestSetBit(x)`.

**R4 · `x ^ m`** flips exactly the bits set in `m`. When every bit of `m` is set in `x`
(`x & m == m`), flipping them clears them: `x ^ m == x & !m`. The `requires` changes the
**context**; without it, `^` would also *set* the bits of `m` that `x` lacks. Placeholders:
`x m: bv8`.

| Experiment | Verifier |
|---|---|
| off R4 `requires x & m == m` | ✗ postcondition `ensures x ^ m == x & !m` |
| probe `assert x ^ m ^ m == x;` | ✓ known |
| probe `assert x \| m == x;` | ✓ known |

`LowestSetBit(x)` is a bit set in `x` (its third ensures), so the ensures of `ClearLowestSetBit`
asks for `x` without that bit. Write it with operators on `x` alone (R2, R3): Part 1 already
computes it. `LowestSetBit` is on the problem's `BANNED:` line: no code outside the spec regions
may call it (the frozen ensures still uses it).

## Traps

- **Wrapping at 0 and 0xFF.** `x - 1` with `x == 0` is `0xFF`, and `x + 1` with `x == 0xFF` is 0
  (R2). A bit trick that works for every other byte usually fails exactly there: `x & (x - 1) == 0`
  is true for 0, which is not a power of two.
- **A `bv8` failure is a real counterexample.** Bit-blasting decides every `bv8` fact, so "could not
  be proved" means some byte breaks it. Adding `assert`s will not help; change the expression.
- **`int` is not needed.** The spec is pure bit-vector reasoning: every body is one `bv8`
  expression, so there is no reason to convert to `int` (`x as int`).
- **No binary literals.** `0b0110_1000` is a parse error in Dafny; write `0x68`.
- **`!` on a byte is the complement.** `!x` flips all 8 bits (`!0x0F == 0xF0`); it is not boolean
  "not". `x & !m` clears the bits of `m` in `x` (R4).
- **Part 3 shows no error until Part 2 is done.** While `LowestSetBit` is still the stub `0`, that
  body contradicts its own ensures for every `x != 0`, so `ClearLowestSetBit` is checked only at
  `x == 0`: the stub `0` and the body `x` verify. Solve `LowestSetBit` first.
- **Do not copy the ensures.** The body `x ^ LowestSetBit(x)` is `ClearLowestSetBit`'s own
  ensures text, and the verifier accepts it. That is why `LowestSetBit` is banned outside the spec
  regions: `./check` rejects the body with "banned for this problem: LowestSetBit". Write it with
  operators on `x` alone. (`ClearLowestSetBit` itself is not hit: the ban matches whole names.)
- **The same shortcut is open for `IsPowerOfTwo`, and nothing blocks it.** The body
  `r := x in {1, 2, 4, 8, 16, 32, 64, 128};` (its ensures text), the eight equalities
  `x == 1 || … || x == 128`, or a `match` on the eight values all verify, and `./check` passes
  them. They skip the exercise: write the one `&` test of Part 1 (R2, R3), minus the byte where
  `x - 1` wraps.
- **Precedence.** In Dafny `&`, `|`, `^` bind tighter than `+` and `-`: `x & x - 1` is
  `(x & x) - 1` (R3's last probe). Always write `x & (x - 1)`, `x & (x + 1)`. A comparison binds
  looser, so `x & (x - 1) == 0` needs no more parentheses.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "x is a single bit among b0..b3" | `x in {1, 2, 4, 8}` | R1 |
| the mask of the bits below a single bit b | `b - 1` | R1 |
| a byte, and its literals | `x: bv8`, `0x0F`, `0xFF`, `(0 as bv8)` | R2 |
| wrapping subtraction, two's complement | `x - 1`, `-x` (`== !x + 1`) | R2 |
| flip every bit (bitwise complement) | `!x` | R2 |
| compare bytes (unsigned, 0 … 255) | `x - 1 < x`, `y <= 15` | R2, R3 |
| the bits set in both / in either | `x & m`, `x \| m` | R3 |
| "every bit of b is set in x" | `x & b == b` | R3 |
| flip the bits of m; clear them when they are set in x | `x ^ m` (`== x & !m` when `x & m == m`) | R4 |
| test "a run of ones at the bottom" | `x & (x + 1) == 0`, minus 0 and 0xFF | W1 |
| the lowest clear bit | `!x & (x + 1)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
