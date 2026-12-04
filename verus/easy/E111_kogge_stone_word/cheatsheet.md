# E111 · 32-bit Kogge-Stone in one bit_vector call: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, `u16`/`u32`, arithmetic
in spec code on `int`, and E029 (`assert(F) by (bit_vector);` hands one fact to the bit-vector
solver). **New here:** a circuit as a `proof fn` whose parameters are its wires and whose
`requires` are the wire equations; `assert(F) by (bit_vector) requires A;` with every wire in `A`;
`wrap(x)`, the topic's meaning of a 32-bit result.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E111` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | nothing proved the ensures: no bit_vector assert, or one whose fact is not the ensures in the same terms | one `by (bit_vector)` assert whose fact is the ensures, written with `wrap` (R2) |
| assertion failed | a plain `assert` about `&`, `\|`, `^`, `<<` went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` (E029) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a wire equation is missing (or mistyped), or there is no `requires` at all | restate every wire the fact depends on, back to `a` and `b` (R1) |
| requires not satisfied (pointing at one equation in the assert's `requires`) | that equation is not what the fn's `requires` say: usually a typo while copying a wire | copy the wire again from the fn's `requires` (R1) |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, and `x << 1u32` is printed
`x << 1`.

---

## Part 1 · `ks32`

Statement: the 32-bit Kogge-Stone network adds. `g0 = a & b` (bit `i` generates a carry: both
bits are 1) and `p0 = a ^ b` (bit `i` propagates a carry: exactly one is 1). Level `k` (shift
`2^k` = 1, 2, 4, 8, 16) merges each bit's group with the group `2^k` bits below:
`g(k+1) = gk | (pk & (gk << 2^k))` (the upper group generates, or propagates what the lower one
generates) and `p(k+1) = pk & (pk << 2^k)` (both propagate). After 5 levels bit `i` of `g5` is the
carry out of bit `i`, so the sum word is `p0 ^ (g5 << 1)`. The theorem: it equals `wrap(a + b)`,
where `wrap(x) = (x % 2^32) as u32` is the low 32 bits of the integer `x`.

### The bit-vector solver with wire hypotheses

**R1 · `assert(F) by (bit_vector) requires A;`** changes the **goal list**, then the **goal**. Each
wire equation in `A` is first a goal at that point, proved by the ordinary solver from what is
known there (the fn's `requires`). Then the bit-vector solver proves `F` from `A` **alone**. The
fn's own `requires` never reach it, so every wire `F` depends on, back to the inputs `a` and `b`,
must be restated in `A`. A `let` name is no different: its definition must be in `A` too.
Placeholders: `a b: u16`, the generate word `g == a & b`, the propagate word `p == a ^ b`, and the
fact `g & p == 0` (no bit both generates and propagates).

| Experiment | Verifier |
|---|---|
| probe `assert(g & p == 0);` | ✗ unknown |
| probe `assert(g & p == 0) by (bit_vector);` | ✗ unknown |
| probe `assert(g & p == 0) by (bit_vector) requires g == a & b;` | ✗ unknown |
| probe `assert(g & p == 0) by (bit_vector) requires g == a & b, p == a \| b;` | ✗ unknown |
| probe `let q = a ^ b; assert(g & q == 0) by (bit_vector) requires g == a & b;` | ✗ unknown |
| off R1 `assert(g & p == 0) by (bit_vector) requires g == a & b, p == a ^ b;` | ✗ postcondition `g & p == 0,` |

The first probe goes to the ordinary solver ("assertion failed"). The second has no hypotheses and
the third lacks `p`'s equation: both are "bitvector assertion not satisfied", although the fn's
`requires` say exactly what `p` is. The fourth has a typo (`|` for `^`): Verus reports "requires not
satisfied" on `p == a | b`, since the fn's `requires` say otherwise, and the fact fails too. The
fifth shows that a `let` name is as opaque as a parameter: `q`'s definition is one line above, but
without `q == a ^ b` in the `requires` the fact is "not satisfied".

### Stating a 32-bit result

**R2 · `wrap16(e)` inside a bit_vector fact** changes the **goal**: the bit-vector solver unfolds the
spec fn and checks the fact with `e % 2^16`, so the fact is stated in the same terms as an ensures
that uses `wrap16`. `(e) as u16` means the same to the bit-vector solver, but outside it the
ordinary solver knows the value of `as u16` only when `e` fits in a `u16`, so it cannot show that
it equals `wrap16(e)`. The exercise's `wrap` is the same function at 32 bits. Placeholders:
`x: u16`, the fact `x << 1u16 == wrap16(2 * x)` (shifting left by one doubles, modulo `2^16`).

| Experiment | Verifier |
|---|---|
| probe `assert(x << 1u16 == (2 * x) as u16) by (bit_vector);` | ✓ known |
| off R2 `assert(x << 1u16 == wrap16(2 * x)) by (bit_vector);` | ✗ postcondition `x << 1u16 == wrap16(2 * x),` |
| probe `assert(wrap16(2 * x) == (2 * x) as u16);` | ✗ unknown |

The first probe is the same fact with `as u16`: the bit-vector solver proves it, but it does not
prove the ensures (comment out the step with the probe uncommented, and the postcondition still
fails). The last probe is the reason: outside bit_vector the two forms are not known to be equal.

### Worked combinations

**W1 · R1 + R2:** two rounds of carry-save addition on `u16`. A round replaces `(a, b)` by the
carry-less sum `s = a ^ b` and the carries `c = (a & b) << 1`; the 16-bit total stays the same,
since the carry out of bit 15 is lost on both sides. One bit_vector assert proves the two-round
network: its `requires` list all four wires, and its fact is stated with `wrap16`.

| Experiment | Verifier |
|---|---|
| probe `assert(wrap16(s2 + c2) == wrap16(a + b)) by (bit_vector) requires s2 == s1 ^ c1, c2 == (s1 & c1) << 1u16;` | ✗ unknown |
| off W1 `assert(wrap16(s2 + c2) == wrap16(a + b)) by (bit_vector) requires s1 == a ^ b, c1 == (a & b) << 1u16, s2 == s1 ^ c1, c2 == (s1 & c1) << 1u16;` | ✗ postcondition `wrap16(s2 + c2) == wrap16(a + b),` |

The probe lists only the last round's wires: "bitvector assertion not satisfied", since then `s1`
and `c1` are arbitrary words. The wires must reach back to the inputs.

The exercise is W1 at 32 bits with 11 wires instead of 4: one assert, the ensures as its fact, and
every wire equation of `ks32` in its `requires`.

## Traps

- **The fn's `requires` do not reach the bit-vector solver** (R1). Copy all 11 wire equations
  into the assert's `requires`; leaving one out (even `p4`) gives "bitvector assertion not
  satisfied".
- **A typo in a copied wire** gives "requires not satisfied" on that equation (R1, fourth probe):
  read the error's line, not just the bit-vector failure next to it.
- **`let` names are opaque inside bit_vector** (R1, last probe). Naming the sum word with
  `let s = p0 ^ (g5 << 1u32);` does not help unless `s == p0 ^ (g5 << 1u32)` is in the
  `requires` too; writing the expression in the fact is simpler.
- **`(a + b) as u32` is not `wrap(a + b)` to the ordinary solver** (R2). The bit-vector assert
  verifies with either, but only the `wrap` form proves the ensures.
- **Shift amounts carry their type:** `g0 << 1u32` on a `u32`. In spec code `a + b` is an `int`,
  so `wrap(a + b)` sees the full sum, up to `2^33 - 2`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `&`, `\|`, `^`, `<<` of wires | `assert(F) by (bit_vector) requires w1 == …, w2 == …;` | R1 |
| which wires to list | every wire `F` mentions, and every wire those depend on, back to the inputs | R1, W1 |
| a 32-bit result as an integer fact | `wrap(e)` = `(e % 0x1_0000_0000) as u32`, the low 32 bits of `e` | R2 |
| a bit_vector fact that proves the ensures | state it with the ensures' own terms (`wrap`, not `as u32`) | R2 |
| a whole circuit in one call | one assert, the ensures as its fact, all wire equations as `requires` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
