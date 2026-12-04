# M131 · CRC-32, bit by bit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`,
slices and their view `s@`, `spec fn`, `proof fn`; unfolding a last-element spec fn on a prefix
with `=~=` (M037); `&`, `|`, `^`, `>>` meaning nothing to the ordinary solver outside
`by (bit_vector)` (M121); `let ghost` (M020, M031); a loop inside a loop (M120); `by (compute)`
on a closed term (M123), which proves the given check value. **New here:** an exec `if` that
copies a spec fn's own test, a spec fn that peels its FIRST step, and the remaining-work
invariant that such a spec fn calls for.

**Symbols.** Bit 0 of a word is its least significant bit (the topic-wide numbering). `^` is
bitwise xor, `>>` a right shift. CRC-32/ISO-HDLC is the CRC of zlib, PNG and Ethernet, in its
reflected form: the register `c: u32` takes bits LSB first. `crc_step(c)` is one bit:
`c >> 1`, xor-ed with the polynomial `0xEDB88320` when the bit shifted out (`c & 1`) was 1.
The CRC divides the message, read as a polynomial over GF(2) (the field {0, 1} with xor as
addition), by the degree-32 generator polynomial `x^32 + x^26 + x^23 + … + x + 1`. Its 32 low
coefficients, with bit `i` holding the coefficient of `x^i`, are `0x04C11DB7`; `0xEDB88320` is that
word bit-reversed, because the register consumes bits LSB first ("reflected").
`crc_bits(c, k)` is defined by peeling the first step: `crc_bits(c, 0) = c` and
`crc_bits(c, k) = crc_bits(crc_step(c), k - 1)`. `crc_byte(c, b)` xors the byte `b`
into the low 8 bits, then takes 8 steps. `crc_raw(c, s)` applies `crc_byte` to each byte of `s` in
order (peeling the LAST byte). `crc32(s)` starts from `0xFFFFFFFF` and xors `0xFFFFFFFF` at the
end. The standard check value is `crc32("123456789") == 0xCBF43926`; the bytes `0x31 … 0x39` are
the ASCII digits.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M131` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, after a loop | the invariants at the loop's end do not give the `ensures` | an invariant that carries the answer (R3), or the `=~=` that turns the full prefix into `s@` (W1) |
| invariant not satisfied at end of loop body, on a done-work invariant `c == f(x, k)` | one more step at the END of a front-peeled spec fn is not known (R2) | state the invariant as remaining work (R3) |
| invariant not satisfied at end of loop body, on a remaining-work invariant | the exec step does not compute the spec step's own terms, e.g. a different test (`c % 2 == 1`); or the target is written with the current register, not its value from before the loop | copy the spec fn's test and expressions (R1); name the start value (R4) |
| invariant not satisfied at end of loop body, on the outer invariant | the spec fn on the longer prefix was not unfolded (R5), or the inner loop's invariant does not say what the byte did (R3, R4) | add the missing step |
| invariant not satisfied before loop | the invariant is false at the start: e.g. its target names the register after the byte was xor-ed in, not before | name the value from before the xor (R4) |
| assertion failed, inside a loop, about a value from before it | loop isolation: inside the loop only the invariant is known (R4) | put the fact in the invariant, or use it after the loop |
| warning: unreachable expression | a probe with `return` makes the lines after it dead code; not an error | nothing |

In the trees Verus writes a parameter `x` as `old(x)`.

---

## Part 1 · `crc32_bitwise`

Statement: return `crc32(data@)`, the CRC-32/ISO-HDLC of the bytes of `data`, computed one bit at a
time: an outer loop over the bytes and an inner loop of 8 shift-and-conditional-xor steps. The spec
fixes one value for every input, and the given check value ties the spec to the standard.

### One step: copy the spec's `if`

**R1 · an exec `if` with the spec fn's own test** changes the **context**: in each branch the test
is known, so the spec fn's body reduces to that branch's expression, and the code computes the very
same terms. Nothing about bits needs proving. A test that means the same but is written
differently (`x % 2 == 1`), or a branch-free formula, does need `bit_vector`: the ordinary solver
does not relate `%` to `&`, and knows nothing about `<<` and `|`. Placeholders: `x: u32`, the
rotation `rot(x)`.

| Experiment | Verifier |
|---|---|
| probe `if x % 2 == 1 { return (x >> 1) \| 0x8000_0000; }` | ✗ postcondition `r == rot(x),` |
| probe `return (x >> 1) \| (x << 31);` | ✗ postcondition `r == rot(x),` |

Both probes compute the right value; neither is proved. In the exercise the test is `c & 1 == 1`
and the branches are `(c >> 1) ^ 0xEDB8_8320` and `c >> 1`, exactly as in `crc_step`.

### Which end a spec fn unfolds at

**R2 · a recursive spec fn peeled from the front** changes the **context** wherever it is
mentioned: `rot_n(x, k + 1)` unfolds (fuel 1) to `rot_n(rot(x), k)`, the first step applied
first. It does not give the step applied last, `rot(rot_n(x, k))`: that equation is a lemma by
induction on `k`. Placeholders: `x: u32`, `k: nat`, `rot_n(x, k)` = `k` rotations.

| Experiment | Verifier |
|---|---|
| probe `assert(rot_n(x, k + 1) == rot_n(rot(x), k));` | ✓ known |
| probe `assert(rot_n(x, k + 1) == rot(rot_n(x, k)));` | ✗ unknown |

`crc_bits` has the same shape as `rot_n`: `crc_bits(c, k)` is `crc_bits(crc_step(c), k - 1)`.

### The inner loop: remaining work

**R3 · a remaining-work invariant** changes the **goal list** of a loop that applies the steps of a
front-peeled spec fn. `rot_n(c, (n - k) as nat) == rot_n(x, n as nat)` says "the `n - k` steps
still to come, applied to the current `c`, give the answer". One pass turns `c` into `rot(c)`, and
R2's unfolding is exactly that step, so the invariant is kept with no lemma. At `k = n` it reads
`rot_n(c, 0) == answer`, which unfolds to `c == answer`. The done-work form
`c == rot_n(x, k as nat)` is just as true, but keeping it needs the step applied last (R2's second
probe). Placeholders: `x, n: u32`, the register `c`.

| Experiment | Verifier |
|---|---|
| off R3 `rot_n(c, (n - k) as nat) == rot_n(x, n as nat),` | ✗ postcondition `r == rot_n(x, n as nat),` |
| probe `c == rot_n(x, k as nat),` | ✗ invariant maintained `c == rot_n(x, k as nat),` |

The probe adds the done-work form as a second invariant: it fails even with the remaining-work
form beside it.

### The inner invariant's target: the value from before the loop

**R4 · the target of an inner invariant** changes the **goal list**: it must name the register's
value from before the loop, by terms the loop does not change. A target written with the current
`c` holds at the start but is not kept by a pass. `let ghost c0 = c;` is a spec-only name for the
value `c` has now (later assignments to `c` leave `c0` alone). It is a convenience, not a
necessity: the same value can always be written without it, here as `rot(x)`. Inside a loop,
facts from before it are not known, not even about `c0` (loop isolation); after the loop they are
known again, because the loop does not modify `c0`. Placeholders: `c` starts as `rot(x)`, then two
more rotations; the guide's invariant is `rot_n(c, (2 - k) as nat) == rot_n(c0, 2)`.

| Experiment | Verifier |
|---|---|
| probe `rot_n(c, (2 - k) as nat) == rot_n(c, 2),` | ✗ invariant maintained `rot_n(c, (2 - k) as nat) == rot_n(c, 2),` |
| probe `rot_n(c, (2 - k) as nat) == rot_n(rot(x), 2),` | ✓ known |
| probe `assert(c0 == rot(x));` | ✗ unknown |
| probe `assert(c0 == rot(x) && c == rot_n(c0, 2));` | ✓ known |

The first two probes add a second invariant; the third is inside the loop, the fourth after it. In
the exercise the target is `crc_byte(c0, b)`, with `c0` the register at the start of the byte,
before the byte is xor-ed in. Without a ghost, `c0` is `crc_raw(0xFFFF_FFFF, data@.subrange(0, i
as int))`, the outer invariant's right-hand side; both forms verify.

### The outer loop: unfolding on a prefix

**R5 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the
**context**: it unfolds a last-element spec fn (`mix` here, `crc_raw` in the exercise) on a prefix
one element, as in M037. Placeholders: `h: u32`, `s: Seq<u8>`, `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `mix(h, s.subrange(0, k + 1)) == rot(mix(h, s.subrange(0, k))) ^ (s[k] as u32),` |

### Worked combinations

**W1 · R5 over a slice:** `mix` of all of `s`, one byte per pass, through `r1_rot_once`. Invariant:
`c` is `mix` of the prefix read so far. Body: unfold `mix` one byte. After the loop: the prefix is
all of `s`.

| Experiment | Verifier |
|---|---|
| off W1 `c == mix(h, s@.subrange(0, i as int)),` | ✗ postcondition `r == mix(h, s@),` |
| off W1 `assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));` | ✗ invariant maintained `c == mix(h, s@.subrange(0, i as int)),` |
| off W1 `assert(s@.subrange(0, s.len() as int) =~= s@);` | ✗ postcondition `r == mix(h, s@),` |

**W2 · R1 + R3:** or a byte into `x`, then rotate 8 times with the `if` written inline. The
register changes before the loop, so the invariant's target names the start value `x | b`.

| Experiment | Verifier |
|---|---|
| off W2 `rot_n(c, (8 - k) as nat) == rot_n(x \| (b as u32), 8),` | ✗ postcondition `r == rot_n(x \| (b as u32), 8),` |
| probe `assert(c & 1 == 1 ==> rot(c) == (c >> 1) \| 0x8000_0000);` | ✓ known |

The exercise puts W2's loop inside W1's body: per byte, name the register (R4), xor the byte in,
then 8 `crc_step`s with a remaining-work invariant whose target is `crc_byte(c0, b)`. After the
outer loop, xor `0xFFFF_FFFF`.

## Traps

- **The done-work invariant is true but not provable here.** `crc_bits` unfolds at the front
  (R2), so "`k` steps done" cannot be extended by one at the end without an induction lemma.
  State what is still to come (R3).
- **Copy `crc_step`'s test and expressions** (R1). `c % 2 == 1`, or a branch-free
  `(c >> 1) ^ (0xEDB8_8320 & …)`, computes the same value but needs `bit_vector` to prove it.
- **`crc_raw` and `crc_bits` peel from opposite ends.** The outer loop needs the `drop_last`
  unfold (R5); the inner loop needs none.
- **The byte is xor-ed in before the 8 steps.** The inner invariant's target is
  `crc_byte(c0, b)` with `c0` the register from BEFORE that xor (R4): `let ghost c0 = c;` above
  the xor, or the outer invariant's `crc_raw(…)` written out. With `c0` taken after the xor the
  invariant is false before the loop.
- **Inside the inner loop the outer facts are not known** (loop isolation); they return after it.
  The inner invariant needs only `c`, `k`, `c0` and `b`.
- **Do not forget the final xor** `c ^ 0xFFFF_FFFF`, and the `=~=` that turns the full prefix into
  `data@`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one spec step in exec code, no bit_vector | `if c & 1 == 1 { c = …; } else { c = …; }`, the spec fn's own test and branches | R1 |
| what a front-peeled spec fn unfolds to | `f(x, k + 1) == f(step(x), k)`; not `step(f(x, k))` | R2 |
| a loop applying `n` front-peeled steps | `invariant f(c, (n - k) as nat) == f(x, n as nat)` | R3 |
| an inner invariant's target | the value from before the loop: `let ghost c0 = c;` (a convenience) or an expression in unchanged terms | R4 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R5 |
| turn the full prefix into `s@` | `assert(s@.subrange(0, s.len() as int) =~= s@);` | W1 |
| a loop inside a loop | the inner invariant names only what the inner loop needs; outer facts return after it | R4, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
