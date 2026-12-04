# M130 · Adler-32: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8`/`u32`,
slices and their view `s@`, `spec fn`, `proof fn`; unfolding a last-element spec fn with
`drop_last` and `=~=` (M037); `assert(F) by (bit_vector) requires A;` (M121). **New here:** an
invariant on a value reduced mod `m` against an unreduced spec, what the verifier knows about `%`
by a literal, one `=~=` unfolding two coupled spec fns, and packing two fields with `<<` and `|`.

**Symbols.** Adler-32 is the checksum of RFC 1950 §9 (zlib). For a byte string `s` with
`n = s.len()`: `sum_bytes(s) = s[0] + … + s[n-1]`, `A = sum_a(s) = 1 + sum_bytes(s)`, and
`B = sum_b(s)`, the sum of `sum_a(p)` over the non-empty prefixes `p` of `s`. The checksum is
`(B % 65521) * 65536 + A % 65521`; 65521 is the largest prime below `2^16`. `x % m` is the
remainder in `0 .. m-1`. `x << k` shifts the bits of `x` up by `k` places (the value times `2^k`
while no bit falls off the top), and `x | y` is bitwise or.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M130` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the unfolding step (R2), or update the running values in the spec's order (R2, W1) |
| invariant not satisfied before loop | the invariant is false at `i = 0` | fix the start values: `sum_a` of no bytes is 1 |
| possible arithmetic underflow/overflow (tree: `c + 1 < 4294967296 ✘`) | an exec `+` whose operands are not known to be small | keep the running value reduced, `x == F % m`, in the invariant: then `x < m` is known (R1) |
| postcondition not satisfied | what is known at the return does not give that `ensures` clause | the prefix-to-whole step (R3), or the `bit_vector` packing assert (R4) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the formula from the assert's own `requires`: a `let` definition or a bound is missing | add the missing `requires` line (R4) |
| requires not satisfied (on a `bit_vector` assert's `requires`, such as `a < 65536`) | that hypothesis is not known where the assert stands | the invariant that gives it (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |

In the trees Verus writes a slice parameter `v` as `old(v)` and its view as `old(v).view()`;
`clip(u32, e)` is `e as u32`, and `tmp%` is an operand that was already computed.

---

## Part 1 · `adler32_bytes`

Statement: return `adler32(data@)` for a byte slice of any length. The spec is unreduced: `sum_a`
and `sum_b` grow without bound, and only the final formula takes them mod 65521. The exec code
must reduce at every step to stay inside a `u32`, so the invariant links a reduced running value
to an unreduced sum. The check value `adler32("Wikipedia") == 0x11E60398` is given, proved
`by (compute)`, and pins the spec to the standard.

### Reduced running values

**R1 · an invariant `x == F % m`** changes the **goal list**: the loop keeps `x` equal to the
unreduced `F` of the prefix read so far, but only mod `m`. It also changes the **context**: from
`x == F % m` the verifier knows `x < m`, which is what makes the next exec `+` safe. With a
literal modulus the verifier knows by itself that reducing early changes nothing, for any addend
`y`: `(x % 7 + y) % 7 == (x + y) % 7`, so no lemma is needed (guide function `r1_mod_facts`). With
a variable modulus `m` it knows only `0 <= x % m < m`, and the same fact needs a
`vstd::arithmetic::div_mod` lemma (not used here). Placeholders: a counter `c: u32` kept as
`i % 7`; arbitrary ints `x`, `y` and `m > 0`.

| Experiment | Verifier |
|---|---|
| off R1 `c == i % 7,` | ✗ overflow `c = (c + 1) % 7;` · ✗ postcondition `c == n % 7` · ✘ `c + 1 < 4294967296` |
| probe `assert(c < 7);` | ✓ known |
| probe `assert((x % 7 + y) % 7 == (x + y) % 7);` | ✓ known |
| probe `assert((x % m + y) % m == (x + y) % m);` | ✗ unknown |

### Unfolding two coupled sums

**R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**:
every last-element spec fn applied to the longer prefix now unfolds one byte. In the guide that is
`odd` and `acc` together; in the exercise it is `sum_bytes`, `sum_a` (whose body is known anyway,
since it is not recursive) and `sum_b`. `acc` (like `sum_b`) adds its inner sum taken on the
**longer** prefix, so a loop that computes both must update the inner running value first and
add the new value. Placeholders: `s: Seq<u8>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `acc(s.subrange(0, k + 1)) == acc(s.subrange(0, k)) + odd(s.subrange(0, k)) + (s[k] % 2) as int` |
| probe `assert(acc(s.subrange(0, k + 1)) == acc(s.subrange(0, k)) + odd(s.subrange(0, k)));` | ✗ unknown |

The probe is the wrong order: adding the old inner sum. It fails even after the step, because it
is false whenever `s[k]` is odd.

### From the prefix to the whole input

**R3 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**. The invariant
speaks about the prefix read so far; after the loop that prefix is all of `s`, but the verifier
does not see that `s.subrange(0, s.len())` and `s` are the same sequence until `=~=` compares them
element by element. Placeholders: `s: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.subrange(0, s.len() as int) =~= s);` | ✗ postcondition `acc(s.subrange(0, s.len() as int)) == acc(s)` |

### Packing two fields into one word

**R4 · `assert(r == hi * 2^k + lo) by (bit_vector) requires …;`** changes the **goal**. Outside
`bit_vector` the solver knows nothing about `<<` and `|`, so the packed word is not known to equal
the arithmetic formula. The bit-vector solver proves it, but sees only the assert's own
`requires`: the definition of `r` (the `let` is invisible to it), a bound keeping `lo` below bit
`k`, so that `|` adds instead of merging bits, and a bound keeping `hi << k` from dropping bits of
`hi`. Each `requires` sits on its own line with a trailing comma, and the `;` on its own line, so
every line can be toggled. Placeholders: a 24-bit `hi` above an 8-bit `lo` in a `u32`; the
exercise has 16 bits each.

| Experiment | Verifier |
|---|---|
| probe `assert(r == hi * 256 + lo);` | ✗ unknown |
| off R4 `r == (hi << 8) \| lo,` | ✗ assertion `assert(r == hi * 256 + lo) by (bit_vector)` |
| off R4 `hi < 0x100_0000,` | ✗ assertion `assert(r == hi * 256 + lo) by (bit_vector)` |
| off R4 `lo < 256,` | ✗ assertion `assert(r == hi * 256 + lo) by (bit_vector)` |

The `✗ assertion` here is Verus's "bitvector assertion not satisfied". Returning `hi * 256 + lo`
directly, with no shift, needs no assert at all: the step is the price of `<<` and `|`.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** return `odd(v@) % 7` packed above a tag byte,
`(odd(v@) % 7) * 256 + tag`. One reduced running value `c` (R1), unfolded one byte per pass (R2),
turned from the prefix into `v@` after the loop (R3), then packed with one `bit_vector` assert
(R4). The assert's bound `c < 7` is a hypothesis the bit-vector solver receives; the invariant is
what proves it, which the plain `assert(c < 7);` before it makes visible.

| Experiment | Verifier |
|---|---|
| off W1 `c == odd(v@.subrange(0, i as int)) % 7,` | ✗ overflow `c = (c + (v[i] % 2) as u32) % 7;` · ✗ assertion `assert(c < 7);` · ✗ postcondition `r == (odd(v@) % 7) * 256 + tag,` · ✘ `< 4294967296` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `c == odd(v@.subrange(0, i as int)) % 7` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `r == (odd(v@) % 7) * 256 + tag,` |
| off W1 `c < 7,` | ✗ assertion `assert(r == c * 256 + t) by (bit_vector)` |

Without the invariant, nothing bounds `c`: the `+` may overflow and `c < 7` is unknown where the
packing needs it. The exercise has **two** running values, and the second is coupled to the
first: `b` adds the new `a`, as `acc` adds `odd` of the longer prefix (R2). Two invariants, one
unfolding assert for both sums, the update order, and R4's packing with 16-bit fields are the
parts W1 does not show together.

## Traps

- **Reduce in the invariant, not only in the code.** An invariant `a == sum_a(…)` without
  `% 65521` cannot survive the first reduction, and nothing then bounds `a` or `b`: Verus reports
  "possible arithmetic underflow/overflow" on `a + data[i]` and `b + a`, and "requires not
  satisfied" on the packing assert's bounds (R1).
- **`b` adds the new `a`** (R2). Updating `b` before `a` makes the `b` invariant "not satisfied at
  end of loop body".
- **`a` starts at 1**, because `sum_a` of no bytes is 1. Starting at 0 gives "invariant not
  satisfied before loop" on the `a` invariant.
- **No lemma for the `%`.** With the literal 65521 the verifier proves
  `(x % 65521 + y) % 65521 == (x + y) % 65521` by itself (R1). A `div_mod` lemma is only needed for
  a variable modulus.
- **The bit-vector solver sees nothing but its `requires`** (R4): restate `r`'s definition and both
  bounds, `a < 65536` and `b < 65536`. Each bound is a goal where the assert stands, proved from
  the invariants (`a < 65521`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a running value that stays small | `x = (x + d) % m;` with `invariant x == F(prefix) % m` | R1 |
| the bound `x < m` | nothing: it follows from `x == F % m` | R1 |
| `(x % m + y) % m == (x + y) % m`, literal `m` | nothing: known | R1 |
| unfold every last-element spec fn on the longer prefix | `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i as int));` | R2 |
| an outer sum that adds an inner one on the longer prefix | update the inner value first, then add the new value | R2, W1 |
| turn the prefix into the whole input | `assert(s.subrange(0, s.len() as int) =~= s);` | R3 |
| pack `hi` above a `k`-bit `lo` | `let r = (hi << k) \| lo;` then `assert(r == hi * 2^k + lo) by (bit_vector) requires r == (hi << k) \| lo, lo < 2^k, hi < 2^(32-k);` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
