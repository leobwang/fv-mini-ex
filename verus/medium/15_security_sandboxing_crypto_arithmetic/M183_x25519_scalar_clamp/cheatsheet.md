# M183 · X25519 scalar clamping: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`, `Seq` and `s.len()`, `spec fn`,
`proof fn` and calling one, `if`/`else` in proofs, fixed-size arrays `[T; N]` with their view
`a@`, `old(a)`/`final(a)` on a `&mut` parameter.
**New here:** a proof by induction (a proof fn that calls itself on `s.drop_first()`), `by
(compute)`, `by (bit_vector)` on bytes called through a lemma before the write, restating a
product with known factors.

**Words.** *X25519* is Diffie-Hellman key exchange on the elliptic curve *Curve25519* (RFC 7748):
both sides multiply a public curve point by their secret scalar. The *secret scalar* is 32 random
bytes `k[0..31]`, read as a *little-endian* number: `le(k) = k[0] + 256 k[1] + 256^2 k[2] + … +
256^31 k[31]`, so `k[0]` is the least significant byte. The spec defines it recursively: `le` of
the empty sequence is `0`, otherwise `le(s) = s[0] + 256 * le(s.drop_first())`. `pow256(n)` is
`256^n`, and the given, proved lemma `le_last(s)` splits off the last byte:
`le(s) == le(s.drop_last()) + pow256(s.len() - 1) * s.last()`. *Clamping* (RFC 7748 §5,
decodeScalar25519) changes three bits before the scalar is used. `k[0] & 248` (248 =
`0b1111_1000`) clears the low 3 bits, so the number is a multiple of 8. 8 is the *cofactor* of
Curve25519: the curve's group has 8 times as many points as the prime-order subgroup the protocol
works in. A *small-order* point (its order divides 8) that an attacker sends is mapped by any
multiple of 8 to the neutral point, so the result reveals nothing about the scalar mod 8. `k[31] & 127` clears bit 255 and
`| 64` sets bit 254, so `2^254 <= le(k) < 2^255`. The scalar multiplication is computed by the
*Montgomery ladder*, a loop that does one fixed step per bit of the scalar from the top set bit
down; a fixed top bit makes it run the same number of steps for every key, so its running time
does not leak the key's length. `pow2_254()` and `pow2_255()` are `2^254` and `2^255` written as hex
literals (`^` in Rust is XOR, not a power).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M183` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the lemma call, `by (compute)` fact or restatement that supplies the missing fact |
| postcondition not satisfied on the bound lemma's own `ensures` | the induction hypothesis is missing | the recursive call on `s.drop_first()` (R1) |
| could not prove termination | a recursive call whose argument is not shorter (`r1_bound(s)` inside `r1_bound(s)`) | call the lemma on `s.drop_first()` (R1) |
| recursive function must have a decreases clause | a proof fn that calls itself, with no `decreases` | `decreases s.len(),` after the `ensures` (R1) |
| assertion failed (on a bit fact such as `(x & 0xF0) % 16 == 0`) | the default solver does not know what `&`, `\|` compute | `by (bit_vector)` (R3) |
| assertion failed (on the restated equation `le(s) == le(s.drop_last()) + pow256(31) * s[31]`) | the split itself is not known | call the given `le_last(s)` first |
| bitvector assertion not satisfied | the formula is false on 8-bit words as written, or needs a fact bit_vector cannot see | state the case inside the formula, or name the values in its `requires` |
| `old` is not supported in `bit_vector` assert | `old(k)[0]` inside a bit_vector formula | call a `u8` lemma on `k[0]` before the write (R4) |
| thread 'interpreter' panicked … Expected the argument to array_view … | `k[0]` (an array entry) inside a bit_vector formula: this Verus version crashes, with no verification result | pass `k[0]` to a `u8` lemma (R4), or copy it first, `let x = k[0];` |
| expression simplifies to `` `4523…2656 == 250` ``, which evaluates to false | `assert(pow256(31) == 2^248) by (compute);`: `^` is XOR, so `2^248` is `250` (there is no power operator); a mistyped hex literal gives the same message with its own value | a hex literal `0x100_0000_…int`: a 1 and 62 hex zeros (R2) |
| a ✔/✘ tree with `let tmp%% = 2894…; … tmp%% <= tmp%% ✘ tmp%% < tmp%% ✘` | the chained `pow2_254() <= le(final(k)@) < pow2_255()`, with the two powers printed in decimal; `✘` marks the side not proved | the R5 restatement (or a missing lemma call or `by (compute)` fact) |

In the trees Verus writes `final(k)` as `mut_ref_future(old(k))` and `old(k)` as
`mut_ref_current(old(k))`, `k@[i]` as `k.view().index(i)`, and a parameter `x` as `old(x)`.

---

## Part 1 · `clamp`

Statement: clamp the 32-byte scalar `k` in place, so that byte 0 becomes `old k[0] & 248`, byte 31
becomes `(old k[31] & 127) | 64`, bytes 1 to 30 are unchanged, and the little-endian value
`le(final(k)@)` is a multiple of 8 between `2^254` (inclusive) and `2^255` (exclusive).

### Induction

**R1 · a proof fn that calls itself on `s.drop_first()`** is a proof by induction on `s.len()`.
The call changes the **context**: its `ensures` for the shorter sequence (the induction hypothesis)
becomes known. `decreases s.len()` adds the **goal** that every recursive call is on a shorter
sequence. The length-0 case needs no call: the spec fn's base case is enough. In the exercise the
bound `le(s) < pow256(s.len())` is proved this way; unfolding `le` alone never reaches it.
Placeholders: the guide's `tot(s)`, the plain sum of the bytes; `r1_bound(s)` with
`ensures tot(s) <= 255 * s.len()`.

| Experiment | Verifier |
|---|---|
| probe `r1_bound(s);` | ✗ termination `r1_bound(s);` |
| off R1 `r1_bound(s.drop_first());` | ✗ postcondition `tot(s) <= 255 * s.len(),` |

### Arithmetic on powers

**R2 · `assert(F) by (compute);`** changes the **goal**: Verus evaluates `F` itself, unfolding the
spec fn to any depth, so `pow3(20)` needs neither fuel nor a lemma. Afterwards `F` is known. The
exercise needs `pow256(31) == 2^248`, the weight of byte 31. Placeholders: `pow3(n) = 3^n`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(20) == 3486784401);` | ✗ assertion `assert(pow3(20) == 3486784401);` |
| off R2 `assert(pow3(20) == 3486784401) by (compute);` | ✗ postcondition `pow3(20) == 3486784401,` |

### Bits of the bytes

**R3 · `assert(F) by (bit_vector);` on `u8`** changes the **goal**: `&`, `|` and the `%` of a
masked byte mean nothing to the default solver, so a plain `assert` of a true byte fact fails.
`by (bit_vector)` proves it on 8-bit words. Chained comparisons (`64 <= e <= 127`) are fine inside
the formula. Placeholders: `x: u8`, the masks `0xF0` (clear the low 4 bits) and `0x80` (set bit 7).

| Experiment | Verifier |
|---|---|
| probe `assert((x & 0xF0) % 16 == 0);` | ✗ assertion `assert((x & 0xF0) % 16 == 0);` |
| off R3 `assert((x & 0xF0) % 16 == 0) by (bit_vector);` | ✗ postcondition `(x & 0xF0) % 16 == 0,` · ✘ `(old(x) & 240) % 16 == 0` |
| off R3 `assert(0x80 <= (x \| 0x80)) by (bit_vector);` | ✗ postcondition `0x80 <= (x \| 0x80),` |

**R4 · `proof { lemma(w[0]); }` before `w[0] = …`** changes the **context**: the lemma's `ensures`
about the current byte become known. bit_vector rejects `old(w)` and crashes on an array entry
`w[0]` (see *Reading the verifier output*), so the lemma takes a plain `u8` and is called before the
write, while `w[0]` is still the old byte. The write makes `final(w)@` the old `w@` with entry 0
replaced, so the byte `ensures` need nothing more. Placeholders: `w: &mut [u8; 4]`, the R3 lemma.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r3_bytes(w[0]); }` | ✗ postcondition `final(w)@[0] % 16 == 0,` · ✘ `(mut_ref_future(old(w))).view().index(0) % 16 == 0` |

### Using the split at length 32

**R5 · restating a product with the factors you know** changes the **context**. The solver treats a
product of two non-literal terms, `pow3((s.len() - 1) as nat) * s.last()`, as a term of its own:
even when it knows the first factor is 81 and `s.last()` is `s[4]`, it does not turn the product
into `81 * s[4]`, so a bound on it stays out of reach. An `assert` that writes the product with the
known factors, `== pow3(4) * s[4]`, is proved (the factors are equal) and links the two; after it
the bound is linear. In the exercise the product is `le_last`'s weight times the last byte, and the
restatement writes it with `pow256(31)` and `s[31]`. Placeholders: `s: Seq<u8>` with
`s.len() == 5`, `s.last() <= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3((s.len() - 1) as nat) == 81);` | ✓ known |
| off R5 `assert(pow3((s.len() - 1) as nat) * s.last() == pow3(4) * s[4]);` | ✗ postcondition `pow3((s.len() - 1) as nat) * s.last() <= 162,` |

The probe shows the factor is known; the product still is not.

### Worked combination

**W1 · R1 + R3 + R4, with a given split:** set the top bit of the last byte of a 4-byte array and
bound the sum of its bytes from both sides. The bit lemma is called on `w[3]` before the write (R3,
R4). The guide's given `tot_last(w@)`, the plain-sum version of `le_last`, gives
`tot >= w[3] >= 0x80`, and the induction bound (R1) gives `tot <= 4 * 255`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { r3_bytes(w[3]); }` | ✗ postcondition `0x80 <= tot(final(w)@) <= 4 * 255,` |
| off W1 `tot_last(w@);` | ✗ postcondition `0x80 <= tot(final(w)@) <= 4 * 255,` |
| off W1 `r1_bound(w@);` | ✗ postcondition `0x80 <= tot(final(w)@) <= 4 * 255,` |

The exercise follows the same plan with a weighted value instead of a plain sum: `le_last` puts
the weight `256^31` on the last byte, which adds the R2 and R5 steps at length 32.

## Traps

- **`le` peels off the first byte, the bound needs the last.** The value facts come from splitting
  off `k[31]` with the given `le_last`: `le(k) = le(k[0..31]) + 2^248 * k[31]`, plus
  `0 <= le(k[0..31]) < 2^248` from your induction lemma (R1) on `k@.drop_last()`. Neither is found
  by unfolding.
- **`reveal_with_fuel` is banned.** Unfolding `le` 33 levels turns `le(k@)` into a linear sum of
  the 32 bytes, which skips the induction and depends on the rlimit; `./check` rejects the name.
- **Products of two non-literal terms are opaque to the linear solver** (R5). After
  `pow256(31) == 2^248` is known, `le_last`'s `pow256(s.len() - 1) * s.last()` is still not
  `2^248 * k[31]`. Restate the equation at length 32 with `pow256(31) * s[31]`.
- **Never write `old(k)` or `k[i]` inside a bit_vector formula** (R4). `old` is rejected and an
  array entry crashes this Verus version. Call a `u8` lemma on `k[0]`, `k[31]` before the writes;
  after a write `k[0]` is the new byte.
- **`le(final(k)@) % 8 == 0` needs no lemma about `le`**: `le` unfolds once to
  `k[0] + 256 * le(…)` by itself, and `256 * x` is a multiple of 8 to the linear solver. It does
  need the bit fact `(x0 & 248) % 8 == 0`.
- **Write powers of two as hex literals** with the `int` suffix (`0x100_0000_…int`), never with
  `^`: `2^248` is XOR and equals `250`.
- **The spec checks values, not timing.** Nothing here rules out a branch on a secret byte; RFC
  7748's two branch-free mask lines are the intended body (constant-time code is M179's subject).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a proof by induction on a sequence | `proof fn l(s: Seq<u8>) … decreases s.len() { if s.len() > 0 { l(s.drop_first()); } }` | R1 |
| evaluate a closed spec fn call | `assert(pow256(31) == 0x100_0000_…int) by (compute);` | R2 |
| a fact about masked bytes | `assert((x & 248) % 8 == 0) by (bit_vector);` | R3 |
| use it on an array entry | `proof { lemma(k[0], k[31]); }` before `k[0] = k[0] & 248;` | R4 |
| make a lemma's product usable | restate it with known factors: `assert(… == pow3(4) * s[4]);` | R5 |
| split off the last byte | the given `le_last(s);` (needs `s.len() > 0`) | |
| `2^248` | `0x100_0000_…int`: a 1 and 62 hex zeros (`^` is XOR) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
