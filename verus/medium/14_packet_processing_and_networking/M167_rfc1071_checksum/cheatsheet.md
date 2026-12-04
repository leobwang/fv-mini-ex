# M167 · Internet checksum of a buffer: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u8`/`u32`/`usize`, slices and their view `b@`, `spec fn`, `proof fn`, widening casts
(`b[i] as u32`). **New here:** a loop that steps by 2 past an odd end, loop isolation for a slice
length, the guarded read of an odd last byte, a fold over a **word count** and the range it does not
carry, and `!` on a machine integer bridged by `by (bit_vector)`.

**Terms.** A *word* is two bytes read big-endian: `b[2k] * 256 + b[2k + 1]`. *One's-complement
addition* `oc_add(a, x)` adds two 16-bit values and, when the sum needs a 17th bit (it exceeds
`0xFFFF`), drops that bit and adds 1 back in, which is `a + x - 0xFFFF`. The RFC 1071 checksum is the
bitwise complement of the one's-complement sum of all the words; for a 16-bit value `x`, the
complement `!x` equals `0xFFFF - x`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M167` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | an invariant (R1, R3) or an `assert` (R4) that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | a stronger invariant: often `i % 2 == 0` (R3) |
| precondition not met: index in bounds for this access | a slice read `b[i]` is not known to be inside `b` | restate `n == b.len()` in the invariant (R2), or guard the read (R2) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a range in the invariant (`acc <= 0xFFFF`, R3), a restated length bound (R2), or a wider type (`u32`) |
| decreases not satisfied at end of loop | at the end of a pass the measure did not shrink, or became negative | `decreases n + 1 - i` for a loop whose last pass steps past `n` (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact at its width, from the assert's own `requires` only | check the width: `!a == 0xFFFFu16 - a` holds for `a: u16`, not for a `u32` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `b[i]` on a slice as `index(b, i)`, its length as `length(b)`, a cast
`x as u32` as `clip(u32, x)`, and an already computed operand as `tmp%`.

---

## Part 1 · `inet_checksum`

Statement: return the RFC 1071 checksum of `b` (at most 65535 bytes): `0xFFFF` minus the
one's-complement sum of its `(b.len() + 1) / 2` big-endian words, where an odd last byte is padded
with a zero byte.

### The loop

**R1 · a `while` loop that steps by 2** changes the **goal list**. When `n` is odd, the last pass
starts at `i == n - 1` and ends at `i == n + 1`, past the end. The invariants `i % 2 == 0` and
`i <= n + 1` pin down the exit: `i == n` for even `n`, `i == n + 1` for odd `n`, so
`i / 2 == (n + 1) / 2` either way. The measure is `decreases n + 1 - i`: with `n - i` the last pass
would leave it at `-1`. Placeholders: `n: usize`, the pair count `k: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `i % 2 == 0,` | ✗ postcondition `k == (n + 1) / 2` |
| off R1 `i <= n + 1,` | ✗ postcondition `k == (n + 1) / 2` |
| probe `assert(i == n);` | ✗ unknown |
| probe `assert(i == n \|\| i == n + 1);` | ✓ known |

Without `i % 2 == 0` the loop could stop at an odd `i == n`; without `i <= n + 1` it could stop
anywhere past `n`.

**R2 · reading a byte pair** changes the **goal list**: `b[i]` and `b[i + 1]` each add a goal
`index < b.len()`. The guard `i < n` gives the first only if the loop knows `n == b.len()`. Facts from
before the loop are **not** known inside it (loop isolation), so restate `n == b.len()` (and the
length bound that keeps `i + 2` from overflowing) in the invariant. The second read does not hold
for an odd last byte, so guard it: `if i + 1 < n { b[i + 1] } else { 0 }`. Placeholders:
`b: &[u8]`, `n = b.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `n == b.len(),` | ✗ precondition `let hi = b[i];` · ✗ precondition `b[i + 1]` · ✘ `tmp% < (length(b))` |
| probe `let bad = b[i + 1];` | ✗ precondition `let bad = b[i + 1];` · ✘ `tmp% < (length(b))` |

### The running sum

**R3 · one pass of a fold over pairs** changes the **context** the pass needs. Written as a
function, its `requires` are the loop invariant at `i` and its `ensures` the invariant at `i + 2`.
Two facts beyond `acc == msum(b@, i / 2)` are needed. `i % 2 == 0`: pair `i / 2` starts at byte
`2 * (i / 2)`, which is `b[i]` only when `i` is even. `acc < 1000`: the verifier unfolds `msum` one
level, never far enough to learn its range (that takes an induction), so without the bound
`acc + pair` may overflow. In the exercise these are `i % 2 == 0` and `acc <= 0xFFFF` next to
`acc == ocsum_words(b@, i as int / 2)`. Placeholders: the guide's `msum` (pair sums mod 1000) and
`mod_add`.

| Experiment | Verifier |
|---|---|
| off R3 `i % 2 == 0,` | ✗ postcondition `r == msum(b@, i as int / 2 + 1)` |
| off R3 `acc < 1000,` | ✗ overflow `let s = acc + (b[i] as u32 + lo);` · ✘ `tmp% + clip(u32, clip(u32, index(b, tmp%)) + lo) < 4294967296` |

### The complement

**R4 · `assert(!a == 0xFFu8 - a) by (bit_vector);`** changes the **context**. Exec `!a` (bitwise
not) has no arithmetic meaning for the main solver; the bit-vector solver proves the identity at the
fixed width, and afterwards it is known. For a `u16` write `0xFFFFu16`. Narrow first: `x as u8` is
exact when `x <= 0xFF` is known (in the exercise, `acc <= 0xFFFF` gives `acc as u16 == acc`).
Placeholders: `x: u32` with `x <= 0xFF`, `a = x as u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(a == x);` | ✓ known |
| probe `assert(!a == 0xFFu8 - a);` | ✗ unknown |
| off R4 `assert(!a == 0xFFu8 - a) by (bit_vector);` | ✗ postcondition `r == 0xFF - x` |

### Worked combination

**W1 · R2 + R3:** the guide's `bsum` (single bytes summed mod 1000) over all of `b`, one byte per
pass: `n == b.len()` restated (R2), `i <= n` so that the loop exits at `i == n`, and the fold of
the bytes before `i` with its range on its own line (R3).

| Experiment | Verifier |
|---|---|
| off W1 `n == b.len(),` | ✗ precondition `let s = acc + b[i] as u32;` · ✘ `tmp% < (length(b))` |
| off W1 `i <= n,` | ✗ postcondition `r == bsum(b@, b.len() as int)` |
| off W1 `acc < 1000,` | ✗ overflow `let s = acc + b[i] as u32;` · ✘ `tmp% + clip(u32, index(b, tmp%)) < 4294967296` |
| off W1 `acc == bsum(b@, i as int),` | ✗ postcondition `r == bsum(b@, b.len() as int)` |

The exercise walks byte pairs instead of bytes, so it needs R1 on top of this: a step of 2, an exit
at `n` or `n + 1`, and the guarded read of R2 for an odd last byte.

## Traps

- **The odd last byte.** `b[i + 1]` with `i + 1 == n` is out of bounds (R2). Read it only when
  `i + 1 < n`, and use `0` otherwise: that is RFC 1071's zero padding.
- **`decreases n - i` fails** with "decreases not satisfied at end of loop": for odd `n` the last pass
  ends at `i == n + 1`. Use `n + 1 - i` (R1).
- **`acc == ocsum_words(…)` does not give `acc <= 0xFFFF`.** The verifier unfolds the fold one level
  only. Keep the range as its own invariant, or `acc + word` overflows (R3).
- **Accumulate in `u32`, not `u16`.** `acc + word` can reach `2 * 0xFFFF`; only the end-around carry
  brings it back below `0x10000`.
- **`i % 2 == 0` is not optional.** Without it the word at `i / 2` is not known to start at `b[i]`,
  and the sum invariant is "not satisfied at end of loop body" (R3).
- **`ocsum_words(b@, i / 2)` is a type error** (E0308, "expected `int`, found `usize`"): `i / 2` on a
  `usize` stays a `usize`. Write `i as int / 2`.
- **`!x` means nothing to the main solver** (R4). Narrow to `u16` first, then assert
  `!a == 0xFFFFu16 - a` by `bit_vector`; on a `u32` the same identity is false.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over byte pairs, odd length allowed | `while i < n invariant i % 2 == 0, i <= n + 1, … decreases n + 1 - i { …; i = i + 2; }` | R1 |
| index the slice inside the loop | `invariant n == b.len(), n <= 0xFFFF, …` | R2 |
| the odd last byte, padded with zero | `let lo: u32 = if i + 1 < n { b[i + 1] as u32 } else { 0 };` | R2 |
| a big-endian word | `hi * 256 + lo` (both widened to `u32`) | |
| a fold over the words before `i` | `invariant acc == f(b@, i as int / 2), acc <= BOUND` | R3 |
| end-around carry | `let s = acc + w; acc = if s > 0xFFFF { s - 0xFFFF } else { s };` | R3 |
| `!x` as arithmetic | `let a = acc as u16; assert(!a == 0xFFFFu16 - a) by (bit_vector);` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
