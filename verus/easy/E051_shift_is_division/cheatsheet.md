# E051 · Shift is division: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `proof { }`
blocks inside exec code, `u64` and the spec types `nat`/`int`, `x as nat`. E029 (*Bit tricks as
arithmetic*) proved one shift with `by (bit_vector)`. **New here:** the vstd library facts that
connect shifts to arithmetic: `lemma_u64_shr_is_div` (vstd::bits) and `pow2`, `lemma2_to64`
(vstd::arithmetic::power2).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E051` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the verifier does not know what `>>` computed, or does not know a concrete `pow2` value | call the shift lemma (R1), or `lemma2_to64()` (R2) |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known there: for the shift lemma, `shift < 64` | call it only with a shift known to be below 64 |
| assertion failed | the asserted fact is not known there | the step that supplies it |
| cannot call function `…` with mode proof | a lemma was called in exec code outside `proof { }` | wrap the call: `proof { lemma(..); }` |

The ✔/✘ tree for postconditions written with `pow2` shows them as written: `pow2(5) == 32 ✘` means
that value of `pow2` is not known.

---

## Part 1 · `shr_div`

Statement: for `x, k: u64` with `k < 64`, return `r: u64` with `r == x / 2^k`, computed as
`x as nat / pow2(k as nat)` (`pow2(n)` is `2^n` on `nat`). The body is a shift.

### Shift is division

**R1 · `lemma_u64_shr_is_div(x, s);`** changes the **context**: afterwards
`x >> s == x as nat / pow2(s as nat)` is known. Its `requires s < 64` becomes a **goal** at the
call. By itself the verifier knows nothing about what `>>` computes, so `x >> s` is an unknown
`u64`. The lemma is a `proof fn`: exec code calls it inside `proof { … }`. It leaves `pow2(s)`
symbolic; the lemma says nothing about its value. vstd has the same lemma for the other unsigned
types (`lemma_u32_shr_is_div`, …). Placeholders: `y: u64`, the shift `5`.

| Experiment | Verifier |
|---|---|
| probe `assert(y >> 5 == y as nat / pow2(5));` | ✗ unknown |
| off R1 `lemma_u64_shr_is_div(y, 5);` | ✗ postcondition `r == y as nat / pow2(5),` |
| probe `lemma_u64_shr_is_div(y, 64);` | ✗ precondition `lemma_u64_shr_is_div(y, 64);` |

The first probe sits above the step: before the call, `>>` means nothing to the verifier.

## Part 2 · `shift_ten`

Statement: for every `x: u64`, `x >> 10 == x / 1024`: shifting a byte count right by 10 gives its
count of KiB (1 KiB = 1024 bytes = `2^10` bytes).

### Concrete powers of two

**R2 · `lemma2_to64();`** changes the **context**: the values `pow2(0) == 1`, `pow2(1) == 2`, …,
`pow2(32) == 0x1_0000_0000`, and `pow2(64)`, become known. vstd defines `pow2` through an opaque
`pow`, so the verifier never unfolds it: without the lemma even `pow2(1) == 2` is unknown. Exponents
33 to 63 are not in this lemma (vstd has `lemma2_to64_rest` for them). Placeholders: the exponents
`5` and `32`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow2(1) == 2);` | ✗ unknown |
| off R2 `lemma2_to64();` | ✗ postcondition `pow2(5) == 32,` · ✗ postcondition `pow2(32) == 0x1_0000_0000,` · ✘ `pow2(5) == 32` · ✘ `pow2(32) == 4294967296` |
| probe `assert(pow2(40) == 0x100_0000_0000);` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2:** a byte count to 512-byte disk sectors with `bytes >> 9`. R1 turns the shift into
`bytes / pow2(9)`; R2 supplies `pow2(9) == 512`. Either step alone leaves the postcondition
unproved.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_u64_shr_is_div(bytes, 9);` | ✗ postcondition `n == bytes / 512,` |
| off W1 `lemma2_to64();` | ✗ postcondition `n == bytes / 512,` |

The exercise's `shift_ten` is the same pair of calls, in a `proof fn` (so no `proof { }` block).

## Traps

- **vstd lemmas are proof mode.** In an exec `fn` the call goes inside `proof { … }`; outside it
  Verus stops with "cannot call function … with mode proof". In a `proof fn` call them directly.
- **The shift amount must be below 64** (R1). In `shr_div` that is exactly the `requires`.
- **The shift lemma leaves `pow2` symbolic** (R1). `x / pow2(10)` and `x / 1024` are different to
  the verifier until `lemma2_to64()` gives `pow2(10) == 1024` (R2).
- **`reveal_with_fuel(pow2, k)` does not work:** vstd's `pow2` is not recursive; it is defined
  through the opaque `pow` (R2). Verus rejects the line: "reveal_with_fuel statements require a
  spec function with a decreases clause".
- **`by (bit_vector)` is banned here:** it would prove `x >> 10 == x / 1024` directly, and could
  not prove `shr_div`'s `pow2` postcondition anyway. Two other routes the checker cannot rule out:
  `broadcast use lemma_u64_shr_is_div;` (the shift lemmas are broadcast lemmas) instead of the call,
  and `reveal(vstd::arithmetic::power::pow);` followed by `assert(pow2(10) == 1024) by (compute);`
  instead of `lemma2_to64()`. Both verify; the plain calls are shorter.
- **The left-shift twin `lemma_u64_shl_is_mul(x, s)`** has a second precondition,
  `x * pow2(s as nat) <= u64::MAX`, which mentions `pow2`: call `lemma2_to64()` **before** it when
  `s` is concrete.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x >> s` as a division (`x: u64`, `s < 64`) | `lemma_u64_shr_is_div(x, s);` gives `x >> s == x as nat / pow2(s as nat)` | R1 |
| a lemma call inside an exec `fn` | `proof { lemma_u64_shr_is_div(x, s); }` | R1 |
| the values of `pow2(0)` … `pow2(32)` and `pow2(64)` | `lemma2_to64();` | R2 |
| a shift by a concrete amount as division by a literal | both calls: the shift lemma, then `lemma2_to64();` | W1 |
| imports | `use vstd::arithmetic::power2::{pow2, lemma2_to64};` `use vstd::bits::lemma_u64_shr_is_div;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
