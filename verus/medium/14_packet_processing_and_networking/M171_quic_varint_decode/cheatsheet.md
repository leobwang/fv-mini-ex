# M171 · QUIC variable-length integer: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u8`/`u64`/`usize`, slices and their view `b@`, `spec fn`, `proof fn`, `proof { }`
blocks, `Option`, widening casts (`b[i] as u64`), loop isolation (M037, M167), a fold over a count
(M167). **New here:** vstd's `pow2` and three of its lemmas (`lemma2_to64`, `lemma_pow2_adds`,
`lemma_pow2_strictly_increases`), an `ensures` over an `Option` of a tuple with `is Some <==>` and
`matches`, and an overflow bound kept as a power of two in a loop invariant.

**Terms.** A QUIC *variable-length integer* (RFC 9000 §16) stores a value in 1, 2, 4 or 8 bytes. The
two high bits of the first byte, the *prefix* `b[0] / 64`, say which: the length is
`2^(b[0] / 64)`. The remaining 6 bits of `b[0]` (`b[0] % 64`) and the following bytes hold the value,
*big-endian* (most significant byte first), so an `n`-byte encoding holds `8n - 2` value bits.
`pow2(e)` is vstd's `2^e` (`e: nat`). Example: `0x25` is 37 in one byte, and `0x40 0x25` is 37 again
in two bytes; RFC 9000 does not require the shortest form.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M171` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | the lemma call that supplies the fact (R1, R3), or an invariant |
| precondition not satisfied, on a lemma call | the lemma's `requires` is not known there (for `lemma_pow2_strictly_increases(e1, e2)`: `e1 < e2`, shown in `power2.rs`) | restate the bound that gives it in the invariant (W1's `n <= 15`) |
| precondition not met: index in bounds for this access | a slice read `b[i]` is not known to be inside `b` | an early `return None` on the short case (R2), or `n <= b.len()` in the invariant |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant, turned into a number with R4 |
| invariant not satisfied before loop | the invariant is false at the start | for a `pow2` bound: call `lemma2_to64()` before the loop (W1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass, do not give the invariant again | the R3 call in the body, and `lemma2_to64()` again inside the loop |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stopped listing the loop's failures | fix the listed ones and rerun |
| error[E0308]: mismatched types, expected `nat`, found `int` | `pow2` takes a `nat`, and `8 * i - 2` is an `int` | `pow2((8 * i - 2) as nat)` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `old(b).len%returns_clause_autospec()` is `b.len()`, `old(b).view().index(0)` is
`b@[0]`, `clip(nat, x)` is `x as nat`, and `tmp%` is an operand computed earlier. A
`matches Some((v, n)) ==>` clause prints as `r is Some && (r.0 is tuple%2 && true && true) ==>`
followed by `let v = r.0.0; let n = r.0.1;`. Hex literals print in decimal (`18446744073709551616`
is `0x1_0000_0000_0000_0000`).

---

## Part 1 · `decode_varint`

Statement: return `Some((value, n))` when `b` is nonempty and holds the `n = pow2(b[0] / 64)` bytes
of the encoding, with `value = varint_value(b@, n)` (the big-endian value of the first `n` bytes,
`b[0]` up to and including `b[n - 1]`, with the prefix bits cleared) and `value < pow2(8n - 2)`;
return `None` otherwise.

### Values of pow2

**R1 · `lemma2_to64();`** changes the **context**. vstd defines `pow2(e)` through an opaque `pow`,
so the verifier knows no value of it, not even `pow2(0) == 1`. The lemma's `ensures` list
`pow2(0)` to `pow2(32)` and `pow2(64)` as numbers; after the call they are known. A spec that says
"2 to the power of a small field" then matches an exec `if` chain over the field's values.
Placeholders: a size class `c < 4` and `s == pow2(c + 9)` bytes.

| Experiment | Verifier |
|---|---|
| probe `assert(pow2(9) == 512);` | ✗ unknown |
| off R1 `lemma2_to64();` | ✗ postcondition `s == pow2(c as nat + 9)` |

When the exponent is a variable known to lie in `0 ..= 32`, `lemma2_to64()` alone is often enough:
the solver tries each value of the variable against the listed numbers. Past 32 (the exercise
reaches `pow2(62)`) it knows nothing, which is why R3 and R4 exist.

### An Option of a tuple

**R2 · `ensures r is Some <==> C, r matches Some((x, y)) ==> P(x, y)`** changes the **goal list** at
every return. `return None;` must prove `!C`. `Some((a, b))` must prove `C` and `P(a, b)`: the
`matches` pattern binds `x, y` to the payload's fields, and the clause says nothing about a `None`.
After `if !C { return None; }`, the code below knows `C`, which is what puts the reads in bounds.
Placeholders: a 2-byte type-length header, `Option<(u8, u8)>`.

| Experiment | Verifier |
|---|---|
| off R2 `if b.len() < 2 { return None; }` | ✗ precondition `Some((b[0], b[1]))` · ✘ `tmp% < (length(b))` |
| probe `return None;` | ✗ postcondition `r is Some <==> b.len() >= 2` · ✘ `r is Some` |
| probe `return Some((b[1], b[0]));` | ✗ postcondition `r matches Some((t, l)) ==> t == b[0] && l == b[1]` · ✘ `t == old(b).view().index(0)` |

`(r->0).1` reads the second field of the payload too, but `r->0.1` does not parse; `matches` names
both fields at once.

### Growing the bound

**R3 · `lemma_pow2_adds(e1, e2);`** changes the **context**: afterwards
`pow2(e1 + e2) == pow2(e1) * pow2(e2)` is known. With `pow2(4) == 16` from R1 this says
`pow2(e + 4) == 16 * pow2(e)`: the bound grows by the same factor as a value that takes one more
digit, so `v < pow2(e)` and `d < 16` give `v * 16 + d < pow2(e + 4)`. In the exercise the digit is a
byte: `pow2(8 * i + 6) == pow2(8 * i - 2) * 256`. Placeholders: `v`, `d: int`, `e: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow2(e + 4) == pow2(e) * 16);` | ✗ unknown |
| off R3 `lemma_pow2_adds(e, 4);` | ✗ postcondition `v * 16 + d < pow2(e + 4)` |

### From a bound to a number

**R4 · `lemma_pow2_strictly_increases(e1, e2);`** (requires `e1 < e2`) changes the **context**:
afterwards `pow2(e1) < pow2(e2)`. For a variable exponent that may lie past 32 nothing is known
about `pow2(e)`; comparing it with `pow2(64) == 0x1_0000_0000_0000_0000` (from R1) turns
`x < pow2(e)` into the bound an overflow check needs. Placeholders: `x: u64`, `e < 64`.

| Experiment | Verifier |
|---|---|
| probe `assert(x + 1 < 0x1_0000_0000_0000_0000);` | ✗ unknown |
| off R4 `lemma_pow2_strictly_increases(e as nat, 64);` | ✗ overflow `x + 1` · ✘ `x + 1 < 18446744073709551616` |

### Worked combination

**W1 · R1 + R3 + R4:** the value of up to 15 hex digits (`hexval`), `v = v * 16 + digit` in a `u64`.
Invariants: `n <= 15` restated, `v` is the value of the digits before `i`, and `v < pow2(4 * i)`. In
the body a proof block: `lemma2_to64()` again, because a lemma called before the loop is not known
inside it (loop isolation), then R3 to keep the bound and R4 to compare `pow2(4 * i + 4)` with
`pow2(64)`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { lemma2_to64(); }` | ✗ invariant on entry `v < pow2(4 * i as nat)` |
| off W1 `n <= 15,` | ✗ precondition `lemma_pow2_strictly_increases(4 * i as nat + 4, 64);` |
| off W1 `v < pow2(4 * i as nat),` | ✗ overflow `v = v * 16 + (s[i] % 16) as u64;` · ✗ postcondition `v < pow2(4 * s.len() as nat)` · ✘ `v * 16 < 18446744073709551616` |
| off W1 `lemma2_to64();` | ✗ overflow `v = v * 16 + (s[i] % 16) as u64;` · ✗ invariant maintained `v < pow2(4 * i as nat)` · ✘ `v * 16 < 18446744073709551616` |
| off W1 `lemma_pow2_adds(4 * i as nat, 4);` | ✗ overflow `v = v * 16 + (s[i] % 16) as u64;` · ✗ invariant maintained `v < pow2(4 * i as nat)` · ✘ `v * 16 < 18446744073709551616` |
| off W1 `lemma_pow2_strictly_increases(4 * i as nat + 4, 64);` | ✗ overflow `v = v * 16 + (s[i] % 16) as u64;` · ✘ `v * 16 < 18446744073709551616` |

`pow2(0) == 1` is needed for the bound at `i == 0`, so the call before the loop is a step too.
The exercise has the same loop with bytes (`* 256`, bound `pow2(8 * i - 2)`), starting at `i == 1`
from `b[0] % 64`, after the R2 returns and the R1 `if` chain for `n`. Leaving out the exercise's first
`lemma2_to64()` gives one error more than W1's row: "postcondition not satisfied" on the
`r is Some <==>` clause as well, because the `if` chain for `n` needs it too.

## Traps

- **`pow2` has no known values until `lemma2_to64()`** (R1), and its facts do not reach the inside
  of a loop: call it again in the loop body (W1).
- **`lemma2_to64()` stops at 32.** The exercise's bound reaches `pow2(62)`, so the overflow check
  needs R4's comparison with `pow2(64)`, not a number for `pow2(8 * i - 2)`.
- **The bound is part of the invariant**, not something the verifier derives from
  `v == varint_value(…)`: the fold unfolds one level only. Without `v < pow2(8 * i - 2)`,
  `v * 256` may overflow and the last `ensures` clause fails.
- **`n <= 8` must be restated in the invariant.** It is what makes `8 * i + 6 < 64` for the R4 call;
  without it the call's `requires` fails.
- **Read the length before any other byte.** `b[0]` needs the `b.len() == 0` return first, and
  `b[i]` for `i < n` needs the `b.len() < n` return (R2).
- **Clear the prefix bits.** Starting from `v = b[0]` instead of `b[0] % 64` makes the value
  invariant false at the start ("invariant not satisfied before loop"), and the bound too.
- **`b[0] >> 6` has no arithmetic meaning** without a `by (bit_vector)` bridge: with it in place of
  `b[0] / 64`, the `if` chain is not related to `varint_len`, and the `r is Some <==>` clause fails.
  Write `/ 64` and `% 64`, or bridge the shift.
- **`pow2` takes a `nat`.** `pow2(8 * i - 2)` is E0308; write `pow2((8 * i - 2) as nat)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| values of `pow2` at constants | `proof { lemma2_to64(); }` | R1 |
| `n = 2^prefix` in exec code | `let n: usize = if p == 0 { 1 } else if p == 1 { 2 } else if p == 2 { 4 } else { 8 };` | R1 |
| an Option of a pair in `ensures` | `r is Some <==> C, r matches Some((v, n)) ==> P(v, n)` | R2 |
| return early on short input | `if b.len() < n { return None; }` | R2 |
| `pow2(e + k) == pow2(e) * pow2(k)` | `lemma_pow2_adds(e, k);` | R3 |
| `pow2(e1) < pow2(e2)` for `e1 < e2` | `lemma_pow2_strictly_increases(e1, e2);` | R4 |
| a running value that cannot overflow | `invariant v < pow2(…)`, then R3 + R4 in the body | W1 |
| a lemma's facts inside a loop | call it again in the body | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
