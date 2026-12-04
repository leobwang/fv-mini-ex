# E122 · Bounds-checked big-endian read: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `u8`/`u16`/`usize`, `bool`,
`spec fn`. **New here:** reading a byte slice `&[u8]` and its view `s@`, an `Option` result
specified with `is Some` and `->Some_0`, a bounds test on an untrusted offset that cannot
overflow, and building a 16-bit value from two bytes. This topic's big-endian field `be16` is
introduced here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E122` checks that.
To try a variant of the exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not met: index in bounds for this access, tree `tmp% < (length(s))` ✘ | a read `s[i]` where `i < s.len()` is not known | read only inside the bounds test (R1) |
| possible arithmetic underflow/overflow, tree `off + 4 < 18446744073709551616` ✘ | an exec `+` on the offset may pass `usize::MAX` | do not add: move the constant across the comparison (R3) |
| possible arithmetic underflow/overflow, tree `0 <= tmp% - 4` ✘ | an exec `-` may go below 0 (the same message as overflow) | a length test on the left of `&&` (R3) |
| postcondition not satisfied on `r is Some <==> …`, tree `r is Some` ✘ | a `Some` or `None` was returned in a case where the other one is due | compare the test with the `ensures` at the boundary (R2) |
| postcondition not satisfied on `r is Some ==> r->Some_0 == …` | the `Some` carries the wrong value | check which byte is high, and that the arithmetic means `* 256 +` (R2, R4) |
| integer literal out of range U(8) | a literal such as `256` meets a `u8` operand, which cannot hold it. Verus stops before verifying | widen the byte first: `b as u16` (R4) |

In the ✔/✘ tree a parameter `off` appears as `old(off)`, `buf@[k]` as `old(buf).view().index(k)`, and
`buf.len()` as `old(buf).len%returns_clause_autospec()`. Each `usize` overflow check is printed twice,
once for 32-bit and once for 64-bit `usize`.

---

## Part 1 · `read_u16_be`

Statement: a packet is a byte buffer `buf: &[u8]`, and its view `buf@` is the same bytes as a
`Seq<u8>`. Multi-byte fields are in network byte order (RFC 791, Appendix B): most significant
byte first. So the 16-bit field at byte offset `off`, a UDP port or the IPv4 total length for
example, has the value `be16(buf@, off) = buf@[off] * 256 + buf@[off + 1]`, defined over the
integers. Return `Some(be16(buf@, off))` exactly when both bytes lie in `buf`, that is
`off + 2 <= buf.len()` as integers, and `None` otherwise. `off` is read from the packet, so it
can be any `usize`, including values near `usize::MAX`. `be16` is a non-recursive `spec fn`, so
its body is known wherever it is used: no step is needed to unfold it. Later problems of this
topic (checksums, header parsers) reuse `be16`.

### Reading a byte

**R1 · `s[i]` on a slice** changes the **goal**: it adds `i < s.len()`, reported as "precondition
not met: index in bounds for this access" when it is not known. Afterwards the byte read is
`s@[i]`, the `i`-th element of the view. Specs speak about `s@`, not `s`. Placeholders:
`s: &[u8]`, `i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `i < s.len(),` | ✗ precondition `s[i]` · ✘ `tmp% < (length(s))` |
| probe `let y = s[i + 1];` | ✗ precondition `let y = s[i + 1];` · ✘ `tmp% < (length(s))` |

In the exercise the bound comes from the test of R3, not from a `requires`: both reads go inside
the `if`.

### An optional result

**R2 · `ensures r is Some <==> P, r is Some ==> r->Some_0 == e`** on an `Option` result changes the
**goal list**: at every return, a `None` must prove `!P`, and a `Some(x)` must prove `P` and
`x == e`. `r is Some` tests the variant, and `r->Some_0` reads the payload. On a `None` the
payload is an unknown value, so the payload clause sits under `r is Some ==>`. Placeholders:
`s: &[u8]`, the last byte `s@[s.len() - 1]`.

| Experiment | Verifier |
|---|---|
| probe `return None;` | ✗ postcondition `r is Some <==> s.len() >= 1,` · ✘ `r is Some` |
| probe `return Some(s[0]);` | ✗ postcondition `r is Some ==> r->Some_0 == s@[s.len() - 1],` · ✘ `r.0 == old(s).view().index(old(s).len%returns_clause_autospec() - 1)` |

The two probes fail different clauses: the wrong variant fails the `<==>`, the wrong payload
fails the `==>`. In the exercise the boundary case is `off + 2 == buf.len()`, where the field
ends exactly at the end of the buffer and must be read.

### A bounds test that cannot overflow

**R3 · `s.len() >= k && off <= s.len() - k`** changes the **goal list**. The natural test
`off + k <= s.len()` computed in exec code adds the overflow goal `off + k <= usize::MAX`, which
fails for an `off` chosen by an attacker. In C the sum wraps to a small number, the test passes,
and the code reads out of bounds. Moving `k` across, `off <= s.len() - k`, means the same over the
integers and adds nothing. Its subtraction underflows when `s.len() < k`, so the length test goes
first, on the left of `&&`: the right side is evaluated, and its goals checked, only when the left
side holds. When it fails the result is `false`, which is right: a buffer shorter than `k` holds
no `k`-byte field. Placeholders: `s: &[u8]`, `off: usize`, `k = 4` (a 4-byte field such as an IPv4
address).

| Experiment | Verifier |
|---|---|
| probe `return off + 4 <= s.len();` | ✗ overflow `return off + 4 <= s.len();` · ✘ `off + 4 < 18446744073709551616` |
| off R3 `s.len() >= 4 &&` | ✗ overflow `off <= s.len() - 4` · ✘ `0 <= tmp% - 4` |

The exercise is this test with `k = 2`, used as the condition of an `if`.

### Two bytes make a 16-bit value

**R4 · exec `hi * 256 + lo`** changes the **goal list**: it adds an overflow goal, met only with a
bound on each part. A widening cast keeps the old range: `lo as u16` of a byte `lo: u8` is known to
be at most 255, with no step. A value that is a `u16` from the start needs its bound from
elsewhere, here a `requires`. In `u8` the arithmetic overflows (`lo * 2` already can), and `256`
does not even fit in a `u8`. So widen first, then multiply. Placeholders: an 802.1Q VLAN ID,
12 bits: `hi: u16`, the low 4 bits of the tag's first byte (`hi < 16`, already masked), times 256,
plus the second byte `lo: u8`.

| Experiment | Verifier |
|---|---|
| off R4 `hi < 16,` | ✗ postcondition `r < 4096,` · ✗ overflow `hi * 256 + lo as u16` · ✘ `r < 4096` |
| probe `assert((lo as u16) <= 255);` | ✓ known |
| probe `let bad: u8 = lo * 2;` | ✗ overflow `let bad: u8 = lo * 2;` · ✘ `lo * 2 < 256` |

In the exercise both parts are widened bytes, so both bounds are free, and the largest value is
`255 * 256 + 255 == 0xFFFF`, exactly `u16::MAX`.

## Traps

- **`off + 2 <= buf.len()` is the bug, not the fix** (R3). It is the classic out-of-bounds read
  pattern: in C a huge `off` wraps the sum, and the check passes. Verus reports it as an
  overflow. `off + 1 < buf.len()` has the same problem.
- **`buf.len() - 2` can underflow too** (R3): a buffer may hold 0 or 1 bytes. Test
  `buf.len() >= 2` first, on the left of the `&&`.
- **Read inside the test** (R1). `let hi = buf[off];` above the `if` is an index error, even though
  the value is used only when the test passes.
- **`<=`, not `<`** (R2). A field that ends exactly at the end of the buffer (`off + 2 ==
  buf.len()`) must be read; `off < buf.len() - 2` returns `None` there.
- **High byte first.** `buf[off]` is multiplied by 256; swapping the two bytes reads the field
  little-endian and fails the payload clause.
- **`<< 8 |` instead of `* 256 +` fails** the payload clause: exec shifts and bitwise or have no
  arithmetic meaning without a `by (bit_vector)` assert. `* 256 +` needs none.
- **Widen before multiplying** (R4): `buf[off] * 256` in `u8` is rejected before verification
  ("integer literal out of range U(8)"). `(buf[off] as u32 * 256 + buf[off + 1] as u32) as u16`
  also verifies: a narrowing cast is exact when the value is known to fit.
- **Other correct tests:** `off < buf.len() && off + 1 < buf.len()` verifies (after the first test,
  `off + 1` cannot overflow), and so does `match off.checked_add(2) { Some(e) => e <= buf.len(),
  None => false }`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a byte of a slice, in bounds | `s[i]` with `i < s.len()` known; its value is `s@[i as int]` | R1 |
| an optional result | `ensures r is Some <==> P, r is Some ==> r->Some_0 == e` | R2 |
| `off + k <= s.len()` without overflow | `s.len() >= k && off <= s.len() - k` | R3 |
| a 16-bit value from two bytes | `(hi as u16) * 256 + lo as u16` | R4 |
| a big-endian 16-bit field (spec) | `be16(b, i) = b[i] * 256 + b[i + 1]` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
