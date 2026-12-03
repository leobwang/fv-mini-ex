# E058 · Fixed-size arrays: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u16`/`u32`, `Vec` and its view
`v@`, widening with `as`. E055 (*Zero a mutable slice*): `s[i] = x` through a `&mut [u64]`,
`old(s)` and `final(s)`. **New here:** fixed-size arrays `[T; N]`: the view `a@`, reading `a[i]`,
writing `a[i] = x` through `&mut [T; N]`, and array literals `[0u8; 4]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E058` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not met: index in bounds for this access | the verifier does not know that the index of `a[i]` is below the array's length `N` | a `requires`, invariant or test that gives `i < N` (R1); a constant index below `N` needs nothing |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | widen with `as` before the arithmetic (W1); do not use `<<` in place of `*` |
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing write (R2) or term (W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `length(a)` for the array's length, `index(a, k)` for `a[k]`, `tmp%` for
an index it has already evaluated, and `clip(u16, e)` for `e as u16`.

---

## Part 1 · `le_u32`

Statement: for `b: [u8; 4]`, return the `u32` whose little-endian bytes are `b`:
`r == b@[0] + 256 * b@[1] + 65536 * b@[2] + 16777216 * b@[3]` (the multipliers are `2^8`, `2^16`,
`2^24`). The spec is in `int`, so the learner must show the machine arithmetic computes it without
overflow; the largest value, all four bytes 255, is exactly `2^32 - 1`.

### Reading an array

**R1 · `a: [T; N]`, `a@` and `a[i]`** change the **context** and the **goal**. The length `N` is
part of the type, so `a@.len() == N` (also written `a.len() == N`) is known everywhere, with no
`requires`. `a[i]` reads entry `i`, whose value is `a@[i]` in specs, and adds the goal `i < N`
(index in bounds). A constant index below `N` meets that goal at once; a variable index needs a
fact such as `requires i < N`. Placeholders: `a: [u64; 4]`, `i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `i < 4,` | ✗ precondition `a[i]` · ✘ `tmp% < (length(a))` |
| probe `assert(a@.len() == 4);` | ✓ known |
| probe `assert(a.len() == 4);` | ✓ known |
| probe `let c = a[3];` | ✓ known |
| probe `let c = a[i + 1];` | ✗ precondition `let c = a[i + 1];` · ✘ `tmp% < (length(a))` |

### Worked combinations

**W1 · R1 + widening:** a weighted sum `a@[0] + 10 * a@[1]` of `a: [u8; 2]`, returned as `u16`.
`u8` arithmetic overflows at 256, so each entry is widened with `as u16` before any `+` or `*`. A
variable times a literal (`10 * x`) is linear, and the verifier bounds it by itself
(`255 + 10 * 255` fits in `u16`). A shift is different: `x << 3` has no arithmetic meaning for the
verifier, so it cannot bound a sum that uses it, even though `(x << 3) + (x << 1)` is `10 * x`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = a[0] + a[1];` | ✗ overflow `let bad: u8 = a[0] + a[1];` · ✘ `tmp% + index(a, tmp%) < 256` |
| off W1 `r = r + 10 * (a[1] as u16);` | ✗ postcondition `r == a@[0] + 10 * a@[1],` |
| probe `r = a[0] as u16 + ((a[1] as u16) << 3) + ((a[1] as u16) << 1);` | ✗ overflow `r = a[0] as u16 + ((a[1] as u16) << 3) + ((a[1] as u16) << 1);` · ✘ `tmp% + (clip(u16, index(a, tmp%)) << 3) < 65536` |

The shift probe reports two overflow errors on its line, one per `+` the verifier could not bound.
The exercise is W1 with four entries, `u32`, and the multipliers `1, 256, 65536, 16777216`.

## Part 2 · `put_last`

Statement: for `b: &mut [u8; 4]` and `x: u8`, overwrite entry 3 with `x` and leave the other
entries alone: `final(b)@ == old(b)@.update(3, x)`.

### Writing an array

**R2 · `a[i] = x` on `a: &mut [T; N]`** changes the **context**: afterwards `a@` is the `a@` from
before the line with entry `i` replaced by `x`, that is `.update(i, x)`. Every other entry is
unchanged, and the length is still `N` (it is in the type, so unlike a `&mut` slice in a loop,
E055, it never needs restating). The write adds the goal `i < N`, as in R1. In the body `a` is the
current value and `old(a)` the value at entry; in `ensures`, `final(a)` is the value at exit.
Placeholders: `a: &mut [u64; 4]`.

| Experiment | Verifier |
|---|---|
| probe `assert(a@ == old(a)@);` | ✓ known |
| off R2 `a[1] = 7;` | ✗ postcondition `final(a)@ == old(a)@.update(1, 7),` |
| probe `assert(a@[1] == 7);` | ✓ known |
| probe `assert(a@[0] == old(a)@[0]);` | ✓ known |

### Worked combinations

**W2 · an array literal + R2:** `[0u8; 4]` is an array of four zeros, and its view is known entry
by entry; `[1u8, 2, 3]` lists the entries instead. A local array declared `let mut` is written like
a `&mut` one, and returned by value (arrays of `u8` are `Copy`).

| Experiment | Verifier |
|---|---|
| probe `assert(r@ == seq![0u8, 0, 0, 0]);` | ✓ known |
| off W2 `r[3] = 9;` | ✗ postcondition `r@ == seq![0u8, 0, 0, 9],` |

The exercise needs only R2: one write.

## Traps

- **`b[i]` in code, `b@[i]` in specs.** The `ensures` speak about the view `b@: Seq<u8>`; the body
  reads the array itself (R1).
- **Widen before the arithmetic** (W1). `b[0] + b[1]` is `u8` arithmetic and overflows at 256;
  `b[0] as u32 + b[1] as u32` cannot. Without the casts, `256 * b[1]` is rejected outright:
  "integer literal out of range U(8)", since 256 is not a `u8`.
- **No shifts.** `(b[1] as u32) << 8` is `256 * b[1]`, but the verifier does not know that: in
  `le_u32` it reports "possible arithmetic underflow/overflow" on the sums (W1). Multiply by the
  constant instead; shifts need `by (bit_vector)`, which this exercise does not need.
- **No array patterns.** `let [b0, b1, b2, b3] = b;` is rejected: "The verifier does not yet support
  the following Rust feature: slice patterns". Index the array.
- **`from_le_bytes` is banned.** At this pin `u32::from_le_bytes` is not supported by Verus anyway,
  and `vstd::bytes::u32_from_le_bytes` has a closed spec that does not give the formula, so neither
  shortcut verifies; the ban keeps it that way.
- **The index goal comes from the length in the type.** `b[3]` needs nothing; `b[4] = x` gives
  "precondition not met: index in bounds for this access".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an array type with its length | `[u8; 4]` | R1 |
| the array as a sequence, in specs | `a@`, `a@[i]`, `a@.len() == 4` | R1 |
| read entry `i` (goal `i < N`) | `a[i]` | R1 |
| write entry `i` through `&mut [T; N]` (goal `i < N`) | `a[i] = x;` gives `a@ == old(a)@.update(i, x)` | R2 |
| a byte times a constant, without overflow | `256 * (b as u32)`: widen first, then a literal multiplier | W1 |
| an array literal | `[0u8; 4]` (all zeros), `[1u8, 2, 3]` (listed) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
