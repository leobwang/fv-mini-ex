# E120 · End-around carry: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `u8`/`u16`/`u32`,
`spec fn`, `x as int`. **New here:** widening before an exec addition, a narrowing cast that is
exact only when the value fits, what each branch of an exec `if` knows, and the topic's
one's-complement addition `oc_add` with its end-around carry.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E120` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range (tree: `x + y < 256` for `u8`), or an exec `-` on an unsigned type may go below 0 (tree: `0 <= x - y`) | widen the operands first (R1); subtract only in a branch whose condition rules out underflow (R3) |
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | for some inputs the returned value differs from the spec, or the verifier does not know its value | check each branch against the spec's branch (R3); make sure every narrowing cast is applied to a value known to fit (R2) |
| note: recommendation not met: value may be out of range of the target type | printed beside a failure that involves a narrowing cast `as u16`/`as u8` whose value may not fit: its result is then unknown | cast only a value known to fit (R2); `#[verifier::truncate]` only silences the note |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `oc_add_exec`

Statement: the **Internet checksum** (RFC 1071), used by IPv4, TCP and UDP headers, adds 16-bit
words in **one's complement**. When `a + b` exceeds `0xFFFF`, the carry out of bit 15 (worth
`2^16`) is not thrown away but added back in at bit 0: the **end-around carry**. The sum is then
`a + b - 2^16 + 1 = a + b - 0xFFFF`. The frozen `spec fn oc_add(a, b)` says this over `int`, where
nothing overflows. For words `a, b <= 0xFFFF` the sum is at most `0x1FFFE`, so `oc_add(a, b)` is at
most `0xFFFF` again, and it equals `a + b` modulo `0xFFFF`. Return the `u16` `r` with
`r == oc_add(a, b)`. Only the addition of two words is in scope here; summing a buffer and taking
the final complement come in later problems of this topic, which reuse `oc_add`.

### Adding without overflow

**R1 · widening `x as u16`** (from `u8`) changes the **goal**: exec `x + y` on `u8` adds the
overflow goal `x + y < 256`, which nothing guarantees for arbitrary bytes. Widen **both** operands
first: `x as u16 + y as u16` is at most 510, so its overflow goal (below `2^16`) holds. A cast
applies to its own operand only: `(x + y) as u16` still adds in `u8` and keeps the `u8` overflow
goal. Placeholders: `x y: u8`, the result `z: u16`. In the exercise the same step goes from `u16`
to `u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = x + y;` | ✗ overflow `let bad: u8 = x + y;` · ✘ `x + y < 256` |
| probe `let bad: u16 = (x + y) as u16;` | ✗ overflow `let bad: u16 = (x + y) as u16;` · ✘ `x + y < 256` |

### Casting back down

**R2 · a narrowing cast `s as u8`** (from `u16`) changes the **context**: the result is some `u8`,
and it equals `s` only when `s` is known to fit (`s < 256`). Otherwise its value is unknown (not
even known to be `s % 256`). There is no overflow error at the cast: the `ensures` that needs the
value fails instead, with the note "value may be out of range of the target type". Placeholders:
`s: u16` with `requires s < 256`, the result `r: u8`.

| Experiment | Verifier |
|---|---|
| off R2 `s < 256,` | ✗ postcondition `r == s` |

### One branch per case

**R3 · `if c { … } else { … }`** changes the **context**: `c` is known in the then-branch and `!c`
in the else-branch. So `x - y` on an unsigned type, whose underflow goal is `0 <= x - y`, is safe
under `if x >= y`. An `if` in the `ensures`, or in a non-recursive `spec fn` it calls, is split the
same way, so each branch of the code is checked against the matching branch of the spec.
Placeholders: `x y: u16`, the distance `d: u16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = x - y;` | ✗ overflow `let bad: u16 = x - y;` · ✘ `0 <= x - y` |
| probe `assert(x >= y);` | ✓ known |
| probe `assert(x < y);` | ✓ known |

The first probe sits before the `if`, the second in the then-branch, the third in the else-branch.

### Worked combinations

**W1 · R1 + R3 + R2:** addition modulo the prime 251 on bytes, `mod_add(x, y) = x + y - 251` when
`x + y >= 251` and `x + y` otherwise, for residues below 251. Widen to `u16` so the sum cannot
overflow (R1); subtract the modulus only in the branch where the sum has reached it (R3); then the
value is below 251 and the cast back to `u8` is exact (R2). `mod_add` is not recursive, so the
verifier unfolds it by itself: the `ensures` is its if-then-else.

| Experiment | Verifier |
|---|---|
| probe `return (s - 251) as u8;` | ✗ overflow `return (s - 251) as u8;` · ✘ `0 <= s - 251` |
| probe `assert(mod_add(250, 250) == 249);` | ✓ known |
| off W1 `t = s - 251;` | ✗ postcondition `r as int == mod_add(a as int, b as int),` |
| probe `assert(t < 251);` | ✓ known |

The first probe skips the `if`: the subtraction may underflow. The second shows that a
non-recursive `spec fn` is evaluated on constants. The last shows the value fits before the cast.
The exercise is W1 with `u16` words widened to `u32`, and a different case split: the carry case
is `s > 0xFFFF` and subtracts `0xFFFF`, not `s >= 251` and `251`. The branches can return their
value directly, with no `let mut`.

## Traps

- **`a + b` on `u16` overflows** for large words ("possible arithmetic underflow/overflow"). Widen
  both operands, `a as u32 + b as u32`; `(a + b) as u32` still adds in `u16` (R1).
- **The carry is added back, not dropped.** Subtracting `0x10000` (2^16) is ordinary addition mod
  2^16 and fails the postcondition; the end-around carry subtracts `0xFFFF` (2^16, then + 1).
- **The boundary is `> 0xFFFF`, not `>= 0xFFFF`.** A sum of exactly `0xFFFF` has no carry, and
  `oc_add` keeps it as `0xFFFF` (one's-complement "negative zero"); `>=` would turn it into 0.
- **A narrowing cast never reports overflow.** `s as u16` on a value that may not fit has an
  unknown result, and the failure appears at the postcondition with the note "value may be out of
  range of the target type" (R2).
- **Folding the carry with bit operations**, `((s & 0xFFFF) + (s >> 16)) as u16`, computes the same
  value, but the verifier does not know what `&` and `>>` mean arithmetically without a
  `by (bit_vector)` step: it reports an overflow and a failed postcondition. The `if` form needs no
  proof.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add two `u16` without overflow | `let s: u32 = a as u32 + b as u32;` (widen each operand) | R1 |
| a narrowing cast that keeps the value | `v as u16` where `v <= 0xFFFF` is known | R2 |
| a subtraction that cannot underflow | `if s > K { s - K } else { … }` | R3 |
| follow a spec fn's case split | one exec `if` with the same condition; each branch meets its spec branch | R3, W1 |
| one's-complement add of two words | `oc_add(a, b) = if a + b > 0xFFFF { a + b - 0xFFFF } else { a + b }` | Part 1 |
| end-around carry | subtract `0xFFFF` (drop 2^16, add 1), never `0x10000` | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
