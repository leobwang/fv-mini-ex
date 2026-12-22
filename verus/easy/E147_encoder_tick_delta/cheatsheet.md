# E147 · Signed tick delta of a wrapping encoder: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `if`/`else`, `u8`/`u16`/
`i16`/`i32`, `as` casts, arithmetic in spec code on `int`. E040 (*Ghost argument*): a parameter
`Ghost(k): Ghost<T>` is a spec value that exec code cannot read. E084 (*Wraparound-safe timer
comparison*): a counter reading is the true value mod 2^w. **New here:** a counter that runs both
ways, and recovering the exact signed move, not only its sign, from two readings. This topic models
every wrapping hardware counter this way: ghost true counts, readings mod 2^w, and a window on how
far the count moves between two readings.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E147` checks that.
To try a variant of the exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the returned value is not known to be the true move; often it is wrong by one lap, 2^w | the wrapped difference (R2), then the branch on its upper half (R3) |
| possible arithmetic underflow/overflow, tree `0 <= x - y` ✘ | an exec `-` on an unsigned type may go below 0 | `x.wrapping_sub(y)` for a difference of readings (R2); a signed wider type to subtract a whole lap (R4) |
| assertion failed | the asserted fact is not known there; about raw readings, often because it is false after a wrap | state it about the residue mod 2^w (R2, R3) |
| note: recommendation not met: value may be out of range of the target type | a cast such as `m as i16` whose value may not fit; its result is then unknown | branch, then widen (R4) |
| integer literal out of range U(16) | `m - 0x1_0000` with `m: u16`: the literal itself does not fit in `u16` | widen `m` first: `m as i32 - 0x1_0000` (R4) |
| cannot access spec-mode place in executable context | exec code read a ghost value such as `tc`, a compile error | compute from `prev` and `cur` only |

In the ✔/✘ tree, `old(e)` is the parameter `e` as it was passed in, `clip(u16, e)` is `e as u16`, and
hex literals appear in decimal: `256` is `0x100`, `65536` is `0x1_0000`.

---

## Part 1 · `tick_delta`

Statement: a wheel encoder drives a 16-bit hardware counter (an STM32 timer in encoder mode, counter
value only). It counts up when the wheel turns forward and down when it turns backward, and wraps
at both ends of `0 .. 0xFFFF`. `prev` and `cur` are two readings, and the ghost `int`s `tp` and `tc`
are the true tick counts at those moments, which never wrap: `prev == tp % 0x1_0000` and
`cur == tc % 0x1_0000`, where `0x1_0000` is 2^16. Between the readings the wheel moves less than
half a lap of the counter, `-0x8000 < tc - tp < 0x8000`. Return the signed move `d == tc - tp` as an
`i32`: positive forward, negative backward.

### The counter model

**R1 · the counter model `c == t % 0x100`** in `requires` changes the **context**: a reading `c` of an
8-bit counter is the true count `t` reduced modulo 2^8, and this is the only link between the two.
Spec `%` with a positive modulus is never negative, so the model also covers a wheel that has turned
backward past its start: `t == -1` reads `0xFF`. In the guide `t` lies in the lap below zero, so the
reading is `t + 0x100`. Placeholders: `c: u8`, the ghost `t: int`.

| Experiment | Verifier |
|---|---|
| off R1 `c == t % 0x100,` | ✗ postcondition `r == t + 0x100,` |
| probe `assert(c == t);` | ✗ unknown |

### The difference of two readings

**R2 · `x.wrapping_sub(y)`** changes the **context**: its result is `(x - y) % 0x100` for `u8`
(`% 0x1_0000` for `u16`), with no overflow goal. For two readings of a counter that is the true move
modulo 2^8, `(tb - ta) % 0x100`, whether or not the counter wrapped in between; the verifier gets
there from R1's model without help. The plain difference `b - a`, which exec code gets by widening
first (`b as i32 - a as i32`), is off by `0x100` whenever the counter wrapped. Placeholders:
readings `a, b: u8`, ghost true counts `ta, tb: int`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = b - a;` | ✗ overflow `let bad: u8 = b - a;` · ✘ `0 <= b - a` |
| off R2 `m = b.wrapping_sub(a);` | ✗ postcondition `m == (tb - ta) % 0x100,` |
| probe `assert(b - a == tb - ta);` | ✗ unknown |

### From a residue to a signed number

**R3 · a half-range window `-0x80 < e < 0x80`** in `requires` changes the **context**: the residue
`e % 0x100` then determines `e` itself. A residue in the lower half `0 .. 0x80` is `e`; a residue in
the upper half `0x80 .. 0x100` is `e + 0x100`, so `e` is the residue minus one lap. Without the
window, `e` and `e + 0x100` have the same residue, and nothing computed from it can tell them apart.
Placeholders: `e: int`, a difference of true counts.

| Experiment | Verifier |
|---|---|
| off R3 `-0x80 < e < 0x80,` | ✗ postcondition `e % 0x100 < 0x80 ==> e == e % 0x100,` · ✗ postcondition `e % 0x100 >= 0x80 ==> e == e % 0x100 - 0x100,` · ✘ `old(e) == old(e) % 256` · ✘ `old(e) == old(e) % 256 - 256` |
| probe `assert(e == e % 0x100);` | ✗ unknown |
| probe `assert(0x80int % 0x100 == (-0x80int) % 0x100);` | ✓ known |

The last probe is why the window is strict on both sides: a move of exactly half a lap forward and
one of half a lap backward give the same readings.

### Computing the negative value

**R4 · widening to a signed type, `raw as i16`** from a `u8`, changes the **context**: every `u8` fits
in `i16`, so the value is exact, and `raw as i16 - 0x100` cannot overflow. An unsigned type is not
enough, however wide, because the result is negative. The same-width cast `raw as i8` is no
shortcut: Verus knows its value only for `raw < 0x80`, and not the two's-complement value above
that. Placeholders: `raw: u8`, a sensor's signed temperature stored as a byte, with `raw >= 0x80`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = raw as u16 - 0x100;` | ✗ overflow `let bad: u16 = raw as u16 - 0x100;` · ✘ `0 <= clip(u16, raw) - 256` |
| probe `return raw as i8 as i16;` | ✗ postcondition `v == raw - 0x100,` |
| off R4 `v = raw as i16 - 0x100;` | ✗ postcondition `v == raw - 0x100,` |

The exercise uses all four at 16 bits: R1's model for both readings, R2 for their difference, R3 to
decide which half means backward, and R4 (from `u16` to `i32`) to return the negative value.

## Traps

- **`cur as i32 - prev as i32` works until the counter wraps** (R2's last probe). On a real robot the
  bug shows up as a sudden jump of 65536 ticks in the odometry.
- **C firmware writes `(int16_t)(cur - prev)`.** In Verus `m as i16` of an `m >= 0x8000` has an unknown
  value, so the postcondition fails. Branch and subtract 2^16 instead (R3, R4).
- **Widen before subtracting.** `m - 0x1_0000` with `m: u16` is rejected ("integer literal out of
  range U(16)"), and in `u32` it underflows. Subtract in `i32`.
- **Mind the direction.** `prev.wrapping_sub(cur)` gives the negated move and fails the postcondition.
- **The window is an assumption about the robot, not about the code**: read the counter often enough
  that the wheel cannot move half a lap in between. After a faster move the result is wrong
  by a multiple of 65536, and no code that sees only the two readings can detect it.
- **The ghost counts cannot be read in the body.** `let e = tc;` is a compile error. `tp` and `tc`
  exist only to say what the result means.
- **`^` is XOR, not a power.** Write powers of two as hex literals: `0x1_0000` (2^16), `0x8000` (2^15).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a w-bit counter reading of the true count `t` | `requires c == t % 0x1_0000` with `Ghost(t): Ghost<int>` | R1 |
| the difference of two readings | `b.wrapping_sub(a)`, known to be `(tb - ta) % 0x1_0000` | R2 |
| read a residue `m` as a signed move | under `-0x8000 < e < 0x8000`: `e == m` if `m < 0x8000`, else `e == m - 0x1_0000` | R3 |
| a negative result from an unsigned value | widen to a signed type first: `x as i32 - K` | R4 |
| 2^16 / 2^15 | `0x1_0000` / `0x8000` | R1, R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
