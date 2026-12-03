# E084 · Wraparound-safe timer comparison: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u16`/`u32`, arithmetic in
spec code on `int`. E040 (*Ghost argument*): a parameter `Ghost(k): Ghost<T>` is a spec value that
`requires`/`ensures` can use and exec code cannot read. E043 (*Wrapping hash step*): the wrapping
methods and hex literals for powers of two. **New here:** modeling a w-bit hardware counter as the
true time modulo 2^w, with the true time as a ghost `int`; `wrapping_sub`; window preconditions,
which turn a difference known only modulo 2^w into an exact count or a sign.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E084` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the value returned is not known to be the one the clause describes | the operation that produces it (R2), or the `requires` fact it rests on (R1, R3, R4) |
| possible arithmetic underflow/overflow (on an exec `x - y`) | nothing in the context rules out `x < y`, so the result may leave the type's range | `x.wrapping_sub(y)` when the modular difference is what you want (R2) |
| assertion failed | the asserted fact is not known there; for a counter, often because it is false once the counter wraps | the window that makes it true (R3, R4) |
| error: cannot access spec-mode place in executable context | exec code read a ghost value such as `ta`, a compile error | compute from the readings `a`, `b` only |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast such as `d as i32`; its value is unknown when `d` does not fit | compare `d` against the half-range instead (Traps) |

In the ✔/✘ tree, `old(e)` is the parameter `e` as it was passed in, and Verus writes hex literals in
decimal: `65536` is `0x1_0000`, `32768` is `0x8000`. For a `<==>` postcondition the tree has two
parts, `r ==> …` and `… ==> r`, one per direction.

---

## Part 1 · `time_after`

Statement: Linux's `time_after(a, b)` on a 32-bit jiffies counter. `a` and `b` are two readings of
a counter that counts up by one per tick and wraps from `0xFFFF_FFFF` to `0`. Their true times `ta`,
`tb` are ghost `int`s that never wrap, and the `requires` tie each reading to its true time:
`a == ta % 0x1_0000_0000` (2^32). The true times are less than 2^31 (`0x8000_0000`) ticks apart.
Return `true` exactly when `a` is the later reading, `ta > tb`. The body sees only `a` and `b`.

### The counter model

**R1 · the counter model `c == t % 0x1_0000`** in `requires` changes the **context**: a reading `c`
of a 16-bit counter is the true time `t` reduced modulo 2^16. `t` is a ghost `int` that never
wraps, so the model holds however long the system has run, and the `requires` is the only link
between the runtime `c` and `t`. In the guide `t` lies in the counter's second lap,
`0x1_0000 <= t < 0x2_0000`, so the reading is `t` minus one lap. Placeholders: `c: u16`, the ghost
`t: int`.

| Experiment | Verifier |
|---|---|
| off R1 `c == t % 0x1_0000,` | ✗ postcondition `r == t - 0x1_0000,` |
| probe `assert(c == t);` | ✗ unknown |

`c == t` is false here: after the first wrap a reading is never the true time.

### The difference of two readings

**R2 · `x.wrapping_sub(y)`** changes the **context**: its result is `(x as int - y as int) % 0x1_0000`
for `u16` (`0x1_0000_0000` for `u32`), the exact difference reduced into `0 .. 0x1_0000`. That is
`x - y` when `x >= y`, and `x - y + 0x1_0000` when `x < y`. It adds no overflow goal, unlike an
exec `x - y`. Spec `%` with a positive modulus always gives a result in `0 .. modulus`, even for a
negative left side. Placeholders: `x, y: u16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = x - y;` | ✗ overflow `let bad: u16 = x - y;` · ✘ `0 <= x - y` |
| off R2 `r = x.wrapping_sub(y);` | ✗ postcondition `r == (x as int - y as int) % 0x1_0000,` |
| probe `assert(x < y ==> r == x as int - y + 0x1_0000);` | ✓ known |

**R3 · a window `0 <= tb - ta < 0x1_0000`** in `requires` changes the **context**. Without any
window the verifier already knows, from R1 and R2, that the wrapped difference of two readings is
the true difference modulo 2^16: `b.wrapping_sub(a) == (tb - ta) % 0x1_0000`. With the window that
reduction does nothing, so the wrapped difference is the exact number of ticks elapsed, even when
the counter wrapped between the readings. Placeholders: readings `a, b: u16`, ghost true times
`ta, tb: int`.

| Experiment | Verifier |
|---|---|
| off R3 `0 <= tb - ta < 0x1_0000,` | ✗ postcondition `d == tb - ta,` |
| probe `assert(d == (tb - ta) % 0x1_0000);` | ✓ known |
| probe `assert(b >= a);` | ✗ unknown |

The last probe is why the raw readings cannot be compared: `b` was read later, yet it can be the
smaller value (`a == 0xFFF0`, `b == 0x0010` after a wrap).

### From a difference mod 2^w to a sign

**R4 · a half-range window `-0x8000 < e < 0x8000`** in `requires` changes the **context**:
`e % 0x1_0000` then determines the sign of `e`. A negative `e` lands in the upper half
`0x8000 .. 0x1_0000`, a nonnegative `e` in the lower half `0 .. 0x8000`. Without the window, `e`
and `e - 0x1_0000` reduce to the same value, so no test on `e % 0x1_0000` can tell them apart.
Placeholders: `e: int`, a difference of true times.

| Experiment | Verifier |
|---|---|
| off R4 `requires -0x8000 < e < 0x8000,` | ✗ postcondition `e < 0 <==> e % 0x1_0000 >= 0x8000,` · ✘ `old(e) % 65536 >= 32768` · ✘ `old(e) < 0` |
| probe `assert(0x8000int % 0x1_0000 == (-0x8000int) % 0x1_0000);` | ✓ known |

The probe is why the window is strict: `0x8000` and `-0x8000` have the same reduction, so times
exactly half the range apart are indistinguishable.

The exercise combines them at 32 bits: the readings follow R1's model, `b.wrapping_sub(a)` is
`(tb - ta) % 0x1_0000_0000` (R2, R3's first probe), and the spec's window `|ta - tb| < 2^31` is
R4's, so the sign of `tb - ta` is read from which half of the `u32` range that value is in.

## Traps

- **Comparing the readings directly (`a > b`) is wrong** once the counter wraps between them (R3's
  `b >= a` probe). Only their difference carries the order.
- **An exec `b - a` underflows** when `b < a`, which happens after every wrap. Use
  `b.wrapping_sub(a)` (R2).
- **Linux writes `(long)(b - a) < 0`**, a reinterpreting cast to a signed type. In Verus
  `d as i32` of a `d >= 2^31` has an unknown value (a "recommendation not met" note, then
  "postcondition not satisfied"). Compare against the half-range, `0x8000_0000`, instead (R4).
- **Mind the direction and equal times.** `time_after` is strict: equal times give `false`. The
  difference `b - a` is in the upper half exactly when `a` is later; `a.wrapping_sub(b) < 0x8000_0000`
  answers `true` for equal times and fails the postcondition.
- **The ghost times cannot be read in the body** (`let e = ta;` is the compile error "cannot access
  spec-mode place in executable context"). The body works on `a` and `b` alone; `ta`, `tb` exist
  only to state what the result means.
- **`^` is XOR, not a power.** Write powers of two as hex literals: `0x1_0000_0000` (2^32),
  `0x8000_0000` (2^31).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a w-bit counter reading of true time `t` | `requires c == t % 0x1_0000_0000` with `Ghost(t): Ghost<int>` | R1 |
| a difference that wraps instead of underflowing | `x.wrapping_sub(y)` | R2 |
| what the verifier knows about it | `r == (x as int - y as int) % 0x1_0000_0000` for `u32` | R2 |
| the wrapped difference of two readings | `b.wrapping_sub(a) == (tb - ta) % 0x1_0000_0000` (automatic) | R3 |
| elapsed ticks, exactly | window `0 <= tb - ta < 0x1_0000_0000`; then `b.wrapping_sub(a) == tb - ta` | R3 |
| the sign of a difference known mod 2^w | window `-2^(w-1) < e < 2^(w-1)`; then `e < 0 <==> e % 2^w >= 2^(w-1)` | R4 |
| 2^32 / 2^31 in a spec | `0x1_0000_0000` / `0x8000_0000` | R1, R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
