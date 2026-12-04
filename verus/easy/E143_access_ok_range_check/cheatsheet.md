# E143 · access_ok without wraparound: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `u32`/`u64`, `bool`.
**New here:** a `const` used by both the code and the spec, a range test that cannot overflow,
the two directions of a `bool` result specified with `<==>`, and `&&` as a guard for a
subtraction. This topic's user address space `[0, TASK_SIZE)` is introduced here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E143` checks that.
To try a variant of the exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, tree `x + y < 18446744073709551616` ✘ | an exec `+` may pass `u64::MAX` | do not add: move one side across the comparison (R2) |
| possible arithmetic underflow/overflow, tree `0 <= c - y` ✘ | an exec `-` may go below 0 (Verus uses the same message for underflow) | a test `y <= c` in front of it, joined with `&&` (R4), or a `requires` (R2) |
| postcondition not satisfied, tree `r ==> P` / `P ==> r` | the returned `bool` is wrong in at least one case: too strict, too loose, or wrapped | compare the test with `P` at the boundary (R3) |
| cannot read const with mode spec | exec code used a `spec const` | declare it `const` (R1) |

In the ✔/✘ tree a const appears as a call, `TASK_SIZE()`, and a parameter `addr` as `old(addr)`.

---

## Part 1 · `access_ok`

Statement: Linux checks every user pointer a system call receives with `access_ok(addr, len)`
before touching it. The user range `[addr, addr + len)` must lie in user space `[0, TASK_SIZE)`,
where `TASK_SIZE = 0x0000_7fff_ffff_f000` is x86-64's `TASK_SIZE_MAX`, `2^47 - 4096` (the last
page below `2^47` is left unmapped). Return true exactly when `addr + len <= TASK_SIZE`, added as
integers. So `len = 0` at `addr = TASK_SIZE` passes, as in Linux. The user chooses both
arguments, so there is no `requires`. The copy problems of this topic (`copy_from_user`,
`strncpy_from_user`, `readv`) reuse `TASK_SIZE` and this check.

### The limit

**R1 · a `const` item** changes the **context**: its value is known everywhere, in exec code,
where it is a machine integer like any other, and in spec code (`requires`, `ensures`,
`assert`). A `spec const` is usable only in spec code: exec code that reads one is rejected
before verification with "cannot read const with mode spec". A limit that the code tests is
therefore a plain `const`. Placeholders: `PIPE_BUF: u32 = 4096`, POSIX's atomic pipe-write limit.

| Experiment | Verifier |
|---|---|
| probe `assert(PIPE_BUF == 4096);` | ✓ known |

### A test that cannot overflow

**R2 · an exec `+` inside a test** changes the **goal list**: `used + n <= PIPE_BUF` computed in
exec code adds the overflow goal `used + n < 2^32`, which fails for a large `n`, even though the
answer would then simply be false. `wrapping_add` has no overflow goal, but its value is
`(used + n) % 2^32`: a huge `n` wraps to a small sum and passes, which is the C bug the exercise
is named after. Moving `used` across, `n <= PIPE_BUF - used`, means the same as integers and adds
nothing; the subtraction is safe because the `requires` puts `used <= PIPE_BUF` in the context.
Placeholders: `used`, `n: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `used <= PIPE_BUF,` | ✗ overflow `n <= PIPE_BUF - used` · ✘ `0 <= PIPE_BUF() - used` |
| probe `let bad: bool = used + n <= PIPE_BUF;` | ✗ overflow `let bad: bool = used + n <= PIPE_BUF;` · ✘ `used + n < 4294967296` |
| probe `return used.wrapping_add(n) <= PIPE_BUF;` | ✗ postcondition `r <==> used + n <= PIPE_BUF,` · ✘ `old(used) + old(n) <= PIPE_BUF()` |

The exercise has no `requires`, so its subtraction needs the guard of R4 instead.

### Both directions of the answer

**R3 · `ensures r <==> P`** on a `bool` result changes the **goal list**: two goals at every
return, `r ==> P` (never accept wrongly) and `P ==> r` (never reject wrongly). A constant
`false` meets the first and fails the second, and so does a test that is too strict at the
boundary, `<` for `<=`. The tree prints both directions; for a wrong `false` it may mark both ✘.
Placeholders: `n: u32`.

| Experiment | Verifier |
|---|---|
| probe `return n < PIPE_BUF;` | ✗ postcondition `r <==> n as int <= PIPE_BUF as int,` · ✘ `old(n) <= PIPE_BUF()` |
| probe `return false;` | ✗ postcondition `r <==> n as int <= PIPE_BUF as int,` · ✘ `old(n) <= PIPE_BUF()` |

In the exercise the boundary case is `len == TASK_SIZE` with `addr == 0`: a `len < TASK_SIZE`
test rejects that range, which fits exactly.

### A guard for the subtraction

**R4 · `A && B` in exec code** changes the **context** of `B`: `B` is evaluated only when `A` is
true, so `B`'s goals (here the underflow of `cap - used`) are checked knowing `A`. This replaces
R2's `requires`: with nothing known about `used`, `used <= cap && n <= cap - used` tests `used`
first, and the subtraction is safe. In the other order `B` is evaluated first, and its goal
fails. When `A` is false, the result is false, which is right here: `used > cap` already means
the range does not fit. Placeholders: `cap`, `used`, `n: u32`, with no `requires`.

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = n <= cap - used && used <= cap;` | ✗ overflow `let bad: bool = n <= cap - used && used <= cap;` · ✘ `0 <= cap - used` |
| off R4 `used <= cap &&` | ✗ overflow `n <= cap - used` · ✘ `0 <= cap - used` |

The exercise is R4 with the fixed limit `TASK_SIZE` in place of `cap`, and `u64` in place of
`u32`.

## Traps

- **`addr + len <= TASK_SIZE` is the bug, not the fix** (R2). In C it wraps for a huge `len` and
  the check passes; in Verus it is an overflow error, and `wrapping_add` turns it into a wrong
  answer, which the `<==>` catches.
- **`TASK_SIZE - len` can underflow too** (R4): `len` is chosen by the user and can exceed
  `TASK_SIZE`. Test `len <= TASK_SIZE` first, on the left of the `&&`.
- **`<=`, not `<`, on both tests** (R3). The range `[addr, addr + len)` excludes its end, so
  `addr + len == TASK_SIZE` fits, and so does `len == TASK_SIZE` at `addr == 0`.
- **The spec adds in `int`.** `addr as int + len as int` in the `ensures` never overflows; only
  exec arithmetic does.
- **Widening also works**: `(addr as u128) + (len as u128) <= TASK_SIZE as u128` verifies, and so
  does `match addr.checked_add(len) { Some(e) => e <= TASK_SIZE, None => false }`. Linux's own
  `__access_ok` uses the rearranged form, which needs no wider type.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a limit used by code and spec | `pub const LIM: u64 = …;` (not `spec const`) | R1 |
| test `x + y <= c` without overflow, `y <= c` known | `x <= c - y` | R2 |
| the same with nothing known | `y <= c && x <= c - y` | R4 |
| a `bool` that is exactly `P` | `ensures r <==> P`; check the boundary in both directions | R3 |
| a subtraction that needs a fact | put the test on the left of `&&` | R4 |
| user range `[addr, addr + len)` in user space | `addr as int + len as int <= TASK_SIZE as int` (spec) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
