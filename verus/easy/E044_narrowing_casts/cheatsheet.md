# E044 · Narrowing casts: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else`, `u8`/`u16`/`u32`/`u64`,
`%` and `/` on integers. E020 (*Checked double subtraction*): `Option` results, built with `Some(v)`
and `None` and described in an `ensures` with `r is Some` and `r->0`. **New here:** exec narrowing
casts `e as T`, whose value the verifier knows only when `e` fits in `T`, and the two ways to make
`e` fit: reduce it first, or test it first.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E044` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return the verifier does not know the cast's value, or the wrong variant is returned | make the value fit before the cast: reduce it (R2) or test it (R3) |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose value may not fit; a note, not an error, shown next to a real failure | the same: the failure above it is the cast's unknown value |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the parameter `x` as `old(x)` (its value as passed in) and `r->0` as
`r.0`.

---

## Part 1 · `low_byte`

Statement: for a `u32` `x`, return the `u8` `r` equal to `x % 256`, the low 8 bits of `x`.

### The cast

**R1 · an exec narrowing cast `e as T`** changes the **context** only a little. The result is some
`T`, and it equals `e` **when `e` fits in `T`**. For a larger `e` the verifier knows only that the
result is some `T`, not which one: that the cast keeps the low bits (`e % 65536` for `u16`) is
unknown. So a narrowing
cast is useful only where the context already says `e` fits; in the guide a `requires` says so. A
widening cast such as `x as u128` is always exact. Placeholders: `x: u64` narrowed to `u16`.

| Experiment | Verifier |
|---|---|
| off R1 `x < 1000,` | ✗ postcondition `r == x,` |
| probe `assert(x as u16 == x);` | ✓ known |
| probe `assert(x as u128 == x);` | ✓ known |

### Reduce first

**R2 · reduce into range, then cast.** `t % 60` is below `60`, which the verifier knows, so the
reduced value fits in `u8` and its cast is exact (R1). Reducing changes the **context**: the cast
now sees a value it knows to be small. Without the reduction the verifier knows only that
`t as u8` is some `u8`, not that it is `t % 256`. Placeholders: `t: u64` seconds, `y: u64` the reduced
value, the result `s: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(t as u8 == t % 256);` | ✗ unknown |
| off R2 `y = t % 60;` | ✗ postcondition `s == t % 60,` |
| probe `assert(y < 60);` | ✓ known |

## Part 2 · `to_u8`

Statement: for a `u32` `x`, return `Some(r)` with `r == x` when `x` fits in `u8` (`x < 256`), and
`None` otherwise.

### Test first

**R3 · a test before the cast** changes the **context** of the code it guards. Past
`if x > 0xFFFF { return …; }` the verifier knows `x <= 0xFFFF`, so `x as u16` is exact there (R1).
The same holds inside the `then` branch of `if x <= 0xFFFF { … }`. Placeholders: `x: u64` saturated
to `r: u16` (values above `0xFFFF` become `0xFFFF`).

| Experiment | Verifier |
|---|---|
| off R3 `if x > 0xFFFF { return 0xFFFF; }` | ✗ postcondition `x > 0xFFFF ==> r == 0xFFFF,` |
| probe `assert(x <= 0xFFFF);` | ✓ known |

### Worked combinations

**W1 · R3 + R1 (division keeps it small) with an `Option` result:** the hour `t / 3600` of a time
`t` in seconds, only while `t` is within one day (`t < 86400`). The test (R3) bounds `t / 3600`
below `24`, so its cast to `u8` is exact (R1); past one day the result is `None`. There is no `%`
step: the division already makes the value small, once the test bounds `t`.

| Experiment | Verifier |
|---|---|
| off W1 `if t >= 86400 { return None; }` | ✗ postcondition `r is Some <==> t < 86400,` · ✗ postcondition `r is Some ==> r->0 == t / 3600,` |

## Traps

- **A narrowing cast compiles and verifies by itself** (R1). Its error shows up later, as a failed
  postcondition, because the verifier does not know the value it produced.
- **The verifier does not know that `x as u8` is `x % 256`** (R2's probe), although that is what
  the machine computes. Reduce with `%` yourself; then the cast is exact.
- **The `Some` value needs the test too.** Without `x < 256` on the path, both postconditions of
  `to_u8` fail: the variant is wrong for large `x`, and `r->0 == x` is not known. The ✔/✘ tree
  printed there marks the second clause `r is Some ==> r.0 == old(x) ✔`, yet that clause is
  reported as failed. Trust the `error:` lines: each names one clause that failed; read the tree
  only for the `✘` parts.
- **Widening is free.** `x as u64` from a `u32` is always exact; only narrowing needs the value to
  fit.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what the verifier knows about `e as T` | `e as T == e` when `e` fits `T`; otherwise only that it is some `T` | R1 |
| a cast that is always exact | widen: `x as u64`, `x as u128` | R1 |
| narrow a value that may be too large | reduce first: `(t % 60) as u8` | R2 |
| narrow only when it fits | test first: `if x > 0xFFFF { return …; } x as u16` | R3 |
| a checked conversion | `if … fits … { Some(… as T) } else { None }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
