# E108 · Lowest set bit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `spec fn`, `proof fn`,
`assert`, `forall` with `#[trigger]`; `x.trailing_zeros()` on a nonzero `x` (E049); `by (bit_vector)`
on a closed fact (E029). **New here:** `trailing_zeros` on a *computed* word, and carrying its facts
back to the words it was computed from with one `by (bit_vector)` assert that has a `requires` and a
`forall` with a well-placed trigger.

- **Bit numbering (this topic).** `bit(x, i)` says bit `i` of the `u64` `x` is 1:
  `(x >> i) & 1 == 1`, with bit 0 the least significant. The guide uses the same definition on
  `u32`, named `bit32`.
- **Masks.** `pending & enabled` has a 1 exactly where both have a 1, so its lowest set bit is the
  lowest line that is both pending and enabled. An interrupt controller dispatches that line first
  when lower numbers mean higher priority.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E108` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `bit(pending, r as u64)` or `bit(enabled, r as u64)` | the verifier knows bit `r` of `m` (from `trailing_zeros`) but nothing links `m`'s bits to `pending`'s and `enabled`'s | the forall `by (bit_vector)` assert (R2, R3) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: here `m` is an unknown `u64` to it | add `requires m == pending & enabled` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| note: function body check: not all errors may have been reported | Verus stopped listing failed clauses for this function; others (the `forall`) may fail too | fix the listed ones and rerun |
| trigger must be a function call, a field access, or arithmetic operator | `#[trigger]` was put on a comparison such as `((m >> j) & 1 == 1)`; Verus stops before verifying | mark a call (`bit(pending, j)`) or a shift (`(pending >> j)`) |

---

## Part 1 · `next_irq`

Statement: `pending` and `enabled` are 64-line masks with at least one line in both
(`pending & enabled != 0`). Return `r < 64` with line `r` pending and enabled, and no line `j < r`
both pending and enabled.

### The lowest set bit of a computed word

**R1 · `w.trailing_zeros()` on a computed word** changes the **context**, but only about `w`. After
`r = (a | b).trailing_zeros();` the verifier knows: `r <= 32`; `r == 32` exactly when `a | b == 0`;
bit `r` of `a | b` is 1 when `r < 32`; every bit of `a | b` below `r` is 0. These facts come from
vstd's always-on axiom for `trailing_zeros` (for `u64`: `r <= 64`, and so on). They say nothing about
the bits of `a` or `b`, because outside `by (bit_vector)` the operators `|`, `&`, `>>` have no
meaning to the verifier. Placeholders: `a b: u32` with `requires a | b != 0`.

| Experiment | Verifier |
|---|---|
| off R1 `r = (a \| b).trailing_zeros();` | ✗ postcondition `bit32(a \| b, r),` |
| probe `assert(r < 32);` | ✓ known |
| probe `assert(bit32(a, r) \|\| bit32(b, r));` | ✗ unknown |

With the step off, `r` stays 0: `r < 32` and the `forall` (nothing below 0) still hold, and only
the bit clause fails. The second probe is true, but it needs R2.

### A bit-vector fact about a named word

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **goal list**, then the **context**.
Each `A` is first a goal where the assert stands. Then the bit-vector solver proves `F` from `A`
alone: the function's `requires` and the lines above it are invisible, so after `let m = a | b;`
the name `m` is an arbitrary `u32` to it unless `A` says what `m` is. Afterwards `F` is known. `F`
may use an open spec fn such as `bit32` or `bit`: the solver unfolds its body. Placeholders:
`m = a | b`, an index `i: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(bit32(m, i) == (bit32(a, i) \|\| bit32(b, i))) by (bit_vector);` | ✗ assertion `assert(bit32(m, i) == (bit32(a, i) \|\| bit32(b, i))) by (bit_vector);` |
| off R2 `assert(bit32(m, i) == (bit32(a, i) \|\| bit32(b, i))) by (bit_vector) requires m == a \| b;` | ✗ postcondition `bit32(m, i) == (bit32(a, i) \|\| bit32(b, i)),` |

The probe is the step without its `requires`: "bitvector assertion not satisfied".

### One assert for every bit

**R3 · a `forall` inside `by (bit_vector)`, with `#[trigger]`** changes the **context**: the per-bit
fact becomes known for every index `j` at once. Like any `forall`, it is used only at an index where
its trigger term appears. Put the trigger on the term the **goal** mentions (`bit32(a, j)` here). The
instance at the goal's `j` then names `bit32(a | b, j)`, which is the trigger of the `requires`
forall, and the two facts together close the goal. Placeholders: a bound `n: u32`, the `requires`
"no bit of `a | b` below `n`", the goal "no bit of `a` below `n`".

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|j: u32\| j < n ==> !bit32(a, j));` | ✗ unknown |
| off R3 `assert(forall\|j: u32\| bit32(a \| b, j) == (#[trigger] bit32(a, j) \|\| bit32(b, j))) by (bit_vector);` | ✗ postcondition `forall\|j: u32\| j < n ==> !bit32(a, j),` |

In the exercise, `trailing_zeros` plays the part of this `requires`: its "every bit of `m` below `r`
is 0" fires on a term `m >> j`, which the instance of your assert supplies once `bit(m, j)` unfolds.

### Worked combinations

**W1 · R2 + R1 + R2 + R3:** the lowest bit where two different words `a` and `b` differ, which is the
lowest set bit of `d = a ^ b`. First a bit-vector assert shows `d != 0` (R2: `a != b` alone says
nothing about `^`). Then `trailing_zeros` on `d` (R1), and one `forall` bit-vector assert carries
`d`'s facts back to `a` and `b` (R2's `requires` naming `d`, R3's trigger on a term of the goal).

| Experiment | Verifier |
|---|---|
| off W1 `assert(d != 0) by (bit_vector) requires d == a ^ b, a != b;` | ✗ postcondition `r < 32,` · ✗ postcondition `bit32(a, r) != bit32(b, r),` · ✘ `r < 32` |
| off W1 `assert(forall\|j: u32\| bit32(d, j) == (#[trigger] bit32(a, j) != bit32(b, j))) by (bit_vector) requires d == a ^ b;` | ✗ postcondition `bit32(a, r) != bit32(b, r),` · ✗ postcondition `forall\|j: u32\| j < r ==> bit32(a, j) == bit32(b, j),` |

Without the first step `r == 32` is possible (that is what `trailing_zeros` returns for 0), so
`r < 32` fails, and so does the bit clause, which needs `r < 32` to say anything. The exercise is W1 with `&` for `^` and without the first step:
there the `requires` already says the word is nonzero.

## Traps

- **`trailing_zeros` speaks only about the word it was called on** (R1). `m.trailing_zeros()` tells
  you about the bits of `m`, not of `pending` or `enabled`. One bit-vector assert carries them over.
- **The bit-vector solver sees only its own `requires`** (R2). `let m = pending & enabled;` is
  invisible inside `by (bit_vector)`: restate `m == pending & enabled` there, or you get "bitvector
  assertion not satisfied".
- **Trigger on a term of the goal, not on `bit(m, j)`.** With `#[trigger] bit(m, j)` the assert
  still verifies, but nothing in the postconditions mentions `bit(m, j)`, so it never fires: the
  same errors as without the assert.
- **`#[trigger]` must mark a call or an arithmetic term**, such as `bit(pending, j)` or
  `(pending >> j)`. On a comparison, `#[trigger] ((m >> j) & 1 == 1)`, Verus stops with "trigger must
  be a function call, a field access, or arithmetic operator".
- **`r` is a `u32`, `bit` takes a `u64` index.** In spec code write `bit(pending, r as u64)`. The
  `trailing_zeros` facts about `m >> r` still apply: the verifier relates the two shift amounts by
  itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| index of the lowest 1 bit of a nonzero word `m` | `let r = m.trailing_zeros();` (`r < 64`, bit `r` set, lower bits 0) | R1 |
| a bit fact about a named word | `assert(F) by (bit_vector) requires m == pending & enabled;` | R2 |
| a bit fact for every index | `assert(forall\|j: u64\| … #[trigger] bit(pending, j) …) by (bit_vector) requires …;` | R3 |
| bit `j` of an AND | `bit(m, j) == (bit(pending, j) && bit(enabled, j))` when `m == pending & enabled` | R2, R3 |
| prove a computed word is nonzero | `assert(d != 0) by (bit_vector) requires d == a ^ b, a != b;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
