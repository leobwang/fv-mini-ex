# E145 · SIGKILL and SIGSTOP cannot be blocked: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `u32`/`u64`, `spec fn`, and
E107's `assert(F) by (bit_vector) requires A;` with a `forall` over bit positions inside `F` (the
bit-vector solver proves facts about `&`, `|`, `!`, `<<`, `>>` from the assert's own `requires`
alone). **New here:** a constant mask built from 1-based numbers (signal `n` is bit `n - 1`),
clearing a mask's bits with `& !`, a per-bit `<==>` that pins the result down exactly, and this
topic's signal-mask layout.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E145` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `by (bit_vector)` assert that states it (R2, R3) |
| assertion failed | a plain `assert` about `<<`, `\|`, `&` went to the ordinary solver, which does not know what they compute, even on literals | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a hypothesis is missing, or the fact is false (a mask off by one bit, a bit that was not cleared) | restate what `r` is in `requires` (R2); check the bit numbers (R1) and both directions of the `<==>` (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, `A <==> B` is printed as
`A == B`, and `j != 2` as `!(j == 2)`.

---

## Part 1 · `sig_block`

Statement: signals are numbered 1 to 64, and a signal mask is a `u64` in which signal `n` is bit
`n - 1` (bit 0 is the least significant). `bit(b, i)` says bit `i` of `b` is 1: shift `b` right by
`i` places and keep the lowest bit, `(b >> i) & 1 == 1`. `sigprocmask(SIG_BLOCK, set)` adds the
signals in `set`, an arbitrary value from user space, to the thread's blocked mask. SIGKILL
(signal 9, bit 8) and SIGSTOP (signal 19, bit 18) can never be blocked: Linux drops them from the
new mask without an error. Return `r` such that, for every bit `i < 64`, bit `i` of `r` is 1 exactly
when it is 1 in `blocked` or in `set` and `i` is neither 8 nor 18. The `<==>` pins down all 64 bits,
so exactly one `r` satisfies it. Later problems of this topic use the same signal numbering and
`bit`.

### The mask

**R1 · a constant mask from 1-based numbers** changes the **context**, but only through the
bit-vector solver. Line `n` (signal `n` in the exercise) is bit `n - 1`, so lines 3 and 6 are
`(1u32 << 2) | (1u32 << 5)`, which is `0x24`. The shift amounts are literals below the width, so
the shift goal is met without a `requires`. The ordinary solver does not know what `<<` and `|`
compute, even on literals; an `assert(… == 0x24) by (bit_vector);` makes the value known. You may
write the mask either way, as shifts of 1 or as one hex literal. Placeholders: `m: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(m == 0x24);` | ✗ unknown |
| probe `assert((1u32 << 3) \| (1u32 << 6) == 0x24) by (bit_vector);` | ✗ unknown |
| off R1 `assert((1u32 << 2) \| (1u32 << 5) == 0x24) by (bit_vector);` | ✗ postcondition `m == 0x24,` |

The first probe goes to the ordinary solver. The second shifts by the line numbers instead of the
bit numbers: `(1 << 3) | (1 << 6)` is `0x48`, so the bit-vector solver answers "bitvector assertion
not satisfied".

### Clearing bits

**R2 · `x & !m` as a per-bit fact** changes the **context**. `!m` has a 1 everywhere `m` has a 0,
so `x & !m` keeps the bits of `x` outside `m` and clears the ones in it; `x | y` has the bits of
either. Over all positions `j`, `on(r, j) <==> on(x, j) && j != 2 && j != 5` says it bit by bit.
The bit-vector solver proves that forall from its own `requires` (what `r` is), and afterwards the
forall is known to the ordinary solver, which proves the postcondition with it. Placeholders:
`x: u32`, `r` is `x` with lines 3 and 6 disabled.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|j: u32\| j < 32 ==> (on(r, j) <==> on(x, j) && j != 2 && j != 5)) by (bit_vector);` | ✗ unknown |
| off R2 `assert(forall\|j: u32\| j < 32 ==> (on(r, j) <==> on(x, j) && j != 2 && j != 5)) by (bit_vector) requires r == x & !0x24u32;` | ✗ postcondition `forall\|j: u32\| j < 32 ==> (on(r, j) <==> on(x, j) && j != 2 && j != 5),` · ✘ `on(r, j)` · ✘ `on(old(x), j)` |

The probe has no `requires`: for the bit-vector solver `r` is then any `u32`, and the fact fails.

### Both directions of `<==>`

**R3 · `<==>` per bit** changes the **goal list**: every bit `j` gives two goals, "every bit of `r`
is allowed" (`==>`) and "every allowed bit is in `r`" (`<==`). Together they pin `r` down exactly.
A spec with only `==>` would accept `r == 0`, one with only `<==` would accept all ones. A union
that forgets to clear a bit meets `<==` and fails `==>`. Placeholders: `x y: u32`, `r == x | y`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|j: u32\| j < 32 ==> (on(r, j) <==> (on(x, j) \|\| on(y, j)) && j != 2)) by (bit_vector) requires r == x \| y;` | ✗ unknown |
| probe `assert(forall\|j: u32\| j < 32 ==> ((on(x, j) \|\| on(y, j)) && j != 2 ==> on(r, j))) by (bit_vector) requires r == x \| y;` | ✓ known |
| off R3 `assert(forall\|j: u32\| j < 32 ==> (on(r, j) <==> on(x, j) \|\| on(y, j))) by (bit_vector) requires r == x \| y;` | ✗ postcondition `forall\|j: u32\| j < 32 ==> (on(r, j) <==> on(x, j) \|\| on(y, j)),` · ✘ `on(r, j)` · ✘ `on(old(y), j)` |

The first probe asks the union to leave out bit 2, which it does not: "bitvector assertion not
satisfied". The second keeps only the `<==` direction, which the union does meet.

### Worked combinations

**W1 · R1 + R2 + R3:** disable the lines in `y`, except that lines 1 and 2 (bits 0 and 1, the mask
`(1u32 << 0) | (1u32 << 1)`) always stay enabled: `r = (x & !y) | mask`. One bit-vector assert
proves the per-bit `<==>` for every `j`, and its `requires` says what `r` is, with the mask written
as in the code.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|j: u32\| j < 32 ==> (on(r, j) <==> (on(x, j) && !on(y, j)) \|\| j == 1 \|\| j == 2)) by (bit_vector) requires r == (x & !y) \| ((1u32 << 0) \| (1u32 << 1));` | ✗ unknown |
| off W1 `assert(forall\|j: u32\| j < 32 ==> (on(r, j) <==> (on(x, j) && !on(y, j)) \|\| j == 0 \|\| j == 1)) by (bit_vector) requires r == (x & !y) \| ((1u32 << 0) \| (1u32 << 1));` | ✗ postcondition `forall\|j: u32\| j < 32 ==> (on(r, j) <==> (on(x, j) && !on(y, j)) \|\| j == 0 \|\| j == 1),` · ✘ `on(r, j)` |

The probe names the lines (1 and 2) where the bit numbers (0 and 1) belong: the bit-vector solver
rejects it. The exercise is W1's shape with a union instead of `& !y`, a cleared mask instead of a
forced one, on a `u64`, with 64 in place of 32.

## Traps

- **Signal `n` is bit `n - 1`** (R1). SIGKILL is signal 9, so its bit is 8; `1u64 << 9` is
  signal 10 (SIGUSR1). A mask built from the signal numbers gives "bitvector assertion not
  satisfied", not a hint about which bit is wrong.
- **The bit-vector solver sees only the assert's own `requires`** (R2). Restate
  `r == (blocked | set) & !…` there, even though the `let` already says it.
- **`<==>` is two goals per bit** (R3). Returning `blocked | set` meets "every allowed bit is in
  `r`" and fails "every bit of `r` is allowed" at bits 8 and 18.
- **`set` is adversarial**: it may contain SIGKILL and SIGSTOP, and so may `blocked`. Clear the
  mask from the final word, after the union: clearing it from `blocked` alone lets `set` bring
  SIGKILL back.
- **Use the exercise's widths.** The mask, `bit` and the index are `u64`, and the bound is 64; the
  guide's 32 is for `u32`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the bit of the 1-based number `n` | bit `n - 1`: `1u64 << (n - 1)` | R1 |
| a constant mask of two bits | `(1u64 << a) \| (1u64 << b)`, or its hex value | R1 |
| the value of a constant mask | `assert((1u32 << 2) \| (1u32 << 5) == 0x24) by (bit_vector);` | R1 |
| add bits / remove bits | `x \| y` / `x & !m` | R2 |
| a per-bit fact about a `let` value | `assert(forall\|j: u64\| j < 64 ==> (… <==> …)) by (bit_vector) requires r == …;` | R2, R3 |
| exactly these bits | `<==>` per bit: no extra bit (`==>`) and none missing (`<==`) | R3 |
| several operations in one word | one assert, `requires r == (x & !y) \| mask` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
