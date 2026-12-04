# E124 · SFI address masking: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `u32`/`u64`, and E107's
`assert(F) by (bit_vector) requires A;` (the bit-vector solver proves facts about `&`, `|`, `!`,
`<<`, `>>` from the assert's own `requires` only). **New here:** a low mask as an offset, `|` in
place of `+` (no overflow goal), an alignment hypothesis, an implication inside a bit-vector fact,
and the topic's sandbox model: a fixed, aligned 2^16-byte region.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E124` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `by (bit_vector)` assert that states it (R1, R2, W1) |
| assertion failed | a plain `assert` about `&` or `\|` went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a hypothesis is missing (what `r` is, or the alignment), or the fact is false at that width | pass the missing hypothesis in `requires` (R3, W1) |
| possible arithmetic underflow/overflow | an exec `+` may pass the type's maximum, here `lo + off` near the top of the address space | use `\|` to combine an aligned base with an offset (R2) |

A chained comparison `lo <= r < lo + 0x100` is one clause: its ✔/✘ tree shows the two halves as
`tmp%% <= tmp%%` and `tmp%% < tmp%%`. `old(a)` is the parameter `a` as it was passed in.

---

## Part 1 · `sandbox_addr`

Statement: software fault isolation (SFI; Wahbe et al. 1993, Google Native Client) keeps
untrusted code inside its **sandbox**, the addresses `base ..= base + 0xFFFF` (2^16 = 64 KiB). A
bounds check before every load or store costs a compare and a branch. SFI instead rewrites the
address `a` so that it cannot leave the sandbox: keep the low 16 bits of `a` (the offset, `a &
0xFFFF`) and replace the high 48 bits by those of `base`. This needs `base` to be **64 KiB
aligned**: `base & 0xFFFF == 0`, its low 16 bits are 0. Return `r` with

- `base <= r < base + 0x10000`: `r` is in the sandbox, whatever `a` is;
- `(base <= a < base + 0x10000) ==> r == a`: an address already inside is unchanged, so correct
  code runs as before. This clause also rules out the answer `r = base`.

`base + 0x10000` is spec arithmetic, on `int`: it does not wrap even for the top sandbox,
`base == 0xFFFF_FFFF_FFFF_0000`. `if`, `match`, loops and the clamps `min`/`max`/`clamp` are
banned in your code: they would give a correct but branching (or clamping) answer, which is not
SFI. The topic uses this fixed 2^16 region; a 2^k region is the same with mask `(1 << k) - 1`.

### The offset

**R1 · a low mask `x & 0xFF`** changes the **context**, but only through the bit-vector solver.
`0xFF` has eight 1s, so `x & 0xFF` keeps the low 8 bits of `x`: a number below `0x100`. The
ordinary solver does not know what `&` computes, so it cannot see even that bound.
`assert(x & 0xFF < 0x100) by (bit_vector);` proves it for every `x`, and afterwards the ordinary
solver has the fact. Placeholders: `x: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 0xFF < 0x100);` | ✗ unknown |
| off R1 `assert(x & 0xFF < 0x100) by (bit_vector);` | ✗ postcondition `r < 0x100,` |

### Into the region

**R2 · `lo | off` in place of `lo + off`** changes the **goal list**: an exec `+` adds an overflow
goal, and `|` adds none, since its result always fits the type. The bit-vector solver knows
`lo <= lo | off` and `lo | off <= lo + off`, so with `off <= 0xFF` the result is below
`lo + 0x100`. That bound holds for any `lo`, aligned or not. Inside the fact, `lo + 0x100` is spec
arithmetic on `int` even in a bit-vector assert: it does not wrap at 2^32. Placeholders:
`lo x: u32`, `r` is `lo | (x & 0xFF)`.

| Experiment | Verifier |
|---|---|
| probe `let bad = lo + (x & 0xFF);` | ✗ overflow `let bad = lo + (x & 0xFF);` · ✘ `lo + (x & 255) < 4294967296` |
| off R2 `assert(lo <= r < lo + 0x100) by (bit_vector) requires r == lo \| (x & 0xFF);` | ✗ postcondition `lo <= r < lo + 0x100,` |
| probe `assert(lo + 0x100 > lo) by (bit_vector);` | ✓ known |

The last probe would be false for a `u32` sum that wraps (at `lo == 0xFFFF_FF00`), so it shows
the solver treats `+` in the fact as `int`.

### Inside addresses stay put

**R3 · an alignment hypothesis `lo & 0xFF == 0`** in the assert's `requires` changes the
**goal**: with it, an address `x` already in the region, `lo <= x < lo + 0x100`, is mapped to
itself, because `x` and `lo` then share every bit above bit 7. The fact is an implication (`==>`),
which the bit-vector solver proves like any other fact; afterwards the ordinary solver uses it to
prove the postcondition. Without alignment the fact is false: `lo = 0x0F` and `x = 0x10` is in
the region, but `lo | (x & 0xFF) == 0x1F`. Placeholders: `lo x: u32` with `lo & 0xFF == 0`.

| Experiment | Verifier |
|---|---|
| off R3 `lo & 0xFF == 0,` | ✗ assertion `assert(lo <= x < lo + 0x100 ==> r == x) by (bit_vector)` |
| probe `assert((0x0Fu32 \| (0x10u32 & 0xFF)) == 0x1F) by (bit_vector);` | ✓ known |

The error is "bitvector assertion not satisfied". The function's own `requires lo & 0xFF == 0`
does not help: the solver does not see it. The probe is the counterexample above.

### Worked combinations

**W1 · R1 + R2 + R3:** force `x` into the 4 KiB page that starts at the aligned address `lo`
(mask `0xFFF`, twelve 1s). One bit-vector assert proves both postconditions, joined with `&&`. It
needs two hypotheses: what `r` is, and that `lo` is aligned.

| Experiment | Verifier |
|---|---|
| off W1 `r == lo \| (x & 0xFFF),` | ✗ assertion `assert(lo <= r < lo + 0x1000 && (lo <= x < lo + 0x1000 ==> r == x)) by (bit_vector)` |
| off W1 `lo & 0xFFF == 0,` | ✗ assertion `assert(lo <= r < lo + 0x1000 && (lo <= x < lo + 0x1000 ==> r == x)) by (bit_vector)` |

Both errors are "bitvector assertion not satisfied". The exercise is W1 on `u64` addresses with a
16-bit mask, `0xFFFF`, and a region of `0x10000`.

## Traps

- **The bit-vector solver sees only the assert's own `requires`** (R3, W1). Restate
  `r == base | (a & 0xFFFF)` and `base & 0xFFFF == 0` there, even though the `let` and the
  function's `requires` already say them.
- **Use `|`, not `+`** (R2). `base + (a & 0xFFFF)` has the same value for an aligned `base`, but it
  adds an overflow goal that you then have to prove.
- **The mask has 16 ones: `0xFFFF`**, and the region size is `0x10000`. `a & 0x10000` would keep
  one bit, not sixteen.
- **Branches and clamps are banned in all your code**, proof code included: the checker matches
  `if`, `match`, `while`, `loop`, `for`, `min`, `max`, `clamp` anywhere outside the spec (comments
  aside). `forall` is not hit.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the low `k` bits of `x` (an offset below `2^k`) | `x & 0xFFFF` (k = 16), `x & 0xFF` (k = 8) | R1 |
| a bound on a masked value | `assert(x & 0xFF < 0x100) by (bit_vector);` | R1 |
| aligned base + offset, no overflow goal | `lo \| (x & 0xFF)` | R2 |
| a fact about a `let` value | `assert(F) by (bit_vector) requires r == lo \| (x & 0xFF);` | R2 |
| an inside address maps to itself | `requires …, lo & 0xFF == 0` in the bit-vector assert | R3 |
| several postconditions, one an implication | `assert(A && (P ==> Q)) by (bit_vector) requires …;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
