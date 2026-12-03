# E029 · Bit tricks as arithmetic: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `ensures`, `assert`, `u32`/`u64`, and that arithmetic in
spec code (`ensures`, `assert`) is on `int`. **New here:** `assert(F) by (bit_vector);`, which
hands one fact to the bit-vector solver, and the bit operations `&` (and), `>>` (shift right).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E029` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `by (bit_vector)` assert that supplies the fact about `&` or `>>` (R1) |
| assertion failed | the asserted fact is not known there: a plain `assert` about `&`, `>>` goes to the ordinary solver, which does not know what they compute | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit-vector solver refuted the fact: it is false for some value of the operands at their width, or it needs a hypothesis that the solver does not see | check the fact at the extreme values (0, the type's maximum); pass a hypothesis with `by (bit_vector) requires Q` |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, and hex literals are printed in
decimal (`0xFFFF_FFF8` is `4294967288`).

---

## Part 1 · `bits_are_arith`

Statement: for every `x: u64`, `x & 1 == x % 2` (keeping only the lowest bit gives the remainder
mod 2) and `x >> 1 == x / 2` (shifting right by one place is division by 2, rounded down).

### The bit-vector solver

**R1 · `assert(F) by (bit_vector);`** changes the **goal**: `F` is proved by the bit-vector solver,
not the ordinary one. That solver sees each fixed-width integer as its bits and knows what `&`,
`|`, `^`, `!`, `<<`, `>>` do to them, along with `+`, `-`, `*`, `/`, `%` and comparisons. The
ordinary solver knows almost nothing about `&` or `>>`: it cannot even show `x & 0xFF < 256`. Two
more things about the bit-vector solver:

- it sees `F` **alone**: no `requires`, no earlier asserts;
- it **decides** `F` at the operands' width: a false `F` fails, and a cast back to `u32` wraps
  around.

Afterwards `F` is known to the ordinary solver for the lines below, which can then reason with it
over `int`. Placeholders: `x: u32`, its low byte `x & 0xFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 0xFF == x % 256);` | ✗ unknown |
| off R1 `assert(x & 0xFF == x % 256) by (bit_vector);` | ✗ postcondition `x & 0xFF == x % 256,` |
| probe `assert(x & 0xFF < 256);` | ✓ known |
| probe `assert((x + 1) as u32 > x) by (bit_vector);` | ✗ assertion `assert((x + 1) as u32 > x) by (bit_vector);` |

The first probe is the same fact without `by (bit_vector)`: the ordinary solver fails on it. The
third probe sits after the step: `x % 256 < 256` is ordinary arithmetic, so once the step has made
`x & 0xFF == x % 256` known, the bound follows. The last probe is false at `x == 0xFFFF_FFFF`,
where `(x + 1) as u32` wraps to 0; the error is "bitvector assertion not satisfied".

### Worked combinations

**W1 · R1, then ordinary arithmetic:** clearing the low 3 bits, `x & 0xFFFF_FFF8`, rounds `x` down
to a multiple of 8. One bit_vector assert says what the mask computes, `x - x % 8`; the ordinary
solver derives all three postconditions (a multiple of 8, at most `x`, less than 8 below `x`) from
that one fact.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 0xFFFF_FFF8 <= x);` | ✗ unknown |
| off W1 `assert(x & 0xFFFF_FFF8 == x - x % 8) by (bit_vector);` | ✗ postcondition `(x & 0xFFFF_FFF8) % 8 == 0,` · ✗ postcondition `x & 0xFFFF_FFF8 <= x,` · ✘ `old(x) - (old(x) & 4294967288) < 8` |

Without the step Verus reports two of the three clauses as errors (it stops after two in one
function); the ✔/✘ tree shows that the third fails too.

The exercise needs R1 twice, one bit_vector assert per `ensures` clause, on a `u64`.

## Traps

- **A plain `assert` about `&` or `>>` fails** even when it is true: it goes to the ordinary
  solver. Write `by (bit_vector)` (R1).
- **The bit-vector solver sees only `F`.** A `requires x < 256` of the enclosing function does not
  reach it: `assert(x & 0xFF == x) by (bit_vector);` fails there with "bitvector assertion not
  satisfied". Pass the hypothesis explicitly: `assert(x & 0xFF == x) by (bit_vector) requires x < 256;`
  (E050 R2 has the experiment).
- **The fact is checked at the operands' width.** `u32` and `u64` give different answers for facts
  that overflow; a cast back to the type wraps (R1's last probe). Write the assert with the
  exercise's own variable, a `u64`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `&`, `\|`, `^`, `!`, `<<`, `>>` on a fixed-width integer | `assert(F) by (bit_vector);` | R1 |
| the low `k` bits as a remainder | `assert(x & 0xFF == x % 256) by (bit_vector);` (mask `2^k - 1`, modulus `2^k`) | R1 |
| a bit fact for several clauses | one bit_vector assert, then let the ordinary solver derive the rest | W1 |
| a bit fact that needs a hypothesis | `assert(F) by (bit_vector) requires Q;` | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
