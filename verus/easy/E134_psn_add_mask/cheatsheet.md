# E134 · PSN addition by masking: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, `u16`/`u32`, `as int`,
spec arithmetic on `int`, and `assert(F) by (bit_vector);` for a fact about `&` (E029).
**New here:** the prelude's spec `add(x, y)`, the machine's wrapping sum, and how the two solvers
split the work: the bit-vector solver proves the fact about `&`, the ordinary solver the
arithmetic. This topic's 24-bit PSN and `psn_add` are introduced here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E134` checks that.
To try a step on the exercise itself, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with a note `clip(u32, old(p) + old(k)) & 16777215 == …` | the ordinary solver does not know what `&` does; `clip(u32, e)` is how the note writes `add` (the sum `e` cut to `u32`) | give the `&` fact to the bit-vector solver (R2) |
| assertion failed on an `assert(… & …)` without `by (bit_vector)` | the same: `&` has no arithmetic meaning for the ordinary solver | add `by (bit_vector)` (R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: it sees nothing else, not even the function's `requires` | state a fact true for every value of its width (R2), or add `requires` to the assert (W1) |
| no method named `spec_bitand` found for struct `vstd::prelude::int` | `&` applied to an `int`: in spec code `p + k` is an `int`, which has no bits | write the fact about `add(p, k)`, the `u32` value (R2) |

In the note a parameter `p` appears as `old(p)`, and `16777215`, `16777216` are `0xFF_FFFF` and
`0x100_0000`.

---

## Part 1 · `lemma_psn_add_hw`

Statement: the model is InfiniBand Architecture Vol 1, RC transport only, and this problem is the
**PSN** (packet sequence number) alone. Each packet of an RC queue pair carries a 24-bit PSN, kept
in a 32-bit register, and PSN arithmetic is modulo `2^24` (`0x100_0000`): the frozen
`psn_add(p, k) = (p + k) % 0x100_0000` is the PSN `k` packets after PSN `p`, over `int`. A NIC
computes it as a 32-bit add followed by the mask `0xFF_FFFF` (`2^24 - 1`), which keeps the low 24
bits; Linux's soft-RoCE driver `rxe` masks with `BTH_PSN_MASK = 0xFFFFFF`. In spec code that 32-bit
add is `add(p, k)`. Prove that for `p, k < 2^24`, `(add(p, k) & 0xFF_FFFF) as int` is
`psn_add(p, k)`. Later problems in this topic (cumulative ACKs, Go-Back-N) use 24-bit PSNs the
same way.

### The machine's sum

**R1 · `add(x, y)`** (vstd prelude, spec code) changes the **context**: it is the sum as the machine
computes it, `x + y` reduced modulo `2^16` for `u16` operands (`2^32` for `u32`), and the ordinary
solver knows exactly that, `add(x, y) == (x + y) % 0x1_0000`. So it knows `add(x, y) == x + y`
whenever the facts it has rule out a wrap, here the `requires`. Without them it cannot, and the note
writes `add(x, y)` as `clip(u16, x + y)`. A plain `x + y` in spec code is an `int` and never wraps.
Placeholders: two 16-bit registers `x y: u16`, both below `2^15`.

| Experiment | Verifier |
|---|---|
| off R1 `x < 0x8000,` | ✗ postcondition `add(x, y) == x + y,` |
| probe `assert(add(x, y) == (x + y) % 0x1_0000);` | ✓ known |

In the exercise the `requires` (`p, k < 2^24`) rule out a wrap of the 32-bit add, so
`add(p, k) == p + k` is known without a line of proof.

### The mask, for the bit-vector solver

**R2 · `assert(F) by (bit_vector);` with `add` inside `F`** changes the **goal**: `F` goes to the
bit-vector solver, which knows what `&` does. It reads `add(x, y)` at the operands' width (16 bits,
wrapping) and `x + y` as the true sum, and it sees `F` **alone**: none of the function's
`requires`, none of the earlier facts. So the fact to give it is one that holds for every `x` and
`y`, like "the low 12 bits are the remainder modulo `2^12`" (`0xFFF = 2^12 - 1`, `0x1000 = 2^12`).
The ordinary solver cannot prove that fact: for it `&` means nothing. Placeholders: `x y: u16`, no
`requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(add(x, y) & 0xFFF == add(x, y) % 0x1000);` | ✗ unknown |
| off R2 `assert(add(x, y) & 0xFFF == add(x, y) % 0x1000) by (bit_vector);` | ✗ postcondition `add(x, y) & 0xFFF == add(x, y) % 0x1000,` |
| probe `assert(add(x, y) == x + y) by (bit_vector);` | ✗ unknown |

The last probe fails with "bitvector assertion not satisfied": with no `requires`, the 16-bit sum
can wrap, so `add(x, y) == x + y` is false at that width.

### Worked combination

**W1 · R2 + R1:** add two 12-bit sequence numbers `a b: u16` in a 16-bit register and mask with
`0xFFF`. The result is the sum, minus `2^12` when it reaches `2^12`. Split the work: the bit-vector
solver proves the mask fact about the 16-bit value `add(a, b)` (R2), and the ordinary solver gets
`add(a, b) == a + b` from the `requires` (R1) and turns the remainder into the `if` by itself. The
probes show the other split: `add(a, b) == a + b` is known to the ordinary solver, but the
bit-vector solver proves it only when the bounds are passed in its own `requires`.

| Experiment | Verifier |
|---|---|
| probe `assert(add(a, b) == a + b);` | ✓ known |
| probe `assert(add(a, b) == a + b) by (bit_vector);` | ✗ unknown |
| probe `assert(add(a, b) == a + b) by (bit_vector) requires a < 0x1000, b < 0x1000;` | ✓ known |
| off W1 `assert(add(a, b) & 0xFFF == add(a, b) % 0x1000) by (bit_vector);` | ✗ postcondition `add(a, b) & 0xFFF == if a + b < 0x1000 { a + b } else { a + b - 0x1000 },` |

The exercise is the same split at 24 bits in a 32-bit register, with `psn_add`'s `%` in place of
W1's `if`.

## Traps

- **`&` means nothing to the ordinary solver** (R2). `x & 0xFF_FFFF == x % 0x100_0000` is true for
  every `u32`, but without `by (bit_vector)` it is "assertion failed".
- **The bit-vector solver sees only its own assert** (R2). The function's `requires` are not
  visible inside `by (bit_vector)`: state a fact that holds for every value, or repeat the bounds
  in the assert's own `requires` (W1).
- **Write the bit fact about `add(p, k)`, not `p + k`.** In spec code `p + k` is an `int`, and
  `(p + k) & 0xFF_FFFF` is rejected before verification: "no method named `spec_bitand` found for
  struct `vstd::prelude::int`". `add(p, k)` is the `u32` value the NIC holds.
- **`add` wraps, `+` does not.** In spec code `add(p, k)` is the 32-bit result and `p + k` the true
  sum; they are equal only when the `requires` rule out a wrap (R1).
- **Another route works in one line**: `assert((add(p, k) & 0xFF_FFFF) as int == psn_add(p as int,
  k as int)) by (bit_vector);` hands the whole postcondition to the bit-vector solver. It needs no
  `requires`, because `2^24` divides `2^32`: the low 24 bits of a sum do not depend on whether the
  32-bit add wrapped.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the machine's sum of two `u32`, in spec code | `add(p, k)` (= `(p + k) % 0x1_0000_0000`) | R1 |
| `add(p, k) == p + k` | known when facts in scope rule out a wrap (`p, k < 2^24` here) | R1 |
| low `n` bits as a remainder | `assert(x & 0xFF_FFFF == x % 0x100_0000) by (bit_vector);` | R2 |
| a bit fact that needs bounds | `assert(F) by (bit_vector) requires a < 0x1000, b < 0x1000;` | W1 |
| PSN `k` packets after `p` (24-bit) | `psn_add(p, k) = (p + k) % 0x100_0000`; hardware: `add(p, k) & 0xFF_FFFF` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
