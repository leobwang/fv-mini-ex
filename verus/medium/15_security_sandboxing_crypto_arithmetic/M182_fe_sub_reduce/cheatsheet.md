# M182 · Field subtraction with bias and weak reduction: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `spec fn`, `proof fn` and
`proof { }` blocks, fixed-size arrays `[T; N]` and `a[i]` in specs, `assert … by (bit_vector)` on
`&` and `>>` (E125). **New here:** a radix-2^51 value function with inline literal weights, a bias
by a multiple of p against u64 underflow, a split lemma on one plain word called on every limb, a
carry chain whose top carry re-enters limb 0 times 19, and a `%` postcondition that linear
arithmetic closes by itself.

**Words.** *p* is `2^255 - 19`, the prime of Curve25519 (X25519, Ed25519). A *field element* is a
number mod p. curve25519-dalek's u64 backend stores it as five *limbs* `l[0..5]`, each a `u64`,
in radix `2^51`: its value is `val(l) = l[0] + l[1]·2^51 + l[2]·2^102 + l[3]·2^153 + l[4]·2^204`
over unbounded integers. A limb may hold more than 51 bits for a while (that slack is why 64-bit
words are used); *weak reduction* brings every limb back to just above 51 bits without making the
value canonical (below p). A *carry* is the part of a limb above bit 51, `t >> 51`, which belongs
one limb up. Since `2^255 = p + 19`, the carry `c` out of the top limb, worth `c·2^255`, equals
`c·p + 19·c`: drop `c·p` (it is 0 mod p) and add `19·c` to limb 0. The *bias* `16p` is written limb
by limb as `16(2^51 - 19)` (limb 0) and `16(2^51 - 1)` (limbs 1–4); each is above `2^54`, the bound
on a limb of `b`. `x % m` in specs is the non-negative remainder.

**Why `%` and `/` are banned.** Exec `t / 0x8_0000_0000_0000` and `t % 0x8_0000_0000_0000` (a
literal divisor) are linear arithmetic for the default solver: with them the whole function
verifies with no proof. dalek uses `>> 51` and `& (2^51 - 1)`, which the default solver knows
nothing about; those need the split lemma, which is what this exercise teaches.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M182` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, on `a[i] … - b[i]` (tree: `0 <= … - index(b, …) ✘`) | that subtraction may go below 0 | add the bias **before** subtracting (R1) |
| possible arithmetic underflow/overflow, on `(t[i] & …) + c` or on `19 * c4` | the verifier does not know how big `t & mask` or the carry `t >> 51` is | call the split lemma on that `t[i]` (R3); the carry's bound comes from the lemma's equation |
| postcondition not satisfied, on a bound `r[…] < pow2_51() + …` | the kept limb `t & mask` is not known to be below `2^51` | the split lemma's `< pow2_51()` ensures (R2) |
| postcondition not satisfied, on `val(r) % p() == …` | the value relation is false: a wrong bias limb, a carry added to the wrong limb, `19 * c4` dropped, or no bias at all (`wrapping_sub`). (A split without its equation shows as overflow instead, see the row above.) | compare the code with the GOAL's algorithm; the proof needs nothing beyond the splits (R4) |
| `✘ … [rlimit exceeded]` in the tree, or "Resource limit (rlimit) exceeded" on the function | the solver searched for a value relation and ran out; with this spec that happens on **wrong code** (`b[i] - a[i]` instead of `a[i] - b[i]`, the top carry added without its factor 19 or with 18) | check the code first, not the proof |
| assertion failed (on a bit fact such as `x & 0xFFF < pow2_12()`) | the default solver does not know what `&` and `>>` compute | `by (bit_vector)` (R2) |
| bitvector assertion not satisfied | the formula is false on machine words as written (a wrong mask or shift) | check the constants: mask `2^51 - 1` is `0x7_FFFF_FFFF_FFFF` |
| `! line N: banned for this problem: %` (from `./check`) | a `%` or `/` outside the spec regions, proof code included | `& 0x7_FFFF_FFFF_FFFF` and `>> 51` |
| note: function body check: not all errors may have been reported | Verus stopped after the first errors in this function | fix those; the rest show on the next run |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `tmp%` is an intermediate value Verus named (here a limb read `a[i]`), `index(t, …)`
is `t[…]`, `old(a)` is `a` at the start, and `clip(u64, e)` is `e` cut to the `u64` range.

---

## Part 1 · `fe_sub`

Statement: for `a, b` with every limb `< 2^54`, return `r` with
`val(r) % p() == (val(a) - val(b)) % p()`, `r[0] < 2^51 + 19·2^13` and `r[1..5] < 2^51 + 2^13`,
the way dalek's `FieldElement51::sub` does it: bias by `16p`, subtract, weak-reduce.

### The bias

**R1 · a bias before a subtraction** changes the **goal**: exec `x - y` on a machine word must not
go below 0, an underflow goal that nothing proves for arbitrary limbs. `x + K - y` is safe when `K`
is at least the bound on `y` (and `x + K` fits the type); `x - y + K` still underflows, since Rust
evaluates left to right. Take `K`'s limbs from a multiple of the modulus, so the value grows by
exactly that multiple and its class mod q is unchanged. The verifier checks the bias arithmetic by
itself. Placeholders: two-limb `x, y: [u32; 2]` of the toy field mod `q = 2^24 - 3`, with limbs
`< 2^13`; the bias `4q` as limbs `0x3FF4 = 4(2^12 - 3)` and `0x3FFC = 4(2^12 - 1)`. The guide adds
`K` to a copy `d0` of `x[0]` first and subtracts `y[0]` after: without the bias step that
subtraction underflows (and the value is off by `4q`); without the bound on `y[0]` the bias is no
longer known to be big enough.

| Experiment | Verifier |
|---|---|
| off R1 `d0 = d0 + 0x3FF4;` | ✗ overflow `d0 = d0 - y[0];` · ✗ postcondition `val2(r) == val2(x) - val2(y) + 4 * q(),` · ✘ `0 <= tmp% - index(y, tmp%)` |
| off R1 `y[0] < 0x2000,` | ✗ overflow `d0 = d0 - y[0];` · ✘ `0 <= tmp% - index(y, tmp%)` |
| probe `let bad: u32 = x[0] - y[0];` | ✗ overflow `let bad: u32 = x[0] - y[0];` · ✘ `0 <= tmp% - index(y, tmp%)` |
| probe `let bad: u32 = x[0] - y[0] + 0x3FF4;` | ✗ overflow `let bad: u32 = x[0] - y[0] + 0x3FF4;` · ✘ `0 <= tmp% - index(y, tmp%)` |
| probe `assert(0x3FF4 + 0x3FFC * pow2_12() == 4 * q());` | ✓ known |

In the exercise the bias is `16p`: `0x7F_FFFF_FFFF_FED0` on limb 0, `0x7F_FFFF_FFFF_FFF0` on
limbs 1–4, both above `2^54`.

### The split lemma

**R2 · a split lemma on one plain word** changes the **goal**: the default solver knows nothing
about `&` and `>>`, so `x & 0xFFF < 2^12` and `x == (x & 0xFFF) + (x >> 12)·2^12` fail as plain
asserts. A `proof fn` on one `u32` proves each by `by (bit_vector)`, on the word itself. It needs
no `requires`: the split holds for every word. The carry's bound (`x >> 12 < 2^20`) can be left out:
from the equation and `x < 2^32` the ordinary solver derives it. Placeholders: `x: u32`, split at
bit 12 with the mask `0xFFF = 2^12 - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 0xFFF < pow2_12());` | ✗ assertion `assert(x & 0xFFF < pow2_12());` |
| off R2 `assert(x & 0xFFF < pow2_12()) by (bit_vector);` | ✗ postcondition `x & 0xFFF < pow2_12(),` · ✘ `old(x) & 4095 < 4096` |
| off R2 `assert(x == (x & 0xFFF) + (x >> 12) * pow2_12()) by (bit_vector);` | ✗ postcondition `x == (x & 0xFFF) + (x >> 12) * pow2_12(),` · ✘ `old(x) == (old(x) & 4095) + (old(x) >> 12) * 4096` |

In the exercise the word is a `u64`, the split is at bit 51 with the mask `0x7_FFFF_FFFF_FFFF`, and
the carry's bound that follows is `x >> 51 < 2^13`: that `2^13` is the one in the frozen bounds.

### Carrying

**R3 · `proof { split(x[0]); }` in an exec fn** changes the **context**: the lemma's two facts
about `x[0] & mask` and `x[0] >> 12` become known at that point. They bound the carry, so the exec
`+` that adds it to the next limb cannot overflow, and they turn the value relation into linear
arithmetic: carrying from limb 0 into limb 1 keeps `val2` exactly. Placeholders: `x: [u32; 2]`
with `x[1] < 2^12`; `val2(l) = l[0] + l[1]·2^12`.

| Experiment | Verifier |
|---|---|
| off R3 `proof { r2_split12(x[0]); }` | ✗ overflow `[x[0] & 0xFFF, x[1] + (x[0] >> 12)]` · ✗ postcondition `r[0] < pow2_12(),` · ✘ `tmp% + (index(x, tmp%) >> 12) < 4294967296` |
| probe `assert(x[0] >> 12 < 0x10_0000);` | ✓ known |

**R4 · folding the top carry** changes the **context** the same way, with a factor: the carry `c`
out of the top limb is worth `c·2^24 = c·q + 3c`, so `3c` goes into limb 0 and the value drops by
exactly `c·q`. The relation is linear (`q()` is an inline literal), so after the split the
verifier proves it with no further step. A fold without the factor loses `2c`. Placeholders:
`x: [u32; 2]` with `x[0] < 2^12`, the carry `c = x[1] >> 12`.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r2_split12(x[1]); }` | ✗ overflow `let r = [x[0] + 3 * c, x[1] & 0xFFF];` · ✘ `3 * c < 4294967296` |
| probe `let r = [x[0] + c, x[1] & 0xFFF];` | ✗ postcondition `val2(r) == val2(x) - (x[1] >> 12) * q(),` · ✘ `val2(r) == val2(old(x)) - (old(x).view().index(1) >> 12) * 16777213` |

In the exercise the factor is 19 (`2^255 = p + 19`), and the frozen postcondition is a congruence,
`val(r) % p() == (val(a) - val(b)) % p()`. It needs no lemma: once every split is known,
`val(r) == val(a) - val(b) + (16 - c4)·p` is linear, and `%` by the literal `p()` of two numbers
that differ by a multiple of `p` is something the default solver settles by itself (measured on the
solution: no `vstd::arithmetic` lemma is called).

### Worked combination

**W1 · R2 + R3 + R4:** weak-reduced **addition** in the toy field: add limb by limb (nothing goes
below 0, so no bias), split both sums, carry limb 0 into limb 1, fold the top carry into limb 0
times 3. The second output `r.1` is the top carry: the number of `q`s dropped.

| Experiment | Verifier |
|---|---|
| off W1 `proof { r2_split12(t0); }` | ✗ overflow `([(t0 & 0xFFF) + 3 * c1, (t1 & 0xFFF) + c0], c1)` · ✘ `tmp% + clip(u32, 3 * c1) < 4294967296` |
| off W1 `proof { r2_split12(t1); }` | ✗ overflow `([(t0 & 0xFFF) + 3 * c1, (t1 & 0xFFF) + c0], c1)` · ✘ `3 * c1 < 4294967296` |

The exercise is W1 with three changes: a subtraction, so R1's bias comes first; five `u64` limbs
split at bit 51, with each carry moving one limb up; and the factor 19 on the top carry.

## Traps

- **Bias first.** `a[i] - b[i] + bias` underflows before the bias is added (R1). Write
  `a[i] + bias - b[i]`.
- **The bias must be a multiple of p, limb by limb.** Limb 0 gets `16(2^51 - 19)`, not
  `16(2^51 - 1)`: with the larger constant on every limb the value is off by `16·18`, and the `%`
  ensures fails although every limb is in range.
- **The top carry goes to limb 0 times 19.** Dropping it fails the `%` ensures (its `✘` line
  ends in `[rlimit exceeded]`); adding it without the factor, or as `18 * c4`, ends in "Resource
  limit (rlimit) exceeded" on the function.
- **The default solver knows nothing about `&` and `>>`.** Without a split call on a limb the very
  next addition is "possible arithmetic underflow/overflow", although it cannot overflow.
- **The split lemma needs its equation, not only the bounds.** Without
  `x == (x & mask) + (x >> 51)·2^51` the carry's bound is unknown too, and `19 * c4` "may overflow".
- **Call the split on the biased word `t[i]`**, the value whose bits you take, not on `a[i]`:
  `split_limb(a[2])` leaves `(t[2] & mask) + c1` "possible arithmetic underflow/overflow".
- **`%` and `/` are banned everywhere outside the spec**, proof code included. The proof needs
  neither.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| subtract limbs without underflow | `a[i] + bias_i - b[i]`, bias_i a limb of `16p` | R1 |
| the limbs of `16p` | `0x7F_FFFF_FFFF_FED0` (limb 0), `0x7F_FFFF_FFFF_FFF0` (limbs 1–4) | R1 |
| facts about `x & mask` and `x >> k` | a `proof fn` on one plain word, each ensures `by (bit_vector)` | R2 |
| the split at bit 51 | `x & 0x7_FFFF_FFFF_FFFF < pow2_51()`, `x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51()` | R2 |
| use the split on a limb | `proof { split(t[i]); }` before using `t[i] & mask`, `t[i] >> 51` | R3 |
| carry one limb up | `r[i] = (t[i] & mask) + (t[i-1] >> 51)` | R3 |
| fold the top carry mod `2^255 - 19` | `r[0] = (t[0] & mask) + 19 * (t[4] >> 51)` | R4 |
| a `%` ensures by a literal modulus | the exact linear relation; no lemma | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
