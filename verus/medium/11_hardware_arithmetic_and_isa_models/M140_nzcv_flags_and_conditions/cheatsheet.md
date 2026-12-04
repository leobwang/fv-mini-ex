# M140 · NZCV flags and condition codes: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `spec fn`, structs and
enums, `u8`/`u32`. E111's `assert(F) by (bit_vector) requires A;` (the bit-vector solver proves
`F` about `&`, `|`, `^`, `<<`, `>>` from its own `requires` only), E112's `signed(x)` convention,
and E040's ghost parameters `Ghost(x): Ghost<T>` (spec values the body cannot read).
**New here:** bridge facts that turn a bit test into a comparison; one fact for a gate formula
over several words; which names may stay inside a bit-vector fact; `wrapping_add`/`wrapping_sub`
as numbers; a struct-valued `ensures` and how its failure prints; an exec `match` checked arm by
arm against a spec `match`. The flag rules themselves (when does an addition overflow, so what
does the V gate mean?) are the exercise's question: no entry answers them.

**The model.** AArch32 sets four flags after `ADDS` (r = a + b), `SUBS` and `CMP` (r = a - b),
on 32-bit words, where r is the wrapped result `wrap(a ± b)` (x mod 2^32 as a `u32`). **N**: r is
negative read as signed, `signed(r) < 0`. **Z**: r is 0. **C**: the unsigned carry out; for an
addition, `a + b >= 2^32`; for a subtraction, ARM sets C to NOT borrow, so C means `a >= b`.
**V**: signed overflow, the exact `signed(a) ± signed(b)` is outside `[-2^31, 2^31)`
(`!in_i32(…)`). `adds_flags`/`subs_flags` say this in terms of exact integers. The ALU has no
exact integers: only the words a, b and the 32-bit result r. So it computes each flag as a gate
on those three words: N is bit 31 of r (a word's sign), V is bit 31 of a formula with `^` and
`&`. The exercise freezes those gates in the bodies of `adds` and `subs`; your part is the proof
that each gate is the flag the spec defines. A condition code (the instruction's 4-bit `cond`
field) asks a question about the last `CMP a, b` using only the flags: `EQ`/`NE` equal or not,
`HS`/`LO`/`HI`/`LS` (Arm also writes `CS`/`CC` for `HS`/`LO`) unsigned `>=`, `<`, `>`, `<=`,
`GE`/`LT`/`GT`/`LE` the signed ones, `MI`/`PL` the sign of r, and `VS`/`VC` the overflow.
`holds(c, a, b)` is each question's meaning.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M140` checks that.
To try a step of the exercise, copy `problem.rs` and run `tools/check-file <copy>` on the copy.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `f == spec_fn(…)` (a struct) | the tree splits the struct equality into fields: the field marked `✘` (`f.v == spec_fn(…).v ✘`) is the one not proved | the bridge fact for that field's gate (R1, R2); if the field is a comparison, or the fact verifies, the rule itself is wrong in some case |
| postcondition not satisfied on `r == spec_fn(*k, …)` after a `match` | some arm's formula is wrong, or the `requires` that says what the summary means is missing (R4). The tree expands the spec fn's arms, and its `✘` marks do not point at the wrong arm | test one arm at a time on a copy |
| bitvector assertion not satisfied | the fact is false for some values of its words. Often it depends on how a name was computed (`t = x & y`), which the bit-vector solver does not see | spell the name out, or state a fact that holds for every value of it (R2) |
| assertion failed on a plain `assert` about `>>`, `&`, `^` | the ordinary solver does not know what these compute | add `by (bit_vector)` (R1) |
| precondition not satisfied at a call | the callee's `requires` is not known for the arguments; for a struct argument the tree names the field | a bridge fact for that field (W2) |
| possible arithmetic underflow/overflow | an exec `a + b` or `a - b` on `u32` | `a.wrapping_add(b)`, `a.wrapping_sub(b)` (R3) |

In the ✔/✘ tree a parameter `a` prints as `old(a)`, `x >> 7u8` as `x >> 7`, and a chained
comparison `lo <= e < hi` as `tmp%%` comparisons.

---

## Part 1 · `adds`

Statement: the body is frozen. It returns the four flags of `ADDS a, b` as gates on the words a,
b and r; the `ensures` says they equal `adds_flags(a, b)`. The hole is the proof block. Finding
what the V gate means in terms of signs is your part; the entries are what the verifier needs
once you know it.

### A bit test as a comparison

**R1 · `assert((x >> 7u8 == 1u8) == (x >= 0x80u8)) by (bit_vector);`** changes the **context**. A
bit test, here bit 7 of a byte, means nothing to the ordinary solver. The bridge fact turns it into
a comparison, and from the comparison the ordinary solver unfolds `s8(x)` (the signed value of a
byte: `x - 256` when `x >= 128`) by itself. In this small case the bit-vector solver could even
prove the whole `ensures` (second probe: it sees `s8`'s body). The comparison is the shorter
fact, and since it holds for every `x` it may keep a name whose value only the ordinary solver
knows, such as a wrapped result (R3, W1). Placeholders: `x: u8`, `s8`.

| Experiment | Verifier |
|---|---|
| probe `assert((x >> 7u8 == 1u8) == (x >= 0x80u8));` | ✗ unknown |
| probe `assert((x >> 7u8 == 1u8) == (s8(x) < 0)) by (bit_vector);` | ✓ known |
| off R1 `assert((x >> 7u8 == 1u8) == (x >= 0x80u8)) by (bit_vector);` | ✗ postcondition `(x >> 7u8 == 1) == (s8(x) < 0)` · ✘ `old(x) >> 7 == 1` |

### A formula over several words

**R2 · one bit-vector fact for a formula over several words,** stated as a combination of
comparisons, changes the **context** the same way. One R1 fact per word is not enough: the
ordinary solver cannot read `x & y` at all, so the fact must be about the whole formula. Which
names may appear in it? Inside `by (bit_vector)` every name is a word with no known value (E111).
So a fact that depends on how a name was computed (`t` is `x & y`) fails unless it spells the
name out. A fact that holds for **every** value of a name may keep the name as it is (second
probe: true for every `t`). Placeholders: `x y: u8`, `t = x & y`.

| Experiment | Verifier |
|---|---|
| probe `assert((t >> 7u8 == 1u8) == (x >= 0x80u8 && y >= 0x80u8)) by (bit_vector);` | ✗ unknown |
| probe `assert(((x & t) >> 7u8 == 1u8) == (x >= 0x80u8 && t >= 0x80u8)) by (bit_vector);` | ✓ known |
| off R2 `assert(((x & y) >> 7u8 == 1u8) == (x >= 0x80u8 && y >= 0x80u8)) by (bit_vector);` | ✗ postcondition `b == (s8(x) < 0 && s8(y) < 0)` · ✘ `s8(old(x)) < 0` |

The first probe is "bitvector assertion not satisfied": for an arbitrary `t` it is false.

### A wrapped result is a number

**R3 · `x.wrapping_add(y)`** (likewise `wrapping_sub`) changes the **context**: there is no
overflow goal, and the result is known as a number, `(x + y) mod 2^8`, the same as `wrap8(x + y)`.
The ordinary solver splits on whether `x + y` reached `2^8` by itself, and can compare the result
with anything. A plain `x + y` on `u8` is an overflow goal it cannot prove. There is no step here.
Placeholders: `x y: u8`, `wrap8(x) = x mod 2^8`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = x + y;` | ✗ overflow `let bad: u8 = x + y;` · ✘ `x + y < 256` |
| probe `assert(r == x + y);` | ✗ unknown |
| probe `assert(x + y >= 0x100 ==> r == x + y - 0x100);` | ✓ known |

In the exercise, the flags that are comparisons of a, b and r (Z, and C) need nothing: the
ordinary solver knows r's value (R3) and splits on the wrap by itself. Each bit test (N, V)
needs an R1 or R2 fact that turns it into comparisons (sizes, and signs as
`x >= 0x8000_0000u32`), with r kept as a name; the ordinary solver then unfolds `signed` and
combines the comparisons with r's value. The verifier checks the rule your fact states; it does
not find it.

## Part 2 · `subs`

Statement: the same for `SUBS a, b`, equal to `subs_flags(a, b)`, with its own frozen gates. No
new entry: R3 with `wrapping_sub`, R1 for N and R2 for V's gate. C is NOT borrow, the frozen
comparison `a >= b`, and needs nothing. The V gate is the subtraction's own: work out what it
means again rather than reusing the addition's rule.

## Part 3 · `cond_passed`

Statement: given only the flags `*f` of `CMP a, b` (`a` and `b` are ghost) and a condition code
`*c`, return whether the condition holds, `holds(*c, a, b)`.

### Matching an enum against a spec match

**R4 · `match k { Kind::Neg => e1, … }`** against a spec fn that matches the same enum changes
the **context** of each arm: the arm knows its variant, so the `ensures` is checked against that
variant's case of the spec fn only (the probe). The body reads only the exec summary `*s`, since
`x` is ghost (E040). The `requires` is what says what `*s` means for `x`; without it every arm
fails. Placeholders: `Seen { top, odd }`, `seen(x)`, the enum `Kind` and `is_kind(k, x)`.

| Experiment | Verifier |
|---|---|
| off R4 `*s == seen(x),` | ✗ postcondition `r == is_kind(*k, x)` · ✘ `is_kind(old(k), old(x))` |
| probe `assert(is_kind(*k, x) == (x % 2 == 1));` | ✓ known |

Once the `requires` is there and every arm is right, nothing else is needed: each arm is a small
fact about the summary.

### Worked combinations

**W1 · R3 + R1:** a byte `x` fits in 7 signed bits (`-64 <= s8(x) < 64`) exactly when `x + 64`,
wrapped, has bit 7 clear. The wrapping add gives the ordinary solver r's value (R3). One
bit-vector fact about r alone, true for every r, turns the bit test into a comparison (R1). The
ordinary solver does the case split on the wrap.

| Experiment | Verifier |
|---|---|
| off W1 `assert((r >> 7u8 == 0u8) == (r < 0x80u8)) by (bit_vector);` | ✗ postcondition `b == (-64 <= s8(x) < 64)` |

**W2 · R1 + R4:** build the summary with gates (`top` from bit 7, `odd` from bit 0) and pass it
to `r4_kind` with `Ghost(x)`. Each gate needs a bridge fact that turns it into what `seen(x)` says,
or the call's `requires` fails on that field.

| Experiment | Verifier |
|---|---|
| off W2 `assert((x >> 7u8 == 1u8) == (x >= 0x80u8)) by (bit_vector);` | ✗ precondition `r4_kind(k, &s, Ghost(x))` · ✘ `s.top == seen(x).top` |
| off W2 `assert((x & 1u8 == 1u8) == (x % 2u8 == 1u8)) by (bit_vector);` | ✗ precondition `r4_kind(k, &s, Ghost(x))` · ✘ `s.odd == seen(x).odd` |

The exercise's `adds` and `subs` are W1's pattern at 32 bits: the frozen gates need one bridge
fact per bit test (R1 for a single bit, R2 for a formula over several words). `cond_passed` is
R4 with the flags as the summary.

## Traps

- **Z and C need no proof:** both frozen flags are comparisons of numbers the ordinary solver
  knows (R3). Only the bit tests N and V need facts.
- **A wrong rule fails in the fact itself.** The gate is frozen, so a V fact that states a rule
  wrong in some case is false: "bitvector assertion not satisfied", and the postcondition still
  fails on `f.v`. Check the rule on small cases first.
- **State the V fact as comparisons, not as sign bits.** `(a >> 31u32) == (b >> 31u32)` is true
  in bit_vector and useless outside it: the fact verifies, and the postcondition still fails on
  `f.v`.
- **r may stay as a name in a fact that holds for every r** (R2). A fact whose truth depends on
  r's value (for example one with `signed(a) + signed(b)` on the right) is false for an arbitrary
  r: "bitvector assertion not satisfied". With r spelled out as `wrap(a + b)` such a fact does
  verify, if your gate is right (the bit-vector solver sees `wrap`'s and `signed`'s bodies).
- **Do not hunt for a wrong `match` arm in the tree** (R4): the ✘ marks under `holds(…)` follow
  the spec fn's arms, not your bug. Change one arm at a time on a copy.
- **GE is not `!N`.** N is the sign of the wrapped difference, which is the wrong sign exactly
  when the subtraction overflowed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit test the ordinary solver can use | `assert((x >> 7u8 == 1u8) == (x >= 0x80u8)) by (bit_vector);` | R1 |
| a formula over several words as comparisons | `assert(((x & y) >> 7u8 == 1u8) == (x >= 0x80u8 && y >= 0x80u8)) by (bit_vector);` | R2 |
| a name inside a bit-vector fact | keep it only if the fact holds for every value of it; else spell it out | R2 |
| a wrapped sum with no overflow goal | `let r = x.wrapping_add(y);` (then `r == wrap8(x + y)` is known) | R3 |
| answer from a summary of ghost inputs | `requires *s == seen(x)`, then `match k { Kind::Neg => s.top, … }` | R4 |
| find the failing field of a struct ensures | read the `✘` field line in the tree | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
