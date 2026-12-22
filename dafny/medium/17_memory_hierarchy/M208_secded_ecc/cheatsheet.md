# M208 · SECDED memory ECC: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the function or lemma whose name
starts with **Rn** there (R1 is `Chk1` with `R1_sees`, R2 `R2_one` and `R2_two`, R3 `R3_flip`, R4
`Open` with `R4_flags`, W1 `Vote` with `W1_repairs`). Toggle its step and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, `if` expressions,
`var x := e; body` inside a function body; bit-vectors (E071): `bv8`, `as`, `<<`, `>>`, `&`, `|`,
`^`. **New here:** parity checks as `^` chains of extracted bits; a `requires` on bit-vector
parameters as an error pattern, checked by the verifier for every value at once; flipping a bit at
a computed position (`x ^ (1 << k)`, with `k < 8`); a result datatype with guard lines; syndrome
decoding.

**Symbols.** An **ECC** (error-correcting code) stores extra **check bits** with every word, so the
memory controller can repair or flag bits that flipped in DRAM. A **parity** is the `^` of some bits:
`1` when an odd number of them are set (`^` on 0/1 values is addition mod 2). **SECDED** (single-error
correcting, double-error detecting) repairs any one flipped bit and reports any two. The exercise's
code is the (8,4) **extended Hamming code**, an 8-bit word (`bv8`) with 4 data bits:

```
position   0   1   2   3   4   5   6   7
holds      P0  P1  P2  d0  P4  d1  d2  d3
```

`d0..d3` are bits 0..3 of the data nibble `d` (`d < 16`). Check bit `Pj` (`j` = 1, 2, 4) is the parity
of the data positions `i` with `i & j != 0`, that is, whose binary form contains the value `j` (P1:
3, 5, 7; P2: 3, 6, 7; P4: 5, 6, 7), and `P0` makes the parity of all 8 bits even. Real DIMMs use the
same kind of SECDED code scaled up: a JEDEC DDR4/DDR5 **ECC DIMM** (a plug-in memory module) has a
72-bit bus carrying 64 data bits and 8 check bits of a (72,64) SECDED code, decoded by the memory
controller ("side-band" ECC). An **error pattern** is a mask `e`:
`w ^ e` flips exactly the bits set in `e`. `OneHot(e)` says `e` has exactly one bit set. The
**syndrome** is the word of check results that a decoder computes from what it read: all zero on a
codeword, and (for a good code) different for every error it must repair.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M208` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: a frozen lemma's `ensures`) | your `Decode` is wrong for some `d` and `e` allowed by that lemma's `requires`, or it is a recursive search the empty lemma bodies cannot unfold (a syndrome decoder needs no steps) | work out one case by hand: which `d`, which flipped bits, what your `Decode` returns; replace a search by the syndrome |
| Verification out of resource (+ a lemma's name) | the lemma is true or false, but your `Decode` is too costly to unfold (e.g. a 16-way chain comparing against every codeword) | the syndrome decoder: a few `^` checks, no search |
| function precondition could not be proved (+ related location: a `requires k < 8`) | a call `Bit(w, i)` (in the guide: `Get`, `Toggle`) where the position is not known to be below 8 | a `requires`, or build the position from 0/1 bits (R3) |
| shift amount must not exceed the width of the result (8) | `x << k` with `k` not known to be at most 8 | the same: a bound on `k` |
| when converting shift amount to a bit vector, the value to be converted might not fit in bv4 | reported with the line above, for the same unbounded `k` (Dafny converts a `bv8` shift amount to a 4-bit value first) | the same bound on `k` fixes both |
| a call to a ghost function is allowed only in specification contexts | compiled `Decode` calls the ghost `Encode` | compute the bits yourself; `Encode` belongs in the lemmas |
| assertion might not hold | the asserted fact is false for some value, or not known there | on bit-vectors it is usually false: look for the value |

A failed `ensures` is assumed afterwards, so with several wrong lemmas only some may be reported in
one run. Fix those and check again.

---

## Part 1 · `Decode`

Statement: write the body of `function Decode(w: bv8): Result`, which returns `Ok(d)` with the data
nibble `d` or `Uncorrectable`, so that the frozen lemmas verify **with their empty bodies**:
`NoError` (`Decode(Encode(d)) == Ok(d)`), `Single` (`Decode(Encode(d) ^ e) == Ok(d)` for every
one-bit `e`) and `Double` (`Decode(Encode(d) ^ e1 ^ e2) == Uncorrectable` for two different one-bit
patterns). `Encode` is ghost, so `Decode` must compute the checks itself.

### Parity checks

**R1 · a parity check `Get(x, i) ^ Get(x, j) ^ …`** changes the **context**: the function's value is
1 exactly when an odd number of the listed bits are set. Flipping a listed bit flips the check;
flipping any other bit leaves it alone, so a check "sees" exactly the bits in its chain. `x ^ m`
flips the bits set in the mask `m`; `4` is bit 2. Placeholders: `Get(x, k)` = `(x >> k) & 1`,
`Chk1(x)` = the parity of bits 0, 2, 4, one term per line.

| Experiment | Verifier |
|---|---|
| off R1 `^ Get(x, 2)` | ✗ postcondition `ensures Chk1(x ^ 4) != Chk1(x)` |
| probe `assert Chk1(x ^ 2) == Chk1(x);` | ✓ known |
| probe `assert Chk1(x) <= 1;` | ✓ known |

The probe on `x ^ 2` is the other half of the rule: bit 1 is not in the chain, so flipping it is
invisible to the check.

### Error patterns as `requires`

**R2 · `requires e in {…}` on a `bv8` parameter** changes the **context**: it names the error
patterns the lemma is about. A lemma with parameters claims its `ensures` for every value its
`requires` allows. For a claim built from bit operations like these (no recursion, no long
search), the verifier checks all `bv8` values by itself (it reasons bit by bit), so a true claim
needs no proof steps and a false one is reported at its `ensures`. Without the
`requires`, `e = 0` (no error), `e = 4` (bit 2, not in the chain) and `e = 10` (bits 1 and 3: two
flips that cancel) are allowed, and the claim is false there.
Placeholders: `Chk2(x)` = the parity of bits 1, 3, 5; masks `2, 8, 32` are bits 1, 3, 5.

| Experiment | Verifier |
|---|---|
| off R2 `requires e in {2, 8, 32}` | ✗ postcondition `ensures Chk2(x ^ e) != Chk2(x)` |
| probe `assert e != 0;` | ✓ known |
| off R2 `requires f1 != f2` | ✗ postcondition `ensures x ^ f1 ^ f2 != x && Chk2(x ^ f1 ^ f2) == Chk2(x)` |

`R2_two` shows two facts at once. Two **different** one-bit errors change the word but cancel in one
parity check, so a single check cannot see them. With `f1 == f2` the two flips undo each other and
the word does not change, which is why `Double` needs `e1 != e2`.

### Flipping a bit at a computed position

**R3 · `x ^ (1 << k)`** flips bit `k`, for a position `k` computed at run time. A shift amount may not
exceed the width (8), and `1 << 8` is `0` (it flips nothing), so `Toggle` `requires k < 8`, the bit
positions that exist (`Get` needs the same). That `requires` changes the **goal list**: every call
`Toggle(x, k)` adds the goal `k < 8` at the call. A value built from three 0/1 bits with `<<` and
`|` is below 8, and the verifier knows it (third probe), so a syndrome can be used as a shift
amount with no step. Placeholders: `Toggle(x, k)` =
`x ^ (1 << k)` with `requires k < 8`.

| Experiment | Verifier |
|---|---|
| off R3 `requires k < 8` | ✗ precondition `ensures Get(Toggle(x, k), k) != Get(x, k)` · ✗ postcondition `ensures Get(Toggle(x, k), k) != Get(x, k)` |
| probe `assert Toggle(Toggle(x, k), k) == x;` | ✓ known |
| probe `assert Toggle(x, k) == x + (1 << k);` | ✗ unknown |
| probe `assert Get(x, 0) \| (Get(x, 1) << 1) \| (Get(x, 2) << 2) < 8;` | ✓ known |

Without the `requires`, the calls in the `ensures` fail their own precondition, and the claim is not
proved for `k >= 8` either. The second probe fails because `^` is not `+`: it adds `1 << k` only when
bit `k` was 0.

### A result datatype and guard lines

**R4 · `datatype Verdict = Good(v: bv8) | Bad` with a guard line `if c then Bad else`** changes the
**context**: the function's value is `Bad` when `c` holds, and the rest of the body is reached only
when `c` is false. Comparisons bind looser than `^`, so `a ^ b == 1` means `(a ^ b) == 1`.
Placeholders: an even-parity code on 4 data bits, `Seal(d)` = `d` with bit 4 set to the parity of
bits 0..3, and `Open(w)` = `Bad` when the 5 bits have odd parity, else `Good(w & 0x0F)`.

| Experiment | Verifier |
|---|---|
| off R4 `if Get(w, 0) ^ Get(w, 1) ^ Get(w, 2) ^ Get(w, 3) ^ Get(w, 4) == 1 then Bad else` | ✗ postcondition `ensures Open(Seal(d) ^ e) == Bad` |
| probe `assert Open(Seal(d)) == Good(d);` | ✓ known |
| probe `assert Open(Seal(d) ^ 1 ^ 2) == Bad;` | ✗ unknown |

The last probe is the limit of one parity bit: two flips keep the parity even, so `Open` returns
`Good` with wrong data. Telling one error from two needs more checks than one.

### Worked combination

**W1 · R1 + R2 + R3 + R4: syndrome decoding** of the triple-repetition code: one data bit `b` copied
into bits 0, 1 and 2 (`Rep(b)`). Two pair checks, `a` = bit 0 `^` bit 1 and `c` = bit 1 `^` bit 2,
form the syndrome `s = a | (c << 1)`. A one-bit error in bit 0, 1 or 2 makes `s` equal to 1, 3 or 2:
each error has its own syndrome, so a table of three guard lines says which bit to flip back
(`Toggle`). Every table line is needed. Two errors give the syndrome of the third bit, so this code
**mis**corrects them (last probe).

| Experiment | Verifier |
|---|---|
| off W1 `else if s == 3 then Toggle(w, 1)` | ✗ postcondition `ensures Vote(Rep(b) ^ e) == Good(Rep(b))` |
| probe `assert Vote(Rep(b)) == Good(Rep(b));` | ✓ known |
| probe `assert Vote(Rep(b) ^ 1 ^ 2) == Good(Rep(b));` | ✗ unknown |

The exercise's code is laid out so that no table is needed: its syndrome, built from the three
checks in order, is itself the position to flip. Its extra bit `P0` is what tells one error from
two, the case where W1 goes wrong.

## Traps

- **`|` binds tighter than `<<`.** `s1 | s2 << 1 | s4 << 2` parses, but as a different expression,
  and the verifier then reports `Single` and `Double`. Parenthesize every shifted operand, as
  `Encode`'s last line does.
- **`Encode` is ghost.** Calling it from `Decode` (to compare against the codeword) is rejected
  before verification: "a call to a ghost function is allowed only in specification contexts".
- **Only the syndrome decoder verifies with the empty lemma bodies.** Decoding by nearest codeword
  (a compiled copy of `Encode`, then "the `d < 16` whose codeword differs from `w` in at most one
  bit") is also a correct decoder, but the verifier cannot unfold it: as a recursive search over
  `d` the three lemmas fail with "a postcondition could not be proved" (the frozen bodies give it
  too little fuel to unroll 16 calls), and as a 16-way `if` chain `Double` runs out of resource.
- **Flip only on odd parity.** Correcting whenever `s != 0` is a plain Hamming (SEC) decoder: two
  flips then give a nonzero syndrome and are "repaired" into wrong data, and `Double` fails.
- **A flip of `P0` gives `s == 0` with `p == 1`.** Flipping bit `s` = bit 0 is harmless (it is a check
  bit), so the one-error branch needs no special case.
- **A shift amount must be known to be at most 8** (the width). `w ^ (1 << s)` with `s` built from
  three bits is fine; an amount the verifier cannot bound gives "shift amount must not exceed the
  width of the result (8)" together with "when converting shift amount to a bit vector, the value
  to be converted might not fit in bv4".
- **The lemmas are tests, not proofs to write.** Their bodies are frozen and empty. For a syndrome
  decoder a failure means `Decode` is wrong for some `d` and error pattern: find that case by hand
  rather than adding steps. (A search decoder can also fail by being too costly to unfold, above.)
- **A failed `ensures` is assumed afterwards**, so a fix can make a new failure appear in a later
  lemma. Check again after each fix.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bit `i` of `w` as 0/1 | `Bit(w, i)` = `(w >> i) & 1`, `i < 8` | R1 |
| the parity of some bits | `Bit(w, i) ^ Bit(w, j) ^ …` | R1 |
| a check sees a flip of bit `i` | `i` is in the check's `^` chain | R1 |
| claim a fact for every one-bit error | `requires e in {…}` (or `OneHot(e)`), no proof steps | R2 |
| two flips that cancel | `x ^ e ^ e == x`; `Double` needs `e1 != e2` | R2 |
| flip bit `k` | `w ^ (1 << k)`, with `k < 8` known | R3 |
| several 0/1 bits side by side | `a \| (b << 1) \| (c << 2)` (< 8, parenthesized) | R3 |
| a result that may fail | `datatype R = Ok(d: bv8) \| Fail`; guard line `if c then Fail else` | R4 |
| syndrome decoding | checks → syndrome → flip the bit it names | W1 |
| tell one error from two | the overall parity `p`: 1 for one flip, 0 for two | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
