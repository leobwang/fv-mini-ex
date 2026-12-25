# M212 · SECDED Hamming(8,4): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `proof { }`
blocks inside exec code, `u8` and its operators `>> << & | ^`, enums and their constructors. E130
(*Tree-PLRU protects the two most recent ways*) met `by (bit_vector)` over nested spec fns.
**New here:** writing spec fn bodies that frozen lemmas constrain, `by (bit_vector)` with its own
`requires`, single-bit flips `c ^ (1u8 << i)`, enum results next to the bit-vector solver, the
overflow goal of an exec shift, and exec code that mirrors a spec fn.

Symbols: `^` is bitwise XOR (exclusive or: 1 when exactly one side is 1), never a power. The
*parity* of some bits is their XOR: 0 when an even number of them are 1. *Position* `k` of a byte is
bit `k`, bit 0 the least significant. A *SECDED* code (single error correction, double error
detection) stores data so that one flipped bit can be located and undone, and two flipped bits are
reported instead of being "corrected" into wrong data. The *syndrome* of a received word is the
number formed by re-checking each parity group: 0 when every group checks out.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M212` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| bitvector assertion not satisfied | the bit-vector solver found a counterexample to the assert from its own `requires`: a bound is missing there (R2, R3, R5), or the fact is false (a wrong parity group in `enc`) | restate the bound in the assert's `requires`; otherwise test the spec fn on literals (R1) |
| assertion failed | a plain `assert` (no `by (bit_vector)`) about `>>`, `&`, `^`, `\|`: the ordinary solver does not know what they compute | add `by (bit_vector)` (R1) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | no fact gives that clause. In `secded`: the bit_vector assert for that clause is missing, or it does not state what `dec`'s if-chain tests (R4). In `decode`: the exec expressions differ from the spec fns' bodies (R7) | the missing assert; in `decode`, copy the spec body exactly |
| possible bit shift underflow/overflow (tree `s < 8 ✘`) | an exec `1u8 << s` with `s` not known to be below 8 | a `proof { }` block with a bit_vector bound (R6) |
| unsupported for bit-vector: expression conversion Ctor(…) | a `by (bit_vector)` assert mentions an enum value (`Decoded::Clean(..)`), directly or inside an unfolded spec fn. Verus stops before verifying anything | assert the `u8` facts instead and let the ordinary solver handle the enum (R4) |

In the trees Verus writes a parameter `x` as `old(x)`, literals in decimal (`with_par(7) == 135`),
and an enum equation `e == Check::Good(v)` as two parts: `!(e is Bad)` (the variant) and
`e.0 == v` (the payload).

---

## Part 1 · `enc`

Statement: `enc(d)` is the codeword for `d < 16` in the GOAL's layout: data bits at positions 3, 5,
6, 7, Hamming parity at 1, 2, 4, overall parity at 0. You write its body. The given lemma
`enc_layout` checks exactly this layout, with one bit_vector assert for the data bits and one per parity
group. It is needed because `secded` (Part 3) holds for other codes too: flipping position 0 in every
codeword, with a matching `dec`, still corrects one error and detects two. Test `enc` on literals first.

### Testing bit-level spec fns

**R1 · `assert(F) by (bit_vector);`** changes the **goal**: `F` goes to the bit-vector solver, which
knows what `>> << & | ^` compute on fixed-width integers and unfolds open, non-recursive spec fns
(here `par7` inside `with_par`). The ordinary solver treats those operators as unknown functions,
even on literals, so a plain `assert` of a true literal fact fails. Use it to test a spec fn on two
or three values before proving anything about it: a wrong value gives "bitvector assertion not
satisfied". Placeholders: the parity byte `with_par(x)` (7-bit `x`, parity in bit 7).

| Experiment | Verifier |
|---|---|
| probe `assert(with_par(0x07u8) == 0x87u8);` | ✗ unknown |
| off R1 `assert(with_par(0x03u8) == 0x03u8 && with_par(0x07u8) == 0x87u8) by (bit_vector);` | ✗ postcondition `with_par(0x03u8) == 0x03u8,` · ✗ postcondition `with_par(0x07u8) == 0x87u8,` · ✘ `with_par(3) == 3` · ✘ `with_par(7) == 135` |

## Part 2 · `dec` (and its helpers `syn`, `par`, `data`)

Statement: `dec(c)` is the decoder's verdict on a received word `c`: `Clean(data)`,
`Corrected(data)` or `DoubleError`. You write its body and the bodies of three helper spec fns the
stub declares outside the spec regions (change, rename or delete them freely).

### Enum results

**R4 · an enum result** changes the **goal** in two parts. The bit-vector solver handles only
integers and bools: an assert that mentions `Check::Good(..)`, even through an unfolded spec fn, is
rejected before verification with "unsupported for bit-vector: expression conversion Ctor(…)". So
a bit-level decoder is an if-chain on `u8`-valued helper spec fns, and a proof asserts
`by (bit_vector)` the `u8` facts the if-chain tests and returns (`par8` is 0, the payload `low7` is
`x`). The ordinary solver then unfolds the if-chain and picks the branch, with no bit reasoning.
Placeholders: `check(c)` returns `Good(low7(c))` when `par8(c) == 0`, else `Bad`.

| Experiment | Verifier |
|---|---|
| probe `assert(par8(with_par(x)) == 0);` | ✗ unknown |
| off R4 `assert(par8(with_par(x)) == 0 && low7(with_par(x)) == x) by (bit_vector) requires x < 128;` | ✗ postcondition `check(with_par(x)) == Check::Good(x),` · ✘ `!(check(with_par(old(x))) is Bad)` · ✘ `check(with_par(old(x))).0 == old(x)` |

The probe is a plain assert: without `by (bit_vector)` even the `u8` fact is unknown (R1).

## Part 3 · `secded`

Statement: for `d < 16` and positions `i != j`, both below 8: `dec(enc(d)) == Clean(d)`; one error
at `i` gives `Corrected(d)`; two errors at `i` and `j` give `DoubleError`. Since some `j != i`
always exists, the middle clause covers every single error. Each clause is an enum equation, so
each needs one bit_vector assert of `u8` facts (R4), with its bounds restated.

### The assert's own requires

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **goal list**: each `A` is first a
goal at that point, then the bit-vector solver proves `F` from `A` alone, for every value of `F`'s
variables at once. It does not see the function's `requires` (nor earlier asserts, nor `let`s), so
a bound `F` needs is restated in the assert's `requires`. Without `x < 128` the fact is false (bit
7 of `x` would collide with the parity bit), and the assert fails with "bitvector assertion not
satisfied". Placeholders: `x: u8` with `x < 128`.

| Experiment | Verifier |
|---|---|
| probe `assert(low7(with_par(x)) == x && par8(with_par(x)) == 0) by (bit_vector);` | ✗ unknown |
| off R2 `assert(low7(with_par(x)) == x && par8(with_par(x)) == 0) by (bit_vector) requires x < 128;` | ✗ postcondition `low7(with_par(x)) == x,` · ✗ postcondition `par8(with_par(x)) == 0,` · ✘ `low7(with_par(old(x))) == old(x)` · ✘ `par8(with_par(old(x))) == 0` |

### One error, two errors

**R3 · `c ^ (1u8 << i)`** is `c` with bit `i` flipped: an error at position `i`. In the bit-vector
solver a shift by 8 or more gives 0, which flips nothing, so the assert's `requires` needs `i < 8`.
One flipped bit always changes a parity (an XOR over all bits). Placeholders: `c, i: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(par8(c ^ (1u8 << i)) != par8(c)) by (bit_vector);` | ✗ unknown |
| off R3 `assert(par8(c ^ (1u8 << i)) != par8(c)) by (bit_vector) requires i < 8;` | ✗ postcondition `par8(c ^ (1u8 << i)) != par8(c),` |

**R5 · two errors `c ^ (1u8 << i) ^ (1u8 << j)`** are two errors only when `i != j`: at `i == j`
the second flip undoes the first and `c` comes back. So `i != j` goes into the `requires` too.
Two flips leave every parity over all bits unchanged, which is why a decoder needs a second test
(the syndrome) to tell "two errors" from "no error". Placeholders: `c, i, j: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(c ^ (1u8 << i) ^ (1u8 << j) != c) by (bit_vector) requires i < 8, j < 8;` | ✗ unknown |
| off R5 `assert(c ^ (1u8 << i) ^ (1u8 << j) != c) by (bit_vector) requires i < 8, j < 8, i != j;` | ✗ postcondition `c ^ (1u8 << i) ^ (1u8 << j) != c,` |

### Worked combination

**W1 · R3 + R4:** the parity checker catches every single error: `check(with_par(x) ^ (1u8 << i))`
is `Bad`. The assert states the `u8` fact the if-chain tests (`par8` is 1, so the else branch), with
both bounds restated (R2, R3). The ordinary solver then unfolds `check` (R4). The exercise does
this three times, once per clause, and the Corrected clause also states the payload.

| Experiment | Verifier |
|---|---|
| off W1 `assert(par8(with_par(x) ^ (1u8 << i)) == 1) by (bit_vector) requires x < 128, i < 8;` | ✗ postcondition `check(with_par(x) ^ (1u8 << i)) == Check::Bad,` |

## Part 4 · `decode`

Statement: exec code with `ensures r == dec(c)`: the decoder as it would run in a memory
controller.

### The shift bound

**R6 · an exec shift `1u8 << s`** adds an **overflow goal** to the goal list: `s < 8` ("possible
bit shift underflow/overflow"). When `s` is computed with bit operators, the ordinary solver cannot
bound it. Prove the bound `by (bit_vector)` in a `proof { }` block. The bit-vector solver does not
see `let`s, so `assert(s < 8) by (bit_vector)` fails (`s` is just some `u8` to it): state the bound
about the parameters, here about `slot(cmd)`, the spec fn whose body `s` copies. By R7 the verifier
knows `s == slot(cmd)`, so the bound carries over. Placeholders: `cmd: u8`, `slot(cmd) = cmd >> 5`.

| Experiment | Verifier |
|---|---|
| probe `assert(s < 8) by (bit_vector);` | ✗ unknown |
| off R6 `assert(slot(cmd) < 8) by (bit_vector);` | ✗ overflow `c ^ (1u8 << s)` · ✘ `s < 8` |

### Exec code that mirrors a spec fn

**R7 · exec expressions vs spec fn bodies** change the **context**. Exec code cannot call a spec fn
(`par8`, `syn`), but exec `>> & ^ |` are the same operators as in spec code. An exec expression
written exactly as a spec fn's body is known equal to that spec fn by unfolding, with no step. An
expression that is equal but written differently (here `par8` computed by folding, 3 XORs instead
of 8; in the exercise even `c & 1` for `bit(c, 0)`, whose body is `(c >> 0) & 1`) is not: link it
with a bit_vector assert about the parameters, as in R6. The probe asks the same about the `let`
`p`, which the bit-vector solver cannot see. Placeholders: `c: u8`, the parity fold `t`, `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(p == par8(c)) by (bit_vector);` | ✗ unknown |
| off R7 `assert(((c ^ (c >> 4u8)) ^ ((c ^ (c >> 4u8)) >> 2u8) ^ (((c ^ (c >> 4u8)) ^ ((c ^ (c >> 4u8)) >> 2u8)) >> 1u8)) & 1 == par8(c)) by (bit_vector);` | ✗ postcondition `r == check(c),` · ✘ `check(old(c)) is Good` |

The exercise's `decode` is easiest as a copy: the eight bits as `let`s with `bit`'s body, then
`syn`'s and `par`'s bodies on them. Then nothing needs linking, and only R6's bound remains.

## Traps

- **The bit-vector solver sees only the assert.** Not the function's `requires`, not earlier
  asserts, not `let`s (R2, R6). Write each received word out in full
  (`enc(d) ^ (1u8 << i)`), and restate `d < 16`, `i < 8`, `j < 8`, `i != j` where needed.
- **No enum inside `by (bit_vector)`** (R4). An assert of `dec(..) == Decoded::Clean(d)` by
  (bit_vector) stops Verus with "unsupported for bit-vector: expression conversion Ctor(…)"
  (measured). Assert the helpers' `u8` values instead.
- **`i != j` matters** (R5). Without it the DoubleError assert is false at `i == j`: "bitvector
  assertion not satisfied".
- **An error in `enc_layout` is an error in `enc`.** The lemma is given; the failing assert names the
  group that is wrong. A wrong group also fails `secded`'s asserts (measured: leaving out position 0
  fails all three). Test `enc(1) == 0x0F` and `enc(2) == 0x33` first (R1).
- **Exec code must copy the spec bodies exactly** (R7). `c & 1` for bit 0 is equal to
  `(c >> 0) & 1`, but the verifier does not know that, and `decode`'s postcondition fails
  (measured). Write `(c >> 0u8) & 1`.
- **An exec `1u8 << s` needs `s < 8`** (R6). Assert `syn(c) < 8` by (bit_vector), not `s < 8`.
- **`^` is XOR, not a power.** `2 ^ 3` is 1.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| test a bit-level spec fn on literals | `assert(f(1) == 0x0F && f(2) == 0x33) by (bit_vector);` | R1 |
| a bit fact for every value, under a bound | `assert(F) by (bit_vector) requires x < 128;` | R2 |
| bit `k` of `c`; `c` with bit `i` flipped | `(c >> k) & 1`; `c ^ (1u8 << i)` with `i < 8` in the `requires` | R3 |
| an enum-valued spec fn's result | if-chain on `u8` helpers; assert the helpers' values by (bit_vector) | R4 |
| two different errors | `c ^ (1u8 << i) ^ (1u8 << j)` with `i != j` in the `requires` | R5 |
| exec `1u8 << s` with a computed `s` | `proof { assert(spec_of_s(c) < 8) by (bit_vector); }` | R6 |
| exec code equal to a spec fn | copy its body exactly (or link by (bit_vector) on the parameters) | R7 |
| a decoder verdict for one error | assert the tested value and the payload, all bounds restated | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
