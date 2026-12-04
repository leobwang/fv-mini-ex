# M117 · ALU subtract flags and signed branches: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, functions, `requires`/`ensures`, datatypes and `match`, ghost
functions (M020). **New here:** bitvector types (`bv4`, `bv8`) and their wrap-around arithmetic,
`>>`, `&` and `^` on bitvectors, unsigned order on bitvectors versus two's-complement order,
signed overflow, and what a method call tells its caller (only the ensures).

**Symbols.** A `bv8` is an 8-bit bitvector: a value 0..255 with bit operations, whose `+` and `-`
wrap around mod 256. `x as int` is its **unsigned** value 0..255 (in the spec only: `as` is banned
in your code). `Signed(x)` is its **two's-complement** value, -128..127: the unsigned value, minus
256 when bit 7 (the sign bit) is 1. ARM's `SUBS` computes `s = a - b` and four flags, as
`SubFlags` does; `CMP a, b` is the same subtraction that keeps only the flags and throws `s` away:

| Flag | Name | Meaning after `a - b` |
|---|---|---|
| N | negative | bit 7 of `s` is 1 |
| Z | zero | `s == 0`, so `a == b` |
| C | carry | ARM convention: NO borrow, `a >= b` as unsigned numbers |
| V | overflow | the true signed difference `Signed(a) - Signed(b)` does not fit in -128..127 |

The spec pins V by the test of BLT, ARM's signed "branch if less than": N != V exactly when
`Signed(a) < Signed(b)`.
The condition codes of `Holds` are ARM's integer comparisons: EQ, NE (equal, not equal); LT, GE,
GT, LE (signed <, >=, >, <=); LO, HS, HI, LS (unsigned <, >=, >, <=; "lower", "higher or same",
"higher", "lower or same").

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) or the errors it causes |

A probe that assigns a variable (`c := s <= a;`) runs after the correct line and overwrites it: it
tries a wrong formula, and the row lists the ensures that formula breaks. Error kinds are the
messages under *Reading the verifier output*. Every row is a result the verifier really gives on
`guide.dfy`; `tools/guide_sync.py dafny M117` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value you computed does not satisfy that `ensures` for some inputs; with `{:isolate_assertions}` the related location is the one flag that is wrong | fix the formula for that output |
| out-parameter 'f', which is subject to definite-assignment rules, might be uninitialized at this return point | the body never assigns that output (the stub's empty body) | assign every output |
| a call to a ghost function is allowed only in specification contexts | code calls `Signed` (or `Holds`, a ghost predicate) | compute the value from the bits |
| ghost variables such as v are allowed only in specification contexts | a `var` computed from a ghost function is ghost, and then flows into an output | the same: no `Signed` in code |
| `banned for this problem: as` (from `./check`, before verification) | your code converts with `as` | bit operations and bitvector comparisons only |

---

## Part 1 · `SubFlags`

Statement: return `s = a - b` and the flags `Flags(n, z, c, v)` with N = bit 7 of `s`, Z = (`s` is 0),
C = (`a >= b` unsigned), and V such that N != V exactly when `Signed(a) < Signed(b)`. The method
carries `{:isolate_assertions}`, so each `ensures` is proved, and reported, on its own.

### Bitvector arithmetic and bits

**R1 · `x - y` on bitvectors wraps around; `requires y <= x`** changes the **context**. Bitvector
arithmetic is modular: `x - y` is never an error, it is the true difference plus 16 (on `bv4`; 256
on `bv8`) when `y > x`, a borrow. With the requires (no borrow) the verifier knows the `bv4`
difference *is* the integer difference of the unsigned values. Comparisons on bitvectors such as
`y <= x` compare unsigned values. The guide's `U4(x)` adds up bit weights 8, 4, 2, 1; the probe
shows it is what `x as int` gives. Placeholders: `x y: bv4`.

| Experiment | Verifier |
|---|---|
| off R1 `requires y <= x` | ✗ postcondition `ensures U4(x - y) == U4(x) - U4(y)` |
| probe `assert U4(x) == x as int;` | ✓ known |

In the exercise, "no borrow" is exactly the carry flag C.

**R2 · `x >> 3 == 1` reads the top bit; as a requires** it changes the **context**. `x >> k` shifts
right by `k` and fills with zeros, so on `bv4` the value `x >> 3` is bit 3 alone, 0 or 1. `x & 8 != 0`
says the same with a mask. With the top bit known to be 1, the verifier knows the signed value is
the unsigned value minus 16, so it is negative. On `bv8` the top bit is bit 7: `x >> 7 == 1`.
Placeholders: `x: bv4`; `S4(x)` is the guide's two's-complement value, with bit 3 weighing -8.

| Experiment | Verifier |
|---|---|
| off R2 `requires x >> 3 == 1` | ✗ postcondition `ensures S4(x) == U4(x) - 16` |
| probe `assert (x >> 3 == 1) == (x & 8 != 0);` | ✓ known |
| probe `assert S4(x) < 0;` | ✓ known |

### Unsigned order, signed order, overflow

**R3 · `<` on bitvectors is unsigned order; `requires a >> 3 == b >> 3`** changes the **context**.
Signed order agrees with unsigned order exactly when the two top bits are equal. With different top
bits they disagree: `0xF < 0x1` is false, but `S4(0xF) = -1 < 1 = S4(0x1)`. So C can be computed
with `>=` directly, and N alone cannot decide signed `<`. Placeholders: `a b: bv4`.

| Experiment | Verifier |
|---|---|
| off R3 `requires a >> 3 == b >> 3` | ✗ postcondition `ensures (a < b) == (S4(a) < S4(b))` |
| probe `assert (a < b) == (U4(a) < U4(b));` | ✓ known |

**R4 · signed overflow; `requires a >> 3 != b >> 3`** changes the **context**. `a + b` on `bv4` has
signed value `S4(a) + S4(b)` only when that sum fits in -8..7. Otherwise the result is off by 16
and its top bit, its sign, is wrong. Adding two values of *different* signs always fits, so the
requires rules overflow out. For subtraction it is the other way round: `a - b` can overflow only
when `a` and `b` have different signs. Placeholders: `a b: bv4`.

| Experiment | Verifier |
|---|---|
| off R4 `requires a >> 3 != b >> 3` | ✗ postcondition `ensures S4(a + b) == S4(a) + S4(b)` |
| probe `assert -8 <= S4(a) + S4(b) <= 7;` | ✓ known |

### Worked combination

**W1 · R1–R4:** the flags of a 4-bit ADD. C is the carry out of bit 3: the unsigned sum needs 5 bits
exactly when the wrapped sum is smaller than `a` (`c := s < a;`). V is signed overflow: it needs `a`
and `b` of the same sign, and shows as an `s` whose sign differs from both. The bits where two
values differ are their xor, so "the sign of `s` differs from `a`'s and from `b`'s" is the top bit
of `(a ^ s) & (b ^ s)`: `v := ((a ^ s) & (b ^ s)) >> 3 == 1;`. The probes try formulas that look
plausible and are wrong.

| Experiment | Verifier |
|---|---|
| probe `c := s <= a;` | ✗ postcondition `ensures c == (U4(a) + U4(b) >= 16)` |
| probe `v := (a ^ s) >> 3 == 1;` | ✗ postcondition `ensures v == (S4(a) + S4(b) != S4(s))` |

`c := s <= a;` is wrong when `b` is 0: no carry, yet `s == a`. `v := (a ^ s) >> 3 == 1;` forgets
the same-sign condition: `1 + 0xE` (that is, 1 + (-2) = -1) gives an `s` whose sign differs from
`a`'s, yet nothing overflowed.
The exercise needs the same reasoning for `-`, with R4's sign condition reversed.

## Part 2 · `Taken`

Statement: decide each condition code from the four flags alone. The frozen `CompareAndBranch`
calls `SubFlags(a, b)` and then `Taken(cc, f)`, and must return `Holds(cc, a, b)`.

### What a method call tells the caller

**R5 · a method call** changes the **context** by the callee's `ensures`, and by nothing else: the
caller never sees the callee's body. A function call is different: the verifier may unfold the
function's body (`R5_IncF`). In the exercise, `CompareAndBranch` knows about `f` only what
`SubFlags`'s ensures say, so `Taken` must be right for every `Flags` value they allow, whatever
your `SubFlags` body computes. `Taken` itself is a function, so `CompareAndBranch` sees its body.
Placeholders: `x: bv4`; `R5_Inc` returns `x + 1`.

| Experiment | Verifier |
|---|---|
| off R5 `ensures y == x + 1` | ✗ postcondition `ensures r != x` |
| probe `assert r == x + 1;` | ✓ known |
| probe `assert R5_IncF(x) != x;` | ✓ known |

### Worked combination

**W2 · R5 + `match` on a datatype:** a sign test from two flags, as a branch unit does after
comparing `x` with 0. `W2_Test` returns N (top bit) and Z (`x == 0`); the function `W2_Pick` has one
`match` arm per `Sign`; `W2_IsSign` calls both and must return `W2_Means(t, x)`. It knows only
`W2_Test`'s ensures (R5), so dropping the Z ensures breaks it. `Pos` needs both flags: "positive" is
"not negative and not zero", and the probe shows that N alone does not decide it.

| Experiment | Verifier |
|---|---|
| off W2 `ensures z == (x == 0)` | ✗ postcondition `ensures r == W2_Means(t, x)` |
| probe `assert t == Pos ==> r == !n;` | ✗ unknown |

The exercise has the same shape with ten conditions: EQ/NE from Z, LO/HS from C, LT/GE from N and V,
and GT, LE, HI, LS from those plus Z.

## Traps

- **`as` is banned outside the spec.** A compiled copy of `Signed`, or `a as nat` arithmetic,
  would compute V from the integer values and skip the bit-level lesson. A copy of `Signed` that
  adds up bit weights (like the guide's `S4`, but compiled) avoids `as` and also verifies: correct,
  but it skips the overflow test, which is the point.
- **`Signed` and `Holds` are ghost.** Calling them in code is rejected before verification ("a
  call to a ghost function is allowed only in specification contexts"). A `var` computed from them
  is ghost too ("ghost variables such as v are allowed only in specification contexts").
- **`<` on `bv8` is unsigned.** `0xFF < 0x01` is false, yet `Signed(0xFF) = -1 < 1`. Signed and
  unsigned order agree only when the sign bits are equal (R3). An unsigned `>=` is exactly the C flag.
- **C is "no borrow" here (ARM).** x86 sets its carry flag on a borrow, so its C is the negation.
  `a < b` for C fails the `ensures f.c == …`.
- **V for `-` is not V for `+`.** W1's `((a ^ s) & (b ^ s))` tests overflow of `a + b`; used for
  `a - b` it fails the last ensures of `SubFlags`. Subtraction overflows when `a` and `b` differ in
  sign (R4 reversed) and `s` then differs in sign from `a`.
- **A signed comparison is a second route to V.** Signed order is unsigned order once bit 7 of
  both operands is flipped (R3 explains why), and V can be derived from that comparison and N. It
  verifies, but it skips the overflow test, which is the point: write the overflow test.
- **GT, LE, HI, LS need Z.** `GT` as `f.n == f.v` alone is also true when `a == b`.
- **One failing condition, one error for all ten.** The error sits on `CompareAndBranch`'s ensures
  and does not name the wrong arm, and `CompareAndBranch` is frozen. To test one condition, add a
  copy of it below with a fixed condition, for example
  `method TryGT(a: bv8, b: bv8) returns (t: bool) ensures t == Holds(GT, a, b) { var s, f := SubFlags(a, b); t := Taken(GT, f); }`,
  and check the file with `tools/check-file <copy>` (delete the copy afterwards).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false**, in general. For bitvector formulas like these the
  verifier decides every case, so here it almost always does mean a wrong formula: try a small
  counterexample by hand (`a = 0x80`, `b = 0x01`: `Signed(a) = -128`, and `-128 - 1` overflows).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| wrapped difference | `s := a - b;` (bv8: mod 256, never an error) | R1 |
| unsigned `a >= b` | `a >= b` on bitvectors | R1, R3 |
| the sign bit of an 8-bit value | `s >> 7 == 1` (or `s & 0x80 != 0`) | R2 |
| signed = unsigned order | only when `a >> 7 == b >> 7` | R3 |
| bits where two values differ | `a ^ b` | W1 |
| signed overflow of `a + b` | `((a ^ s) & (b ^ s)) >> 7 == 1` | R4, W1 |
| a datatype value | `Flags(n, z, c, v)`; fields `f.n`, `f.z`, … | |
| one result per constructor | `match cc case EQ => … case NE => …` | W2 |
| what a caller knows after a method call | the callee's `ensures`, nothing from its body | R5 |
| "greater" from flags | "greater or equal" and not Z | W2 |
| test one case of a frozen method | a copy with the case fixed, checked with `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
