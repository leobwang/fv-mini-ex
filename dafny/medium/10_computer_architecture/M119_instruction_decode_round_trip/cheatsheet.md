# M119 · Instruction decode round trip: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`, ghost
functions (M020), and bitvectors with `<<`, `>>`, `&`, `|` (M117). **New here:** cutting a word
into bit fields and putting it back together, field bounds, an `Option` result, what an equation
between constructor values tells the verifier, and splitting a proof that runs out of resource
into one lemma per constructor.

**Symbols.** A `bv16` is a 16-bit bitvector: a value 0..65535 with bit operations. `w >> k` shifts
right by `k` and fills with zeros from the top; `w << k` shifts left and drops the bits that pass
bit 15; `&` and `|` are bitwise and/or. Bits are numbered from 0 (the lowest); `[11:8]` means bits
11 down to 8, a 4-bit **field**. The toy ISA (not a subset of a real ISA such as RV32I) packs one
instruction into a 16-bit word:

| Bits | [15:12] | [11:8] | [7:4] | [3:0] |
|---|---|---|---|---|
| `Add(rd, rs1, rs2)` | 1 | rd | rs1 | rs2 |
| `Sub(rd, rs1, rs2)` | 2 | rd | rs1 | rs2 |
| `Addi(rd, rs1, imm)` | 3 | rd | rs1 | imm |
| `Beq(rs1, rs2, off)` | 4 | off | rs1 | rs2 |

rd is the destination register, rs1 and rs2 the source registers, imm a 4-bit immediate and off
Beq's branch offset (like RISC-V's branches, Beq writes no register, and its offset uses the rd
slot). The fields are `bv16` values; `WF(i)` (well formed) says each is below 16, so it fits in
its 4 bits. `Encode(i)` is the frozen packing above. `Option<T>` is `None` or `Some(value)`;
`Decode(w)` is `None` for opcodes 0 and 5–15. **RoundTrip**: `Decode(Encode(i)) == Some(i)` for
every WF `i`. **NoJunk**: if `Decode(w) == Some(i)` then `i` is WF and `Encode(i) == w`.
Together: `Decode` accepts exactly the encodings, and nothing else.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M119` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | for some field values the `ensures` is false, or a fact it needs is missing. For bitvector goals the verifier checks every case, so it usually means a wrong formula: a missing mask, a field at the wrong position, a missing bound | compare the function with the layout table; add the bound to the `requires` |
| Verification out of resource (RoundTrip) | the solver gave up within the resource limit: the query (the whole lemma body) is too big, not wrong | split the lemma: one helper lemma per constructor (R3) |
| first argument to & must be of a bitvector type (instead got int), then second argument to & must be of a bitvector type (instead got int) | `w >> 8 & 0xF` parses as `w >> (8 & 0xF)`: `&` binds tighter than `>>`, and `8 & 0xF` is an `int` | parenthesise the shift: `(w >> 8) & 0xF` |
| a call to a ghost function is allowed only in specification contexts | code calls `Encode` (or `WF`) | `Decode` uses the bits of `w` only |
| `banned for this problem: as` (from `./check`, before verification) | your code converts with `as` | shifts and masks only |

---

## Part 1 · `Decode`

Statement: `Decode(w)` cuts `w` into its four fields and returns the instruction for opcodes 1–4,
`None` otherwise. It is tested only through the two lemmas. A wrong `Decode` already fails while
their bodies are empty: "a postcondition could not be proved on this return path" at RoundTrip or
NoJunk (the stub's `None` fails RoundTrip; junk opcodes fail NoJunk). Only a correct `Decode`
leaves both empty bodies out of resource. Once their proofs are split (Parts 2 and 3), a wrong
field shows as an error at the helper lemmas of its opcode.

### Fields

**R1 · `(b >> k) & m` extracts a field; as a requires** it changes the **context**. `>> k` moves
bit `k` down to bit 0 and fills with zeros from the top. `& m` with `m = 2^width - 1` (`7` is three
ones, `0xF` four) keeps the low `width` bits and clears the rest. So `(b >> 3) & 7` is the field
`[5:3]` of `b`. Without the mask, the bits above the field come down with it: the probe shows
`b >> 3` can be 8 or more. The top field of a word needs no mask, because nothing is above it.
Placeholders: `b f: bv8`.

| Experiment | Verifier |
|---|---|
| off R1 `requires f == (b >> 3) & 7` | ✗ postcondition `ensures f < 8` · ✗ postcondition `ensures (f << 3) == (b & 0x38)` |
| probe `assert (b >> 3) < 8;` | ✗ unknown |

**R2 · `(x << k) | y` places fields side by side; `requires y < 8`** changes the **context**: `y`
fits in the 3 bits below `x`, so `| y` touches none of `x`'s bits, and `& 7` gets `y` back. A field
that does not fit spills into its neighbour. The top field loses bits at the other end: the probe
fails because bits of `x` shifted past bit 7 are gone. `WF` is exactly the "every field fits"
condition. Placeholders: `x y: bv8`.

| Experiment | Verifier |
|---|---|
| off R2 `requires y < 8` | ✗ postcondition `ensures ((x << 3) \| y) & 7 == y` |
| probe `assert ((x << 3) \| y) >> 3 == x;` | ✗ unknown |

In the exercise, read each arm of `Encode` field by field: which bits hold which parameter. The
constructor's parameter order and the order of its fields in the word need not agree.

## Part 2 · `RoundTrip`

Statement: for every WF instruction `i`, `Decode(Encode(i)) == Some(i)`. The stub's empty body is
out of resource once `Decode` is right.

### One lemma per constructor

**R3 · a separate lemma per constructor** changes the **goal list**. Dafny sends a lemma body to
the solver as one query. With both constructors of the guide's 32-bit `Mem` format and their
bitvector fields in that query, the solver gives up: "Verification out of resource". `match m` on
its own does not help. A call to a lemma stated over the fields of one constructor does: that
lemma is its own, small query (its body is empty), and the call adds its `ensures` to the context
of the arm. Placeholders: `m: Mem` with constructors `Ld(r, a)` and `St(r, a)`, a 14-bit `r` and a
16-bit `a` in a `bv32`; `R3_LdBack`, `R3_StBack` are the per-constructor lemmas.

| Experiment | Verifier |
|---|---|
| off R3 `R3_LdBack(r, a);` | ✗ out of resource `lemma R3_back(m: Mem)` |
| off R3 `R3_StBack(r, a);` | ✗ out of resource `lemma R3_back(m: Mem)` |

The per-constructor lemmas take the field bounds as their `requires` (R2), and their `ensures` is
the main lemma's `ensures` with the constructor written out. In the exercise there are four
constructors and three fields each.

## Part 3 · `NoJunk`

Statement: a word that decodes to `i` is exactly `Encode(i)`, and `i` is WF. The stub's empty body
is out of resource once `Decode` is right (with the stub's `None` it passes, because no word
decodes, and the requires is false). The split is R3's, in the other direction: the per-opcode lemma now starts from
the decode result.

### What a decode result says

**R4 · `requires Unpack8(b) == Just(Pair(x, y))`** changes the **context**. `Just` and `Pair` are
constructors: two values built by the same constructor are equal exactly when their fields are
equal. So the requires names the fields of `b` (`x == (b >> 3) & 7`, `y == b & 7`) and says the tag
was 1, because `Unpack8` returns `Just` only then. Placeholders: `b x y: bv8`; `Unpack8` is the
guide's decoder for the 8-bit format `[7:6]` tag 1, `[5:3]` x, `[2:0]` y.

| Experiment | Verifier |
|---|---|
| off R4 `requires Unpack8(b) == Just(Pair(x, y))` | ✗ postcondition `ensures b == (1 << 6) \| (x << 3) \| y` |
| probe `assert b >> 6 == 1;` | ✓ known |
| probe `assert x < 8 && y < 8;` | ✓ known |

The second probe is why NoJunk can promise WF: the fields came out of masks.

### Worked combination

**W1 · R1, R2, R4:** both directions of the 8-bit round trip, stated over a datatype value `p`.
There: a `Pair` whose fields fit comes back from `Unpack8`. Back: a byte that unpacks to `p` is
`Pack8(p)`, and `p`'s fields fit. One constructor and 8 bits make a small query, so both bodies are
empty and no split is needed. The exercise has four constructors and 16 bits, so each direction
needs R3's split.

| Experiment | Verifier |
|---|---|
| off W1 `requires p.x < 8 && p.y < 8` | ✗ postcondition `ensures Unpack8(Pack8(p)) == Just(p)` |
| off W1 `requires Unpack8(b) == Just(p)` | ✗ postcondition `ensures p.x < 8` · ✗ postcondition `ensures p.y < 8` · ✗ postcondition `ensures Pack8(p) == b` |

## Traps

- **Out of resource is not "false", and a postcondition error is not "too big".** With a correct
  `Decode`, the empty lemma bodies, and the same bodies with only a `match i` and empty arms, run
  out of resource: the statement is true, the query is too big, and the fix is smaller queries
  (R3). With a wrong `Decode`, the empty bodies usually fail fast with "a postcondition could not
  be proved on this return path" instead: that is a real counterexample, so fix `Decode` first.
- **After a split the verifier manages some arms alone**, and which ones depends on the rest of
  the query. Measured on this exercise: RoundTrip verifies with only the Beq helper call (the
  other three arms empty), and NoJunk verifies at `./check`'s limit with only the Beq or only
  the Sub helper call. `./check dafny M119` uses the learner resource limit (10M); the reference
  solution must also pass a stricter one (5M), and the one-helper NoJunk fails there with "out of
  resource". So a proof with fewer helpers can pass `./check` today and break when anything
  changes. Write a helper for every arm: then each query is small with room to spare.
- **Parenthesise every shift.** `&`, `|` and `^` bind tighter than `<<` and `>>`, so
  `w >> 8 & 0xF` is `w >> (8 & 0xF)`. Here that is even a type error, reported twice ("first
  argument to & must be of a bitvector type (instead got int)", then the same for the second
  argument), because `8 & 0xF` is computed on `int`.
- **A missing mask.** `w >> 8` for the field `[11:8]` keeps the opcode bits above it. Every helper
  of both lemmas fails with "a postcondition could not be proved on this return path".
- **Beq's offset sits in the rd slot**, but `off` is the last parameter of `Beq`. Building
  `Beq` from the fields in bit order fails only the two Beq helpers.
- **Junk opcodes.** Accepting more opcodes than 1–4 (say `op >= 4` for Beq) breaks only NoJunk:
  that word decodes, but no instruction encodes to it.
- **`as` is banned outside the spec.** Arithmetic through `int` (`w as int % 16`) is not only
  banned: with it even the per-opcode helpers run out of resource. Shifts and masks keep the goals
  in bitvector arithmetic, which the solver decides bit by bit.
- **`Encode` and `WF` are ghost.** `Decode` cannot call them ("a call to a ghost function is
  allowed only in specification contexts"); it reads the bits of `w`.
- **Trying a checkpoint.** Copy your `problem.dfy` to a scratch file outside the problem folder,
  break one line (drop a mask, a helper call, a bound), and run `tools/check-file <copy>`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the top field of a word (bits [15:12]) | `w >> 12` | R1 |
| a 4-bit field at bits [k+3:k] | `(w >> k) & 0xF` | R1 |
| put fields side by side | `(a << 8) \| (b << 4) \| c`, each field below 16 | R2 |
| several values at once | `var op, a, b, c := e1, e2, e3, e4;` | |
| a result or nothing | `Some(Add(a, b, c))`, `None` | |
| a proof that runs out of resource on a datatype | `match i case Add(rd, rs1, rs2) => L(rd, rs1, rs2); …`, one lemma per constructor over its fields | R3 |
| the per-constructor lemma (encode, then decode) | requires the field bounds; ensures the main `ensures` with `C(..)` written out | R2, R3 |
| use a decode result | `requires F(w) == Some(C(x, y, z))`: names the fields of `w` | R4 |
| the per-constructor lemma (decode, then encode) | requires `F(w) == Some(C(..))`; ensures the main `ensures` with `C(..)` written out | R3, R4, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
