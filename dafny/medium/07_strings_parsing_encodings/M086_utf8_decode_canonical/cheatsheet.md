# M086 · UTF-8: the decoder accepts only shortest forms: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices `s[..k]`.
An `Option`/`Maybe` result is read with `.Some?`/`.Just?` and `.value`/`.get` (E097); a newtype
such as `byte` is a range of ints (M085). **New here:** "Verification out of resource" and what to
do about it: a case split that names the case a decoder took, a quotient helper lemma with a
literal divisor called at each layer of a number, and nested quotients stated as asserts.

**Words.** A **code point** `cp` is an int; a **Unicode scalar value** (`IsScalar(cp)`) is one in
`0 .. 0x10FFFF` that is not a **surrogate** (`0xD800 .. 0xDFFF`, reserved for UTF-16). UTF-8
(RFC 3629, sections 3-4) writes a scalar as 1 to 4 **bytes** (ints `0 .. 255`): a **lead byte**
that says how many bytes follow and holds the high bits of `cp`, then **continuation bytes**
(`Cont`: `0x80 .. 0xBF`), each holding 6 more bits as `0x80 + digit`, the digit in `0 .. 63`. So
`cp` is written in base 64: `EncodeCp(0x20AC)` (the euro sign) is `[0xE2, 0x82, 0xAC]`, because
`0x20AC == 2 * 4096 + 2 * 64 + 44`. The **shortest form** uses the fewest bytes; a longer one
(an **overlong form**, such as `[0xC0, 0x80]` for 0) is ill-formed. Section 4's table of
well-formed sequences, which `DecodeOne` follows byte for byte (`SecondOk` is the second column):

| Code points | Byte 1 | Byte 2 | Byte 3 | Byte 4 |
|---|---|---|---|---|
| `U+0000 .. U+007F` | `00 .. 7F` | | | |
| `U+0080 .. U+07FF` | `C2 .. DF` | `80 .. BF` | | |
| `U+0800 .. U+0FFF` | `E0` | `A0 .. BF` | `80 .. BF` | |
| `U+1000 .. U+CFFF`, `U+E000 .. U+FFFF` | `E1 .. EC`, `EE .. EF` | `80 .. BF` | `80 .. BF` | |
| `U+D000 .. U+D7FF` | `ED` | `80 .. 9F` | `80 .. BF` | |
| `U+10000 .. U+3FFFF` | `F0` | `90 .. BF` | `80 .. BF` | `80 .. BF` |
| `U+40000 .. U+FFFFF` | `F1 .. F3` | `80 .. BF` | `80 .. BF` | `80 .. BF` |
| `U+100000 .. U+10FFFF` | `F4` | `80 .. 8F` | `80 .. BF` | `80 .. BF` |

The narrowed ranges are where the rules live: `C0`, `C1`, `E0 80 .. 9F` and `F0 80 .. 8F` would be
overlong, `ED A0 .. BF` would be a surrogate, and `F4 90 .. BF` and `F5 .. FF` would be above
`0x10FFFF`. `Canonical` proves that this table alone has those consequences.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M086` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (Name) | the verifier gave up on lemma `Name` within its budget. It says nothing about which `ensures` or which case was too hard, and nothing about truth: every fact in this exercise is true | hand it the facts it did not find: a helper call at each layer (R2), a nested-quotient assert (R3) |
| index out of range | `b[i]` with `\|b\| > i` not known there | read the byte inside the branch that knows the length (R1) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a helper call, a digit is not known to be in range there | make the call inside the branch whose tests bound the digits (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the verifier finished but the facts it had do not give that `ensures` | a missing helper call, or a call at the wrong layer |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Canonical`

Statement: if `DecodeOne(b)` is `Some((cp, n))`, then `cp` is a scalar, `1 <= n <= |b|`, and the
first `n` bytes of `b` are exactly `EncodeCp(cp)`. The second `ensures` comes before the third
because the third reads `b[..n]`, which needs `n <= |b|`. The proof is pure arithmetic on one
case of `DecodeOne` at a time; with an empty body the verifier tries all cases at once and runs
out of resource.

### Naming the case that fired

**R1 · `if F(x).get.1 == k { … }`** changes the **context**. `F` is a chain of cases, and its
result alone does not say which case fired. Testing a part of the result that only one case
produces (here, the number of digits read) makes that case's tests known inside the branch: the
length and the range of every digit. Outside the branch only what holds in every case is known,
so a read of `d[1]` or a helper call that needs those ranges belongs inside the branch. In the
exercise the part to test is `DecodeOne(b).value.1`, the number of bytes read: each value comes from
exactly one case of the table. Placeholders: `Read2(d)`, which reads one or two decimal digits
from the front of `d` and returns `Just((value, digits read))`, and the guide's helper `Q10` (R2).

| Experiment | Verifier |
|---|---|
| probe `assert 1 <= Read2(d).get.1 <= \|d\|;` | ✓ known |
| probe `var x := d[1];` | ✗ index `var x := d[1];` |
| probe `Q10(d[0], d[1]);` | ✗ index `Q10(d[0], d[1]);` · ✗ precondition `requires h >= 0 && 0 <= l < 10` · ✗ precondition `requires h >= 0 && 0 <= l < 10` |
| probe `assert \|d\| >= 2 && 0 <= d[1] <= 9;` | ✓ known |
| probe `Q10(d[0], d[1]); assert Read2(d).get.0 / 10 == d[0];` | ✓ known |

The first three probes are before the `if`: the length bound holds in both cases, but `d[1]` may
not exist, and neither digit is known to be in range (two precondition errors, both pointing at
`Q10`'s `requires`). The last two are inside it, where the two-digit case's tests are known.
R1 has no step to toggle in the guide: its experiments are these probes. `Canonical`'s third
checkpoint is the same: the four-byte digits and calls written before the `if` give three "index
out of range" and a precondition error.

### A quotient helper, at each layer

**R2 · a call of a helper lemma with a literal divisor, at one layer of a number,** changes the
**context**. Write `h * 1000 + a * 100 + b * 10 + c` in layers, `((h * 10 + a) * 10 + b) * 10 + c`.
`Q10(x, l)` gives `(x * 10 + l) / 10 == x` and `(x * 10 + l) % 10 == l` outright, so a call at a
layer hands the verifier that layer's quotient and remainder. It can find each such fact alone
(the probe), but not all of them at once: without the call it runs out of resource. The helper's
own body is empty because the divisor is a literal; with a symbolic divisor `d > 0` the same
lemma runs out of resource itself (probed). Here one call, at the middle layer, is enough. In
`Canonical`'s four-byte case, with three layers of base 64, any two of the three calls verify
under `./check` and one call at the innermost layer does not (probed); all three is the robust
choice, and the cheapest. Placeholders: four decimal digits `h` (any `h >= 0`), `a`, `b`, `c`.

| Experiment | Verifier |
|---|---|
| probe `assert (h * 100 + a * 10 + b) / 10 == h * 10 + a;` | ✓ known |
| off R2 `Q10(h * 10 + a, b);` | ✗ out of resource `lemma R2_digits(h: int, a: int, b: int, c: int)` |

In the exercise the digits of a four-byte sequence are `h = b[0] - 0xF0` and `b[i] - 0x80` for the
continuation bytes, `DecodeOne` sums them with the weights 262144, 4096, 64 and 1, and
`EncodeCp` divides that sum by 262144, 4096 and 64. The three-byte case verifies without calls (at
about 2.5 times the cost), the one- and two-byte cases need nothing.

---

## Part 2 · `Complete`

Statement: for every scalar `cp` and every byte sequence `rest`, decoding `EncodeCp(cp) + rest`
gives `Some((cp, |EncodeCp(cp)|))`: `DecodeOne` accepts every shortest form, reads exactly its
bytes, and ignores what follows. With an empty body the verifier runs out of resource.

### Nested quotients

**R3 · `assert t / 1000 == t / 10 / 10 / 10;`** changes the **context**. A quotient by 1000 is
three quotients by 10 in a row. The verifier proves that in one step when asked, but it does not
think of it while it rebuilds `t` from its digits: without the assert it runs out of resource. In
the exercise the same holds for `cp / 4096 == cp / 64 / 64` and `cp / 262144 == cp / 4096 / 64`:
`EncodeCp` divides by 4096 and 262144, and `DecodeOne` multiplies the digits back by 64 at a time.
Both facts hold for every `cp >= 0`, so they go at the top of the body, with no case split.
Placeholders: `t: int`, `t >= 0`, and its five decimal digits.

| Experiment | Verifier |
|---|---|
| probe `assert t == t / 10 * 10 + t % 10;` | ✓ known |
| off R3 `assert t / 1000 == t / 10 / 10 / 10;` | ✗ out of resource `lemma R3_nested(t: int)` |

The probe is the one-layer fact, which the verifier knows by itself.

## Traps

- **"Out of resource" is not "false".** It means the verifier stopped searching. The message
  points at the lemma's name only, never at a case or an `ensures`: find the expensive part by
  adding the steps for one case at a time.
- **Calls before the branch.** The digits `b[1]`, `b[2]`, `b[3]` exist only in the case that read
  them, and only that case bounds them below 64. Written before the `if`, the four-byte calls give
  "index out of range" three times and "a precondition for this call could not be proved".
- **One helper per divisor, never a generic one.** `lemma QD(h, l, d) requires d > 0 && h >= 0 &&
  0 <= l < d ensures (h * d + l) / d == h && (h * d + l) % d == l` with an empty body runs out of
  resource (probed). `DM` with the literal 64 needs no proof.
- **A case split alone does not save `Canonical`.** An `if` on `DecodeOne(b).value.1`, or on the
  lead byte, with empty branches still runs out of resource (probed): the branches only make the
  helper calls possible.
- **`Complete` has a robust route and a fragile one.** A four-way `if` on `cp`'s ranges with
  empty branches, and no asserts, verifies under `./check` at three quarters of its budget
  (probed), and fails at the 5M limit the reference solutions use: a small change of solver or
  platform can tip it over, so it is not a proof to keep. The two R3 asserts cost about a
  fourteenth of that. With only one of the two, `Complete` still verifies, at 4 to 10 times the
  cost.
- **`resource_limit`, `rlimit` and `timeLimitMultiplier` are banned.** With a bigger budget the
  empty `Complete` passes (about 25M, two and a half times `./check`'s limit), so a helper with its
  statement, an empty body and `{:resource_limit …}`, called from `Complete`, would skip the
  lesson. `{:timeLimitMultiplier 10}` does the same: it multiplies the resource budget too, not
  only the time limit (probed). `{:timeLimit …}`, `{:smt_option "rlimit", …}` and
  `{:isolate_assertions}` on such a helper do not help: it still runs out of resource (probed).
- **Digits are ints, not bytes.** `b[1] - 0x80` is a `byte`, and passing it to an `int` parameter
  is rejected before verification: "incorrect argument type at index 1 for lemma in-parameter 'l'
  (expected int, found byte)". Write `b[1] as int - 0x80`, as `DecodeOne` does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| know which case of a decoder fired | `if F(x).get.1 == k { … }` on a result only that case gives; reads and calls inside | R1 |
| a digit of a byte, as an int | `x as int - 0x80` | R1 |
| quotient and remainder of one layer, base `B` a literal | `lemma Q(h: int, l: int) requires h >= 0 && 0 <= l < B ensures (h * B + l) / B == h && (h * B + l) % B == l { }` | R2 |
| a number in layers | `((h * B + a) * B + b) * B + c`, one call `Q(…)` per layer | R2 |
| a quotient by a power of the base | `assert t / 1000 == t / 10 / 10 / 10;` | R3 |
| "Verification out of resource" | hand the verifier the facts: helper calls (R2), nested-quotient asserts (R3) | R2, R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; for a scratch copy outside a problem folder, `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
