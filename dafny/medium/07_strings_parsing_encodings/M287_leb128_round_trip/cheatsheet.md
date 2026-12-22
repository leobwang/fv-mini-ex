# M287 · LEB128 varint round trip: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices
`s[..k]`, `s[k..]`. A lemma with `{:induction false}` gets its induction hypothesis only from a call
you write on a smaller argument (M080). **New here:** a decoder that finds out by itself where its
input ends and returns a pair inside an `Option`, a checked conversion into a 64-bit newtype, an
induction on `x / 128` with unread input behind the encoding, and an induction that follows the
decoder.

**Words.** A **byte** is an int in `0 .. 255` (the exercise's `newtype byte`). A **group** is one
base-128 digit, an int in `0 .. 127` (7 bits). **LEB128** writes the groups of a number lowest first,
one per byte. The last byte is its group as it is (`< 128`); every earlier byte is its group plus
128, the **continuation bit** (`0x80`), which means "more bytes follow". So the reader sees where an
encoding ends:

| number | groups, lowest first | bytes |
|---|---|---|
| 0 | 0 | `[0x00]` |
| 127 | 127 | `[0x7F]` |
| 128 | 0, 1 | `[0x80, 0x01]` |
| 300 = 2 * 128 + 44 | 44, 2 | `[0xAC, 0x02]` |

The encoding is **canonical** when the last group is not 0 (a leading zero of the number), except for
0 itself. `[0x80, 0x00]` also has the value 0 but is not canonical, and `Encode` never writes it. Rejecting
it is this exercise's choice: decoders for DWARF, WebAssembly (up to a maximum length) and protobuf
accept such padding. A **u64** is an int in `0 .. 2^64 - 1`. A decoder is **complete** when it decodes every encoding, and
**sound** when everything it accepts is an encoding of what it returned.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M287` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, or one half of it) | what the verifier knows at the end does not imply that `ensures` | the induction hypothesis (R5), the sequence step (R4), or a fix to `Decode` |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a lemma call, the callee's `requires` is not known at those arguments | call it at the values the unfolding gives, inside the `if` (W2) |
| index out of range | `s[0]` where `\|s\| > 0` is not known | test for the empty sequence first (R1) |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `r.value` where `r.Some?` is not known | `match r` (R1) |
| wrong number of arguments (got 2, but datatype constructor 'Some' expects 1: (value: T)) | `Some(a, b)`, before verification | a pair has its own parentheses: `Some((a, b))` (R1) |
| result of operation might violate newtype constraint for 'u64' | arithmetic on `u64` values, or an `e as u64`, where the range is not known | compute in int, test, then convert (R2) |
| value does not satisfy the subset constraints of 'nat' | `n - 1` is passed as a `nat` where `n >= 1` is not known | `Decode` counts at least one byte: check its `k + 1` |
| cannot prove termination; try supplying a decreases clause | the recursive lemma call is not known to be on a smaller argument | put it under the `if` (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Decode`

Statement: `Some((x, n))` when the first `n` bytes of `s` are the encoding of the u64 `x`, `None`
otherwise. Nothing in its signature says so: `Complete` and `Sound` do. `n` is a count of bytes read,
not the unread rest that this topic's other prefix parsers return.

### Reading until the end marker

**R1 · `match F(s[1..]) { case Nothing => … case Just((t, k)) => … }`** changes the **context**: in
the second case the recursive answer is `Just((t, k))`, with both parts of the pair named. A pair
inside a constructor has its own parentheses. The test for the empty sequence comes before `s[0]`.
Where the tests are known, the function unfolds by itself, `match` included. Placeholders:
`Bill(s)`, for prices closed by a 0: `Just((sum, entries read))`, or `Nothing` when there is no 0.
In `R1_unfold`, `s` starts with 5 and `Bill(s[1..]) == Just((7, 2))`; `u` is any sequence.

| Experiment | Verifier |
|---|---|
| off R1 `if \|s\| == 0 then Nothing else` | ✗ index `if s[0] == 0 then Just((0, 1)) else` · ✗ index `if s[0] != 0 {` · ✗ index `if s[0] != 0 {` |
| probe `assert Bill(s) == Just((12, 3));` | ✓ known |
| probe `var p := Bill(u).get;` | ✗ unknown |

Without the first line, `W1_ignore` and `W2_closed` fail too: they read `s[0]` because `Bill(s)` being
a `Just` rules out the empty sequence. The last probe gives "destructor 'get' can only be applied to
datatype values constructed by 'Just'".

### A sum that may not fit

**R2 · `e as T` into a newtype** changes the **goal**: `e` must satisfy `T`'s constraint. There is no
wrap-around, and arithmetic on two values of `T` has the same goal. A sum that may be too big is
computed in int, tested, and only then converted. Placeholders: `newtype score`, the ints
`0 .. 1000000`, and `R2_Add(a, b)`, `Nothing` when the sum is too big.

| Experiment | Verifier |
|---|---|
| probe `var bad := a + b;` | ✗ unknown |
| probe `assert t >= 0;` | ✓ known |
| off R2 `if t > 1_000_000 then Nothing else` | ✗ assertion `assert t <= 1_000_000;` |

The first probe gives "result of operation might violate newtype constraint for 'score'". The assert
in `R2_Add` writes out the goal of `t as score`; without it, that same message appears at the
conversion.

### Splitting off a digit

**R3 · `/` and `%` by a literal** change the **context**. With `0 <= d < 10`, the number
`y * 10 + d` has last digit `d` and remaining digits `y`, and the verifier knows both with no step.
The bound on the digit matters. Placeholders: `d < 10`, `e <= 10`, any `y: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert (y * 10 + d) / 10 == y;` | ✓ known |
| probe `assert (y * 10 + d) % 10 == d;` | ✓ known |
| probe `assert (y * 10 + e) / 10 == y;` | ✗ unknown |
| probe `assert y > 0 ==> y * 10 + d >= 10;` | ✓ known |
| probe `assert y * 10 + d >= 10;` | ✗ unknown |

The last two probes are the canonical-form question. A number written with a second digit is really
10 or more only when what the later digits say is not 0. The exercise asks the same with 128 for 10.

---

## Part 2 · `Complete`

Statement: `Decode` reads `Encode(x)` back whatever bytes `rest` follow it, and counts exactly the
bytes of the encoding.

### A slice of a concatenation

**R4 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**: the verifier compares the two
sequences element by element (extensionality), and afterwards a function of one is the same function
of the other. `Bill(s + t)` recurses on `(s + t)[1..]`, while what is known is about `s[1..] + t`.
Placeholders: `s` starts with 5, and `Bill(s[1..] + t) == Just((7, 2))`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + t)[0] == 5;` | ✓ known |
| off R4 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Bill(s + t) == Just((12, 3))` |

In the exercise the first part is `Encode(x as nat)`, and the first part without its first byte has a
shorter name: look at `Encode`'s `else` branch.

### Induction on a quotient

**R5 · a recursive lemma call at `x / 10`** changes the **context**: the lemma's `ensures` is known
at `x / 10`. It also adds a termination goal, which holds under `x >= 10`. For `x` of a newtype,
`x / 10` is again a value of it, and converting before or after the division gives the same `nat`.
Placeholders: `DigitSum(x)`, the sum of the decimal digits, and `x: score`.

| Experiment | Verifier |
|---|---|
| probe `assert (x / 10) as nat == x as nat / 10;` | ✓ known |
| probe `assert DigitSum(x as nat / 10) <= x as nat / 10;` | ✗ unknown |
| off R5 `R5_digits(x / 10);` | ✗ postcondition `ensures DigitSum(x as nat) <= x as nat` |

The middle probe is the induction hypothesis, before the call supplies it.

### Worked combination

**W1 · R4 + R5: what follows the end does not matter.** Induction on `s` with `t` unchanged. The call
gives the fact about `s[1..] + t`; the assert carries it over to `(s + t)[1..]`, on which `Bill`
recurses. Both are needed, in either order.

| Experiment | Verifier |
|---|---|
| off W1 `W1_ignore(s[1..], t);` | ✗ postcondition `ensures Bill(s + t) == Bill(s)` |
| off W1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Bill(s + t) == Bill(s)` |

---

## Part 3 · `Sound`

Statement: if `Decode(s) == Some((x, n))`, then `s` has at least `n` bytes and the first `n` are
`Encode(x)`. It uses R3's arithmetic and an induction like W2. No new R entry.

### Worked combination

**W2 · R1 + R5: an induction that follows the function it is about.** `Bill(s) == Just((t, n))` with
`s[0] != 0` unfolds to: `Bill(s[1..])` is a `Just` too, of the pair without the first price. The
call must be made at exactly that pair, computed back from `t` and `n`; at any other pair its
`requires` fails.

| Experiment | Verifier |
|---|---|
| probe `assert Bill(s[1..]) == Just((t - s[0], n - 1));` | ✓ known |
| probe `W2_closed(s[1..], t, n - 1);` | ✗ precondition `requires Bill(s) == Just((t, n))` |
| off W2 `W2_closed(s[1..], t - s[0], n - 1);` | ✗ postcondition `ensures 1 <= n <= \|s\| && s[n - 1] == 0` · ✗ postcondition `ensures 1 <= n <= \|s\| && s[n - 1] == 0` |

In `Sound` the number is undone by a division instead of a subtraction (R3's first probe).

## Traps

- **`Sound` shows no error in the stub.** `Decode`'s stub `None` makes its `requires` false, so it
  holds for nothing. `Sound` alone allows a decoder that rejects everything; `Complete` alone allows
  one that accepts too much. Only together do they pin `Decode` down.
- **A missing canonicity test shows up in `Sound`, not in `Decode`.** `[0x80, 0x00]` accepted as 0
  leaves `Decode` and `Complete` green. If `Sound` fails on `s[..n] == Encode(x as nat)` although its
  call is right, look for bytes that `Decode` accepts and `Encode` never writes.
- **Too big for a u64 is a `None`, not a wrap.** Ten bytes can carry 70 bits. Test the value in int
  against `0x1_0000_0000_0000_0000` (2^64) with `>=`: with `>` the conversion still fails at 2^64.
- **The continuation bit is not part of the value.** Subtract 128 from a byte that has it.
- **The first group is the lowest.** The later groups are the ones to multiply by 128. Swapped,
  `Decode` verifies and both lemmas fail.
- **`Encode` is ghost.** Compiled code may not call it, so `Decode` cannot compare with it. A
  compiled copy of `Encode`, with a lemma that the two are equal, gives a `Decode` that computes a
  candidate and re-encodes it; `Sound` is then one lemma call (probed) and the canonicity test never
  comes up. The review rule excludes it.
- **A function's `ensures` is an induction too.** An `ensures` on `Decode` that states soundness,
  written after its `// END SPEC`, verifies by itself and makes an empty `Sound` pass (probed). So does
  a `requires false` added to `Sound`. `./check` prints PASS on both: the review rule is read, not
  tested.
- **`{:induction false}`** keeps the induction hypothesis something you write. Without it both empty
  bodies, and `Complete` without its call, still fail (probed). But on a helper lemma about a
  decoder that returns a `nat`, the completeness proof passes with the R4 assert and no call
  (probed), so the review rule asks for the attribute on every lemma you add.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read one byte safely | `if \|s\| == 0 then None else …` before `s[0]` | R1 |
| use a recursive answer that is a pair | `match F(s[1..]) case None => None case Some((y, k)) => …` | R1 |
| return a pair in an Option | `Some((v, k))` | R1 |
| a sum that may not fit a newtype | `var t := a as int + b as int; if t > max then None else Some(t as T)` | R2 |
| split off the last base-10 digit | `(y * 10 + d) / 10 == y`, known for `0 <= d < 10` | R3 |
| a function of `(s + t)[1..]` | `assert (s + t)[1..] == s[1..] + t;` | R4 |
| induction on the digits of `x` | `if x >= 10 { L(x / 10); }` | R5 |
| induction with input left over | the recursive call with `t` unchanged, plus the R4 assert | W1 |
| induction that follows a decoder | `L(s[1..], …)` at the pair the unfolding gives | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; for a scratch copy, `tools/check-file <copy>` | |
