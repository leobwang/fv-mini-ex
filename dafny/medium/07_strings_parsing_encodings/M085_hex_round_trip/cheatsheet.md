# M085 · Hex encoding round trip: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices
`s[..k]`, `s[k..]`. A `string` is a `seq<char>`. A lemma with `{:induction false}` gets its
induction hypothesis only from a call you write on a smaller argument (M080). **New here:**
character codes and `as char`, converting into a newtype with `as byte`, a function that reads two
characters per step and matches on its own recursive result, sequence equality inside a
constructor, and inductions that step two characters at a time, alone or together with a second
argument that steps by one.

**Words.** A **byte** is an int in `0 .. 255` (the exercise's `newtype byte`). A **nibble** is an
int in `0 .. 15`, one hex digit's worth: a byte `b` has the high nibble `b / 16` and the low nibble
`b % 16`, and `b == 16 * (b / 16) + b % 16`. **Hex** writes each byte as two **hex digits**, high
nibble first. RFC 4648 section 8 (base16) uses the uppercase digits and decodes case-insensitively;
the exercise uses a canonical lowercase variant, in which only the lowercase digits count:

| nibble | 0 … 9 | 10 … 15 |
|---|---|---|
| `HexDigit(v)` | `'0'` … `'9'` (codes 48 … 57) | `'a'` … `'f'` (codes 97 … 102) |

So the bytes `[0, 171, 255]` encode as `"00abff"`. `HexVal(c)` is the inverse: `HexVal('b') == 11`.
A decoder is **complete** when it decodes every encoding back to its bytes, and **sound** when
everything it accepts is an encoding (of what it returned). With both, it accepts exactly the
encodings: `"0"` (odd length), `"0A"` (uppercase, which the RFC's decoder would accept) and `"zz"`
must give `None`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M085` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, or one conjunct of it) | what the verifier knows at the end does not imply that `ensures` | the induction hypothesis (a recursive call, R5), a sequence step (R4), or a fix to the function's body |
| function precondition could not be proved (+ related location: the `requires`) | a function is applied where its `requires` is not known, e.g. `HexVal(s[0])` with `IsHex(s[0])` untested | test it first, in an earlier `if … then None` line (R3) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a lemma call, the verifier does not know the callee's `requires` at those arguments | call it on the arguments where the `requires` unfolds (W1) |
| index out of range | `s[i]` with `i` not known to be below `\|s\|` | test the length before reading (R3) |
| lower bound out of range | a slice `s[2..]` with `\|s\| >= 2` not known | the same test, or an `if` around the call |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `r.value` where `r.Some?` is not known (in `HexDecode`, `Sound`'s recursive call then fails its `requires` too) | `match r` (R3) |
| value to be converted might not fit in char | an `n as char` where `n` is not known to be a valid character code | convert only where a test or `requires` bounds `n` (R1) |
| result of operation might violate newtype constraint for 'hour' (or 'byte') | an `e as hour` (or arithmetic on `hour` values) where the range is not known | compute in int, convert once, where the range is known (R2) |
| type of right argument to + (seq<byte>) must agree with the result type (seq<int>) (covariant type parameter would require byte <: int), and incorrect argument type for datatype constructor parameter 'value' (expected seq<byte>, found seq<int>) | two type errors, before verification: an int put where a byte belongs, so `[n] + rest` is a `seq<int>`, and `Some` of it is not an `Option<seq<byte>>` | convert: `e as byte` (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `HexVal`

Statement: for a hex digit `c`, a nibble whose `HexDigit` is `c` again. The frozen `ensures` has two
conjuncts, the range `0 <= HexVal(c) < 16` and the inverse `HexDigit(HexVal(c)) == c`, and Dafny
reports which of the two fails.

### Character codes

**R1 · `c as int` and `n as char`** change the **goal**. `c as int` is the character's code and adds
no goal. `n as char` adds the goal that `n` is a valid character code. The verifier knows the codes
of literals (`'a' as int == 97`) and that the two conversions undo each other. So a function that
inverts another by code arithmetic proves "I am its inverse" with no step. Placeholders: `Up(c)`
(lower to upper case, the code minus 32), and `R1_Low(c)`, its inverse, for `'A' <= c <= 'Z'`.

| Experiment | Verifier |
|---|---|
| probe `assert 'a' as int - 'A' as int == 32;` | ✓ known |
| probe `assert (c as int) as char == c;` | ✓ known |
| probe `var bad := (c as int - 100) as char;` | ✗ unknown |
| off R1 `+ ('a' as int - 'A' as int)` | ✗ postcondition `ensures 'a' <= R1_Low(c) <= 'z' && Up(R1_Low(c)) == c` |

The third probe gives "value to be converted might not fit in char": `c as int - 100` is negative.
`HexVal` is the same idea with two ranges, so it has two cases, and a letter's value is 10 more
than its distance from `'a'`.

---

## Part 2 · `HexDecode`

Statement: `Some(bytes)` for an encoding, `None` otherwise. Nothing in its signature constrains it:
`Complete` and `Sound` do. `HexDecode` is a compiled function, so it computes; the frozen lemmas
are where the proof is.

### Converting into the newtype

**R2 · `e as T` into a newtype** changes the **goal**: `e` must satisfy `T`'s constraint. There is
no wrap-around. Placeholders: `newtype hour = x: int | 0 <= x < 24` (the ints `0 .. 23`), and
`R2_Clock(h, pm)` for `0 <= h < 12`, which converts into `hour`, so there the goal is
`0 <= e < 24`. The fact comes from what is known at that point: a `requires`, the test of an
enclosing `if`, or the `ensures` of a function called inside `e`. Compute in int and convert once,
at the end. In the exercise `T` is `byte` (`0 <= e < 256`), and `HexVal`'s frozen `ensures` bounds
both nibbles, so `16 * h + l <= 16 * 15 + 15 = 255` is known with no step.

| Experiment | Verifier |
|---|---|
| probe `var bad := (h + 13) as hour;` | ✗ unknown |
| probe `assert h + 12 < 24;` | ✓ known |

The first probe gives "result of operation might violate newtype constraint for 'hour'": `h + 13`
can be 24.

### Two characters per step, and a match

**R3 · a function that reads two characters per step** changes the **goal list**: `s[1]` and `s[2..]`
add the goal `|s| >= 2`, so a test that fails first on a shorter string must come before them. The
recursive call is on `s[2..]`, a slice of `s`, so Dafny accepts its termination by itself.
`match F(s[2..]) { case Nothing => … case Just(n) => … }` names the value inside the `Just`; reading
`.get` without a test is an error. Where the tests are known, the verifier unfolds the function,
`match` included, by itself. Placeholders: `Pairs(s)`, the number of pairs of equal characters
(`Nothing` for an odd length or an unequal pair), and `W1_len`, which uses it (Part 4).

| Experiment | Verifier |
|---|---|
| off R3 `if \|s\| < 2 then Nothing else` | ✗ index `if s[0] != s[1] then Nothing else` · ✗ postcondition `ensures \|s\| == 2 * n` |
| probe `assert Pairs(s) == Just(5);` | ✓ known |
| probe `assert \|s[2..]\| < \|s\|;` | ✓ known |
| probe `var n := Pairs(s[1..]).get;` | ✗ unknown |

Without the length test, `s[1]` is out of range on a one-character string, and `W1_len` fails too:
`Pairs` no longer rejects an odd length, so `|s| == 2 * n` has no reason to hold. In the exercise
the same test is what makes `Sound` true for odd lengths. The last probe gives "destructor 'get'
can only be applied to datatype values constructed by 'Just'".

---

## Part 3 · `Complete`

Statement: `HexDecode(HexEncode(bs)) == Some(bs)` for every byte sequence `bs`. `{:induction false}`
is on, so the induction hypothesis is a call you write.

### Sequence equality inside a constructor

**R4 · `assert u == v;` on two sequences** changes the **context**: the verifier compares them
element by element (extensionality), and afterwards `u == v` is known. It does that by itself only
when the sequence equation is the goal. Inside a constructor, `Just(u) == Just(v)`, it does not:
that needs the assert on `u` and `v` first. Placeholders: `s: seq<int>`, non-empty.

| Experiment | Verifier |
|---|---|
| probe `assert Just([s[0]] + s[1..]).get == s;` | ✓ known |
| off R4 `assert [s[0]] + s[1..] == s;` | ✗ postcondition `ensures Just([s[0]] + s[1..]) == Just(s)` |

The probe is the same equation outside the constructor: there it is known. In `Complete`, after
the induction hypothesis the decoder's result is `Some` of the first byte in front of the rest of
`bs`, and the goal is `Some(bs)`.

### Induction two characters at a time

**R5 · `L(s[2..]);` under `if |s| >= 2`** changes the **context**: the lemma's `ensures` at `s[2..]`
becomes known (the induction hypothesis). The function's unfolding writes the slice of the
concatenation itself, so no cancel step (E098) is needed to see that `Swap2(s)` without its first
two characters is `Swap2(s[2..])`. The same holds for `HexEncode`: `HexDecode` reads two characters
and decodes `HexEncode(bs)[2..]`, which the verifier knows is `HexEncode(bs[1..])`. Placeholders:
`Swap2(s)`, which swaps the characters of each pair.

| Experiment | Verifier |
|---|---|
| probe `assert Swap2(s)[2..] == Swap2(s[2..]);` | ✓ known |
| probe `assert Swap2(Swap2(s[2..])) == s[2..];` | ✗ unknown |
| off R5 `R5_swap(s[2..]);` | ✗ postcondition `ensures Swap2(Swap2(s)) == s` |

`Complete` steps through `bs` one byte at a time, which is two characters of `HexEncode(bs)`.

---

## Part 4 · `Sound`

Statement: if `HexDecode(s) == Some(bs)` then `HexEncode(bs) == s`. It uses R3's unfolding of a
decoder and R5's induction, combined in W1. No new entry.

### Worked combination

**W1 · R3 + R5: an induction that follows the function it is about.** `Pairs(s) == Just(n)` unfolds
to: `s` starts with two equal characters, and `Pairs(s[2..]) == Just(n - 1)`. So the induction steps
`s` by two characters and `n` by one, at the same time: both arguments shrink, at different rates.
The call's `requires` then holds by unfolding (the first probe). Stepping `s` by one character
breaks that.

| Experiment | Verifier |
|---|---|
| probe `assert n >= 1 && Pairs(s[2..]) == Just(n - 1);` | ✓ known |
| probe `W1_len(s[1..], n - 1);` | ✗ precondition `requires Pairs(s) == Just(n)` |
| off W1 `W1_len(s[2..], n - 1);` | ✗ postcondition `ensures \|s\| == 2 * n` |

`Sound` is shaped the same way: `HexDecode(s) == Some(bs)` unfolds to two hex digits in front and
the rest of `s` decoding to the rest of `bs`. The re-encoding then needs no step: `HexVal`'s
`ensures` gives `HexDigit(HexVal(c)) == c`, and `(16 * h + l) / 16 == h`, `(16 * h + l) % 16 == l`
for nibbles are arithmetic the verifier knows.

## Traps

- **`{:induction false}` on both lemmas.** Without it, Dafny's automatic induction proves `Sound`
  with an empty body (probed); `Complete` would still need its R4 step. With it, an empty body fails
  with "a postcondition could not be proved", and the recursive call is required.
- **The attribute covers one lemma, not the file.** A helper lemma with `Sound`'s statement and an
  empty body, called as `Sound`'s whole proof, verifies under `./check`: automatic induction is on
  for the helper. So does a helper marked `{:induction s, bs}` or `{:induction true}`, and a helper
  with `Complete`'s statement whose body is only the R4 assert. That is why the card's review rule
  asks for `{:induction false}` on every lemma you add and forbids any other `{:induction …}`
  attribute. `./check` prints PASS on all of these: the rule is read in review, not tested.
- **A function's `ensures` is an induction too.** Dafny proves a recursive function's `ensures` with
  the `ensures` already known at its own recursive calls. A decoder helper `D` with
  `ensures D(s).Some? ==> HexEncode(D(s).value) == s`, and `HexDecode(s)` defined as `D(s)`, makes
  an empty `Sound` verify (probed). The same `ensures` written on `HexDecode` itself, on the line
  after its `// END SPEC`, does too (probed): `./check` compares only the text between the markers.
  The review rule forbids an `ensures` on functions you add and any clause after a `// END SPEC`.
- **Nothing between `// END SPEC` and the body.** A `requires false` added there to `Sound` (or to
  `Complete`) makes that hole verify with an empty body, and `./check` prints PASS
  (probed). The frozen statement is the text between the markers, so a clause after them changes
  the exercise without failing the spec check; the review rule forbids it.
- **Both lemmas are needed.** In the stub, `Sound` shows no error: `HexDecode`'s stub `None` makes
  its `requires` false, so it holds for nothing. `Sound` alone allows a decoder that rejects
  everything; `Complete` alone allows one that accepts too much (`"0"` as `Some([])`, `"0A"`).
- **A decoder that validates by re-encoding is allowed.** Computing a candidate `bs` and returning it
  only when `HexEncode(bs) == s` makes `Sound` free; `Complete` then still needs its induction.
- **Tests before reads.** `s[1]` and `s[2..]` need `|s| >= 2`, and `HexVal(s[0])` needs
  `IsHex(s[0])`: put each test in an `if … then None` line before the reads. Without the length
  test: "index out of range"; without the hex tests: "function precondition could not be proved".
- **Inside `Some`, sequences are not compared element by element** (R4). After the induction
  hypothesis `Complete` still fails until you assert that `bs` is its first byte in front of its
  rest.
- **Compute in int, convert once.** `[16 * HexVal(s[0]) + HexVal(s[1])] + rest` is a `seq<int>` and
  is rejected before verification, with two type errors (at `+` and at `Some`); write `(…) as byte`
  around the whole sum.
- **Mind the nibble order.** The high nibble is the first character. Swapped, `HexDecode` still
  verifies, and `Complete` and `Sound` fail with "a postcondition could not be proved".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a character's code / a character from a code | `c as int` / `n as char` (needs a valid code) | R1 |
| the value of a digit by its code | `c as int - '0' as int` | R1 |
| an int into a newtype | `(16 * h + l) as byte`, where the range is known | R2 |
| read two characters safely | `if \|s\| < 2 then None else …` before `s[1]`, `s[2..]` | R3 |
| use a recursive `Option` result | `match F(s[2..]) case None => None case Some(r) => Some(…)` | R3 |
| `Some(u) == Some(v)` for sequences | `assert u == v;` first | R4 |
| induction two characters per step | `if \|s\| >= 2 { L(s[2..]); }` | R5 |
| induction that follows a decoder | `if \|s\| > 0 { L(s[2..], bs[1..]); }` (both arguments shrink) | W1 |
| make the recursive call required | `lemma {:induction false} L(…)` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; for a scratch copy outside a problem folder, `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
