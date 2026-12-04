# H050 · Base64 with padding: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices
`s[..k]`, `s[k..]`. A `string` is a `seq<char>`. `/` and `%` on `int`. A lemma with
`{:induction false}` gets its induction hypothesis only from a call you write on a smaller
argument (M080), and a decoder's round trip is proved in two directions, Complete and Sound
(M085, hex). **New here:** fixing a quotient and a remainder by a lemma call, arithmetic proved
on bare ints and called at the terms of a bigger goal, and an induction that steps three bytes
(four characters) at a time with padded tails.

**Words.** A **byte** is an int in `0 .. 255` (8 bits); a **sextet** is an int in `0 .. 63`
(6 bits). Three bytes are 24 bits, which are also four sextets: the number
`n = x * 65536 + y * 256 + z` written in base 256 has the digits `x y z`, and written in base 64
it has the digits `n / 262144`, `n / 4096 % 64`, `n / 64 % 64`, `n % 64` (262144 = 64³,
4096 = 64², 65536 = 256²). Base64 writes each sextet as one **symbol**:

| sextet | 0 … 25 | 26 … 51 | 52 … 61 | 62 | 63 |
|---|---|---|---|---|---|
| `Sym(v)` | `'A'` … `'Z'` | `'a'` … `'z'` | `'0'` … `'9'` | `'+'` | `'/'` |

The bytes `M a n` (77, 97, 110) are the bits `010011 010110 000101 101110`, the sextets 19, 22,
5, 46, the string `"TWFu"`. At the end, one leftover byte (8 bits) is shifted left by 4 **padding
bits** of zero to make two sextets (`n = x * 16`), and two leftover bytes (16 bits) by 2 (`n =
(x * 256 + y) * 4`) to make three; `'='` fills the group to four characters. So `"M"` encodes as
`"TQ=="` and `"Ma"` as `"TWE="`. The decoder is **strict** (RFC 4648 section 3.5 allows a
decoder to reject non-zero padding bits): `"TR=="` would be the byte 77 with a padding bit set,
and gives `None`, as do `"TWF="` (same reason), `"TQ==TWFu"` (padding before the end) and any
length that is not a multiple of 4. **Complete** means every encoding decodes back to its bytes;
**Sound** means everything the decoder accepts is the encoding of what it returned. With both,
each byte sequence has exactly one accepted string.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H050` checks that. For an `out of resource`
row the clause is the lemma's first line: that error points at the lemma's name, not at a line
inside it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on lemma `L` within the resource limit. The statement may well be true: here it is nearly always a quotient (`/`, `%`) it would have to find by itself, inside a goal that also unfolds `Sym`, `Val`, `Enc3` or `Dec4`. The error names the lemma, not a line | a Q call that fixes the quotient (R1), the bare-int lemma called at the terms (R2), or the missing milestone call |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not imply the `ensures` | the induction hypothesis (R4, R5), or the extensionality step (R3) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a lemma call, the callee's `requires` does not hold at those arguments: for a Q call, `n` is not `q * k + r` with `0 <= r < k`; for `Digits3`, a digit is out of range or the two bases do not give the same number | recompute `q` and `r` (or the digits) from the parts of `n` |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `o.value` where `o.Some?` is not known | read `.value` only where an unfolded `requires` (or a test) says `Some` (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Digits3` (milestone)

Statement: if the bytes `x y z` (base 256) and the sextets `a b c d` (base 64) write the same
number `n`, then each digit is the matching quotient-and-remainder of `n`, in both bases. Pure
`int` arithmetic: no `Sym`, no `Val`, no `byte`.

### Fixing a quotient

**R1 · a quotient lemma call `Q3600(n, q, r);`** changes the **context**: `n / 3600 == q` and
`n % 3600 == r` become known. Its `requires`, `n == q * 3600 + r && 0 <= r < 3600`, is a goal at the
call; it is linear arithmetic, which the verifier checks by itself. What it does not do is pick `q`:
one quotient alone it finds (the second probe), but several quotients of one sum inside a bigger
goal make it run out of resource. Write `q` and `r` from the parts of `n` (`h` and `m * 60 + s`),
never as `n / 3600`: that would only restate the question. Placeholders: `Secs(h, m, s) = h * 3600 +
m * 60 + s` seconds, `Hms(t) = [t / 3600, t / 60 % 60, t % 60]`, and the GIVEN-style lemmas `Q60`,
`Q3600`.

| Experiment | Verifier |
|---|---|
| probe `Q3600(Secs(h, m, s), h + 1, m * 60 + s);` | ✗ precondition `Q3600(Secs(h, m, s), h + 1, m * 60 + s);` |
| probe `assert Secs(h, m, s) / 3600 == h;` | ✓ known |
| off R1 `Q3600(Secs(h, m, s), h, m * 60 + s);` | ✗ out of resource `lemma R1_quotient` |

`Digits3`'s `ensures` has seven quotients and remainders. A nested one such as `n / 4096 % 64` takes
two calls: `Q4096(n, q1, r1)` makes `n / 4096` equal to `q1 = a * 64 + b`, and `Q64(q1, a, b)` then
gives `q1 % 64 == b`. In the exercise the empty body runs out of resource; eight calls, one per
quotient, verify. Measured: any single call can go (the others cover it), and so can the three
base-256 calls together, but not the five base-64 calls.

---

## Part 2 · `Group3` (milestone) and `Ungroup4` (milestone)

Statements: `Dec4(Enc3(x, y, z)) == Some([x, y, z])`: a full group decodes back. And if
`Dec4(g) == Some(t)` then `Enc3(t[0], t[1], t[2]) == g`: a group that decodes re-encodes to itself.

### Arithmetic on bare ints, called at the terms

**R2 · a lemma on bare ints, called at the terms of a bigger goal** changes the **context**: only
its `ensures` arrive, about the arguments you passed; the arithmetic inside it was proved once,
away from any function. `Show(t)` unfolds into six character conversions around the quotients of
`t`, and `R1`'s single Q call is no longer enough (it is still in `R2_bare`): without the call to
the bare-int lemma `HmsDigits`, the verifier runs out of resource. Placeholders: `Two(v)`, the two
decimal digits of `v < 60` as characters; `Show(t)`, the time `t` as `"hh:mm:ss"`; `HmsDigits(h, m,
s)`, `Hms`'s three quotients of `Secs(h, m, s)`.

| Experiment | Verifier |
|---|---|
| off R2 `HmsDigits(h, m, s);` | ✗ out of resource `lemma R2_bare` |

In the exercise the bare-int lemma is `Digits3`, and both group lemmas call it, with arguments
computed from the representation they start from:

| Lemma | knows | computes, each from at most two neighbouring digits | calls |
|---|---|---|---|
| `Group3` | the bytes (8 bits each) | the sextets: x's top 6 bits; x's low 2 bits, then y's top 4; y's low 4, then z's top 2; z's low 6 | `Digits3(bytes, sextets)` |
| `Ungroup4` | the sextets (the `Val(g[k]).value`) | the bytes: the same bits, cut the other way | `Digits3(bytes, sextets)` |

"The top 2 bits of a byte" is `/ 64`, "its low 2 bits" is `% 4`, "2 bits, then 4 more" is
`* 16 +`. The equation in `Digits3`'s `requires` then holds by itself: `/` and `%` of one digit by
a literal is arithmetic the verifier knows. A wrong digit fails that `requires` at the call: "a precondition
for this call could not be proved". Without the `Digits3` call either lemma runs out of resource.

The GIVEN `SymVal(v)` (`Val(Sym(v)) == Some(v)`) and `ValSym(c)` (`Sym(Val(c).value) == c`) are
true by unfolding, and Dafny proves them with an empty body. Calling them at each symbol still
matters: it saves the verifier a case split through `Sym`'s and `Val`'s if-chains for every symbol.
Measured in the solution: without the `SymVal` calls `Group3` costs about ten times as much, close
to `./check`'s limit; without the `ValSym` calls `Ungroup4` costs about 2.5 times as much.

---

## Part 3 · `Pad2` (milestone) and `Unpad` (milestone)

Statements: `DecPad(Enc2(x, y)) == Some([x, y])`: the two-byte tail decodes back. And if a padded
last group `g` (`g[3] == '='`) has `DecPad(g) == Some(t)`, then `Encode(t) == g`. No new entry:
R1 and R2 again, on the 18-bit number `(x * 256 + y) * 4`.

- `Pad2` needs a bare-int lemma of its own, `Digits3`'s little brother, for bytes `x y` and
  sextets `a b c` (the Pad2 SKELETON gives the same statement):

  ```dafny
  lemma {:induction false} Digits2(x: int, y: int, a: int, b: int, c: int)
    requires 0 <= x < 256 && 0 <= y < 256
    requires 0 <= a < 64 && 0 <= b < 64 && 0 <= c < 64
    requires (x * 256 + y) * 4 == a * 4096 + b * 64 + c
    ensures var n := (x * 256 + y) * 4;
            n / 1024 == x && n / 4 % 256 == y &&
            n / 4096 == a && n / 64 % 64 == b && n % 64 == c
  ```

  For the bytes, `n / 1024 == x` and `n / 4 % 256 == y`: dividing by 4 drops the two padding
  bits. Its body is `Digits3`'s base-64 calls with one sextet fewer; the byte side it finds alone
  (measured), though Q1024 and Q4 are among the GIVEN lemmas if you want to write it. `Pad2` calls
  it with the sextets from the bits: the last one is `j % 16 * 4`, which ends in two zero bits.
- The one-byte tail needs no lemma: `DecPad(Enc1(x)) == Some([x])` is 12-bit arithmetic that Dafny
  does by itself, and so is the `"xx=="` case of `Unpad`.
- `Unpad`'s `"xxx="` case calls the same lemma the other way round (bytes from the sextets): `x`
  is `a`, then `b`'s top 2 bits (`a * 4 + b / 16`); `y` is `b`'s low 4 bits, then `c`'s top 4
  (`b % 16 * 16 + c / 4`). The algebra, with `b == b / 16 * 16 + b % 16` and
  `c == c / 4 * 4 + c % 4`:
  `(x * 256 + y) * 4 == a * 4096 + b / 16 * 1024 + b % 16 * 64 + c / 4 * 4 == a * 4096 + b * 64 + c - c % 4`.
  So the call's `requires` holds only because `DecPad` checked `c % 4 == 0`: in a scratch copy
  without that test the call fails with "a precondition for this call could not be proved".
  Without the `b % 16 == 0` test the `"xx=="` case fails ("a postcondition could not be proved"). This is the
  strict decoding at work: a padding bit that is not zero is lost when re-encoding, so `"TR=="`
  would decode to the byte of `"TQ=="`, and Sound would be false.

---

## Part 4 · `Complete`

Statement: `Decode(Encode(bs)) == Some(bs)` for every byte sequence `bs`. `{:induction false}` is
on, so the induction hypothesis is a call you write.

### Sequence equality inside a constructor

**R3 · `assert u == v;` on two sequences** changes the **context**: the verifier compares them
element by element (extensionality), and afterwards `u == v` is known. It does that by itself only
when the sequence equation is the goal. Inside a constructor, `Just(u) == Just(v)`, it does not:
that needs the assert on `u` and `v` first. Placeholders: `s: seq<int>` with at least three
elements.

| Experiment | Verifier |
|---|---|
| probe `assert ([s[0], s[1], s[2]] + s[3..])[3..] == s[3..];` | ✓ known |
| off R3 `assert [s[0], s[1], s[2]] + s[3..] == s;` | ✗ postcondition `ensures Just([s[0], s[1], s[2]] + s[3..]) == Just(s)` |

The probe shows the verifier knows the slice of a concatenation (E098's cancel step is not needed
here). In `Complete` every case ends with such a goal: `Some([bs[0]]) == Some(bs)` for one byte,
`Some([bs[0], bs[1]])` for two, `Some([bs[0], bs[1], bs[2]] + bs[3..])` for more.

### Induction one group at a time

**R4 · `L(s[1..]);` under `if |s| > 0`, in a lemma with `{:induction false}`** changes the
**context**: `L`'s `ensures` at `s[1..]` becomes known, the induction hypothesis. The function
unfolds one step by itself, so the hypothesis is the only thing missing. Placeholders: `Dup(s)`,
every element of `s` twice.

| Experiment | Verifier |
|---|---|
| probe `assert \|Dup(s[1..])\| == 2 * \|s[1..]\|;` | ✗ unknown |
| off R4 `R4_len(s[1..]);` | ✗ postcondition `ensures \|Dup(s)\| == 2 * \|s\|` |

In `Complete` the step is three bytes: `Complete(bs[3..])` under `|bs| >= 3`. `Encode(bs)` is
`Enc3(…) + Encode(bs[3..])`, and `Decode` of it reads the first four characters and decodes the
rest; both slices of that concatenation are known with no step.

### Worked combination

**W1 · R4 + R3: "encode, then decode, gives `Just` of the input".** The induction hypothesis on
`s[1..]` gives `Undup(Dup(s[1..])) == Just(s[1..])`; `Undup`'s unfolding then builds
`Just([s[0]] + s[1..])`, and R3's step turns that into `Just(s)`. Placeholders: `Undup(t)`, which
reads `t` two elements at a time and gives `Just(s)` when `t == Dup(s)`, `Nothing` otherwise.

| Experiment | Verifier |
|---|---|
| off W1 `W1_complete(s[1..]);` | ✗ postcondition `ensures Undup(Dup(s)) == Just(s)` |
| off W1 `assert [s[0]] + s[1..] == s;` | ✗ postcondition `ensures Undup(Dup(s)) == Just(s)` |

`Complete` is W1 with a case split in front (`|bs|` is 1, 2, or at least 3, as in `Encode`) and a
milestone call in the cases that need arithmetic: `Pad2` for two bytes, `Group3` before the
induction hypothesis. Without either call, `Complete` runs out of resource.

---

## Part 5 · `Sound`

Statement: if `Decode(s) == Some(bs)` then `Encode(bs) == s`.

### The induction hypothesis on what the rest decodes to

**R5 · the induction hypothesis of a "decoded, so it re-encodes" lemma** changes the **context**,
as R4, but its second argument has to be named: the elements the rest decodes to. The `requires`
`Undup(t) == Just(s)` unfolds by itself, so `Undup(t[2..])` is known to be a `Just`, and
`Undup(t[2..]).get` is allowed and names them. `s[1..]` names the same list (the second probe).
Reading `.get` where `Just?` is not known is an error. Placeholders: `Dup`, `Undup` as above.

| Experiment | Verifier |
|---|---|
| probe `assert Undup(t[2..]).Just?;` | ✓ known |
| probe `R5_sound(t[2..], s[1..]);` | ✓ known |
| probe `var r := Undup(t[1..]).get;` | ✗ "destructor 'get' can only be applied to datatype values constructed by 'Just'" |
| off R5 `R5_sound(t[2..], Undup(t[2..]).get);` | ✗ postcondition `ensures Dup(s) == t` |

`Sound` follows `Decode`'s cases: the padded last group (`|s| == 4 && s[3] == '='`) is `Unpad`;
otherwise `Ungroup4` on `s[..4]` with `Dec4(s[..4]).value`, then the induction hypothesis on
`s[4..]` with `Decode(s[4..]).value` (or `bs[3..]`). `Encode(bs)` then unfolds into the
re-encoded first group and the encoding of the rest by itself. Without the `Unpad` or the
`Ungroup4` call, `Sound` runs out of resource; without the recursive call, its postcondition
fails.

## Traps

- **`{:induction false}` on both lemmas.** Without it, Dafny's automatic induction proves
  `Complete` and `Sound` from the solution's bodies with the recursive calls deleted (probed). With
  it, the recursive call is required.
- **The attribute covers one lemma, not the file.** A helper with `Complete`'s statement and no
  attribute, called as `Complete`'s whole proof, gets the induction hypothesis for free in the same
  way. So does a helper marked `{:induction bs}` or `{:induction true}`. That is why the GOAL's
  review rule asks for `{:induction false}` on every lemma you add and forbids any other
  `{:induction …}` attribute. `./check` cannot tell: the rule is read in review.
- **The opening `{` is frozen.** `Complete` and `Sound` end their spec region after the `{` of the
  body, so the proof goes between that `{` and the closing `}`. A clause added to the signature,
  such as `requires false` (which would make an empty body verify), would change the frozen
  region, and `./check` reports "spec region at line … was modified".
- **Out of resource is not "false".** Almost every missing step in this exercise shows as
  "Verification out of resource (L)" on the whole lemma, not as an error at a line. Look for the
  quotient the verifier would have to find by itself (R1) or the arithmetic that belongs in a
  bare-int lemma (R2). To find the line, verify a scratch copy with `--isolate-assertions` added to
  the command: each assertion and `ensures` clause is then checked on its own.
- **Write q and r from the parts.** `Q64(n, a * 4096 + b * 64 + c, d)` pins `n / 64` to digits
  you know; with `q` written as `n / 64` the call only restates the question. A `q` or `r` that
  does not fit the `requires` fails at the call ("a precondition for this call could not be
  proved"), which is a cheap way to test a guess.
- **Nested quotients take two calls.** `n / 4096 % 64` is `(n / 4096) % 64`: one call for
  `n / 4096`, then one on that quotient for `% 64`.
- **Keep `SymVal` and `ValSym`.** They are not needed for the truth of anything, but without them
  the group lemmas cost several times as much (Part 2), and a proof near the limit can tip over.
- **The tails are separate cases.** `Encode` treats 1, 2 and at least 3 bytes differently, and so
  must `Complete`; `Decode` treats a padded last group (`|s| == 4 && s[3] == '='`) differently,
  and so must `Sound`. A padded group anywhere but at the end is rejected by `Dec4` (`'='` is not
  a symbol), so `Sound` never meets it.
- **Inside `Some`, sequences are not compared element by element** (R3). Every case of `Complete`
  ends with an assert that `bs` is the sequence `Decode` built.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| fix `n / k` and `n % k` (k a literal) | `Qk(n, q, r);` with `n == q * k + r`, `0 <= r < k`, q and r from the parts of n | R1 |
| a nested quotient `n / 4096 % 64` | `Q4096(n, q1, r1); Q64(q1, a, b);` | R1 |
| quotient facts inside a goal about functions | a bare-int lemma (`Digits3`), called at the terms | R2 |
| top bits / low bits of a digit | `v / 64` (top 2 of 8) / `v % 4` (low 2) | R2 |
| bits of two digits side by side | `u % 4 * 16 + v / 16` (2 bits of u, then 4 of v) | R2 |
| `Val(Sym(v))` / `Sym(Val(c).value)` cheaply | `SymVal(v);` / `ValSym(c);` (GIVEN) | |
| `Some(u) == Some(v)` for sequences | `assert u == v;` first | R3 |
| induction one group per step | `if \|bs\| >= 3 { …; L(bs[3..]); }` | R4 |
| induction that follows a decoder | `L(s[4..], Decode(s[4..]).value);` (or `bs[3..]`) | R5 |
| make the recursive call required | `lemma {:induction false} L(…)` | R4 |
| find the line behind "out of resource" | verify a scratch copy with `--isolate-assertions` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; for a scratch copy outside a problem folder, `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
