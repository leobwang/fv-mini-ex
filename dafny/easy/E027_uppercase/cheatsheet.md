# E027 · Uppercase string: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E003: functions with `ensures`, and the conditional expression
`if … then … else` (in the then-arm the test is known, in the else-arm its negation). Sequences
and slices `s[1..]`. **New here:** characters (`char`), their codes (`c as int`), converting a code
back to a character (`n as char`), strings as sequences of characters, and a recursive function
over a string whose `ensures` index its result.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E027` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | for some input, the function's value does not satisfy that `ensures` | check the arm of the conditional the input goes to |
| value to be converted might not fit in char | an `e as char` where `e` is not known to be a valid character code | convert only where a guard or `requires` bounds `e` (R2) |
| index out of range | `s[i]` (or `F(s)[i]`) with `i` not known to be below the length | a base case for `""`, or an earlier `ensures` that gives the length (R3) |
| type of right argument to - (int) must agree with the result type (char) | arithmetic on a char with an int, such as `c - 32` | go through int: `(c as int - 32) as char` (R1, R2) |
| the two branches of an if-then-else expression must have the same type (got int and char) | one arm is an int (a code) and the other a char | convert the int arm back with `as char` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `UpChar`

Statement: a lowercase ASCII letter (`'a'` to `'z'`) becomes the uppercase letter (its code minus
32); every other character is returned unchanged.

### Characters and their codes

**R1 · char literals, comparisons on chars, and `c as int`** change the **context**. A `char` is a
Unicode character; `'a'` is a literal. Chars are ordered by their code, and comparisons chain:
`'0' <= c <= '9'` means `'0' <= c && c <= '9'`. `c as int` is the code as a number
(`'0' as int == 48`), so arithmetic on characters goes through `int`. The verifier knows the code of
every literal, and a comparison of chars is a comparison of their codes. Placeholders: a digit
`c` (`'0'` to `'9'`), its value 0 to 9.

| Experiment | Verifier |
|---|---|
| probe `assert '0' as int == 48;` | ✓ known |
| probe `assert c as int <= 57;` | ✓ known |
| off R1 `- '0' as int` | ✗ postcondition `ensures 0 <= R1_DigitVal(c) <= 9` |

Without the step the value is the code itself (48 to 57), not 0 to 9. The second probe shows that
the `requires` on chars is known as a bound on the code.

**R2 · `e as char`** changes the **goal list**: one more goal, "`e` is a valid character code"
(0 to 0x10FFFF, minus the surrogates 0xD800 to 0xDFFF). The fact that makes it fit must be known
at that point. In R2 it comes from the `requires`; inside the then-arm of `if g then … else …` it
can come from the guard `g`. Afterwards the verifier knows `(e as char) as int == e`.
Placeholders: a value `n` (0 to 9), its digit `'0'` to `'9'`.

| Experiment | Verifier |
|---|---|
| probe `var bad := (n - 10) as char;` | ✗ unknown |
| probe `assert (n + 48) as char as int == n + 48;` | ✓ known |
| off R2 `+ '0' as int` | ✗ postcondition `ensures '0' <= R2_DigitChar(n) <= '9'` |

The first probe fails with "value to be converted might not fit in char": `n - 10` is negative.
Without the step, `n as char` still fits (0 to 9 are codes), but it is a control character, not a
digit. Only the first failing `ensures` is reported.

UpChar combines the two: test `c` with a chained comparison (R1), and in the then-arm compute the
new code as an int and convert it back (R1, R2). The guard is what makes that conversion fit.

## Part 2 · `Upper`

Statement: `Upper(s)` has the length of `s`, and its character at each index `i` is `UpChar(s[i])`.

### Recursion over a string

**R3 · `string` is `seq<char>`, and a recursive function over it.** `""` is the empty sequence,
`"ab" == ['a', 'b']`, and every sequence operation works: `|s|`, `s[i]`, `s[1..]`, `[c] + s`,
`s + t`. A recursive function changes the **context** at its recursive call: the verifier knows
the function's `ensures` for the smaller argument (the induction hypothesis) and can unfold the
body one level, but it does not do the induction itself. So an `ensures` that indexes the result,
`F(s)[i]`, needs an earlier `ensures` that gives the result's length. Placeholders: `R3_Rev(s)`, the reverse of `s`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures \|R3_Rev(s)\| == \|s\|` | ✗ index `ensures forall i :: 0 <= i < \|s\| ==> R3_Rev(s)[i] == s[\|s\| - 1 - i]` · ✗ postcondition `ensures forall i :: 0 <= i < \|s\| ==> R3_Rev(s)[i] == s[\|s\| - 1 - i]` |
| probe `assert "ab" == ['a', 'b'];` | ✓ known |
| probe `assert s == "";` | ✓ known |
| probe `assert s == [s[0]] + s[1..];` | ✓ known |
| probe `assert \|R3_Rev(t)\| == \|t\|;` | ✓ known |
| probe `assert R3_Rev("ab") == "ba";` | ✓ known |

Without the length `ensures`, the forall `ensures` is not even well-formed (`R3_Rev(s)[i]` may be
out of range), and at the recursive call nothing says how long `R3_Rev(s[1..])` is (unfolding
its body one level only moves the question to `R3_Rev(s[2..])`), so the characters cannot be
located. The probes inside the arms show the test of the conditional at work
(`|s| == 0` gives `s == ""`), and that splitting a nonempty string into its first character and the
rest is known without help.

Upper uses R3 directly: base case `""`, otherwise the first character (through UpChar) in front of
the recursive call on `s[1..]`. Its two `ensures` come in the right order already: length, then
each index.

## Traps

- **The codes:** `'A' as int == 65` and `'a' as int == 97`, so lowercase to uppercase is minus 32.
  `'0' as int == 48`.
- **No arithmetic directly on chars with ints.** `c - 32` is a type error ("type of right argument
  to - (int) must agree with the result type (char)"). Go through int and back:
  `(c as int - 32) as char`.
- **`as char` is a proof obligation.** Not every int is a character. Outside the guard,
  `(c as int - 32) as char` gives "value to be converted might not fit in char" (the input could be
  a character with a code below 32).
- **Prepend, do not append.** `Upper(s[1..]) + [UpChar(s[0])]` moves the first character to the end;
  the forall `ensures` then fails.
- **The base case is needed** even though the else-arm looks general: without it `s[0]` is "index
  out of range" on `""`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a character literal, a string literal | `'a'`, `"abc"`, `""` | R1, R3 |
| test whether c is in a range | `'a' <= c <= 'z'` (chained) | R1 |
| the code of a character | `c as int` | R1 |
| the character with code e | `e as char`, where `e` is known to be a valid code | R2 |
| first character, rest of a string | `s[0]`, `s[1..]` (when `\|s\| > 0`) | R3 |
| put a character in front | `[c] + t` | R3 |
| index the result in an `ensures` | an earlier `ensures \|F(s)\| == …` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
