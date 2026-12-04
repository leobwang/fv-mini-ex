# E097 · Parse one character: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, `if-then-else` expressions,
sequences and slices `s[i..]`, and E028's `Option`: `datatype Option<T> = None | Some(value: T)`,
`o.Some?`, `o.value`. **New here:** `string` as `seq<char>`, an `Option` whose value is a pair
(`(char, string)`, `.0`, `.1`), the prefix-parser contract (value plus unconsumed rest), and the
prefix operator `p <= s`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E097` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value built on that branch breaks that `ensures`; for `A ==> B && C` Dafny marks the `&&` and does not say which half | fix that branch: test before you consume (R3), the right rest (R3), or succeed where the `None` clause demands it (R4) |
| index out of range | `s[0]` where `\|s\| > 0` is not known | a guard `if \|s\| == 0 then None else` before it (R2) |
| destructor 'get' can only be applied to datatype values constructed by 'Just' | `r.get` (or `r.value`, `r.value.0`) where `r.Just?` (`r.Some?`) is not known | guard it: `r.Just? ==> …`, `if r.Just? { … }` (R1) |
| wrong number of arguments (got 2, but datatype constructor 'Some' expects 1: (value: T)) | `Some(c, rest)`: the pair is missing its own parentheses | `Some((c, rest))` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ParseChar`

Statement: a **prefix parser** reads a `string` (in Dafny, `string` is `seq<char>`) from the front
and returns `Option<(T, string)>`. `None` means "the input cannot start here".
`Some((v, rest))` means it read the value `v` from the front of the input, and `rest` is the
unconsumed part, which the next parser reads. `ParseChar(c, s)` reads exactly the character `c`.
Its two `ensures` are the contract. On success, the value is `c` and `s == [c] + rest`, where
`[c]` is the one-character string. On failure, `!([c] <= s)`: `s` does not start with `c`, so
`None` is allowed only where success is impossible. Without the second clause, the body `None`
would satisfy the first one.

### A pair inside an Option

**R1 · `Just((x, rest))`, `r.get.0`, `r.get.1`** change nothing for the verifier, only the syntax.
The result type is `Maybe<(char, string)>` (`Option<(char, string)>` in the exercise). A value is
built with **double parentheses**: the outer pair is `Just`'s argument list, the inner pair is the
tuple. `r.get.0` and `r.get.1` read its two components and, like `r.get`, need `r.Just?` to be
known. Placeholders: the guide's `datatype Maybe<T> = Nothing | Just(get: T)`, `R1_Split(s)` (the
first character and the rest), and `R1_read(r)` with `requires r.Just? ==> r.get.0 == 'a'`.

| Experiment | Verifier |
|---|---|
| probe `assert Just((s[0], s[1..])).get.1 == s[1..];` | ✓ known |
| probe `assert r.get.0 == 'a';` | ✗ "destructor 'get' can only be applied to datatype values constructed by 'Just'" |
| probe `if r.Just? { assert r.get.0 == 'a'; }` | ✓ known |

The second probe fails before the fact is even considered: on `Nothing` there is no `get`. Inside
`if r.Just?` it is the `requires`.

### Failing on empty input

**R2 · `if |s| == 0 then Nothing else`** before reading `s[0]` changes the **goal list**. `s[0]`
adds the goal `0 < |s|`, and the branch makes `|s| > 0` known in everything after `else`. An empty
input is the first way a parser fails: there is nothing to read. Placeholders: `R2_Any(s)` parses
any one character, with `ensures R2_Any(s).Nothing? ==> s == ""`.

| Experiment | Verifier |
|---|---|
| off R2 `if \|s\| == 0 then Nothing else` | ✗ index `Just((s[0], s[1..]))` |

### The contract: value and rest

**R3 · `ensures P(s).Just? ==> s == [P(s).get.0] + P(s).get.1`** is the parser contract. It
changes the **goal**: the parser consumed exactly the characters of its value and hands back the
rest, everything after them. After one character the rest is `s[1..]`, and `|rest| < |s|` follows
(later parsers use that for termination). The verifier proves such a sequence equation element by
element, with no step. A parser that accepts only some characters **tests `s[0]` before it
consumes it**: a second `if … then Nothing else` line. Placeholders: `IsDigit(ch)` is
`'0' <= ch <= '9'` (chars compare by code), and `R3_Digit(s)` parses one digit.

| Experiment | Verifier |
|---|---|
| off R3 `if !IsDigit(s[0]) then Nothing else` | ✗ postcondition `IsDigit(R3_Digit(s).get.0)` |
| probe `assert s == [s[0]] + s[1..];` | ✓ known |
| probe `assert s == [s[0]] + s;` | ✗ unknown |
| probe `assert \|s[1..]\| < \|s\|;` | ✓ known |

Without the test, `Just((s[0], s[1..]))` also answers for `"x1"`, whose first character is no
digit. The second probe is the classic wrong rest: returning `s` itself says nothing was consumed.

### What None promises

**R4 · the prefix operator `p <= s`** ("`s` starts with `p`") changes the **context**. For a
one-character `p = [x]` the verifier reads `[x] <= s` as `|s| > 0 && s[0] == x`, in both
directions, with no step. A string literal is a sequence: `"x"` is `['x']`. So a failure clause
`ensures P(s).Nothing? ==> !([x] <= s)` is a **promise**: `Nothing` only when `s` does not start
with `x`. Proving `!([x] <= s)` needs exactly the index fact that rules it out, here the
`requires`. Placeholders: `R4_not_prefix(s)` with `ensures !("x" <= s)`.

| Experiment | Verifier |
|---|---|
| off R4 `requires \|s\| > 0 ==> s[0] != 'x'` | ✗ postcondition `ensures !("x" <= s)` |
| probe `assert "x" == ['x'];` | ✓ known |
| probe `assert "x" <= "xyz";` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** parse an `'a'` or a `'b'`. The body has one guard line per way to fail
(empty input), one line per accepted character, and `Nothing` last. Its `Nothing` clause is the
R4 promise for both characters, so leaving out an accepted character breaks it.

| Experiment | Verifier |
|---|---|
| off W1 `if \|s\| == 0 then Nothing else` | ✗ index `if s[0] == 'a' then Just(('a', s[1..])) else` |
| off W1 `if s[0] == 'b' then Just(('b', s[1..])) else` | ✗ postcondition `ensures W1_AorB(s).Nothing? ==> !("a" <= s) && !("b" <= s)` |

Without the `'b'` line, the parser says `Nothing` on `"b…"`, which starts with `"b"`: the error
sits at that `Nothing`. `ParseChar` is W1 with one accepted character, given as the parameter `c`:
the test compares `s[0]` with `c` instead of a literal.

## Traps

- **`Some(c, s[1..])` is rejected** before verification: "wrong number of arguments (got 2, but
  datatype constructor 'Some' expects 1: (value: T))". A pair needs its own parentheses:
  `Some((c, s[1..]))`.
- **The rest is what was NOT consumed.** `Some((c, s))` fails the first `ensures`: `s == [c] + s`
  is false. `s[..1]` is the consumed part, not the rest.
- **Test before you consume.** `if |s| > 0 then Some((s[0], s[1..]))` accepts every first
  character; the first `ensures` fails on inputs that start with another character.
- **`None` is a promise, not a safe default.** The stub `None` satisfies the first `ensures`
  vacuously but fails the second: `!([c] <= s)` is false when `s` starts with `c`.
- **`[c] <= s` is the prefix operator on sequences**, not a comparison of characters. It needs no
  unfolding: the verifier knows it as `|s| > 0 && s[0] == c`. Writing the body as
  `if [c] <= s then Some((c, s[1..])) else None` also verifies: `s[1..]` is in range because
  `[c] <= s` gives `|s| >= 1`.
- **Dafny does not say which half of `A && B` failed** in a postcondition: the related location
  marks the `&&`. Check both halves (the value, and the rest).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an Option holding a pair | type `Option<(char, string)>`, value `Some((v, rest))` | R1 |
| read the pair | `r.value.0`, `r.value.1`, where `r.Some?` is known | R1 |
| fail on empty input | `if \|s\| == 0 then None else` before any `s[0]` | R2 |
| fail when the first character is wrong | `if s[0] != c then None else` before consuming | R3 |
| the rest after one character | `s[1..]`; then `s == [s[0]] + s[1..]` and `\|s[1..]\| < \|s\|` are known | R3 |
| "s starts with p" | `p <= s`; for `p = [c]` it is `\|s\| > 0 && s[0] == c` | R4 |
| a one-character string | `[c]`, or the literal `"x"` (= `['x']`) | R4 |
| None only where parsing is impossible | `ensures P(s).None? ==> !(… <= s)` | R4, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` (in a function body: `assert F; e`) | |
