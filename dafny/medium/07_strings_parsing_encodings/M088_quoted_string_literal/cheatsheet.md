# M088 · Quoted string literals: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if-then-else` expressions,
sequences, slices `s[k..]` and concatenation `u + v`. A `string` is a `seq<char>`. From E097: a
prefix parser returns `Option<(T, string)>`, the value read and the unconsumed rest, built with
double parentheses `Some((v, rest))`. From M080: `{:induction false}` and an induction hypothesis
written as a call on the tail. **New here:** a recursive parser that builds its value from its
own recursive result (`match` on it), a two-character token (an escape), a completeness lemma
stated for every rest and proved by induction on the printed value, regrouping a concatenation
so the parser's unfolding sees the first token, a sequence equation inside a constructor, and a
soundness lemma proved by induction on the input.

**Words.** In Dafny source `'\\'` is the one character backslash and `'"'` the double quote; the
string `"\""` is the one-character string `"`. **Escaping** writes a character that has a special
meaning (here `"`, which would end the literal, and the backslash itself) as a backslash followed
by that character. So `Escape(['a', '"'])` is `['a', '\\', '"']`, and `Quote(['a', '"'])` is the
five characters `"a\""`. A reader takes an **escape** as one token of two characters: the
backslash and the character after it, which must exist and must be one of the two that can be
escaped; no flag or state variable is needed. **Complete** (for a parser): every printed value
reads back. **Sound**: everything the parser accepts was printed. **`Maybe`** is the guide's own
stand-in for `Option`: `datatype Maybe<T> = Nothing | Just(get: T)`, so `Nothing`, `Just(v)` and
`.get` play the roles of `None`, `Some(v)` and `.value`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M088` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not give that `ensures` | the induction hypothesis (R4, R6), a regrouping of the input (R3), or a sequence equation of its own (R5) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a lemma call, the callee's `requires` is not known at those arguments | supply the missing fact first, e.g. the induction hypothesis before R3's lemma (R4) |
| index out of range | `t[1]` where `\|t\| > 1` is not known | a bound test before the second character (R1) |
| lower bound out of range | a slice `t[2..]` where `2 <= \|t\|` is not known | the same bound, or a `requires` that implies it |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| wrong number of arguments (got 2, but datatype constructor 'Some' expects 1: (value: T)) | `Some(c, r)`: the pair is missing its own parentheses | `Some((c, r))` |
| constructor Some of arity 1 is applied to 2 argument(s) | the same mistake in a pattern, `case Some(c, r)` | `case Some((c, r)) =>` |

---

## Part 1 · `Unquote`

Statement: `Unquote(t)` reads one quoted literal at the front of `t`. On success it returns
`Some((s, rest))`: the contents `s` with every escape undone, and the input `rest` after the
closing quote. On anything else it returns `None`. The function has no `ensures`: the two lemmas
below say what it must do. Unquote checks the opening quote; a recursive helper of your own does
the rest, one token per call.

### Reading two characters

**R1 · a bound test before the second character** changes the **goal list**. Reading `t[1]` adds
the goal `1 < |t|`, and a test on the first character (here `IsDigit(t[0])`, in the exercise
`t[0] == '\\'`) says nothing about the length. A parser that has seen the first character of a
two-character token tests the length before it reads the second; when the input ends there, the
token is incomplete and the answer is `Nothing`. Placeholders: `R1_TwoDigits(t)` reads exactly two
digits, with `IsDigit(ch)` meaning `'0' <= ch <= '9'`.

| Experiment | Verifier |
|---|---|
| off R1 `else if \|t\| < 2 then Nothing` | ✗ index `else if !IsDigit(t[1]) then Nothing` |

### A parser that builds on its own result

**R2 · a recursive parser written with `match`** changes the **context** like any recursive
function body. `ReadTally(t)` reads unary bars up to a `'.'`: on a bar it calls itself on `t[1..]`
and, in `case Just((k, r))`, returns `Just((k + 1, r))`. On literal input the verifier evaluates
it; on symbolic input it unfolds one level, so a fact about `ReadTally(t)` follows from one about
`ReadTally(t[1..])`. A fact about printed input of every length needs an induction (R4).
Placeholders: `Tally(n)`, the number `n` as `n` bars (the printer); `ReadTally(t)` (the parser).

| Experiment | Verifier |
|---|---|
| probe `assert ReadTally("\|\|.x") == Just((2, "x"));` | ✓ known |
| probe `assert \|t\| > 0 && t[0] == '\|' && ReadTally(t[1..]) == Just((k, r)) ==> ReadTally(t) == Just((k + 1, r));` | ✓ known |
| probe `assert ReadTally(Tally(k) + ".").Just?;` | ✗ unknown |

The exercise's helper has the same shape with a string for the count: put the character read in
front of the contents that the recursive call returned, `Some(([ch] + c, r))`.

---

## Part 2 · `Complete`

Statement: for every contents `s` and every `rest`, `Unquote(Quote(s) + rest) == Some((s, rest))`.
The rest is arbitrary on purpose: a literal in a program is followed by more program, which may
begin with another `"`. The work is a helper lemma about your helper function, by induction on
`s`; `Complete` itself is a wrapper.

### One step of the induction

**R3 · `assert big == token + (smaller input);`** changes the **context**. Dafny reads
`Tally(n) + "." + rest` as `(Tally(n) + ".") + rest`. The parser looks at its first character and
calls itself on everything after it, and neither is visible in that shape. Writing the input as
the first token, then the smaller input in parentheses, lets the unfolding (R2) find the token,
and find the smaller input, which is what the induction hypothesis talks about. Once the term
`token + x` is written, Dafny knows by itself that its slice after the token is `x`. In R3 the
induction hypothesis is a `requires`, so the entry is the step alone. Placeholders: `n > 0`,
`rest: string`.

| Experiment | Verifier |
|---|---|
| probe `assert ReadTally(Tally(n) + "." + rest) == Just((n, rest));` | ✗ unknown |
| off R3 `assert Tally(n) + "." + rest == "\|" + (Tally(n - 1) + "." + rest);` | ✗ postcondition `ensures ReadTally(Tally(n) + "." + rest) == Just((n, rest))` |

In the exercise `Escape(s)` starts with a token of two characters or of one, depending on `s[0]`:
one regrouping per case.

### The induction hypothesis, with the rest generalised

**R4 · `{:induction false}` and the call `L(n - 1, rest);`** change the **context**: the lemma's
own `ensures` at the smaller value, with the **same** rest, becomes known. The lemma is stated
for every rest, not for `""` only, so it applies wherever the printed value is followed by more
input (W1); and inside the induction the printed tail is followed by the closing `'.'` and the
rest. Placeholders: `R4_complete(n, rest)`, which calls R3's lemma for the step.

| Experiment | Verifier |
|---|---|
| off R4 `R4_complete(n - 1, rest);` | ✗ precondition `requires ReadTally(Tally(n - 1) + "." + rest) == Just((n - 1, rest))` · ✗ precondition `R3_regroup(n, rest);` |

### A sequence equation inside a constructor

**R5 · `assert [s[0]] + s[1..] == s;`** changes the **context**. Dafny proves an equation between
sequences element by element, but only when that equation is itself a goal or a fact. Inside a
tuple or a constructor (`Just(([s[0]] + s[1..], r)) == Just((s, r))`) it compares the two
sequences as values it knows nothing about, and the element-by-element proof is never tried.
Asserting the bare equation first makes it a fact. Placeholders: `s` nonempty, `r: string`.

| Experiment | Verifier |
|---|---|
| probe `assert ([s[0]] + s[1..], r) == (s, r);` | ✗ unknown |
| off R5 `assert [s[0]] + s[1..] == s;` | ✗ postcondition `ensures Just(([s[0]] + s[1..], r)) == Just((s, r))` |

In the exercise the parser returns `Some(([s[0]] + s[1..], rest))` and the lemma wants
`Some((s, rest))`.

### Worked combination

**W1 · R3 + R4 with a rest that is itself printed:** two tallies in a row. Reading the first
leaves the second as its rest. R4's lemma holds for every rest, so it applies with the rest
`Tally(b) + "." + rest`; the input then has to be regrouped (R3) so that this rest shows.

| Experiment | Verifier |
|---|---|
| off W1 `R4_complete(a, Tally(b) + "." + rest);` | ✗ postcondition `ensures ReadTally(Tally(a) + "." + Tally(b) + "." + rest) == Just((a, Tally(b) + "." + rest))` |
| off W1 `assert Tally(a) + "." + Tally(b) + "." + rest == Tally(a) + "." + (Tally(b) + "." + rest);` | ✗ postcondition `ensures ReadTally(Tally(a) + "." + Tally(b) + "." + rest) == Just((a, Tally(b) + "." + rest))` |

`Complete` is a wrapper of this kind: your helper lemma at `s` and `rest`, and `Quote(s) + rest`
regrouped as the opening quote followed by the helper's input.

---

## Part 3 · `Sound`

Statement: if `Unquote(t) == Some((s, rest))` then `t == Quote(s) + rest`. So `Unquote` may not
accept an unterminated literal, nor read a backslash before any character other than `"` and `\`.
Again a helper lemma about your helper function does the work, here by induction on its input.

### Induction on the input

**R6 · soundness by induction on the input** changes the **context**. "Whatever the parser
accepts was printed" follows the parser's own cases. The `requires` (the parser said `Just`)
unfolds one level and rules out every `Nothing` case by itself; the case that ends the input needs
nothing; a case that recursed on a smaller input needs the induction hypothesis on that same
input. Placeholders: `R6_sound(t)`, with `ReadTally`'s cases `'.'` and `'|'`.

| Experiment | Verifier |
|---|---|
| probe `assert t[0] == '.' \|\| t[0] == '\|';` | ✓ known |
| off R6 `R6_sound(t[1..]);` | ✗ postcondition `ensures t == Tally(ReadTally(t).get.0) + "." + ReadTally(t).get.1` |

The exercise's helper function has two recursive cases (an escape recurses on `t[2..]`, a plain
character on `t[1..]`), so its soundness lemma has two calls. `Sound` is then one call, on the
input after the opening quote: the rest of the equation Dafny sees by itself.

## Traps

- **`{:induction false}` on helper lemmas.** A soundness helper with an empty body and no attribute
  verifies: Dafny's automatic induction finds the proof of R6's kind by itself, and Part 3 is
  skipped. With the attribute the empty body fails with "a postcondition could not be proved".
  Hence the review rule: every lemma you add carries `{:induction false}`, and no other
  `{:induction …}` attribute appears (a helper marked with its own induction variables is the same
  loophole).
- **No `ensures` on the helper function.** `ensures Body(t).Some? ==> t == Escape(…) + "\"" + …` on
  the recursive helper is proved with the recursive call's `ensures` assumed, which is the same
  automatic induction: `Sound` then verifies with an empty body. The review rule forbids it.
- **No re-encoding check in `Unquote`.** An `Unquote` that runs the helper and then accepts only
  `if t == Quote(c) + r` makes `Sound` verify with an empty body: its soundness is checked at run
  time instead of proved, and Part 3 is skipped. Renaming does not help: with `MyEscape`, a copy of
  `Escape`, the check `t == "\"" + MyEscape(c) + "\"" + r` plus a three-line lemma
  `MyEscape(s) == Escape(s)` gives the same shortcut, and the helper may then accept any escaped
  character. So the review rule is about what the code does, not the names it calls: no function
  you add calls `Escape`, `Quote` or a copy of either, and `Unquote` never compares its input with
  a literal it rebuilt. Your lemmas may still state `Escape` and `Quote`.
- **`None` is a promise, not a safe default.** The stub `None` makes `Sound` hold vacuously, and
  `Complete` fails. Answering `None` on input that a printed literal could start would break
  `Complete` the same way.
- **The escape needs its own bound.** `t[0] == '\\'` says nothing about `t[1]`: without the
  `|t| < 2` test, "index out of range" at `t[1]` (R1), and "lower bound out of range" at the
  soundness helper's `t[2..]`.
- **Accepting any escaped character breaks only `Sound`.** Reading `\x` as `x` makes `Unquote` and
  `Complete` verify, but the soundness helper fails at its escape case: `Escape(['x'])` is `['x']`,
  not `['\\', 'x']`.
- **The rest after the closing quote is `t[1..]`, not `t`.** Returning `t` keeps the quote in the
  rest: both helpers fail with "a postcondition could not be proved".
- **Regroup, do not slice.** Asking Dafny directly for the slice of a three-part concatenation,
  `(Tally(n) + "." + rest)[1..] == …`, can run out of resources. Write the regrouped equation
  (R3); the slice then comes for free.
- **Double parentheses.** `Some(c, r)` is rejected before verification with "wrong number of
  arguments (got 2, but datatype constructor 'Some' expects 1: (value: T))", and the pattern
  `case Some(c, r)` with "constructor Some of arity 1 is applied to 2 argument(s)".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a second character safely | `else if \|t\| < 2 then None` before `t[1]` | R1 |
| build the value from the recursive result | `match P(t[1..]) case None => None case Some((c, r)) => Some(([t[0]] + c, r))` | R2 |
| let the unfolding see the first token | `assert big == token + (smaller input);` | R3 |
| induction hypothesis with the rest generalised | `L(s[1..], rest);` in `lemma {:induction false} L(s, rest)` | R4 |
| a sequence equation inside `Some((…, r))` | `assert [s[0]] + s[1..] == s;` first | R5 |
| apply a lemma where more input follows | call it with `rest := (what follows)`, regroup the input | W1 |
| soundness: induction on the input | one `if` per recursive case of the parser, the call on the same smaller input | R6 |
| a wrapper lemma for the opening token | the helper lemma on `t[1..]` (sound) or the regrouped input (complete) | W1, R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; for a scratch copy outside a problem folder: `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
