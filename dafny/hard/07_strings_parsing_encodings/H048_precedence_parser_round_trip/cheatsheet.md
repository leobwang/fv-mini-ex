# H048 · Precedence parser and minimal-parenthesis printer: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences, slices `s[k..]` and concatenation `+`. A `string` is a `seq<char>`, and `p <= s` says
`p` is a prefix of `s`. From E097: a **prefix parser** returns `Option<(T, string)>`, `None` or
`Some((v, rest))`, where `rest` is the text it did not consume. From M089: structural induction on
a syntax tree with `{:induction false}`, a call of the lemma on a field being the induction
hypothesis, used at whatever rest the parser hands to that field. **New here:** lemmas that call
each other on the same value under a measure with a rank, a conclusion that ends in a tail
function (the generalised hypothesis), a `requires` on the rest that makes the tail stop,
naming the first character of a concatenation to meet that `requires`, regrouping both ways a
concatenation can be bracketed, and using a rest-lemma at the empty rest.

**Words.** An **expression** is built from single digits with `+` and `*`. **Precedence**: `*`
binds tighter, so `1+2*3` means `1+(2*3)`. **Left associativity**: `1+2+3` means `(1+2)+3`. The
**grammar** has one level per precedence: an **E** is one or more T's joined by `+`, a **T** is one
or more F's joined by `*`, and an **F** is a digit or `(` E `)`. `Expr` is the **syntax tree**
(`Lit(d)`, `Add(l, r)`, `Mul(l, r)`); `WF(e)` says each `Lit` holds one digit `0..9`.
`PrintE`/`PrintT`/`PrintF` print a tree at each level with the **fewest parentheses**: only
`PrintF` adds `(` `)`, around a sum or a product, so `(1+2)*3` and `1+(2+3)` keep theirs and
`1+2*3` has none. `ParseE`/`ParseT`/`ParseF` are the matching **recursive-descent** parsers: each
decides from the first character what to read, and calls the parser of the level below. The
**tail functions** `ETail(acc, s)` and `TTail(acc, s)` are the loops of `ParseE` and `ParseT`:
`acc` has been read, and while `s` starts with the operator they read one more operand and go on
with `Add(acc, t)` (or `Mul(acc, f)`), which is what makes the result group to the left.
**Mutually recursive** lemmas call each other. A **rank** is a number per constructor that orders
the levels, so that a call to another level on the same tree still counts as smaller.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H048` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of that path (for a `match`, at the case line) the verifier does not know the `ensures` | the hypothesis call (R4), a regrouping (R1), or the empty-rest equation (R2); Dafny does not say which is missing |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires` at that call | supply the fact; for `!("*" <= t)`, name `t`'s first character (R6) |
| cannot prove termination; try supplying a decreases clause | a call on the same value (not a part of it) under the default measure | `decreases e, Rank(e)` like the function the lemma follows (R3) |
| decreases clause might not decrease | a call into a group member whose measure is not below the caller's | give every member of the group its rank (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RoundTrip`

Statement: for every well-formed `e`, `ParseE(PrintE(e)) == Some((e, ""))`. The text, the
parsers and the printers are frozen. The three milestones state what each level's parser does
on its printed text **followed by any rest**; they call each other, and RoundTrip is one call of
`ParsePrintE` at the empty rest plus R2's equation `PrintE(e) + "" == PrintE(e)` (W1).

### Regrouping and the empty rest (all milestones, RoundTrip)

**R1 · `assert u == v;` between two groupings of one string** changes the **context**: a fact
about `F(v)` then applies to `F(u)`. A printer that builds from the left gives
`(Dots(n - 1) + ".") + rest`; the fact you have is about `Dots(n - 1)` followed by something,
`Dots(n - 1) + ("." + rest)`. The verifier proves such an equation element by element, but only
when it is asked for. The same goes for a slice of a left-grouped concatenation:
`("." + x + rest)[1..]` is `x + rest` only once that is written down. Placeholders: `Dots(n)` (`n`
dots, built from the left: `Dots(n - 1) + "."`); `Tally(k, s)`, a scanning loop written as a tail
function: `k` dots were counted already, and while `s` starts with `.` it counts one more and goes
on with `s[1..]`; when `s` does not start with `.` it returns `(k, s)`, the count and the text it
did not consume; `x rest: string`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Dots(n) + rest\| == \|Dots(n - 1) + ("." + rest)\|;` | ✓ known |
| probe `assert Dots(n) + rest == Dots(n - 1) + "." + rest;` | ✓ known |
| off R1 `assert Dots(n) + rest == Dots(n - 1) + ("." + rest);` | ✗ postcondition `ensures Tally(0, Dots(n) + rest) == Tally(0, Dots(n - 1) + ("." + rest))` |
| probe `assert "." <= "." + x + rest;` | ✓ known |
| off R1 `assert ("." + x + rest)[1..] == x + rest;` | ✗ postcondition `ensures Tally(k, "." + x + rest) == Tally(k + 1, x + rest)` |

The second probe passes: the left grouping is just the unfolded definition. The right grouping
is the one that needs the step. In the exercise: `PrintT(e) + rest` is
`PrintT(l) + "*" + PrintF(r) + rest`, grouped from the left, and the hypothesis on `l` is about
`PrintT(l) + tail`; then `tail[1..]`, the part `TTail` reads after `'*'`, must become
`PrintF(r) + rest`; and in `ParsePrintF`, `(PrintF(e) + rest)[1..]` must become
`PrintE(e) + (")" + rest)`.

**R2 · `assert s + "" == s;`** changes the **context**. A lemma about "s followed by any rest",
used at the empty rest, speaks of `s + ""`, and the verifier does not rewrite that to `s` by
itself, even though it knows the lengths agree. Placeholders: `s: string`, `Tally` of R1.

| Experiment | Verifier |
|---|---|
| probe `assert \|s + ""\| == \|s\|;` | ✓ known |
| off R2 `assert s + "" == s;` | ✗ postcondition `ensures Tally(0, s) == (3, "")` |

### Lemmas that call each other on the same tree (step 2 of the SKELETON)

**R3 · `decreases r, Rank(r)` on mutually recursive lemmas** changes the **goal list**. A lemma that
follows a function's recursion makes the same calls, so it needs the same measure: the tree, then
the rank. A call on a part of the tree lowers the first component, whatever the ranks are; a call
on the tree itself must lower the rank. With no `decreases`, the measure is the parameters, and
a call on the same tree does not lower it. With one of the pair missing, its partner's call into
it fails instead. The message depends on the **caller**: a call made by a lemma with no
`decreases` clause gives "cannot prove termination; try supplying a decreases clause", a call made
by a lemma that has one gives "decreases clause might not decrease". Placeholders: `Rope` (`Chr(c)`
leaves, `Cat(a, b)` nodes), the printers `Outer` and `Inner` with ranks `RankO`/`RankI`, `Chrs(r)`
(the number of leaves).

| Experiment | Verifier |
|---|---|
| off R3 `decreases r, RankO(r)` | ✗ termination `R3_outer(r);` |
| off R3 `decreases r, RankI(r)` | ✗ termination `R3_inner(r);` |

The message is "decreases clause might not decrease" (the caller has its clause). Without both
clauses the message at each call on the same tree is "cannot prove termination; try supplying a
decreases clause". In the exercise the printers already carry `decreases e, RankE(e)` and so on:
copy them onto the milestone that follows each printer. There a milestone without its clause gets
both messages: "cannot prove termination" at its own call on the same `e` (its default measure is
its parameters `e, rest`), and "decreases clause might not decrease" at the call into it from the
milestone one level up.

### The generalised hypothesis (`ParsePrintT`, `ParsePrintE`)

**R4 · a conclusion that ends in the tail function** changes the **goal**. `Tally(k, s)` (R1) is a
loop written as a tail function: `k` dots were counted already, and while `s` starts with `.` it
counts one more. "After `Dots(n)`, `Tally` goes on as if the `n` dots had just been counted" is
`Tally(k, Dots(n) + rest) == Tally(k + n, rest)`. The plain answer `(k + n, rest)` is false
whenever `rest` starts with `.`, since `Tally` then counts on. And the induction needs the
hypothesis at the rest `"." + rest`, which does start with `.`: only the tail form survives that.
The step is the hypothesis; the line before it is R1, and the base case is R2's kind of
equation (`"" + rest`). Placeholders: `k n: nat`, `rest: string`.

| Experiment | Verifier |
|---|---|
| probe `ensures Tally(k, Dots(n) + rest) == (k + n, rest)` | ✗ postcondition `ensures Tally(k, Dots(n) + rest) == (k + n, rest)` |
| off R4 `R4_tally(k, n - 1, "." + rest);` | ✗ postcondition `ensures Tally(k, Dots(n) + rest) == Tally(k + n, rest)` |

In the exercise: `ParsePrintT(e, rest)` ends in `TTail(e, rest)`, "go on as if `e` had just been
read". In the `Mul(l, r)` case its hypothesis on `l` is at the tail `"*" + PrintF(r) + rest`,
which starts with `'*'`, and `TTail(l, tail)` then reads `r` itself and steps to
`TTail(Mul(l, r), rest)`. The plain statement `Some((e, rest))` fails at the case for everything
else (the last of the SKELETON's checkpoints).

### Stopping the tail (`ParsePrintE`, `ParsePrintF`)

**R5 · `requires !("." <= rest)`** changes the **context**: the tail function stops at once on
`rest`, so R4's tail form becomes the plain answer. In exchange, every caller must show that its
rest does not start with `.`. Placeholders: as in R4.

| Experiment | Verifier |
|---|---|
| off R5 `requires !("." <= rest)` | ✗ postcondition `ensures Tally(k, Dots(n) + rest) == (k + n, rest)` |
| probe `assert Tally(k + n, rest) == (k + n, rest);` | ✓ known |

In the exercise: `ParsePrintE` requires `!("*" <= rest)`, so that `TTail(r, rest)` (and
`TTail(e, rest)`) stops and the `+` level can go on. Its callers pass `")" + rest` (from
`ParsePrintF`) and the tail `"+" + PrintT(r) + rest` (from itself), and the empty rest from
RoundTrip, which needs no step.

**R6 · `assert ("," + x)[0] == ',';`** changes the **context**: the first character of a
concatenation becomes a known term, and with it the verifier sees that `"," + x` does not start
with `.`. Without it, R5's `requires` is not known at the call. Placeholders: `n: nat`,
`x: string`.

| Experiment | Verifier |
|---|---|
| probe `assert !("." <= "," + x);` | ✗ unknown |
| off R6 `assert ("," + x)[0] == ',';` | ✗ precondition `R5_stop(0, n, "," + x);` |

The message is "a precondition for this call could not be proved", related location the
`requires`. In the exercise: `assert (")" + rest)[0] == ')';` before `ParsePrintF`'s call, and
the same for the tail before `ParsePrintE`'s call on `l`.

### Worked combination

**W1 · R5 + R2:** the whole string is `n` dots: use R5 at the empty rest (the empty string does
not start with `.`, with no step), then R2's equation turns `Dots(n) + ""` into `Dots(n)`.

| Experiment | Verifier |
|---|---|
| off W1 `R5_stop(0, n, "");` | ✗ postcondition `ensures Tally(0, Dots(n)) == (n, "")` |
| probe `assert Tally(0, Dots(n) + "") == (n, "");` | ✓ known |
| off W1 `assert Dots(n) + "" == Dots(n);` | ✗ postcondition `ensures Tally(0, Dots(n)) == (n, "")` |

RoundTrip is W1 with `ParsePrintE` for `R5_stop`. The milestones are R3–R6 on three levels: each
case regroups (R1), calls the milestone of the left operand at the tail (R4), names a first
character where `ParsePrintE` is called (R6), and lets the tail function do the last step.

## Traps

- **The plain statement is false.** `ParseT(PrintT(e) + rest) == Some((e, rest))` fails when
  `rest` starts with `'*'`: `ParseT` reads on. It also cannot be proved by induction, because the
  hypothesis on `l` is needed at a rest that starts with `'*'`. State the milestone with the tail
  function (R4), and stop the tail only where the rest allows it (R5).
- **`{:induction false}` on the milestones.** Without it, Dafny's automatic induction adds the
  calls on `l` by itself (measured: the solution still verifies with those calls deleted). The
  calls on `r` and on the same `e` go to other lemmas, which automatic induction never adds. The
  attribute covers one lemma, not the file: hence the review rule in the GOAL.
- **Every milestone needs a `decreases` clause** with its printer's rank. With none, "cannot
  prove termination; try supplying a decreases clause" at each call on the same `e`. With one
  missing, two messages: "cannot prove termination" at that milestone's own call on the same `e`,
  and "decreases clause might not decrease" at the call into it from the level above (measured:
  without `ParsePrintF`'s clause, the first at its `ParsePrintE(e, ")" + rest);`, the second at
  `ParsePrintT`'s `ParsePrintF(e, rest);`). The second error sits in a lemma that has its
  clause: look for the missing one in the lemma being called.
- **Dafny does not say which step is missing.** A missing regrouping or call gives the same
  "a postcondition could not be proved on this return path" at the case line. Probe after each
  call: assert what the parser returns on the text so far, and see where it stops being known.
- **`case _ =>` is every other constructor.** In `ParsePrintT` it covers `Lit` and `Add`; both are
  printed by `PrintF`, so one call of `ParsePrintF` covers them.
- **A prefix test on a concatenation needs its first character.** `!("*" <= ")" + rest)` is not
  known until `(")" + rest)[0]` appears (R6): "a precondition for this call could not be proved".
- **`s + ""` is not `s` to the verifier** until an equation says so (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| move a fact about `x + (y + z)` to `(x + y) + z` | `assert x + y + z == x + (y + z);` | R1 |
| what is left after the first character of a left-grouped text | `assert ("." + x + rest)[1..] == x + rest;` | R1 |
| use a rest-lemma at the empty rest | `assert s + "" == s;` | R2, W1 |
| lemmas that call each other on the same tree | `decreases e, RankE(e)` (the measure of the function it follows) | R3 |
| induction hypothesis | `L(l, <what follows l in the text>);` | R4 |
| a statement that survives such a hypothesis | `P(Print(e) + rest) == Tail(e, rest)` | R4 |
| make the tail function stop | `requires !("*" <= rest)` | R5 |
| meet `!("*" <= c + t)` at a call | `assert (c + t)[0] == …;` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy outside a problem folder: `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
