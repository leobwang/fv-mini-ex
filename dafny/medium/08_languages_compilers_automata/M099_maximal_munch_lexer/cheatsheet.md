# M099 · Maximal-munch lexer: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there
(R1's steps are the `ensures` of the guide function `Pos`, used by `R1_Before` and `R1_All`).
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, datatypes and
`match`, sequences, slices `s[..k]` / `s[k..]` and concatenation, recursive functions. From M091:
structural induction with `{:induction false}`. **New here:** a recursive helper function whose
`ensures` carry the facts its callers need (bound, run, maximality), a lookahead guard that
chooses between a short and a long token, and an induction on a string that follows a function's
own branches, recursing on suffixes of different lengths.

**Words.** A **lexer** (tokenizer) cuts a string into **tokens**, the words of a language: here
numbers, identifiers, space runs and the operators `<`, `<=`, `=`, `==`. **Maximal munch** (the
longest-match rule) says each token is as long as possible: `ab` is one identifier, not `a`, `b`;
`<=` is one operator, not `<`, `=`. A **run** is a maximal block of characters of one class
(digits, letters a-z, spaces). A **lookahead** is reading the character after the current one to
decide which token to take. `Flatten` glues the token texts back together; `Flatten(Lex(s)) == s`
says the lexer loses and invents nothing. **The modeling rules:** strings are Dafny `string`s
(sequences of `char`), nothing can fail at run time, and inputs with other characters are ruled
out by `Lex`'s `requires` instead of being reported as errors.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M099` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (an `if` branch of the lemma, or the body's opening brace) the context does not imply that `ensures` | the missing recursive call in that branch, or the missing `ensures` on the helper function |
| index out of range | `s[1]` (or `w[i]`) where the index is not known to be below the length | a guard first: `\|s\| > 1 && s[1] == '='` |
| upper bound below lower bound or above length of sequence; lower bound out of range | a slice `s[..n]` / `s[n..]` with `n <= \|s\|` not known | the bound `ensures Span(s, k) <= \|s\|` on the helper |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |
| cannot prove termination; try supplying a decreases clause | a recursive call on an argument that is not known to be smaller | here it does not appear: `s[n..]` with `n >= 1` known counts as smaller |
| Verification out of resource (LexCorrect) | the verifier gave up within the resource limit: a cost, not a missing fact | measured here only for the run branch with `var k` but no `var n` (call `LexCorrect(s[Span(s, k)..])`): add `var n := Span(s, k);` and call `LexCorrect(s[n..])` |

---

## Part 1 · `Lex`

Statement: write the body of `Lex(s)`. `LexCorrect` (Part 2) says what it must do: the tokens glue
back to `s` (`Flatten`), every token is `ValidTok` (a non-empty run of one class for `KNum`,
`KIdent`, `KSpace`; exactly its operator for `KLt`, `KLe`, `KAssign`, `KEq`), and every adjacent
pair obeys `Munch`. `Munch` is what makes the answer unique: a lexer that cuts every character into
its own token fails it on `"ab"`, and one that never looks ahead fails it on `"<="`. The clean
way: a chain of cases on `s[0]`; runs measured by a helper function with three `ensures` (R1);
operators chosen by a lookahead (R2); then `Lex` on the rest.

### The longest run

**R1 · a recursive function's `ensures`** changes the **context** at every use. Callers know the
`ensures` at any argument, while the body unfolds only about two levels by itself on a symbolic
argument (on a literal it unfolds further: the probes). `Pos(w)` is the length of the longest
prefix of `w` whose elements are all `> 0`, the guide's version of the exercise's run length.
Its three `ensures` are the three facts a lexer needs: the **bound** (`Pos(w) <= |w|`, so the
slices `w[..Pos(w)]` and `w[Pos(w)..]` are legal), the **run** (every element before `Pos(w)` is
`> 0`, which gives `ValidTok`), and **maximality** (the element at `Pos(w)`, if any, is not `> 0`,
which gives `Munch`). The body proves them by an induction Dafny does by itself for functions: at
the recursive call the `ensures` is already known. The two uses carry `{:induction false}` so
that only the `ensures` can help them. Placeholders: `w: seq<int>`, the class "`> 0`".

| Experiment | Verifier |
|---|---|
| off R1 `ensures Pos(w) <= \|w\|` | ✗ index `ensures forall i :: 0 <= i < Pos(w) ==> w[i] > 0` · ✗ postcondition `ensures forall i :: 0 <= i < Pos(w) ==> w[i] > 0` · ✗ postcondition `ensures Pos(w) == \|w\|` |
| off R1 `ensures forall i :: 0 <= i < Pos(w) ==> w[i] > 0` | ✗ postcondition `ensures Pos(w) <= j` |
| off R1 `ensures Pos(w) < \|w\| ==> w[Pos(w)] <= 0` | ✗ postcondition `ensures Pos(w) == \|w\|` |
| probe `assert Pos([1, 2, 0]) == 2;` | ✓ known |
| probe `assert Pos([1, 2, 3, 4, 0]) == 4;` | ✓ known |

The first row shows that the bound is needed even inside `Pos`: the run `ensures` reads `w[i]` for
`i < Pos(w)`, which is in range only if `Pos(w) <= |w|` is known. The exercise's `Span(s, k)` is
`Pos` with the class `InClass(k, ·)` in place of `> 0`.

### Choosing the longer operator

**R2 · a lookahead guard `|w| > 1 && w[1] == 7`** changes the **context** of both branches. In the
then-branch the verifier knows `|w| > 1` and `w[1] == 7`: the two-element token is there. In the
else-branch it knows the negation, `|w| <= 1 || w[1] != 7`, so the rest `w[1..]` is empty or does
not start with `7`. That is the longest-match rule in one line: take the short token only when the
long one is not there; then the next token cannot complete it. The guard comes first, because
`&&` checks `w[1]` only once `|w| > 1` is known. Placeholders: `w` with `w[0] == 7`; the long
token is `7, 7`.

| Experiment | Verifier |
|---|---|
| probe `assert w[..2] == [7, 7];` | ✓ known |
| probe `assert \|w[1..]\| > 0 ==> w[1..][0] != 7;` | ✓ known |
| probe `assert w[1] != 7;` | ✗ assertion `assert w[1] != 7;` · ✗ index `assert w[1] != 7;` |
| probe `var bad := w[1] == 7;` | ✗ index `var bad := w[1] == 7;` |

The second probe is the fact `Munch` needs after `<` and `=`. The third fails in the else-branch:
there `w[1]` may not exist. The last probe, after the `if`, is the unguarded lookahead.

## Part 2 · `LexCorrect`

Statement: `Flatten(Lex(s)) == s`, every token `ValidTok`, every adjacent pair `Munch`, for every
`Lexable` string `s`. The lemma carries `{:induction false}`: once `Lex` is right, Dafny's
automatic induction would prove it with an empty body, and the exercise is to write that
induction yourself.

### Induction that follows the function

**R3 · the same `if`/`else` chain as the function, plus a call on the same suffix** (in a lemma
marked `{:induction false}`) changes the **context**: the call is the induction hypothesis for the
suffix the function recursed on. In each branch the verifier knows the branch condition, so the
function unfolds one level there by itself (the first probe). The suffix is a slice `w[k..]` with
`k >= 1` known, so the call needs no `decreases`. Calling on the wrong suffix (`w[1..]` where the
function took two elements) gives no hypothesis about the right one. Placeholders: `Hop(w)`, where a
`0` drops itself and the element after it and any other element is kept; `R3_HopShort(w)`:
`|Hop(w)| <= |w|`.

| Experiment | Verifier |
|---|---|
| probe `assert Hop(w) == Hop(w[2..]);` | ✓ known |
| probe `assert \|Hop(w[2..])\| <= \|w\| - 2;` | ✗ unknown |
| off R3 `R3_HopShort(w[2..]);` | ✗ postcondition `ensures \|Hop(w)\| <= \|w\|` |
| off R3 `R3_HopShort(w[1..]);` | ✗ postcondition `ensures \|Hop(w)\| <= \|w\|` |

The second probe sits before the call: the fact about the suffix is not known until the call.
Each error is reported at the branch whose call is missing.

## Worked combinations

**W1 · R1 + R3:** cut a `seq<int>` into pieces, `Zs(part)` (a maximal run of `0`s) or `One(v)` (one
non-zero element). `Split` uses `ZRun`, which is R1's `Pos` for the class "`== 0`". `W1_SplitOk`
proves the three properties of the exercise for this smaller language: the pieces glue back
(`Expand`), every piece is `Good`, and no two runs are adjacent. The lemma follows `Split`'s
branches (R3) with one call each. Everything else is automatic: `Split(w)` unfolds in the
branch, `Expand` unfolds on `[p] + rest`, and the first piece of the rest starts with
`w[ZRun(w)]`, which is not `0` by maximality (the probe).

| Experiment | Verifier |
|---|---|
| off W1 `W1_SplitOk(w[ZRun(w)..]);` | ✗ postcondition `ensures Expand(Split(w)) == w` · ✗ postcondition `ensures forall i :: 0 <= i < \|Split(w)\| ==> Good(Split(w)[i])` · ✗ postcondition `ensures forall i :: 0 <= i < \|Split(w)\| - 1 ==> !(Split(w)[i].Zs? && Split(w)[i + 1].Zs?)` |
| probe `assert \|Split(w[ZRun(w)..])\| > 0 ==> !Split(w[ZRun(w)..])[0].Zs?;` | ✓ known |
| off W1 `W1_SplitOk(w[1..]);` | ✗ postcondition `ensures Expand(Split(w)) == w` · ✗ postcondition `ensures forall i :: 0 <= i < \|Split(w)\| ==> Good(Split(w)[i])` · ✗ postcondition `ensures forall i :: 0 <= i < \|Split(w)\| - 1 ==> !(Split(w)[i].Zs? && Split(w)[i + 1].Zs?)` |

**W2 · R2 + R3:** pair up `7`s. Two `7`s in a row become one `Dbl`; any other element, and a `7`
with no `7` after it, becomes `Sgl(v)`. `W2_PairOk` proves the tokens glue back (`Unpair`) and
that after `Sgl(7)` the next token never starts with `7` (`First`): the guide's `Munch` for one
operator. `Pair` looks ahead (R2), and the lemma follows `Pair`'s branches with one call each
(R3), including the guard in its own `if`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_PairOk(w[2..]);` | ✗ postcondition `ensures Unpair(Pair(w)) == w` · ✗ postcondition `ensures forall i :: 0 <= i < \|Pair(w)\| - 1 ==> Pair(w)[i] == Sgl(7) ==> First(Pair(w)[i + 1]) != 7` |
| off W2 `W2_PairOk(w[1..]);` | ✗ postcondition `ensures Unpair(Pair(w)) == w` · ✗ postcondition `ensures forall i :: 0 <= i < \|Pair(w)\| - 1 ==> Pair(w)[i] == Sgl(7) ==> First(Pair(w)[i + 1]) != 7` |

The exercise is W1 and W2 together, scaled up: three run classes instead of one (pick the kind
from `s[0]`, then one `Span` with that kind), and two operators with a lookahead each instead of
one. The lemma has one branch per branch of `Lex`, five recursive calls in all.

## Traps

- **`{:induction false}` on `LexCorrect`.** Without it, Dafny's automatic induction proves the
  lemma with an empty body once `Lex` is right (measured). With it, an empty body gives three
  postcondition errors at the opening brace, one per `ensures`. The attribute covers only the
  lemma it is on: a helper lemma with the same `ensures` and no attribute is proved by automatic
  induction again, and calling it skips the exercise. Write no lemma of your own; helper
  *functions* such as `Span` are fine.
- **All three `ensures` on the run helper.** Dafny unfolds a recursive function only about two
  levels on a symbolic string, so `Lex` and `LexCorrect` know about `Span(s, k)` only what its
  `ensures` say. Without maximality, `Munch` fails at `LexCorrect`'s run branch; without the run,
  `ValidTok` fails there. Without the bound, four errors: "upper bound below lower bound or above
  length of sequence" at `s[..n]` in `Lex`, "lower bound out of range" at `s[n..]` in
  `LexCorrect`, and two inside `Span` itself, "index out of range" at `s[i]` in the run `ensures`
  and a postcondition error for that `ensures` in `Span`'s body (R1's first row, for `Pos`).
  `s[n..]` in `Lex` is not reported: the failed check on `s[..n]` is assumed afterwards.
- **Look ahead with a guard.** `if s[1] == '='` without `|s| > 1 &&` in front is "index out of
  range" in `Lex`: the input may end right after `<`.
- **Without the lookahead the spec rejects the lexer.** Taking `<` alone every time gives
  `"<="` as `<`, `=`, and `Munch` fails at the lemma's `'<'` branch. The spec has no example
  inputs: maximal munch is entirely in `Munch`.
- **Out of resource is a cost, not a missing fact.** One spelling of the run branch's call fails:
  with `var k := …;` but no `var n`, calling `LexCorrect(s[Span(s, k)..])` needs about 12.9M
  resource units and fails with "Verification out of resource (LexCorrect)" at the learner limit
  of 10M. Other spellings of the same call verify (measured): `var n := Span(s, k);` then
  `LexCorrect(s[n..])` (the solution) 2.2M; that `var n` with `LexCorrect(s[Span(s, k)..])` 1.4M;
  no lets at all, the kind written inline, 2.2M. This is solver brittleness, not a rule about
  lets: if you hit it, respell the call (the solution's form is a safe one) rather than add facts.
- **Call on the suffix `Lex` recursed on.** In the `'<'` branch, `LexCorrect(s[1..])` where `Lex`
  took `"<="` gives no fact about `Lex(s[2..])`: three postcondition errors at that branch.
- **The calls are the whole proof; extra asserts can hurt.** After `LexCorrect(s[n..]);` in the run
  branch, `assert |Lex(s[n..])| > 0 ==> Lex(s[n..])[0].text[0] == s[n];` verifies, and so does
  `assert Lex(s) == [Tok(k, s[..n])] + Lex(s[n..]);`, each on its own. With both, the `ValidTok`
  `ensures` fails at that branch, even at ten times the resource limit. Delete probes once they
  have answered.
- **A failed `ensures` is assumed afterwards.** Without the call in the run branch only two errors
  appear (`Flatten` and `ValidTok`); the `Munch` one is hidden behind them. Fix the first error
  first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| length of the longest run of a class | `if \|s\| > 0 && InClass(k, s[0]) then 1 + Span(s[1..], k) else 0` | R1 |
| the facts callers need about it | `ensures Span(s, k) <= \|s\|`, the run, and `ensures Span(s, k) < \|s\| ==> !InClass(k, s[Span(s, k)])` | R1 |
| take the longer operator | `if \|s\| > 1 && s[1] == '=' then … Lex(s[2..]) else … Lex(s[1..])` | R2 |
| what the short branch knows | `\|s\| <= 1 \|\| s[1] != '='`: the rest does not start with `=` | R2 |
| one token, then the rest | `[Tok(k, s[..n])] + Lex(s[n..])` (no `decreases`: `n >= 1` is known) | R1 |
| induction over a recursive function | the same `if`/`else` chain, one call per recursive branch on the same suffix | R3 |
| out of resource on the run branch's call | `var n := Span(s, k);` then `LexCorrect(s[n..])` (the measured failure: `var k` alone, `s[Span(s, k)..]`) | R3 |
| `Flatten([t] + rest)`, the first token of the rest | nothing: both are automatic in the branch (`Lex` unfolds once on the rest too) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
