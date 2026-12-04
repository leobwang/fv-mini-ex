# M080 · Lexicographic order on strings: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences and slices `s[..k]`, `s[k..]`. A `string` is a `seq<char>`, so everything about sequences
applies. **New here:** unfolding a recursive ghost predicate on strings, induction on several
strings at once with `{:induction false}`, a loop over a common prefix, and an invariant that
carries a question about the whole string over to the suffix not yet passed.

**Words.** `x < y` on two `char`s compares their character codes (`'A' < 'a'`, `'Z' < 'a'`). The
exercise's `Lt(s, t)` is the strict **lexicographic** (dictionary) order: `""` is below every
non-empty string and nothing is below `""` (`Lt(s, "")` is false); otherwise the first characters
decide, and when they are equal the rest does. So `Lt("ab", "b")`, `Lt("a", "ab")`, and not
`Lt("ab", "ab")`. A **common prefix** of `s` and `t` is a
length `i` with `s[..i] == t[..i]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M080` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and maybe a line of the predicate's body) | what the verifier knows at the end does not imply that `ensures`; the related body line is the part of the unfolded predicate it could not show | the induction hypothesis (a recursive call, R2), or a missing invariant (R3–R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a lemma call, the verifier does not know the callee's `requires` at those arguments | call only in the case where they hold: put the call under the right `if` |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` | test the bound first in an `&&` guard, or add a bound invariant (R3) |
| upper bound below lower bound or above length of sequence / lower bound out of range | a slice `s[..i]` or `s[i..]` with `i` not known to be in `0 .. \|s\|` | the bound invariant `i <= \|s\|` (R3) |

---

## Part 1 · `Trans`

Statement: if `Lt(a, b)` and `Lt(b, c)` then `Lt(a, c)`. The lemma carries `{:induction false}`:
Dafny's automatic induction would prove it with an empty body, so the induction hypothesis must be
a call you write. The attribute acts on `Trans` only, so the card's review rule extends it to every
lemma you add (see Traps).

### Unfolding the predicate

**R1 · a recursive predicate's body** changes the **context**: wherever `Dom(s, t)` appears, the
verifier may replace it by its body, one level (sometimes two) deep. So every case that the first
characters decide is known with no help. A fact that needs the body unfolded all the way down, for
every length, is not known: it needs an induction (R2). Placeholders: `s t: string`, both non-empty;
`Dom(s, t)` is "same length and `s[k] >= t[k]` at every position".

| Experiment | Verifier |
|---|---|
| probe `assert s[0] < t[0] ==> !Dom(s, t);` | ✓ known |
| probe `assert \|s\| == \|t\| && s[0] >= t[0] ==> (Dom(s, t) <==> Dom(s[1..], t[1..]));` | ✓ known |
| probe `assert Dom(s, s);` | ✗ unknown |

In `Trans`, every case where `a`, `b`, `c` do not all start with the same character (or `a` is
empty) is decided by the first characters, so R1 settles it.

### The induction hypothesis

**R2 · `{:induction false}` and the call `L(s[1..]);`** change the **context**. The call adds the
lemma's own `ensures` at `s[1..]` (the induction hypothesis). `s[1..]` is shorter than `s`, so the
recursion terminates. `{:induction false}` stops Dafny from adding such calls by itself: without it
the step below could be deleted and the lemma would still verify. The `if |s| > 0` keeps the call
where `s[1..]` exists. Placeholders: `s: string`, the lemma `R2_refl` (`Dom(s, s)`).

| Experiment | Verifier |
|---|---|
| probe `assert Dom(s[1..], s[1..]);` | ✗ unknown |
| off R2 `R2_refl(s[1..]);` | ✗ postcondition `ensures Dom(s, s)` |

### Worked combination

**W1 · R1 + R2 on three strings:** `Pre` (is a prefix of) is transitive. The induction walks
through `a`, `b` and `c` together, one character per step. The first characters are R1's business;
the tails need the induction hypothesis on `a[1..]`, `b[1..]`, `c[1..]`. Its `requires` hold there,
because `Pre(a, b)` unfolds to `Pre(a[1..], b[1..])`.

| Experiment | Verifier |
|---|---|
| probe `assert a[0] == c[0];` | ✓ known |
| probe `assert Pre(a[1..], b[1..]) && Pre(b[1..], c[1..]);` | ✓ known |
| probe `assert Pre(a[1..], c[1..]);` | ✗ unknown |
| off W1 `W1_trans(a[1..], b[1..], c[1..]);` | ✗ postcondition `ensures Pre(a, c)` |

`Pre` recurses in one case only, so W1's `if` is just `|a| > 0`. `Lt` recurses only when the first
characters are equal, so `Trans` calls itself only when `a[0] == b[0] == c[0]`; anywhere else the
call's `requires` fails.

---

## Part 2 · `Compare`

Statement: return `r` negative, zero or positive as `s` is below, equal to or above `t`. `Lt` is
ghost, so the code compares characters: one loop over the common prefix, then a case split. The
invariants carry the question "how do `s` and `t` compare?" over to the suffixes not yet passed.

### The loop and its bound

**R3 · `invariant i <= |s|`** changes the **goal list**: one more fact to keep, and then known after
the loop. A guard `i < |s| && s[i] == ' '` stops when `i` reaches `|s|` or at the first non-space;
`&&` is checked left to right, so `s[i]` is read only when `i < |s|`. After the loop the verifier
knows the invariants and the negated guard, and nothing else. Placeholders: `s: string`, the index
`i: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant i <= \|s\|` | ✗ postcondition `ensures i <= \|s\|` |
| probe `assert i == \|s\| \|\| s[i] != ' ';` | ✓ known |
| probe `var c := s[i];` | ✗ index `var c := s[i];` |

The second probe is why the code after the loop must test `i == |s|` before it reads `s[i]`.

### The common prefix

**R4 · `invariant s[..n] == t[..n]`** changes the **goal list**: it holds at `n = 0` (two empty
slices), and a pass that steps only past equal characters keeps it. After the loop, with
`n == |s| == |t|`, the verifier turns it into `s == t` by itself. Placeholders: `s t: string`, the
index `n: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant s[..n] == t[..n]` | ✗ postcondition `ensures n <= \|s\| && n <= \|t\| && s[..n] == t[..n]` |
| probe `assert n == \|s\| && n == \|t\| ==> s == t;` | ✓ known |
| probe `assert n < \|s\| && n < \|t\| ==> s[n] != t[n];` | ✓ known |

### The whole string answers as the suffix does

**R5 · `invariant P(s) <==> P(s[i..])`** changes the **goal list**. It says: the question about the
whole string has the same answer as the question about the part not yet passed. It holds at
`i = 0` (`s[0..]` is `s`). One pass keeps it when `P` unfolds one level at `s[i..]` and the
character passed is one that `P` skips over (R1). After the loop, one more unfolding at `s[i..]`
answers the question. Placeholders: `s: string`, `Num(s)` ("after leading spaces, a digit").

| Experiment | Verifier |
|---|---|
| off R5 `invariant Num(s) <==> Num(s[i..])` | ✗ postcondition `ensures b <==> Num(s)` |
| probe `assert Num(s[i..]) <==> Num(s[i + 1..]);` | ✓ known |

`Lt` takes two strings, so the exercise's version is about the suffixes of both, and it is needed
once per direction: `Lt(s, t)` and `Lt(t, s)` are two different questions.

### Worked combination

**W2 · R3 + R4 + R5 on two strings:** decide `Pre(p, s)` with one loop over the common prefix. The
bound (R3) keeps the slices well-formed, the common prefix (R4) gives `s[..|p|] == p`, and "the
whole pair answers as the suffixes do" (R5) gives `Pre(p, s)`. After the loop, `i == |p|` means `p`
was passed completely; otherwise `s` is used up or the suffixes from `i` start with different
characters, and `Pre` unfolds to false there.

| Experiment | Verifier |
|---|---|
| off W2 `invariant p[..i] == s[..i]` | ✗ postcondition `ensures b ==> \|p\| <= \|s\| && s[..\|p\|] == p` |
| off W2 `invariant Pre(p, s) <==> Pre(p[i..], s[i..])` | ✗ postcondition `ensures b <==> Pre(p, s)` |

`Compare` is W2 with two predicate questions instead of one, and an if-chain of five cases after
the loop instead of one comparison.

## Traps

- **`{:induction false}` on `Trans`.** Without it, Dafny's automatic induction proves `Trans` with an
  empty body. With it, an empty body fails with "a postcondition could not be proved", and the
  recursive call is required. The guide's induction lemmas carry it too: without it, deleting
  their step would change nothing.
- **The attribute covers one lemma, not the file.** A helper lemma with `Trans`'s statement and an
  empty body, called as `Trans`'s whole proof, verifies under `./check`: automatic induction is on
  for the helper. So does a helper marked `{:induction a, b, c}`. That is why the card's review
  rule asks for `{:induction false}` on every lemma you add (with it, the empty helper fails with
  "a postcondition could not be proved") and forbids any other `{:induction …}` attribute.
- **Call `Trans` on the tails only when all three first characters are equal.** Under `if |a| > 0`
  alone, the call's `requires` fails four times ("a precondition for this call could not be
  proved"): when the first characters differ, `Lt(a, b)` says nothing about the tails. With no `if`
  at all, `a[1..]` is also out of range when `a` is empty.
- **`Lt` is ghost.** `r := if Lt(s, t) then -1 else 1;` is rejected before verification ("a call
  to a ghost predicate is allowed only in specification contexts"). Compare characters in code;
  `Lt` belongs in the invariants.
- **Both directions.** `Lt(t, s)` is not `!Lt(s, t)` (equal strings are in neither), and the
  verifier treats it as a separate predicate call: it needs its own invariant. Without it, the
  `ensures r > 0 <==> Lt(t, s)` fails.
- **Bounds first in the guard.** `while s[i] == t[i] && i < |s| && i < |t|` reads `s[i]` before
  testing `i`: four "index out of range" errors on the guard. After the loop, test `i == |s|` and
  `i == |t|` before reading `s[i]` and `t[i]` (R3's second probe).
- **A recursive comparison is a different exercise.** A compiled function `Cmp` that compares
  the first characters and recurses on the tails, plus a lemma `Cmp(s, t) < 0 <==> Lt(s, t)` (and
  the other two cases), also meets the spec. Without `{:induction false}`, automatic induction
  proves that lemma with an empty body, which the review rule forbids; with it, the lemma needs its
  own recursive call on the tails (`if |s| > 0 && |t| > 0 && s[0] == t[0]`). That version is a
  real proof, but of a recursion, not of the loop the card asks for: the invariants (R3–R5) are
  the point here.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see what a recursive predicate's first characters decide | `assert s[0] < t[0] ==> !P(s, t);` (unfolds by itself) | R1 |
| an induction hypothesis on the tail | `if \|s\| > 0 { L(s[1..]); }` inside lemma `L` | R2 |
| make the recursive call required | `lemma {:induction false} L(…)` | R2 |
| induction on three strings together | `L(a[1..], b[1..], c[1..]);` under the `if` where the predicate recursed | W1 |
| a loop over a prefix with a safe guard | `while i < \|s\| && s[i] == …` (bound test first) | R3 |
| keep slices `s[..i]`, `s[i..]` well-formed | `invariant i <= \|s\|` | R3 |
| "the part passed is common" | `invariant s[..i] == t[..i]` | R4 |
| ask the question about the rest instead of the whole | `invariant P(s, t) <==> P(s[i..], t[i..])` | R5 |
| a loop over the common prefix of two strings | `while i < \|s\| && i < \|t\| && s[i] == t[i]` + R3, R4, R5 | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
