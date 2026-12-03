# M016 · Count occurrences: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
arrays, sequences, slices `s[..k]` and `s[1..]`, and `+` on sequences. **New here:** unfolding a
front-recursive function on an append (extensionality), a helper lemma proved by induction, calling
a lemma, and rewriting a growing prefix as an append.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M016` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures`; in a lemma the return path is the branch (`if \|s\| > 0 {`) that lacks the fact | the missing step in that branch: an extensionality `assert` (R1, R4) or the recursive call (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the steps in the body that relate `a[..i + 1]` to `a[..i]`: R4, then a lemma call (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved | a lemma's `requires` is not known at its arguments | prove the `requires` before the call |

---

## Part 1 · `CountOccurrences`

Statement: return `c` equal to `Count(a[..], x)`, the number of positions of `a` holding `x`.
`Count` is defined from the FRONT: `Count(s, x)` looks at `s[0]` and recurses on `s[1..]`. A loop
from the left grows the scanned prefix at the BACK. The two meet in a helper lemma about
`Count(s + [y], x)`, for a sequence `s` and one element `y` appended at its end, that you state
and prove yourself. `Count` is a `ghost function`: it may appear in `ensures`, invariants, asserts
and lemmas, but the method's code cannot call it, so the loop computes `c` itself.

### Unfolding at the front of an append

**R1 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. `Sum(s + t)` (the guide's
front-recursive sum) unfolds to `(s + t)[0] + Sum((s + t)[1..])`, and the verifier knows
`(s + t)[0] == s[0]`. It does not see that "`s + t` without its first element" is the sequence
`s[1..] + t`. The assert makes it compare the two element by element (extensionality); afterwards
`Sum((s + t)[1..])` is `Sum(s[1..] + t)`. The exercise needs it with `t = [y]`. Placeholders:
`s t: seq<int>`, `|s| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + t)[0] == s[0];` | ✓ known |
| probe `assert Sum(s + t) == s[0] + Sum((s + t)[1..]);` | ✓ known |
| off R1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Sum(s + t) == s[0] + Sum(s[1..] + t)` |

The probes show the gap: the one-level unfolding is known, but it is about the term
`(s + t)[1..]`, which the verifier does not identify with `s[1..] + t` until the R1 step.

### A helper lemma by induction

**R2 · a lemma that calls itself on `s[1..]`** is a proof by induction on `s`. The call changes the
**context** of the case `|s| > 0`: the lemma's `ensures` at `s[1..]` (the induction hypothesis)
becomes known. Dafny tries such an induction by itself on simple lemmas, so in the exercise the
recursive call may be redundant; the guide lemma carries `{:induction false}`, which switches the
automatic induction off, so you see what the call does. Placeholders: `s: seq<int>` with all
elements `>= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Sum(s[1..]) >= 0;` | ✗ unknown |
| off R2 `R2_nonneg(s[1..]);` | ✗ postcondition `ensures Sum(s) >= 0` |

### Using the lemma

**R3 · a lemma call `L(e);`** changes the **context**: `L`'s `ensures`, with `e` put in for its
parameter, is known after the call, and `L`'s `requires` at `e` becomes a goal. A lemma proves
nothing at a use site until it is called there. Placeholders: `a: array<int>` with all elements
`>= 0`, the lemma `R2_nonneg`.

| Experiment | Verifier |
|---|---|
| probe `assert t >= 0;` | ✗ unknown |
| off R3 `R2_nonneg(a[..]);` | ✗ postcondition `ensures t >= 0` |

**R4 · `assert s[..i + 1] == s[..i] + [s[i]];`** changes the **context**. A lemma about `xs + [y]`
speaks about an append; a loop speaks about the prefix `s[..i + 1]`. They are the same sequence,
but the verifier sees that only after this extensionality step; then any fact about
`F(s[..i] + [s[i]])` is a fact about `F(s[..i + 1])`. Placeholders: `s: seq<int>`, `i: nat` with
`i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s[..i + 1]\| == \|s[..i] + [s[i]]\|;` | ✓ known |
| off R4 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ postcondition `ensures Sum(s[..i + 1]) == Sum(s[..i] + [s[i]])` |

The lengths agree, but equal lengths are not equal sequences: the step is what links them.

### Worked combinations

**W1 · R1 + R2:** `Sum(s + t) == Sum(s) + Sum(t)` by induction on `s`. Case `|s| == 0`: `s + t`
is `t` (one more extensionality step). Case `|s| > 0`: unfold at the front (R1), then the induction
hypothesis (R2).

| Experiment | Verifier |
|---|---|
| off W1 `assert s + t == t;` | ✗ postcondition `ensures Sum(s + t) == Sum(s) + Sum(t)` |
| off W1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Sum(s + t) == Sum(s) + Sum(t)` |
| off W1 `W1_append(s[1..], t);` | ✗ postcondition `ensures Sum(s + t) == Sum(s) + Sum(t)` |

All three report the same `ensures`; the related "return path" line tells which case is missing its
step (`if |s| == 0 {` or `} else {`).

**W2 · R3 + R4:** the total of an array with a running total `t`. Invariant: `t` is the `Sum` of
the scanned part. Body: the prefix grows by one element (R4), and W1 at that append (R3). After the
loop the scanned part `a[..a.Length]` must become `a[..]`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant t == Sum(a[..i])` | ✗ postcondition `ensures t == Sum(a[..])` |
| off W2 `assert a[..i + 1] == a[..i] + [a[i]];` | ✗ invariant maintained `invariant t == Sum(a[..i])` |
| off W2 `W1_append(a[..i], [a[i]]);` | ✗ invariant maintained `invariant t == Sum(a[..i])` |
| probe `assert Sum([a[i]]) == a[i];` | ✓ known |
| probe `assert t == Sum(a[..a.Length]);` | ✓ known |
| probe `assert t == Sum(a[..]);` | ✗ unknown |
| off W2 `assert a[..a.Length] == a[..];` | ✗ postcondition `ensures t == Sum(a[..])` |

The exercise is W2 with `Count` for `Sum`, and its own lemma about `s + [y]` (proved like W1) in
place of `W1_append`.

## Traps

- **Front recursion, back growth.** `Count` peels off `s[0]`; a loop that scans from the left adds
  `a[i]` at the end. For such a loop the verifier will not bridge the two by unfolding; you need the
  helper lemma about `Count(s + [y], x)`. (A loop that scans from the right, with invariant
  `c == Count(a[i..], x)`, grows a suffix at the FRONT and verifies with no lemma.)
- **The verifier does not identify `(s + [y])[1..]` with `s[1..] + [y]`** (R1). Without the step
  the lemma fails with "a postcondition could not be proved on this return path", even with the
  recursive call.
- **Automatic induction hides the recursive call.** Dafny inducts on `s` by itself for a simple
  lemma like `CountSnoc`, so deleting the recursive call does not make it fail. Writing the call is
  still the proof; `{:induction false}` on a lemma (as in the guide) shows that it is needed.
- **`a[..i + 1]` is not literally `a[..i] + [a[i]]`** (R4), and `a[..a.Length]` is not literally
  `a[..]`: both need an extensionality `assert` before a fact about one applies to the other.
- **`Count` is ghost, so `c := Count(a[..], x);` is rejected** with "a call to a ghost function is
  allowed only in specification contexts". The guide's `Sum` is compiled, which is why R3 can write
  `t := Sum(a[..]);`; here the loop has to build `c`, and `Count` appears only in the invariant.
- **A compiled copy of `Count` verifies too, and skips the exercise.** A non-ghost `function` with
  `Count`'s body plus a lemma that the two are equal (Dafny proves it by automatic induction), or a
  recursive `method` with `ensures r == Count(s, x)`, makes the body one line. The checker does
  not stop either; the exercise is the left-to-right loop and the lemma about `Count(s + [y], x)`.
- **A lemma works only where it is called** (R3). Call it in the loop body, at `a[..i]` and `a[i]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact, not a bug in the
  statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a front-recursive function on `s + t` | `assert (s + t)[1..] == s[1..] + t;` (here `t = [y]`) | R1 |
| a fact for every sequence, by induction on `s` | a lemma with `if \|s\| > 0 { L(s[1..], …); }` | R2 |
| switch off Dafny's automatic induction | `lemma {:induction false} L(…)` | R2 |
| use a lemma's `ensures` at a point | call it there: `L(a[..i], a[i], x);` | R3 |
| a prefix grown by one element | `assert a[..i + 1] == a[..i] + [a[i]];`, first in the loop body | R4 |
| a running count over a loop | `invariant c == F(a[..i])` | W2 |
| turn `a[..a.Length]` into `a[..]` | `assert a[..a.Length] == a[..];` after the loop | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
