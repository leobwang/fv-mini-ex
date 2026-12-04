# E098 · Cancel a common prefix: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences, slices `s[..k]`, `s[k..]` and
concatenation `s + t`; sequence extensionality (E040). **New here:** text as Dafny's `string`, which
is `seq<char>` (so `+`, `|s|`, slices and every sequence fact apply to strings); the rest of a
concatenation `(u + v)[|u|..]`; and proving an equation between two sequences that the hypothesis
mentions only inside longer strings.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E098` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an `assert` that writes down the term linking the goal to the hypothesis (R1, R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; or the assert itself is wrong (a slice at the wrong position) |

---

## Part 1 · `Cancel`

Statement: for strings `a`, `x` and `y`, if `a + x == a + y` then `x == y`. Cancelling the part a
parser has already consumed is a step in every round-trip proof of this topic: once
`s == p + rest1` and `s == p + rest2`, the two rests are the same string.

### The rest of a concatenation

**R1 · `(u + v)[|u|..]`** changes the **context**. As soon as this term occurs, the verifier knows
by itself that it equals `v`; likewise `(u + v)[..|u|]` equals `u`. But it never writes such a term
down on its own. So from a fact about the whole string `u + v` it gets the same fact about the rest
`v` only after you mention the rest as a slice of `u + v`; asserting `v == (u + v)[|u|..]` is the
usual way to mention it. Placeholders: `u v: string`, and `NoSpace(s)` = no character of `s` is a
space (a `forall` over the indices of `s`).

| Experiment | Verifier |
|---|---|
| probe `assert NoSpace(v);` | ✗ unknown |
| probe `assert (u + v)[\|u\|..] == v;` | ✓ known |
| off R1 `assert v == (u + v)[\|u\|..];` | ✗ postcondition `ensures NoSpace(v)` |

The first probe is the goal before the step: unknown. The second is the step's own equation: known
with no help, because writing it down is all the step does.

### An equation between sequences

**R2 · `assert s == e;`, with `e` built from a hypothesis,** changes the **context**. A goal
`s == t` between sequences is proved element by element (same length, same element at every
index), but only with facts about terms that occur. From `s + c == t + c` the verifier knows the
lengths agree (`|s| + |c| == |t| + |c|`), and nothing about `s[i]` and `t[i]`. Writing `s` as a piece
of `s + c` links it to the hypothesis: `(s + c)[..|s|]` is `s` (as in R1); it is also
`(t + c)[..|s|]`, because `s + c == t + c` and equal sequences have equal slices; and that is `t`,
because `|s| == |t|`. Placeholders: `s t c: string` with `s + c == t + c` (a common **suffix** `c`,
the mirror image of the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert \|s\| == \|t\|;` | ✓ known |
| probe `assert forall i :: 0 <= i < \|s\| ==> s[i] == t[i];` | ✗ unknown |
| off R2 `assert s == (s + c)[..\|s\|];` | ✗ postcondition `ensures s == t` |

The exercise is R2 on the other side of the string: the common part is a prefix, so the piece of
`a + x` that is `x` is the rest after `|a|` characters, the R1 term.

## Traps

- **The empty body fails, although cancelling looks obvious.** The verifier proves `x == y` element
  by element, and nothing in the hypothesis mentions `x[i]`: its terms are `a + x` and `a + y`.
- **Lengths are not enough.** `assert |x| == |y|;` verifies (it is already known) and the
  postcondition still fails. Asserting the elements one by one,
  `assert forall i :: 0 <= i < |x| ==> x[i] == y[i];`, fails: it is the same gap.
- **The slice must drop exactly the prefix.** Its start is the length of the part you cancel,
  not of the part you keep: a slice of `a + x` that starts at `|x|` makes the assert fail with
  "assertion might not hold".
- **One line is enough.** The hypothesis carries the slice from `a + x` to `a + y`, so the same
  line about `y` is not needed (that one alone works too). What matters is that the slice term
  occurs: a `var` that only names it also verifies, and so does an assert about the slice that
  keeps the prefix, since the verifier knows `s[..k] + s[k..] == s` and so meets the rest as well.
  An assert that the slice equals `x` is the version that says why.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing term, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the rest of `u + v` after `u` | `(u + v)[\|u\|..]` (known to be `v` once written) | R1 |
| the first part of `u + v` | `(u + v)[..\|u\|]` (known to be `u` once written) | R1, R2 |
| move a fact about `u + v` to the rest `v` | `assert v == (u + v)[\|u\|..];` | R1 |
| cancel a common suffix: `s + c == t + c` gives `s == t` | `assert s == (s + c)[..\|s\|];` | R2 |
| prove an equation between sequences | the verifier compares elements; supply a term that links them to the hypothesis | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
