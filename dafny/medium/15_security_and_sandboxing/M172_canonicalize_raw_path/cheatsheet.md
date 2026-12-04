# M172 · Canonicalize a raw path: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, `s[k..]`, datatypes and `match`, ghost functions (M020). **New here:** a
left fold as the spec and the "done + remaining" invariant that goes with it, the sequence-equality
assert that unfolds a mapped sequence (or the slice that avoids it), string tests that
decide a ghost classifier, and a sequence used as a stack (push `r + [c]`, pop `r[..|r| - 1]`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M172` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant that carries the missing fact through the loop (R1, R3, R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | for a front-to-back fold, the "done + remaining" form (R1); over a mapped input, slice the mapped sequence or add the R5 assert; or a body case that does not match the spec function's case (R2) |
| assertion might not hold | the asserted fact is not known there | the test or step that would supply it |
| upper bound below lower bound or above length of sequence | a slice `r[..\|r\| - 1]` where `\|r\| > 0` is not known | pop only under `if \|r\| > 0` |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` tests a ghost function (`if Clean(c)`), so its branches are ghost and cannot change `r` | test the strings themselves in code |

---

## Part 1 · `Canonicalize`

Statement: read `raw` once, keeping the directory reached so far in `r` (a stack: push a name, pop
on `".."`), and return exactly `Resolve([], Parse(raw))`. Two more postconditions: every component
of `r` is `Clean` (none of `""`, `"."`, `".."`), and `|r| <= |raw|`. `Step`, `Resolve`, `Parse`
(with its helper `Classify`) and `Clean` are ghost, so the code tests the strings itself and the
specs say what the result must equal.

**The path model** (every path problem in this topic uses it): a path is a `seq<string>` of
components; raw input is already split on `/`, so `//` gives the component `""`. `""` and `"."`
are `Dot`, `".."` is `Up`, any other string `n` is `Name(n)`. A directory is the list of names from
the root, `[]` being the root, and `Up` at the root stays at the root (POSIX: `/..` is `/`).
`Step(cur, s)` does one `Seg`; `Resolve(cur, p)` does all of `p` from `cur`, first `Seg` first.

### The loop: a left fold

**R1 · a "done + remaining" invariant `invariant Walk(x, s[i..]) == Walk(x0, s)`** changes the
**goal list**. `Walk`, like the exercise's `Resolve`, is a left fold: it does `s[0]` first and
recurses on `s[1..]`, carrying the state. So "the state after `i` items is `Walk(x0, s[..i])`"
cannot be kept by the loop: `Walk(x0, s[..i + 1])` starts again from `s[0]` and the verifier sees no
link to `Walk(x0, s[..i])`. Instead the invariant says "finishing the fold from the current state
gives the answer". At `i = 0` it is trivially true; one pass of the body unfolds `Walk` by one item
(the verifier knows `s[i..][1..] == s[i + 1..]` by itself, for a plain slice; for a mapped
sequence see R5); at `i = |s|` the rest is empty, so
`Walk(x, []) == x` is the postcondition. Placeholders: `s: seq<int>`, the level `x`, start
`x0 = 0`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant Walk(x, s[i..]) == Walk(0, s)` | ✗ postcondition `ensures x == Walk(0, s)` |
| probe `invariant x == Walk(0, s[..i])` | ✗ invariant maintained `invariant x == Walk(0, s[..i])` |
| probe `assert s[i..][1..] == s[i + 1..];` | ✓ known |
| probe `assert s[\|s\|..] == [];` | ✓ known |

The second row is the trap: the "done" form that works for M020's `Sum` (which peels off the
**last** element) fails here, because `Walk` peels off the **first**.

**R5 · a sequence-equality assert `assert Neg(s[i..])[1..] == Neg(s[i + 1..]);`** changes the
**context**. When the fold runs over a mapped sequence (`Neg(s)` here, built by a comprehension
`seq(|s|, j => -s[j])`; `Parse(raw)` in the exercise), the part not read yet can be written two
ways: `Neg(s)[i..]` (slice the mapped sequence) or `Neg(s[i..])` (map the sliced input). They are
the same sequence. With the first, one pass unfolds by itself, since a slice of a slice is known
(`Neg(s)[i..][1..] == Neg(s)[i + 1..]`). With the second, the body needs
`Neg(s[i..])[1..] == Neg(s[i + 1..])`: two sequences built differently, which the verifier
compares element by element only when an `assert` of their equality asks it to. Each element is
known (`Neg(s[i..])[0] == -s[i]`); the equality of the whole sequences is not. Placeholders:
`s: seq<int>`, `Neg(s)` = `s` with every number negated, `Walk` as in R1.

| Experiment | Verifier |
|---|---|
| off R5 `assert Neg(s[i..])[1..] == Neg(s[i + 1..]);` | ✗ invariant maintained `invariant Walk(x, Neg(s[i..])) == Walk(0, Neg(s))` |
| probe `assert Neg(s)[i..][1..] == Neg(s)[i + 1..];` | ✓ known |
| probe `assert Neg(s[i..])[0] == -s[i];` | ✓ known |

In the exercise: `Resolve(r, Parse(raw)[i..])` needs no assert; `Resolve(r, Parse(raw[i..]))`
needs `assert Parse(raw[i..])[1..] == Parse(raw[i + 1..]);` at the top of the body.

### Classifying a component

**R2 · a string test `if w == "-" { … }`** changes the **context**: inside the branch `w == "-"`
is known, so a ghost function that tests `w` (`Sign` in the guide, `Classify` in the exercise)
unfolds to its `"-"` case; after a test that failed, `w != "-"` is known. Two different string
literals are known to differ, and `w != ""` gives `|w| > 0`. Nothing else is known: every string
the spec function treats specially needs its own test in the code, and missing one makes the code
take the wrong case for that string. Placeholders: `w: string`, `Sign(w)` = 1 for `"+"`, -1 for
`"-"`, else 0.

| Experiment | Verifier |
|---|---|
| off R2 `if w == "-" { k := -1; }` | ✗ postcondition `ensures k == Sign(w)` |
| probe `assert \|w\| > 0;` | ✓ known |
| probe `assert w != "+";` | ✗ unknown |
| probe `assert w != "-";` | ✓ known |

The first two probes sit inside `if w != ""`, the last inside `if w == "+"`.

### The stack

**R3 · an "every element is good" invariant `invariant forall k :: 0 <= k < |st| ==> P(st[k])`**
over a sequence used as a stack changes the **goal list**. Push is `st := st + [v]` and keeps the
invariant when `P(v)` holds; pop is `st := st[..|st| - 1]` and always keeps it (what is left was
already there). The verifier knows both by itself; what it does not have without the invariant is
any fact about `st` after the loop. Placeholders: `s: seq<int>`, `P(v)` = `v > 0`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: 0 <= k < \|st\| ==> st[k] > 0` | ✗ postcondition `ensures forall k :: 0 <= k < \|st\| ==> st[k] > 0` |
| probe `assert st[\|st\| - 1] == s[i];` | ✓ known |

**R4 · a size invariant `invariant |st| <= i`** changes the **goal list**: each pass pushes at most
one item, so the stack is never longer than the part read, and at `i = |s|` that is the bound
`|st| <= |s|`. The loop forgets the length of `st` without it. Placeholders as in R3.

| Experiment | Verifier |
|---|---|
| off R4 `invariant \|st\| <= i` | ✗ postcondition `ensures \|st\| <= \|s\|` |

### Worked combinations

**W1 · R1 + R3:** replay a log of stack commands `Skip | Undo | Push(v)` (every pushed `v` is
positive) and return `Replay([], ops)`, the left fold of `Do`. Invariants: finishing the replay
from `st` gives the answer (R1), and every value on the stack is positive (R3). The body has one
case per constructor, the same cases as `Do`, with `Undo` popping only a nonempty stack.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Replay(st, ops[i..]) == Replay([], ops)` | ✗ postcondition `ensures st == Replay([], ops)` |
| off W1 `invariant forall k :: 0 <= k < \|st\| ==> st[k] > 0` | ✗ postcondition `ensures forall k :: 0 <= k < \|st\| ==> st[k] > 0` |

The exercise is W1 with strings for the commands (R2 decides which command a component is) and
the size bound of R4 added.

## Traps

- **The "done" invariant fails for a front-to-back fold.** `r == Resolve([], Parse(raw)[..i])` is
  true but not maintained (R1's probe): `Resolve` of a longer prefix starts again from the first
  component. Use the done + remaining form.
- **Slice the parsed sequence, not the raw one.** `Resolve(r, Parse(raw[i..]))` is the same
  sequence as `Resolve(r, Parse(raw)[i..])`, but with it the invariant is "not maintained": the
  verifier does not see `Parse(raw[i..])[1..] == Parse(raw[i + 1..])` until an `assert` of that
  equality asks it to compare the two (R5). `Parse(raw)[i..]` needs nothing.
- **`""` is `Dot`, not a name.** `a//b` splits to `["a", "", "b"]`. Testing only `"."` and `".."`
  pushes `""`, and both the `Resolve` invariant and the `Clean` invariant are "not maintained".
- **`".."` at the root stays at the root.** Popping without `if |r| > 0` gives "upper bound below
  lower bound or above length of sequence": an index error, not a postcondition error.
- **The spec functions are ghost.** `if Clean(c) { r := r + [c]; }` makes the branch ghost and is
  rejected before verification ("assignment to non-ghost variable is not allowed in this context").
  Test the strings in code: `c != "" && c != "." && c != ".."` (in the branch after the `".."`
  test, `c != ".."` is already known).
- **A string test gives only what it tests** (R2): inside `if w != ""` the verifier knows
  `|w| > 0`, not that `w` is some other particular string.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop that computes a front-to-back fold `F(x0, s)` | `invariant F(x, s[i..]) == F(x0, s)` | R1 |
| unfold the fold one item in the body | nothing: `s[i..][1..] == s[i + 1..]` is known | R1 |
| unfold a fold over a mapped sequence `M(s)` | slice it as `M(s)[i..]` (nothing to write), or keep `M(s[i..])` and `assert M(s[i..])[1..] == M(s[i + 1..]);` | R5 |
| after the loop, nothing left | nothing: `s[\|s\|..] == []` is known | R1 |
| decide a ghost classifier on strings | one `if c == "lit"` per special string; after it fails, `c != "lit"` is known | R2 |
| push / pop on a `seq` stack | `r := r + [c];` / `if \|r\| > 0 { r := r[..\|r\| - 1]; }` | R3 |
| every stacked element is good | `invariant forall k :: 0 <= k < \|r\| ==> P(r[k])` | R3 |
| the output is no longer than the input | `invariant \|r\| <= i` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
