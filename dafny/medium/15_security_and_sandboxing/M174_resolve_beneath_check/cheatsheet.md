# M174 · RESOLVE_BENEATH checker: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, `s[k..]`, datatypes and `match`, ghost functions, lemmas; M016's snoc helper
lemma (R1 and R2 repeat it on `Total`, for reference); M020's running sum over prefixes; M172's
path model and its "done + remaining" loop for a front-to-back fold. **New here:** a running value
of a FRONT-recursive function kept prefix by prefix (R3: the extensionality assert on
`s[..i + 1]` plus the snoc lemma); a prefix-quantified invariant; and an early `return false`
against an `ok <==> …` postcondition (R4, W1).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M174` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures`. At a `return false` inside the loop: it does not know the bad prefix's value. At the end of a lemma: a missing unfold step or induction call | the R3 steps before the `return`; the R1 step or the R2 call in the lemma; an invariant that carries the fact out of the loop (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the R3 steps (the next prefix as the previous one plus one element, and the snoc lemma); or a body that updates and tests in the wrong order |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter 'ok', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning `ok` (the empty stub) | assign `ok` on every path: `return false` in the loop, `ok := true` after it |

---

## Part 1 · `CheckBeneath`

Statement: given a path `p: seq<Seg>`, return `ok` exactly when `Beneath(p)` holds, in one pass
with a running depth. `D(s)` is one `Seg`'s change in depth (`Name` +1, `Up` −1, `Dot` 0);
`Depth(p)` adds them up **from the front**: `D(p[0]) + Depth(p[1..])`. `Beneath(p)` says every
prefix `p[..k]`, `k = 0 … |p|`, has `Depth >= 0`. `D`, `Depth` and `Beneath` are ghost, so the
code looks at `p[i]` itself (a `match` on its constructor) and keeps its own integer `d`.

**The model.** openat2(2), called as `openat2(dirfd, path, &how, sizeof(how))` with
`RESOLVE_BENEATH` set in `how.resolve`, resolves `path` relative to `dirfd` (an open file
descriptor of the start directory) and fails with the error number `EXDEV` ("cross-device link",
the errno Linux uses here) if resolution would ever leave that directory. Only that rule is modeled: the path
has no symlinks and is not absolute, and it is already parsed into `Seg`s by M172's `Classify`
(`""` and `"."` are `Dot`, `".."` is `Up`, anything else is `Name`), so a `Name(n)` never has
`n` equal to `""`, `"."` or `".."`, and never contains `/`. The `Seg` datatype itself does not
enforce that; the GOAL states it, and `D` counts every `Name` as +1. The depth below the start
directory is the number of names entered minus the number of `..` taken. The check is on every
**prefix**, not on the end: `[Up, Name("a")]` ends at depth 0 but leaves the start directory at its
first step, so it is refused. (H103 proves that every path this check accepts resolves inside the
start directory.)

### A lemma about the end of a front-recursive function

**R1 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. A function defined
from the front (`Total` in the guide, `Depth` in the exercise) unfolds on `s + [x]` by itself:
`Total(s + [x]) == (s + [x])[0] + Total((s + [x])[1..])`, and `(s + [x])[0] == s[0]` is known. But
the rest is a slice of a concatenation, and the verifier does not identify it with the sequence
`s[1..] + [x]`, even though it knows their lengths agree. The assert makes it compare the two
element by element; afterwards, `Total` of the rest is `Total(s[1..] + [x])`, the same shape on a
shorter `s`. Placeholders: `s: seq<int>` with `|s| > 0`, `x: int`, `Total(s)` = the sum of `s`
from the front.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s + [x]) == s[0] + Total((s + [x])[1..]);` | ✓ known |
| probe `assert (s + [x])[0] == s[0];` | ✓ known |
| probe `assert \|(s + [x])[1..]\| == \|s[1..] + [x]\|;` | ✓ known |
| off R1 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Total((s + [x])[1..]) == Total(s[1..] + [x])` |

**R2 · an induction lemma: the recursive call `R2_snoc(s[1..], x);`** changes the **context**: it
adds the lemma's own `ensures` at the shorter sequence `s[1..]` (the induction hypothesis), and
`decreases |s|` makes that call legal. With the R1 step the chain closes:
`Total(s + [x]) == s[0] + Total(s[1..] + [x]) == s[0] + Total(s[1..]) + x == Total(s) + x`. The
case `|s| == 0` needs nothing (`[] + [x]` unfolds by itself). The lemma carries
`{:induction false}`, which turns off Dafny's automatic induction so the call is a step you can
toggle. Placeholders as in R1; the statement is `Total(s + [x]) == Total(s) + x`.

| Experiment | Verifier |
|---|---|
| off R2 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Total(s + [x]) == Total(s) + x` |
| probe `assert Total(s[1..] + [x]) == Total(s[1..]) + x;` | ✗ unknown |
| off R2 `R2_snoc(s[1..], x);` | ✗ postcondition `ensures Total(s + [x]) == Total(s) + x` |
| probe `assert Total(s + [x]) == Total(s) + x;` | ✓ known |

The unknown probe sits before the recursive call, the known one after it: the call is what
supplies the hypothesis.

### The loop: a running value

**R3 · a running value `invariant t == Total(s[..i])`** changes the **goal list**: one pass must
turn `Total(s[..i])` into `Total(s[..i + 1])`. For a function that peels off the FIRST element the
verifier sees no link between the two (the probe). Two steps make one: an extensionality assert
that writes the longer prefix as the shorter one with one element added at the end, then the R2
lemma on it. After the loop, the invariant at `i = |s|` speaks of `s[..|s|]`, which the verifier
does not identify with `s` by itself. Placeholders: `s: seq<int>`, the running total `t`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s[..i + 1]) == Total(s[..i]) + s[i];` | ✗ unknown |
| off R3 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant t == Total(s[..i])` |
| off R3 `R2_snoc(s[..i], s[i]);` | ✗ invariant maintained `invariant t == Total(s[..i])` |
| probe `assert t == Total(s[..\|s\|]);` | ✓ known |
| off R3 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures t == Total(s)` |

For the total alone, M172's done + remaining form would need no lemma. It says nothing about the
value at each prefix, though, and a spec quantified over prefixes needs exactly that.

### Returning early

**R4 · `return false;` inside the loop, against `ok <==> forall …`** changes the **goal list**.
The `<==>` is two goals, one per way out. At the early return `ok` is false, so the goal is that
the `forall` fails: the verifier needs one bad index, and it finds `k = i` by itself because the
term `s[i]` is in the test (the probe). At the normal exit `ok` is true, so the goal is the
`forall` itself, and only an invariant "everything read so far is good" carries it out of the
loop. Placeholders: `s: seq<int>`, a bound `cap`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: 0 <= k < i ==> s[k] <= cap` | ✗ postcondition `ensures ok <==> forall k :: 0 <= k < \|s\| ==> s[k] <= cap` |
| probe `assert !(forall k :: 0 <= k < \|s\| ==> s[k] <= cap);` | ✓ known |

### Worked combinations

**W1 · R4 over prefixes, with a running value:** does the running sum of `s` stay at most `cap`
at every prefix, the empty one included? One pass with a running sum `t`. Here `Sum` peels off
the LAST element (M020's direction), so the running value needs only a take-of-take assert:
`Sum(s[..i + 1])` unfolds to `Sum(s[..i + 1][..i]) + s[i]`, and the assert makes the inner
prefix `s[..i]` (the probe shows the unfolding is unknown without it). Invariants: `t` is the sum
of the part read, and every prefix `k = 0 … i` is within the bound (R4 over prefixes, `<= i` so
the newest prefix is included). Body: the assert, update `t`, then `return false` if it is over.
After the loop the prefix invariant at `i = |s|` is the postcondition as written. Placeholders:
`s: seq<int>`, a bound `cap >= 0`, `Sum(s)` = the sum of `s` from the back.

| Experiment | Verifier |
|---|---|
| off W1 `invariant t == Sum(s[..i])` | ✗ invariant maintained `invariant forall k :: 0 <= k <= i ==> Sum(s[..k]) <= cap` · ✗ postcondition `ensures ok <==> forall k :: 0 <= k <= \|s\| ==> Sum(s[..k]) <= cap` |
| off W1 `invariant forall k :: 0 <= k <= i ==> Sum(s[..k]) <= cap` | ✗ postcondition `ensures ok <==> forall k :: 0 <= k <= \|s\| ==> Sum(s[..k]) <= cap` |
| probe `assert Sum(s[..i + 1]) == Sum(s[..i]) + s[i];` | ✗ unknown |
| off W1 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant t == Sum(s[..i])` · ✗ postcondition `ensures ok <==> forall k :: 0 <= k <= \|s\| ==> Sum(s[..k]) <= cap` |

Without the take-of-take assert, the postcondition fails at the `return false`: the verifier no
longer knows the bad prefix's sum there. Without the prefix invariant it fails at the method
body's opening `{` (the normal exit).

The exercise is W1 with one change: `Depth` peels off the FIRST `Seg`, like `Total`, not the last,
so W1's take-of-take assert is replaced by R3's two steps and a snoc lemma written like R2. (The
elements are weighed by `D`, a `match` on the `Seg` in code, and the bound is 0 from below.)

## Traps

- **The done + remaining form from M172 is the wrong invariant here.** With
  `d + Depth(p[i..]) == Depth(p)` (and no lemma) the running depth is maintained, but the prefix
  invariant is "not maintained" and the `return false` gets "a postcondition could not be proved
  on this return path": nothing ties `d` to `Depth(p[..i + 1])`.
- **A running value of a front-recursive function needs the snoc lemma.** Without the lemma call,
  or without the extensionality assert in front of it, the running-depth invariant is "not
  maintained", even though it is true. W1's take-of-take assert in their place gives the same
  error: it unfolds a function that peels off the LAST element, not one that peels off the first.
- **In the snoc lemma the R1 step is needed whether or not you write `{:induction false}`.**
  Without that attribute Dafny supplies the recursive call itself and the lemma verifies with only
  the assert; without the assert it fails with "a postcondition could not be proved on this return
  path" at the lemma's `if`, related location its `ensures`, either way. With the attribute, leaving
  out the recursive call gives the same error.
- **Test after you update.** The prefix that can fail in pass `i` is `p[..i + 1]`, which includes
  `p[i]`. Testing `d < 0` before the `match` checks the old prefix, and the prefix invariant is "not
  maintained".
- **A `match` statement without braces runs to the end of the block.** Statements written after
  its last case belong to that case, so a `return false` placed after an unbraced `match` runs only
  for that constructor. The verifier reports it as the prefix invariant "not maintained", not as a
  syntax error. Put braces around the cases when anything follows.
- **`s[..|s|]` is not `s` to the verifier** (R3). The exercise never needs that step, because
  `Beneath` is itself written over prefixes `p[..k]`; a postcondition about the whole sequence
  would.
- **The spec functions are ghost.** `d := d + D(p[i]);` is rejected before verification ("a call
  to a ghost function is allowed only in specification contexts"). Match on `p[i]` in code; `D`
  belongs in specs and lemmas.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a front-recursive `F` on `s + [x]` | `assert (s + [x])[1..] == s[1..] + [x];` | R1 |
| `F` of a sequence with one element added at the end | a lemma `ensures F(s + [x]) == F(s) ⊕ x`, `decreases \|s\|`, body `if \|s\| > 0 { R1 step; Lemma(s[1..], x); }` | R2 |
| turn off automatic induction | `lemma {:induction false} L(…)` | R2 |
| a running value of a front-recursive `F` | `invariant t == F(s[..i])`; body `assert s[..i + 1] == s[..i] + [s[i]]; Snoc(s[..i], s[i]);` | R3 |
| turn `s[..\|s\|]` into `s` | `assert s[..\|s\|] == s;` | R3 |
| unfold a back-recursive `F` on `s[..i + 1]` | `assert s[..i + 1][..i] == s[..i];` | W1 |
| "every prefix so far is good" | `invariant forall k :: 0 <= k <= i ==> P(s[..k])` | W1 |
| stop at the first bad item, `ok <==> forall …` | `if bad { return false; }` in the loop, `ok := true;` after it | R4 |
| a `match` followed by more statements | `match e { case A => … case B => … }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
