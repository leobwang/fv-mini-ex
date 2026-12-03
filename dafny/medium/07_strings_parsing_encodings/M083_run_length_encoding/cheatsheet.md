# M083 · Run-length encoding: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences, slices `s[..k]`, `s[k..]` and concatenation `s + t`. **New here:** tuples, sequence
comprehensions `seq(n, i => …)` (`seq(n, f)` is the sequence `[f(0), f(1), …, f(n-1)]`; in the
exercise's `Repeat`, `seq(n, _ => x)`, the `_` is the index, which the lambda ignores, so every
element is `x`), unfolding a front-recursive function on `s + [x]`, induction by
a recursive lemma call (and `{:induction false}`), and loop invariants with a closed part, an open
part and a boundary between them.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M083` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, a lemma call or an `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a lemma call in the body (R4, W1), or a stronger invariant (W2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at the first `i` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter …, which is subject to definite-assignment rules, might be uninitialized | some path returns before the result was assigned | assign the result first (`runs := [];`) |

---

## Part 1 · `Encode`

Statement: return a sequence of pairs `(value, count)` whose decoding (each value repeated `count`
times, in order) is `s`, with every count positive and no two neighbouring pairs with the same
value (the runs are maximal).

### Pairs and comprehensions

**R1 · tuples `(x, n)`, `p.0`, `p.1`** change the **context**: after `qs := ps; qs := qs + [(x, 1)];` the
verifier knows the new last pair and its components, `qs[|ps|].0 == x` and `qs[|ps|].1 == 1`. A tuple
type is written `(int, nat)`, a sequence of them `seq<(int, nat)>`; `qs[k].1` is the second
component of the `k`-th pair. Placeholders: `ps: seq<(int, nat)>`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R1 `qs := qs + [(x, 1)];` | ✗ postcondition `ensures \|qs\| == \|ps\| + 1 && qs[\|ps\|].0 == x && qs[\|ps\|].1 == 1` |
| probe `assert qs[\|ps\|] == (x, 1);` | ✓ known |
| probe `assert qs[..\|ps\|] == ps;` | ✓ known |

**R2 · `assert E(n + 1) == E(n) + [e];`** for a comprehension `E(n) = seq(n, i => f(i))` (the sequence
`[f(0), …, f(n-1)]`, so `E(n + 1)` is `E(n)` with `e = f(n)` appended) changes the **context**. The verifier knows the length and every element of a comprehension by itself (the two
probes). A sequence equality as a *goal* it also proves by itself, element by element. But a
function applied to the two sides, `Total(Squares(n + 1))` and `Total(Squares(n) + [n * n])`, is
rewritten from one to the other only after the equation has been stated. The exercise's
`Repeat(x, n)` is such a comprehension: `n` copies of `x`. Placeholders: `Squares(n)` (the first
`n` squares), `Total(s)` (the sum of `s`, recursing from the front).

| Experiment | Verifier |
|---|---|
| probe `assert \|Squares(n)\| == n;` | ✓ known |
| probe `assert Squares(n + 1)[n] == n * n;` | ✓ known |
| off R2 `assert Squares(n + 1) == Squares(n) + [n * n];` | ✗ postcondition `ensures Total(Squares(n + 1)) == Total(Squares(n) + [n * n])` |

### The helper lemma: appending at the back

**R3 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. A function that recurses
from the front (`Total` in the guide, `Decode` in the exercise) unfolds `Total(s + [x])` to
`(s + [x])[0] + Total((s + [x])[1..])`. To use anything known about `s[1..]`, the verifier needs
"`s + [x]` without its first element is `s[1..] + [x]`", and it does not see that by itself. The
assert makes it compare the two sequences element by element (extensionality). In this lemma Dafny's
automatic induction supplies the statement for `s[1..]`, and this step is still missing.
Placeholders: `s: seq<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R3 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Total(s + [x]) == Total(s) + x` |

**R4 · a recursive lemma call `R4_snoc(s[1..], x);`** changes the **context**: the lemma's
statement for the smaller `s[1..]` becomes known (the induction hypothesis), and the case
`|s| > 0` follows from it with the R3 step. Dafny tries simple inductions by itself;
`{:induction false}` on the lemma switches that off, so in the guide the call is the proof. The
probe shows the hypothesis is not known before the call. Placeholders as in R3.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s[1..] + [x]) == Total(s[1..]) + x;` | ✗ unknown |
| off R4 `R4_snoc(s[1..], x);` | ✗ postcondition `ensures Total(s + [x]) == Total(s) + x` |

### Worked combinations

**W1 · closed part + open part (R4 in a loop).** Cut `s` at its zeros into blocks and return the
block totals. `sums` holds the totals of the finished blocks, `part` the total of the block in
progress. The invariant says closed part + open part = what was scanned. Each pass calls the
lemma at the *old* values before they change: once for the scanned prefix (`s[..i]` grows by
`s[i]`), and once for `sums` when a block is closed. After the loop the open block is closed once
more, with the lemma again (the probe shows the fact is unknown before that call), and
`s[..|s|]` is turned into `s`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Total(sums) + part == Total(s[..i])` | ✗ postcondition `ensures Total(sums) == Total(s)` |
| off W1 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant Total(sums) + part == Total(s[..i])` |
| off W1 `R4_snoc(s[..i], s[i]);` | ✗ invariant maintained `invariant Total(sums) + part == Total(s[..i])` |
| off W1 `R4_snoc(sums, part);` | ✗ invariant maintained `invariant Total(sums) + part == Total(s[..i])` |
| probe `assert Total(sums + [part]) == Total(sums) + part;` | ✗ unknown |
| off W1 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures Total(sums) == Total(s)` |

The exercise's main invariant has the same shape: the decoded closed runs, followed by the copies
of the open run, are the scanned part.

**W2 · a boundary invariant.** Records: `out` lists the running maxima of `s`, each at the moment
it is beaten, and ends with the overall maximum; `cur` is the record in progress, not yet in
`out`. To keep "`out` is strictly increasing" through `out := out + [cur]`, the verifier needs a
fact about the boundary: the last closed record is below `cur`. Without it, the increasing
invariant is not maintained.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: 0 <= k < \|out\| - 1 ==> out[k] < out[k + 1]` | ✗ postcondition `ensures forall k :: 0 <= k < \|out\| - 1 ==> out[k] < out[k + 1]` |
| off W2 `invariant \|out\| > 0 ==> out[\|out\| - 1] < cur` | ✗ postcondition `ensures forall k :: 0 <= k < \|out\| - 1 ==> out[k] < out[k + 1]` · ✗ invariant maintained `invariant forall k :: 0 <= k < \|out\| - 1 ==> out[k] < out[k + 1]` |

In the exercise the boundary fact is about values that differ (`!=`), not values that increase.

**W3 · R2 + R4: using the lemma on a comprehension.** `Total(Squares(n + 1))` is `Total(Squares(n))`
plus `n * n`. The lemma speaks about `s + [x]`, so first show the comprehension has that form (R2),
then call the lemma at `s = Squares(n)`.

| Experiment | Verifier |
|---|---|
| off W3 `assert Squares(n + 1) == Squares(n) + [n * n];` | ✗ postcondition `ensures Total(Squares(n + 1)) == Total(Squares(n)) + n * n` |
| off W3 `R4_snoc(Squares(n), n * n);` | ✗ postcondition `ensures Total(Squares(n + 1)) == Total(Squares(n)) + n * n` |

The exercise uses all three: an invariant like W1's with a boundary invariant like W2's, and a
lemma call like W3's each time a run is closed.

## Traps

- **Call the helper lemma before appending.** The call must be about the *old* `runs` and the pair
  `(cur, cnt)` being closed, so put it before `runs := runs + [(cur, cnt)]`. Without the call in the
  loop, the closed + open invariant is "not maintained"; without the call after the loop, the
  postcondition `Decode(runs) == s` fails.
- **Close the open run once more after the loop.** The last run is still in `(cur, cnt)` when the
  loop ends.
- **The boundary invariant is needed.** Adjacent closed runs differ is kept only if the verifier
  knows the last closed run's value differs from `cur`. Without it: the third postcondition fails
  and the adjacent-runs invariant is "not maintained".
- **Dafny's automatic induction.** In the exercise, the helper lemma verifies with only the R3
  step: Dafny's automatic induction supplies the statement for `runs[1..]`, so the recursive call is
  optional there. In the guide `{:induction false}` switches that off to show the call's role.
- **Steps the verifier finds by itself in one place and not another.** The guide needs
  `assert s[..i + 1] == s[..i] + [s[i]];` and `assert s[..|s|] == s;` (W1) and the R2 equation
  for `Total`. In the exercise the verifier happens to find those facts for `Decode` and `Repeat`
  without help. Writing them anyway is harmless.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a pair, its components | `(cur, cnt)`, `p.0`, `p.1`; type `(int, nat)` | R1 |
| append a pair to a sequence of pairs | `runs := runs + [(cur, cnt)];` | R1 |
| a comprehension one longer | `assert E(n + 1) == E(n) + [e];` | R2 |
| unfold a front-recursive function on `s + [x]` | `assert (s + [x])[1..] == s[1..] + [x];` | R3 |
| induction on a sequence | `if \|s\| > 0 { …; L(s[1..], x); }` in lemma `L` | R4 |
| switch off automatic induction | `lemma {:induction false} L(…)` | R4 |
| a fact about appending at the back of a front-recursive `F` | a lemma `F(s + [x]) == F(s) + G(x)`, where `G(x)` is `x`'s own contribution (`x` for `Total`, `Repeat(r.0, r.1)` for a pair `r` in `Decode`) and `+` adds or concatenates; call it before the append | W1, W3 |
| closed part + part in progress | `invariant F(closed) + open == F(s[..i])`; close once more after the loop | W1 |
| keep a property of neighbours while appending | a boundary invariant on the last closed element and the open one | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
