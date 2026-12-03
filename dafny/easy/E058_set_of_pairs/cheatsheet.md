# E058 · Inversion pairs: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and functions with `ensures`, sequences and indexing `s[i]`, set
literals `{1, 2}`, a set comprehension with one bound variable `set y | y in s :: 2 * y` (E041),
and tuple types and literals `(a, b)` with components `p.0`, `p.1` (E054). **New here:** a set
comprehension with two bound variables and a pair as its element, `set x, y | R :: (x, y)`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E058` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the set built is not the set the `ensures` describes: a pair is missing or one too many | compare the range and the element `(i, j)` with the `ensures`, clause by clause |
| index out of range | the range reads `s[i]` before it has said `0 <= i < \|s\|` | put the bounds first: `&&` lets each conjunct use only the ones before it |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'j' | a **resolution** error: the file does not verify at all. Some bound variable has no explicit bound in the range | give every variable a bound (`x in A`, `0 <= j < n`); use one variable per pair component |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Inversions`

Statement: return the set of pairs of positions `(i, j)` of `s` with `i < j` and `s[i] > s[j]`.

### A set of pairs in one expression

**R1 · `set x, y | R :: (x, y)`** changes the **context**. The comprehension has two bound variables
`x` and `y`, a range `R` (a boolean expression over both) and, after `::`, the term that becomes the
element: here the pair `(x, y)`, so the set has type `set<(int, int)>`. After `r := set x, y | R ::
(x, y);` the verifier knows, for every `a` and `b`: `(a, b) in r` exactly when `R` holds with `a`
for `x` and `b` for `y`. The order inside the term matters: `(y, x)` gives the mirrored set. The
range must bound **each** variable, or the file does not resolve; a single variable `p` ranging over
pairs, `set p: (int, int) | 0 <= p.0 < p.1 < n`, is not bounded by conditions on `p.0` and `p.1`,
so a set of pairs needs one variable per component. Placeholders: `A B: set<int>`, the result `r`,
`ensures forall x, y :: (x, y) in r <==> x in A && y in B` (the product of `A` and `B`).

| Experiment | Verifier |
|---|---|
| probe `assert forall x, y :: x in A && y in B ==> (x, y) in r;` | ✗ unknown |
| off R1 `r := set x, y \| x in A && y in B :: (x, y);` | ✗ postcondition `ensures forall x, y :: (x, y) in r <==> x in A && y in B` |
| probe `assert forall p :: p in r ==> p.0 in A && p.1 in B;` | ✓ known |
| probe `assert 1 in A && 2 in B ==> (2, 1) in r;` | ✗ unknown |
| probe `assert (set x, y \| x in {1, 2} && y in {5} :: (x, y)) == {(1, 5), (2, 5)};` | ✓ known |

Before the step `r` is `{}`, so no pair is known to be in it. After it, every pair in `r` has its
first component from `A` and its second from `B`, but `(2, 1)` is not known to be in `r`: that would
need `2 in A && 1 in B`. On concrete sets the verifier evaluates the comprehension: one pair per
choice of `x` and `y`.

### Worked combinations

**W1 · R1 over the positions of two sequences:** the matches between `a` and `b`, the pairs `(i, j)`
with `a[i] == b[j]`. The range bounds `i` by `|a|` and `j` by `|b|`, and only then reads `a[i]` and
`b[j]`. `&&` is short-circuit, so a conjunct may use the facts of the conjuncts before it. With the
comparison first, the range is still bounded, but `a[i]` and `b[j]` are read at positions not yet
known to be in range.

| Experiment | Verifier |
|---|---|
| off W1 `r := set i, j \| 0 <= i < \|a\| && 0 <= j < \|b\| && a[i] == b[j] :: (i, j);` | ✗ postcondition `ensures forall i, j :: (i, j) in r <==> 0 <= i < \|a\| && 0 <= j < \|b\| && a[i] == b[j]` |
| probe `assert \|a\| > 0 && \|b\| > 0 && a[0] == b[0] ==> (0, 0) in r;` | ✓ known |
| probe `var bad := set i, j \| a[i] == b[j] && 0 <= i < \|a\| && 0 <= j < \|b\| :: (i, j);` | ✗ index `a[i] == b[j] && 0 <= i` · ✗ index `a[i] == b[j] && 0 <= i` |

The broken alternative gives two errors on its line: one for `a[i]`, one for `b[j]`.

The exercise combines the two: one comprehension with two bound variables and the pair as its
element (R1), its range over positions of one sequence, bounds first (W1). A chain
`0 <= i < j < |s|` bounds both `i` and `j` at once.

## Traps

- **One bound variable per component.** `set p: (int, int) | 0 <= p.0 < p.1 < |s| && …` does not
  resolve ("the result of a set comprehension must be finite …"): Dafny finds no bound for `p`.
  Write `set i, j | … :: (i, j)`.
- **Every variable needs an explicit bound in the range.** `0 <= i < |s| && i < j && s[i] > s[j]`
  bounds `j` only from below, and gives the same resolution error for `j`; that `s[j]` must be in
  range does not count as a bound. The chain `0 <= i < j < |s|` bounds both.
- **Bounds before reads.** `s[i] > s[j] && 0 <= i < j < |s|` resolves (the bounds are found in any
  conjunct) but gives two "index out of range" errors: `&&` is checked left to right.
- **The element's order is the pair's order.** `:: (j, i)` builds the mirrored set; the stub's
  postcondition error stays.
- **Forgetting `i < j`** (`0 <= i < |s| && 0 <= j < |s| && s[i] > s[j]`) adds the pairs with
  `i > j`: the postcondition fails.
- **What the checker forces.** The one-variable form is rejected by the resolver, so the short
  route is this comprehension. The checker does not forbid other bodies (say, a recursive
  construction), but nothing else fits in one line.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set of all pairs `(x, y)` with property `R` | `set x, y \| R :: (x, y)` (type `set<(int, int)>`) | R1 |
| the product of two sets | `set x, y \| x in A && y in B :: (x, y)` | R1 |
| pairs of positions of sequences | `set i, j \| 0 <= i < \|a\| && 0 <= j < \|b\| && … :: (i, j)` | W1 |
| pairs `i < j` of positions of one sequence | `0 <= i < j < \|s\|` in the range (bounds both) | W1 |
| read `s[i]` in the range | after its bound, `0 <= i < \|s\| && … s[i] …` | W1 |
| the first, second component of a pair | `p.0`, `p.1` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
