# H044 · Edit distance with an optimal script: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, datatypes with `match`, `{:induction false}` with a recursive call as the
induction hypothesis. From H042: 2-D arrays (`new nat[r, c]`, `T[i, j]`, `T.Length0` rows,
`T.Length1` columns) and nested loops over a table that restate the outer invariant. **New
here:** an optimality spec over explicit objects (a witness plus a bound over every candidate), a
relational predicate on a datatype of operations, induction on a script with one call per `match`
case, a table over suffix pairs filled from the far end with `downto`, a recursive method with a
`decreases` on two indices, building a script by putting an op in front, and a `forall`
statement that turns a lemma into a fact about every script.

**The edit-script model.** An edit script `ops: seq<Op>` turns `a: seq<int>` into `b: seq<int>`,
read left to right, one op at a time, each looking at the first remaining elements:

| Op | Needs | Consumes | Cost |
|---|---|---|---|
| `Keep` | `a` and `b` nonempty, `a[0] == b[0]` | `a[0]` and `b[0]` | 0 |
| `Sub(c)` | `a` and `b` nonempty, `b[0] == c` | `a[0]` and `b[0]` | 1 |
| `Ins(c)` | `b` nonempty, `b[0] == c` | `b[0]` | 1 |
| `Del` | `a` nonempty | `a[0]` | 1 |

`Edits(ops, a, b)` holds when the ops, in order, consume all of `a` and all of `b` (the empty
script edits only `[]` into `[]`). It is **relational**: it checks a given script, it computes
nothing. `Cost(ops)` counts the ops that are not `Keep`. The **edit distance** of `a` and `b` is
the least cost of a script; the spec says it with a witness and a bound: `Edits(ops, a, b)`,
`Cost(ops) == d`, and every `ops'` with `Edits(ops', a, b)` has `Cost(ops') >= d`. The spec also
gives the **recurrence** `ED(a, b)`, which looks at the first elements: `|b|` if `a` is empty,
`|a|` if `b` is empty, else the `Min3` (the smallest of three naturals) of three branches: Keep
or Sub (0 or 1, then both tails), Del (1, then `a[1..]` and `b`), Ins (1, then `a` and
`b[1..]`). The frozen lemma `LowerBound` says no script costs less than `ED`; a script whose cost
is `ED(a, b)` is therefore a cheapest one. `s[i..]` is the suffix of `s` from index `i`
(`s[|s|..]` is empty). The milestone table `T` has a row per
suffix of `a` and a column per suffix of `b`: `T[i, j]` is the edit distance of `a[i..]` and
`b[j..]`, so row `|a|` and column `|b|` are the empty suffixes.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H044` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures`; in a lemma with `match`, the path is one case | the recursive call of that case (R1), an invariant (R2), or the lemma call that supplies a `forall` (R6) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary value | the lemma call in the body (R6) |
| this invariant could not be proved to be maintained by the loop | invariants + guard, then one pass, do not give this invariant again | on an outer invariant: restate it in the inner loop (R3), or add the row invariant |
| this loop invariant could not be proved on entry | the invariant is false, or not known, before the first pass | write the border before the loop (R2), start the outer loop one row further out, or (on an inner copy) the outer invariant it comes from |
| cannot prove termination; try supplying a decreases clause | a recursive call does not lower the default measure (the parameters in order) | `decreases` on what shrinks, here a sum of distances to the end (R4) |
| decreases expression at index 0 must be bounded below by 0 | the guessed measure is an `int` that may be negative | a `decreases` that is a `nat` (R4, W2) |
| index out of range / index 0 out of range / index 1 out of range | `s[k]`, or a table cell `T[i, j]` whose row (index 0) or column (index 1) is not known to be in range | the border cases first in the body; a table of `\|a\| + 1` by `\|b\| + 1` |
| out-parameter 'T', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub's empty body never assigns its result | write the body |
| missing case in match statement: Keep | a `match` has no case for that constructor | here every constructor needs a case, even with an empty body: `cs[0]` can be any of them |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `LowerBound`

Statement: every script `ops` with `Edits(ops, a, b)` has `Cost(ops) >= ED(a, b)`. The lemma
carries `{:induction false}`, so the proof is an induction on the script that you write: one
recursive call per kind of first op. `Edits`, `Cost` and `ED` all peel off the first element,
and the verifier unfolds each of them one level by itself (and `Min3` too).

**R1 · `match cs[0]` with one recursive lemma call per case** changes the **context**. In each case
the verifier knows which constructor comes first, so a predicate or function defined by `match` on
the first element unfolds to that case's line. With `{:induction false}` the lemma's own `ensures`
at the shorter list is known only after the call on `cs[1..]`, at the arguments that case's line
mentions. Placeholders: `cs: seq<Cmd>`, positions `x y: int`, `Drives(cs, x, y)` (the run `cs`
takes `x` to `y`), `Moves(cs)` (how many commands move), `Gap(x, y)` (the distance).

| Experiment | Verifier |
|---|---|
| probe `assert Drives(cs[1..], x + 1, y);` | ✓ known |
| probe `assert Moves(cs[1..]) >= Gap(x + 1, y);` | ✗ unknown |
| off R1 `R1_match(cs[1..], x + 1, y);` | ✗ postcondition `ensures Moves(cs) >= Gap(x, y)` |
| off R1 `R1_match(cs[1..], x - 1, y);` | ✗ postcondition `ensures Moves(cs) >= Gap(x, y)` |
| probe `assert Moves(cs) == Moves(cs[1..]);` | ✓ known |
| off R1 `R1_match(cs[1..], x, y);` | ✗ postcondition `ensures Moves(cs) >= Gap(x, y)` |

The second probe is the gap the call closes: before it, the induction hypothesis is not known.
In `LowerBound`, `Keep` and `Sub` drop both heads, `Ins` drops `b`'s, `Del` drops `a`'s, and each
case's call follows. The empty script needs no call. Deleting a whole `case` line instead of its
call gives "missing case in match statement: Keep" at the `match`: comment out the call only.

## Part 2 · `EditDistance`

Statement: return `d` and `ops` with `Edits(ops, a, b)`, `Cost(ops) == d`, and
`Cost(ops') >= d` for every script `ops'` that turns `a` into `b`. `Edits`, `Cost` and `ED` are
ghost: code cannot compute them, so `d` comes from code (the table) and the bound from
`LowerBound`. The milestones split the work: `FillTable` (the table of `ED` over suffix pairs)
and `Trace` (a script that achieves the table's value).

### The table (milestone `FillTable`)

**R2 · `for i := hi downto lo` with an invariant over the done part** changes the **goal list**.
The loop runs `i = hi - 1` down to `lo`, so the done part `i <= k <= |s|` grows to the left. The
invariant must hold at `i = hi` before the first pass: here that is the border entry `|s|`, which
the code writes before the loop. A function that peels off the **first** element unfolds on a
suffix with no step: `Total(s[i..])` is `s[i] + Total(s[i + 1..])`, and `s[i..][1..]` is
`s[i + 1..]`. The same holds for `ED(a[i..], b[j..])`. Placeholders: `s: seq<int>`, `Total(s)`
(the sum of `s`), the result `c: array<int>` with `c[k] == Total(s[k..])`.

| Experiment | Verifier |
|---|---|
| off R2 `c[\|s\|] := 0;` | ✗ invariant on entry `invariant forall k :: i <= k <= \|s\| ==> c[k] == Total(s[k..])` |
| off R2 `invariant forall k :: i <= k <= \|s\| ==> c[k] == Total(s[k..])` | ✗ postcondition `ensures forall k :: 0 <= k <= \|s\| ==> c[k] == Total(s[k..])` |
| probe `assert 0 <= i < \|s\|;` | ✓ known |
| probe `assert s[i..][1..] == s[i + 1..];` | ✓ known |
| probe `assert Total(s[i..]) == s[i] + Total(s[i + 1..]);` | ✓ known |

In `FillTable` there is no border written before the loops: start the outer loop at
`|a| + 1` (so `i = |a|` is its first pass) and let the body handle the border rows and columns.

**R3 · nested `downto` loops over a table** changes the **context**. The inner loop writes `M`, so
at its head every cell is forgotten except what its own invariants say. The rows already done lie
**below** row `r` (larger indices), so the inner loop restates them for `p > r`. Then a cell of
row `r + 1` can be read while row `r` is filled, and the outer invariant comes back at the end of
the pass. Placeholders: `M: array2<int>`, row `r`, column `c`, the value `10 * r + c`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall p, q :: r < p < M.Length0 && 0 <= q < M.Length1 ==> M[p, q] == 10 * p + q` | ✗ invariant maintained `invariant forall p, q :: r <= p < M.Length0 && 0 <= q < M.Length1 ==> M[p, q] == 10 * p + q` |
| probe `assert r + 1 < M.Length0 ==> M[r + 1, c] == 10 * (r + 1) + c;` | ✓ known |

The row invariant (`forall q :: c <= q < M.Length1 ==> M[r, q] == …`) is the other half: without
it, the outer invariant is "not maintained" too (W1).

### The traceback (milestone `Trace`)

**R4 · `decreases e` on a recursive method** changes the **goal list**: every recursive call must
make `e` smaller, and `e` must stay `>= 0`. Without it Dafny compares the parameters in order, and
a call that increases one index fails. When either of two indices moves toward its end, the
measure is the sum of the two distances to the end. Placeholders: `r c R C: nat` with `r <= R`,
`c <= C`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases (R - r) + (C - c)` | ✗ termination `k := R4_corner(r + 1, c, R, C);` · ✗ termination `k := R4_corner(r, c + 1, R, C);` |

**R5 · `[x] + rest`** (put one element in front) changes the **context**: `([x] + rest)[0] == x`
and `([x] + rest)[1..] == rest` are known with no step, so a predicate or function that peels off
the first element unfolds on `[x] + rest` to `x` and `rest`. Compare `(p + [v])[1..]`, which needs
an extensionality assert (ANNOTATION_EFFECTS, *Common moves*). Placeholders: `rest: seq<Cmd>`,
`x y: int`.

| Experiment | Verifier |
|---|---|
| probe `assert ([Inc] + rest)[1..] == rest;` | ✓ known |

So in `Trace`, `Edits([Del] + rest, a[i..], b[j..])` follows from `Edits(rest, a[i + 1..], b[j..])`
with no step, and `Cost([Del] + rest)` is `1 + Cost(rest)`.

### Optimality over every script

**R6 · `forall v | R(v) ensures Q(v) { L(v); }`** changes the **context**: it proves `Q(v)` for an
arbitrary `v` with `R(v)`, using the lemma call in its body, and afterwards
`forall v :: R(v) ==> Q(v)` is known. A lemma about one script becomes a fact about all scripts.
Placeholders: `x y: int`, the lemma `R1_match`.

| Experiment | Verifier |
|---|---|
| off R6 `R1_match(cs, x, y);` | ✗ forall postcondition `forall cs \| Drives(cs, x, y) ensures Moves(cs) >= Gap(x, y) {` |

### Worked combinations

**W1 · R2 + R3:** a table `M[r, c] == Lcp(s[r..], t[c..])` (the length of the longest common prefix
of two suffixes), filled from the far end. Row `|s|` and column `|t|` are the empty suffixes and
read no cell; every other cell reads the cell below-right.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall p, q :: r <= p <= \|s\| && 0 <= q <= \|t\| ==> M[p, q] == Lcp(s[p..], t[q..])` | ✗ postcondition `ensures forall r, c :: 0 <= r <= \|s\| && 0 <= c <= \|t\| ==> M[r, c] == Lcp(s[r..], t[c..])` · ✗ invariant on entry `invariant forall p, q :: r < p <= \|s\| && 0 <= q <= \|t\| ==> M[p, q] == Lcp(s[p..], t[q..])` |
| off W1 `invariant forall p, q :: r < p <= \|s\| && 0 <= q <= \|t\| ==> M[p, q] == Lcp(s[p..], t[q..])` | ✗ invariant maintained `invariant forall p, q :: r <= p <= \|s\| && 0 <= q <= \|t\| ==> M[p, q] == Lcp(s[p..], t[q..])` · ✗ invariant maintained `invariant forall q :: c <= q <= \|t\| ==> M[r, q] == Lcp(s[r..], t[q..])` |
| off W1 `invariant forall q :: c <= q <= \|t\| ==> M[r, q] == Lcp(s[r..], t[q..])` | ✗ invariant maintained `invariant forall p, q :: r <= p <= \|s\| && 0 <= q <= \|t\| ==> M[p, q] == Lcp(s[p..], t[q..])` |
| probe `assert Lcp(s[r..], t[c..]) == 1 + Lcp(s[r + 1..], t[c + 1..]);` | ✓ known |

Without the inner copy, both the outer invariant and the row invariant fail: the row invariant
too, because a cell reads row `r + 1`, which the inner loop has forgotten. `FillTable` is this
shape with `ED`'s three branches instead of `Lcp`'s one, and its cells read three neighbours:
below-right, below and right.

**W2 · R4 + R5:** a run from `x` to `y` with `Gap(x, y)` moves, built by recursion: each call puts
one command in front of the run it gets back. `x` moves either way, so the measure is the distance
still to cover.

| Experiment | Verifier |
|---|---|
| off W2 `decreases Gap(x, y)` | ✗ termination `var rest := W2_route(x + 1, y);` · ✗ termination `method W2_route(x: int, y: int) returns (cs: seq<Cmd>)` · ✗ termination `var rest := W2_route(x - 1, y);` |

Without the clause Dafny guesses the measure `x`, an `int`, and reports three errors: at the call
on `x + 1`, "cannot prove termination" and "decreases expression at index 0 must be bounded below
by 0"; at the call on `x - 1`, "decreases expression at index 0 must be bounded below by 0" again.
Each "bounded below" error carries the related location "this decreases clause was not
satisfied" on the method line, which is why the row above lists that line. `Trace` is this shape
with the table: at a border one op is forced; inside, the branch whose cost matches `T[i, j]`.

**W3 · W2 + R6:** a cheapest run: the witness from W2, the bound over every run from R6 (through
the lemma `R6_all`, whose body is R6's `forall` statement).

| Experiment | Verifier |
|---|---|
| off W3 `R6_all(x, y);` | ✗ postcondition `ensures forall cs' :: Drives(cs', x, y) ==> Moves(cs') >= d` |

`EditDistance` is this shape: `FillTable`, `Trace` from `(0, 0)`, `d := T[0, 0]`, and the `forall`
statement with `LowerBound` in its body. `a[0..]` is `a` with no step.

## Traps

- **`LowerBound` carries `{:induction false}`.** Without it Dafny would prove the lemma with an
  empty body, by an induction of its own. With it, the lemma's own `ensures` at a shorter script
  is known only where the body calls it on `ops[1..]` (R1), so the stub fails. The attribute
  covers `LowerBound` only: a helper lemma with the same `requires` and `ensures` and no
  attribute verifies with an empty body, and `LowerBound`'s body can then be one call to it.
  `./check` prints PASS for that and cannot tell it apart; the GOAL's first review rule forbids
  it, because it hands the induction, the exercise, back to Dafny.
- **Why `ED` keeps Keep inside `Min3`.** The usual textbook recurrence forces Keep: "if
  `a[0] == b[0]` then `ED(a[1..], b[1..])`". That value is still the edit distance, but with it
  `LowerBound` fails ("a postcondition could not be proved", in the `Del` case): it would need
  `ED(a, b) <= 1 + ED(a[1..], b)`, a fact with an induction of its own. With all three branches
  inside `Min3`, every case of `LowerBound` is one call.
- **`Sub(c)` with `c == a[0]` is a legal script step** and costs 1. The spec allows it; a cheapest
  script never needs it, and `Trace` writes `Keep` there.
- **The table is `|a| + 1` by `|b| + 1`.** With `new nat[|a|, |b|]` the invariants themselves fail:
  "index 0 out of range" and "index 1 out of range" on the cells they read. With the outer loop
  `for i := |a| downto 0`, row `|a|` is never written: "this loop invariant could not be proved on
  entry" on the outer invariant.
- **Borders first in the body.** At `i == |a|` or `j == |b|` there is no `a[i]` or `b[j]`, and the
  middle branch reads them: "index out of range". Test the borders before the `Min3` branch.
- **The inner loop forgets the rows below** (R3). Restate the outer invariant in it for `p > i`;
  without it, the outer invariant and the row invariant are "not maintained".
- **`Trace` needs `decreases (|a| - i) + (|b| - j)`.** Each call advances `i`, `j` or both, so
  neither index alone goes down (R4). Without the clause: "cannot prove termination" at recursive
  calls.
- **`Trace` reads `T` but never writes it**, so it needs no `modifies`, and the table facts in its
  `requires` stay known through every recursive call.
- **The spec does not force the table.** A recursive method that computes the best script for
  `a` and `b` directly, recursing on `ED`'s three branches, also verifies, in exponential time
  (`LowerBound` is still needed for the bound). Dafny's specs say nothing about running time, so
  `./check` passes it; the GOAL's second review rule (`O(|a|·|b|)` steps) rules it out. The
  milestones use the table because it is the algorithm, quadratic in time, and its invariants
  are the lesson.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact (a recursive call, an invariant, a measure), not a bug in the
  statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the edit distance of two sequences | given: `ED(a, b)` is `\|b\|`, `\|a\|`, or `Min3` of the three branches | |
| induction on a script | `if \|ops\| > 0 { match ops[0] case Keep => L(ops[1..], a[1..], b[1..]); … }` | R1 |
| a loop that fills from the far end | `for i := n + 1 downto 0 invariant forall p :: i <= p <= n ==> …` | R2 |
| unfold a front-recursive function on a suffix | no step: `F(s[i..])` unfolds to `s[i]` and `F(s[i + 1..])` | R2 |
| keep the rows below in an inner loop | repeat the outer invariant with `i < p` | R3 |
| row `i` is right from column `j` on | `invariant forall q :: j <= q <= m ==> T[i, q] == …` | W1 |
| recursion where either index grows | `decreases (\|a\| - i) + (\|b\| - j)` | R4 |
| put an op in front of a script | `ops := [Del] + rest;` (no step to unfold `Edits`/`Cost`) | R5 |
| a fact about every script from a lemma | `forall v \| R(v) ensures Q(v) { L(v); }` | R6 |
| a cheapest witness plus a bound | witness from the traceback, bound from the `forall` statement | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
