# M286 · Sweep-and-prune along x finds every overlapping pair: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_evens`, R2 `R2_all`, R3 `R3_distinct`, R4 `R4_stop`, R5 `R5_untested`,
R6 `R6_pairs`, R7 `R7_witness`, W1 `W1_row`, `W1_rows` and `W1_zeros`). Toggle its step and watch
the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, sequences, sets,
`forall … ensures … { }` statements.
**New here:** a lemma about a scan at every start index, two conclusions of which the second needs
the first, an early stop justified by sortedness, a comparison that the code skips and the proof
must supply, an equation between sets of pairs (`(int, int)`, with components `p.0` and `p.1`), and
a witness for an `exists` over a list.

**Symbols.** The **broad phase** of a collision engine finds the pairs of boxes that may touch,
before the exact shapes are compared. **Sweep-and-prune** does it on boxes sorted by left edge: it
scans to the right of each box and stops ("prunes") at the first box that starts beyond its right
edge.

| Name | Meaning |
|---|---|
| `Box(minx, maxx, miny, maxy)` | a closed rectangle of integer points: `minx <= x <= maxx`, `miny <= y <= maxy` |
| `WF(b)` | well-formed: `min <= max` on both axes |
| `Overlap(a, b)` | the boxes share a point; touching counts. Two comparisons on x, two on y |
| `YOverlap(a, b)` | the two comparisons on y only |
| `SortedMin(bs)` | the boxes are in order of `minx`, ties allowed |
| `SweepFrom(bs, i, j)` | row `i` of the sweep from index `j` on: the pairs `(i, …)` it reports |
| `SweepRows(bs, i)` | the reports of the rows `i`, `i + 1`, … |
| `SAP(bs)` | the whole sweep, `SweepRows(bs, 0)` |
| `AllPairs(bs)` | the set of all pairs `(i, j)` with `i < j` whose boxes overlap |
| `NoDup(ps)` | no pair occurs twice in the list `ps` |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M286` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | a lemma call (R1, R2), a missing hypothesis (R4, R5), another conclusion (R3), or a witness (R7) |
| a precondition for this call could not be proved (+ related location: the `requires`) | your lemma calls another one without knowing its hypothesis | pass the hypothesis on: add it as a `requires` of the calling lemma |
| cannot prove termination; try supplying a decreases clause | the recursive call does not make the default measure smaller | the scan's own measure (R1) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | split the pair (R6) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it, or another witness (R7) |

---

## Part 1 · `SAPExact`

Statement: on well-formed boxes sorted by left edge, the pairs that the sweep reports are exactly
the overlapping pairs `(i, j)` with `i < j`, and no pair is reported twice. This says three things
at once: every report is right, no overlapping pair is pruned away, and none is listed twice.

The sweep is two recursions, one inside the other, and the statement is about their start values.
The work is to say what each recursion returns from any start, and which hypotheses that needs.

### A lemma that follows a scan

**R1 · the recursive call and `decreases |s| - k`** change the **context** and the **goal list**.
`Evens(s, k)` returns the even places of `s` from index `k` on and calls itself at `k + 1`. A lemma
about it speaks about every `k`, so that its own `ensures` at `k + 1`, the induction hypothesis, is
about the rest of the scan. The recursive call must make a measure smaller. The default measure is
the parameters in order, and `k` grows; the distance to the end, `|s| - k`, shrinks. (`R1_evens`
carries `{:induction false}`, which turns off Dafny's automatic induction; without the attribute
Dafny makes the call by itself.) Placeholders: `s: seq<int>`, `k: nat` the start index.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\| - k` | ✗ termination `if k < \|s\| { R1_evens(s, k + 1); }` |
| off R1 `if k < \|s\| { R1_evens(s, k + 1); }` | ✗ postcondition `ensures forall x :: x in Evens(s, k) <==> k <= x < \|s\| && s[x] % 2 == 0` |

**R2 · a general lemma, called at the start value** changes the **context**. `R2_all` is about the
scan from 0, and the rest of that scan starts at 1, so it cannot be its own induction hypothesis.
`R1_evens` speaks about every start; its call at 0 adds exactly what `R2_all` needs. Placeholders:
`s: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in Evens(s, 0) ==> 0 <= x < \|s\|;` | ✗ unknown |
| off R2 `R1_evens(s, 0);` | ✗ postcondition `ensures forall x :: x in Evens(s, 0) <==> 0 <= x < \|s\| && s[x] % 2 == 0` |

### A conclusion that needs another one

**R3 · a second `ensures` that the induction needs** changes the **context** (of the recursive
call) and the **goal list**. For a list `[k] + rest` to have no duplicates, `rest` must have none,
and `k` must not be in `rest`. The second fact is about membership, so "no duplicates" alone is not
inductive. With the membership `ensures` of R1 added, the recursive call also says what is in
`rest`: only indexes `>= k + 1`. Placeholders: `s: seq<int>`, `k: nat`; `Distinct(t)` says that `t`
has no duplicates.

| Experiment | Verifier |
|---|---|
| off R3 `ensures forall x :: x in Evens(s, k) <==> k <= x < \|s\| && s[x] % 2 == 0` | ✗ postcondition `ensures Distinct(Evens(s, k))` |

### Why the early stop is right

**R4 · `requires Ascending(s)`** changes the **context**. `Upto(s, k, cap)` stops at the first number
above `cap` and never looks at the rest. That the rest holds nothing it should return is a fact
about `s`, not about the code: in a sorted sequence everything after `s[k]` is at least `s[k]`. With
the hypothesis written as "every earlier element is `<=` every later one", the verifier finds this
by itself (the probe), so the branch that stops needs no step. Placeholders: `s: seq<int>`,
`k: nat`, `cap: int`; `Ascending(s)` says that the numbers never go down.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: k <= x < \|s\| ==> s[x] > cap;` | ✓ known |
| off R4 `requires Ascending(s)` | ✗ postcondition `ensures forall x :: x in Upto(s, k, cap) <==> k <= x < \|s\| && s[x] <= cap` |

**R5 · a hypothesis for a comparison that the code skips** changes the **context**. The conclusion
of `R5_untested` has two comparisons, `s[x] <= cap` and `s[m] <= t[x]`, but `Upto` makes only the
first. The second has to come from the hypotheses, as a chain of two links: `s[m] <= s[x]`, because
`s` is sorted and the scan starts after place `m` (`m < k`), then `s[x] <= t[x]`, a hypothesis about
the single place `x`. Drop either link and the conclusion is false. In the exercise, compare
`Overlap` with what `SweepFrom` tests. Placeholders: `s t: seq<int>` of the same length, `m k: nat`,
`cap: int`.

| Experiment | Verifier |
|---|---|
| off R5 `requires m < k` | ✗ postcondition `ensures forall x :: x in Upto(s, k, cap) <==> k <= x < \|s\| && s[x] <= cap && s[m] <= t[x]` |
| off R5 `requires forall x :: 0 <= x < \|s\| ==> s[x] <= t[x]` | ✗ postcondition `ensures forall x :: x in Upto(s, k, cap) <==> k <= x < \|s\| && s[x] <= cap && s[m] <= t[x]` |
| probe `assert s[m] <= s[k];` | ✓ known |
| probe `assert s[m] <= t[k];` | ✓ known |

### From a list of pairs to a set of pairs

**R6 · `var (x, y) := p;`** changes the **context**: it names the two components of the pair `p`, and
`p == (x, y)` is known. The goal `p in set x, y | R(x, y) :: (x, y)` means "some `x` and `y` satisfy
`R`, and `p == (x, y)`". That is a hidden `exists`, and the verifier does not invent its witnesses,
although it knows `R` for `p.0` and `p.1` already (first probe). Name them and it tries them. Do this inside a
`forall p | p in ps ensures p in …` statement; the other inclusion needs no step. Placeholders:
`ps: seq<(int, int)>`, `n: nat`, with `(x, y) in ps` exactly when `0 <= x < y < n`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= p.0 < p.1 < n;` | ✓ known |
| probe `assert p == (p.0, p.1);` | ✓ known |
| off R6 `var (x, y) := p;` | ✗ forall postcondition `forall p \| p in ps ensures p in set x, y \| 0 <= x < y < n :: (x, y) {` |
| probe `assert 0 <= x < y < n;` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R6 on two nested recursions:** `Zeros(g, 0)` lists every zero of a table `g`
once, as pairs (row, column). `RowZeros(g, r, c)` scans row `r` from column `c` on; `Zeros(g, r)`
joins the rows from `r` on. Three lemmas:

- **One row, from any column** (`W1_row`): its pairs have first component `r` and a column `>= c`
  (R1), and there are no duplicates (R3). Without the first conclusion both lemmas fail: the next
  one knows nothing about the row.
- **The rows, from any row** (`W1_rows`): the row lemma describes the front of the list, the
  recursive call the rest. No pair is in both, because the first components differ. The verifier
  sees that from the two membership conclusions, with no step.
- **The statement** (`W1_zeros`): the call at row 0 (R2), then the split of the pairs (R6).

| Experiment | Verifier |
|---|---|
| off W1 `ensures forall x, y :: (x, y) in RowZeros(g, r, c) <==> x == r && c <= y < \|g[r]\| && g[r][y] == 0` | ✗ postcondition `ensures Once(RowZeros(g, r, c))` · ✗ postcondition `ensures forall x, y :: (x, y) in Zeros(g, r) <==> r <= x < \|g\| && 0 <= y < \|g[x]\| && g[x][y] == 0` · ✗ postcondition `ensures Once(Zeros(g, r))` |
| off W1 `W1_row(g, r, 0);` | ✗ postcondition `ensures forall x, y :: (x, y) in Zeros(g, r) <==> r <= x < \|g\| && 0 <= y < \|g[x]\| && g[x][y] == 0` · ✗ postcondition `ensures Once(Zeros(g, r))` |
| off W1 `W1_rows(g, r + 1);` | ✗ postcondition `ensures forall x, y :: (x, y) in Zeros(g, r) <==> r <= x < \|g\| && 0 <= y < \|g[x]\| && g[x][y] == 0` · ✗ postcondition `ensures Once(Zeros(g, r))` |
| off W1 `W1_rows(g, 0);` | ✗ postcondition `ensures (set p \| p in Zeros(g, 0)) == set x, y \| 0 <= x < \|g\| && 0 <= y < \|g[x]\| && g[x][y] == 0 :: (x, y)` · ✗ postcondition `ensures Once(Zeros(g, 0))` · ✗ forall postcondition `ensures p in set x, y \| 0 <= x < \|g\| && 0 <= y < \|g[x]\| && g[x][y] == 0 :: (x, y)` |
| off W1 `var (x, y) := p;` | ✗ forall postcondition `ensures p in set x, y \| 0 <= x < \|g\| && 0 <= y < \|g[x]\| && g[x][y] == 0 :: (x, y)` |

The exercise has the same plan. What W1 does not have is the early stop, the skipped comparison and
a scan that starts next to its own row number: those are R4 and R5.

## Part 2 · `UnsortedMisses`

Statement: some list of well-formed boxes, not sorted, has an overlapping pair that the sweep does
not report. So the hypothesis `SortedMin` of `SAPExact` is needed.

**R7 · a named witness for an `exists`** changes the **context**. The verifier never invents a list.
Name one, `var s := [4, 7];`, and assert one conjunct of the `exists` at it. That puts the terms `s`
and `1` into the proof; the verifier tries them and evaluates the other conjuncts by itself. The
name alone is not enough. Placeholders: `s: seq<int>`, `x: nat`.

| Experiment | Verifier |
|---|---|
| off R7 `assert 1 !in Evens(s, 0);` | ✗ postcondition `ensures exists s: seq<int>, x: nat :: x < \|s\| && s[x] == 7 && x !in Evens(s, 0)` |

## Traps

- **Induction on the list does not fit.** `SAPExact(bs[1..])` is about boxes that all moved one
  place to the left, so its pairs carry other numbers. Both postconditions still fail. Keep `bs` and
  move the start index (R1).
- **State membership pair by pair.** A first conclusion written as an equation between sets,
  `(set p | p in …) == set …`, is just as true, but then all four postconditions of the two lemmas
  fail. Write `forall a, b :: (a, b) in … <==> …`, and go to sets once, in `SAPExact` (R6).
- **`<==>`, not `==>`.** With only "reported ==> right" the row lemma can verify, but the lemma about
  the rows then fails: nothing says that the row reports every partner.
- **WF is not decoration.** It is tempting to think that only `SortedMin` matters. The sweep never
  compares `bs[i].minx` with `bs[j].maxx`. The proof gets it in two links: `bs[i].minx <= bs[j].minx`
  (`SortedMin`, `i < j`), then `bs[j].minx <= bs[j].maxx` (`WF` of box `j`). Without `WF` a box could
  end before it starts, and the second link breaks (R5).
- **Every lemma on the way needs the hypotheses.** If the lemma about the rows lacks one that the row
  lemma requires: "a precondition for this call could not be proved" at the call.
- **`assert p == (p.0, p.1);` does not split a pair.** It verifies, and the `forall` statement still
  fails. `var (i, j) := p;` works (R6).
- **An unsorted sweep can also report a wrong pair.** So for `UnsortedMisses` assert that the one
  missed pair is not in `SAP(bs)`, not that the whole list is empty.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction along a scan | a lemma for every start `k`, a call at `k + 1`, `decreases \|s\| - k` | R1 |
| a statement about the start value only | prove the general lemma, then call it at the start | R2 |
| no duplicates in a recursive list | an `ensures` that says what is in the list, next to `NoDup` | R3 |
| an early stop loses nothing | `requires` sortedness for all pairs of indexes; no step in the stop branch | R4 |
| a comparison that the code skips | a chain: sortedness from the start of the scan, then a hypothesis on the single element | R5 |
| `p in set x, y \| … :: (x, y)` | `var (x, y) := p;` inside `forall p \| … ensures …` | R6 |
| two nested recursions | one lemma each; the outer one calls the inner one and itself | W1 |
| a list as the witness of an `exists` | `var bs := [ … ];` and an assert of one conjunct at it | R7 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
