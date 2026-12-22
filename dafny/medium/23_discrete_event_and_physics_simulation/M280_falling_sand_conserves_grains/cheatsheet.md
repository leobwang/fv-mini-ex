# M280 · A falling-sand gravity tick conserves grains: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_comprehension`, R2 `R2_unfold`, R3 `R3_prefix` and `R3_whole`, R4 `R4_every`
and `R4_even`, R5 `R5_cut`, W1 `W1_prefix` and `W1_pass`, W2 `W2_lift`). Toggle its step and watch
the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices `s[..k]`,
and induction by a recursive lemma call. **New here:** a sequence comprehension `seq(n, i => e)`,
slice steps for a function that peels off the last element, a lemma about every prefix of a fixed
sequence, a correction term that makes a statement inductive (**inductive**: the statement at
`n - 1` is enough to prove it at `n`), and lifting a fact about one list to a list of lists.

**Symbols.** A **falling-sand** game is a grid of cells updated in discrete **ticks**. The update is
**synchronous**: all cells change at once, and every new cell is computed from the old grid. A
quantity is **conserved** when a tick does not change it.

| Name | Meaning |
|---|---|
| `c: seq<bool>` | a column: `true` is a grain; index 0 is on the floor, the last index under the ceiling |
| `B(b)` | 1 for `true`, 0 for `false` |
| `Count(s)` | the number of grains in `s`; it peels off the last cell |
| `NewCell(c, i)` | cell `i` after one tick: a grain stays on the floor or on a full cell; an empty cell fills from the cell above |
| `Fall(c)` | the column after one tick: `NewCell(c, i)` for every `i` |
| `g: seq<seq<bool>>` | a grid, as a sequence of columns |
| `FallGrid(g)`, `Total(g)` | `Fall` applied to every column; the sum of the columns' counts |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M280` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | a missing slice step (R2, R3, R5), a missing lemma call (R3, W2), or a statement that is false for some `k` (R4) |
| assertion might not hold | the asserted fact is not known there, or it is false | check it on a short example first |
| index out of range | `c[k]` where `k < \|c\|` is not known | test the range first: `k < \|c\| && c[k]` |
| cannot prove termination; try supplying a decreases clause | the recursive call is not on something smaller | call the lemma on `k - 1`, or on `g[..n]` with `n == \|g\| - 1` |

A false statement and a missing step give the same message. When a postcondition stays unproved,
try the `ensures` by hand on a short sequence before looking for more steps.

---

## Part 1 · `ColumnConserves`

Statement: for every column `c`, `Fall(c)` has as many grains as `c`.

`Count` is recursive, so the proof is an induction. The work is to choose what it is about: a tick
does not keep the number of grains in every part of the column, only in the whole column.

### Building a sequence from a rule

**R1 · `seq(n, k requires 0 <= k < n => e)`** changes the **context**: the length `n` and every
element `e` at `k` are known with no step. The `requires` inside the lambda (the unnamed function
`k => e`) is what allows `s[k]` in `e`. Nothing follows by itself about a *recursive* function of
the new sequence: that needs induction. Placeholders: `s: seq<int>`, `Dbl(s)` is `s` with every
element doubled, `Sum(s)` the sum of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Dbl(s)\| == \|s\|;` | ✓ known |
| probe `assert Dbl(s)[k] == 2 * s[k];` | ✓ known |
| probe `assert Sum(Dbl(s)) == 2 * Sum(s);` | ✗ unknown |

### Unfolding on a prefix

**R2 · `assert t[..k][..k - 1] == t[..k - 1];`** changes the **context**. `Sum` peels off the last
element, so `Sum(t[..k])` unfolds to `Sum(t[..k][..k - 1])` plus `t[..k][k - 1]`. The last element is
known to be `t[k - 1]` (the probe), but the slice of a slice is not known to be `t[..k - 1]`. The
assert makes the verifier compare the two element by element (extensionality). Placeholders:
`t: seq<int>`, `0 < k <= |t|`. `t` may be any expression, for example `Dbl(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert t[..k][k - 1] == t[k - 1];` | ✓ known |
| off R2 `assert t[..k][..k - 1] == t[..k - 1];` | ✗ postcondition `ensures Sum(t[..k]) == Sum(t[..k - 1]) + t[k - 1]` |

### Induction over the prefixes

**R3 · a lemma about every prefix, then a call at the full length** changes the **context**. The
sequence `s` stays the same in every call; only the length `k` of the prefix gets smaller. That is
what you want when an element of the result depends on more than one element of `s`: the call at
`k - 1` still speaks about the same `Dbl(s)`. The step for `k` is the recursive call plus one R2 step
for each side. At the end, `s[..|s|]` and `s` are two terms, and the verifier does not connect them
inside `Sum` by itself: say it for each side. (`{:induction false}` turns off Dafny's automatic
induction, so the recursive call has to be written.) Placeholders: `s: seq<int>`, `k: nat` with
`k <= |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_prefix(s, k - 1);` | ✗ postcondition `ensures Sum(Dbl(s)[..k]) == 2 * Sum(s[..k])` |
| off R3 `assert s[..k][..k - 1] == s[..k - 1];` | ✗ postcondition `ensures Sum(Dbl(s)[..k]) == 2 * Sum(s[..k])` |
| off R3 `assert Dbl(s)[..k][..k - 1] == Dbl(s)[..k - 1];` | ✗ postcondition `ensures Sum(Dbl(s)[..k]) == 2 * Sum(s[..k])` |
| off R3 `R3_prefix(s, \|s\|);` | ✗ postcondition `ensures Sum(Dbl(s)) == 2 * Sum(s)` |
| off R3 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures Sum(Dbl(s)) == 2 * Sum(s)` |
| off R3 `assert Dbl(s)[..\|s\|] == Dbl(s);` | ✗ postcondition `ensures Sum(Dbl(s)) == 2 * Sum(s)` |

### A correction term

**R4 · a correction term** changes the **goal**. A claim that holds at the end but not on the way
there cannot be proved by induction as it stands: the step to `n` would use the claim at `n - 1`,
and that is false (the probe). Compute by how much the two sides differ at *every* `n` and write
that into the `ensures`. The new statement is inductive: it holds at every `n`, and the recursive
call at `n - 1` is enough to prove it at `n`. Where the term is 0 it is the old claim.
Placeholders: `n: nat`, `Odds(n)` is how many of the numbers `0 .. n - 1` are odd. The claim: for
an even `n`, half of them.

| Experiment | Verifier |
|---|---|
| probe `assert n > 0 ==> 2 * Odds(n - 1) == n - 1;` | ✗ unknown |
| off R4 `- n % 2` | ✗ postcondition `ensures 2 * Odds(n) == n` |
| off R4 `R4_every(n - 1);` | ✗ postcondition `ensures 2 * Odds(n) == n` |
| off R4 `R4_every(n);` | ✗ postcondition `ensures 2 * Odds(n) == n` |

### Worked combination

**W1 · R2 + R3 + R4:** readers sit in a row, reader `i` with `s[i]` books. At a signal everyone who
holds a book hands one to the reader on the right, all at the same time; the last reader keeps
everything. `Pass(s)` is the row afterwards, `Gives(s, i)` the number of books (0 or 1) that reader
`i` hands over. The claim is `Sum(Pass(s)) == Sum(s)`.

- **Why it is not simply R3.** Take `s = [2, 0, 1]`, so `Pass(s) = [1, 1, 1]`:

  | `k` | `Sum(s[..k])` | `Sum(Pass(s)[..k])` | book that crosses the cut |
  |---|---|---|---|
  | 0 | 0 | 0 | none |
  | 1 | 2 | 1 | reader 0 gives one to reader 1 |
  | 2 | 2 | 2 | none: reader 1 had no book |
  | 3 | 3 | 3 | none: there is no reader 3 |

- **The correction term.** The two sums differ by the book that leaves the prefix, which is
  `Gives(s, k - 1)`. Books that move inside the prefix, or outside it, change nothing.
- **Cutting first is something else** (the probe): in `s[..k]` reader `k - 1` is the last one and
  keeps the book. So the lemma keeps `s` whole and cuts `Pass(s)`.
- **At the full length the term is 0**, and the verifier sees it (the second probe).

| Experiment | Verifier |
|---|---|
| off W1 `- (if k > 0 then Gives(s, k - 1) else 0)` | ✗ postcondition `ensures Sum(Pass(s)[..k]) == Sum(s[..k])` |
| probe `assert Pass(s)[..k] == Pass(s[..k]);` | ✗ unknown |
| off W1 `W1_prefix(s, k - 1);` | ✗ postcondition `ensures Sum(Pass(s)[..k]) == Sum(s[..k])` |
| off W1 `assert s[..k][..k - 1] == s[..k - 1];` | ✗ postcondition `ensures Sum(Pass(s)[..k]) == Sum(s[..k])` |
| off W1 `assert Pass(s)[..k][..k - 1] == Pass(s)[..k - 1];` | ✗ postcondition `ensures Sum(Pass(s)[..k]) == Sum(s[..k])` |
| off W1 `W1_prefix(s, \|s\|);` | ✗ postcondition `ensures Sum(Pass(s)) == Sum(s)` |
| probe `assert \|s\| > 0 ==> Gives(s, \|s\| - 1) == 0;` | ✓ known |
| off W1 `assert s[..\|s\|] == s && Pass(s)[..\|s\|] == Pass(s);` | ✗ postcondition `ensures Sum(Pass(s)) == Sum(s)` |

The exercise has the same plan, with things that move the other way and a different rule for when
one moves.

## Part 2 · `GridConserves`

Statement: for every grid `g`, `FallGrid(g)` has as many grains as `g`. `Total` peels off the last
column, so the induction is on the grid without its last column.

**R5 · `assert DblEach(ss)[..n] == DblEach(ss[..n]);`** changes the **context**. Element `j` of
`DblEach(ss)` depends on `ss[j]` alone, so it does not matter whether you cut the list before or
after applying the rule. The verifier proves that element by element when asked, not by itself. In
W1 the same equation was false, because an element there looks at its neighbour. Placeholders:
`ss: seq<seq<int>>`, `n <= |ss|`; `DblEach(ss)` doubles every list, `Grand(ss)` adds up their sums.

| Experiment | Verifier |
|---|---|
| off R5 `assert DblEach(ss)[..n] == DblEach(ss[..n]);` | ✗ postcondition `ensures Grand(DblEach(ss)[..n]) == Grand(DblEach(ss[..n]))` |

**W2 · R3 + R5:** a fact about one list, lifted to a list of lists. The recursive call gives the
fact for the first `n` lists, the lemma for one list gives it for the last, and the R5 step connects
the first `n` lists of the result with the call.

| Experiment | Verifier |
|---|---|
| off W2 `W2_lift(ss[..n]);` | ✗ postcondition `ensures Grand(DblEach(ss)) == 2 * Grand(ss)` |
| off W2 `R3_whole(ss[n]);` | ✗ postcondition `ensures Grand(DblEach(ss)) == 2 * Grand(ss)` |
| off W2 `assert DblEach(ss)[..n] == DblEach(ss[..n]);` | ✗ postcondition `ensures Grand(DblEach(ss)) == 2 * Grand(ss)` |

## Traps

- **The prefix counts are not equal.** `Count(Fall(c)[..k]) == Count(c[..k])` is false for some `c`
  and `k`, so no number of asserts proves it (R4). The error is the same as for a missing step.
- **`Fall(c)[..k]` is not `Fall(c[..k])`.** The cut removes the cell above it. An assert that says
  they are equal fails with "assertion might not hold" (W1). `FallGrid(g)[..n] == FallGrid(g[..n])`
  is true, because no column looks at another (R5).
- **Every new cell reads the old column.** An update in place, from the floor up, would be a
  different rule. `NewCell(c, i)` never mentions `Fall`.
- **The ends of the column.** `c[k]` exists only for `k < |c|`, and `c[k - 1]` only for `k > 0`. Test
  the range to the left of the read: `k < |c| && c[k]`.
- **`{:induction false}` on both spec lemmas.** Dafny does no induction on them by itself, so
  `GridConserves` needs its recursive call written out. A lemma of your own has no such attribute,
  but its recursive call is needed too: here the automatic induction does not find it.
- **Induct on the end that the function peels off.** `Count` and `Total` take off the last element.
  An induction on `g[1..]` leaves the postcondition unproved.
- **Another correct route.** Induction on `c` without its last cell also works, with no lemma of
  your own: compare `Fall(c)` with `Fall` of the shorter column, in two cases. If you find it, it is
  a full solution. The prefix lemma is the method that carries over to other moving quantities.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sequence from a rule | `seq(\|s\|, i requires 0 <= i < \|s\| => e)`; length and elements are known | R1 |
| unfold a last-element recursive function on a prefix | `assert t[..k][..k - 1] == t[..k - 1];` | R2 |
| a fact about every prefix | `lemma P(s, k) requires k <= \|s\|`, the call `P(s, k - 1)` under `if k > 0`, one R2 step per side | R3 |
| from the prefix of full length to the whole | `P(s, \|s\|); assert s[..\|s\|] == s;` and the same for the result | R3 |
| a claim that holds only at the end | put the difference into the `ensures` as a term that is 0 at the end | R4 |
| a quantity that moves between neighbours | the term is what crosses the cut at `k` | W1 |
| cut before or after an element-wise function | `assert F(ss)[..n] == F(ss[..n]);` | R5 |
| a fact about each list, for the sum over all lists | the call on `ss[..n]`, the lemma at `ss[n]`, the R5 step | W2 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
