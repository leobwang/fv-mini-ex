# H042 · Longest common subsequence: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences, and the 1-D invariant "every entry written so far is right" (M020). **New here:** 2-D
arrays (`array2`), nested loops over a table, triggers on quantifiers (`{:trigger}`), a loop's own
`modifies` clause, arrays created with an initializer function (`new nat[n](k => 2 * k)`), and
induction on two arguments with several recursive lemma calls under `{:induction false}`.

**Symbols.** `T[p, q]` is the cell of the table `T` in row `p`, column `q`. `LCS(a, b, i, j)` is the length of a longest common subsequence of the prefixes
`a[..i]` and `b[..j]` (a subsequence keeps elements in order but may skip some). The guide uses
`Scs(s, t, i, j)`, the length of a shortest common supersequence of `s[..i]` and `t[..j]` (a
shortest sequence that has both as subsequences), and `Binom(i, q)`, the binomial coefficient
"i choose q".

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H042` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact; in a lemma under `{:induction false}`, a recursive call (R6) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next index | a missing invariant (often in the inner loop, R3), or a missing `modifies` on the loop (R5) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | write the cells the invariant covers before the loop (`cur[0] := 0`), or fix the start index |
| assertion might not hold | the asserted fact is not known there | the invariant that would supply it |
| Verification out of resource (+ the method's name) | the verifier gave up within its budget: usually quantifier instances multiplying | put a `{:trigger}` on the table quantifiers (R4) |
| out-parameter '…' might be uninitialized | a result is never assigned (the stub) | assign it on every path |

---

## Part 1 · `LCSLength`

Statement: return `LCS(a, b, |a|, |b|)`, computed bottom-up in an `(|a| + 1) × (|b| + 1)` table
`T` with `T[i, j] == LCS(a, b, i, j)`, filled row by row.

### The table

**R1 · `T := new nat[r, c]`** changes the **context**: `T` is a fresh `array2<nat>` with
`T.Length0 == r` rows and `T.Length1 == c` columns, indexed `T[i, j]` with `0 <= i < r`,
`0 <= j < c`. Its cells hold arbitrary values of the element type (any `nat`), not `0`, so every
cell the proof uses must be written. Writing `T[i, j] := v` makes `T[i, j] == v` and leaves every
other cell unchanged. Placeholders: `r c: nat`, both positive.

| Experiment | Verifier |
|---|---|
| probe `assert T.Length0 == r && T.Length1 == c;` | ✓ known |
| probe `assert fresh(T);` | ✓ known |
| probe `assert T[0, 0] == 0;` | ✗ unknown |
| off R1 `T[r - 1, c - 1] := 5;` | ✗ postcondition `ensures T[r - 1, c - 1] == 5` |

### Filling a row

**R2 · the row invariant** `forall q :: 0 <= q < j ==> T[k, q] == F(k, q)` changes the **goal
list**, exactly as the 1-D "every entry written so far is right" invariant: it holds at `j = 0`,
writing `T[k, j]` keeps it, and at `j = T.Length1` it is the whole row. Placeholders: a table
`T` (with `modifies T`), a row `k < T.Length0`, the rule `F(k, q) = k + q`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall q :: 0 <= q < j ==> T[k, q] == k + q` | ✗ postcondition `ensures forall q :: 0 <= q < T.Length1 ==> T[k, q] == k + q` |

### Nested loops

**R3 · a loop inside a loop** changes the **goal list** of the inner loop. The inner loop writes
`T`, so at its start the verifier forgets every fact about `T`'s cells, the outer invariant "rows
`0 .. i - 1` are filled" included. The inner loop repeats it as its own invariant, next to the R2
invariant for row `i`. When the inner loop ends (`j = c`), the two give the outer invariant at
`i + 1`. Inside the inner loop the rows above are then available, which is what a recurrence
reads. Placeholders: `r c: nat`, the rule `T[p, q] == p * q`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall p, q :: 0 <= p < i && 0 <= q < c ==> T[p, q] == p * q` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < i && 0 <= q < c ==> T[p, q] == p * q` |
| probe `assert i > 0 ==> T[i - 1, j] == (i - 1) * j;` | ✓ known |

Without the inner copy, the outer invariant is "not maintained": after the inner loop the
verifier no longer knows anything about rows `0 .. i - 1`.

### Triggers on the table invariants

**R4 · `{:trigger T[p, q]}`** after `forall p, q` changes the **context**: the verifier uses the
fact `forall p, q :: … ==> T[p, q] == F(p, q)` only for the cells `T[p, q]` that occur in the
proof. Without it, the terms `F(p, q)` are triggers too: each unfolding of the recursive `F`
creates new `F` terms, each new term creates a new instance of the fact, and the proof runs
**out of resource**. The entry fills an `Scs` table column by column (the exercise goes row by
row); the step is the trigger, written on its own line so that it can be toggled. Placeholders:
`s t: seq<int>`, the table `T` of size `(|s| + 1) × (|t| + 1)`.

| Experiment | Verifier |
|---|---|
| off R4 `{:trigger T[p, q]}` | ✗ out of resource `method R4_trigger` |

R4 is also the worked combination for this part: a fresh table (R1), a nested fill whose inner
loop repeats the outer invariant (R3) next to the invariant for the current column (R2), and the
triggers (R4). Swap rows and columns, and the recurrence, for the exercise.

## Part 2 · `LCSTwoRows` (milestone)

Statement: the same answer with only the previous row: `O(|b|)` memory instead of a table.

### A loop's own frame

**R5 · `modifies cur` on a loop** changes the **goal list**: the loop may write only `cur`, so
every other object keeps its contents across the loop. Without it, a loop may write any array the
method allocated (here `prev`), and facts about those arrays are forgotten after the loop.
`new nat[n](k => e)` creates an array whose cell `k` is `e` for every `k`, and the verifier
knows that at once. Placeholders: `n: nat`, two arrays `prev` and `cur` allocated in the method.

| Experiment | Verifier |
|---|---|
| probe `assert forall q :: 0 <= q < n ==> prev[q] == 2 * q;` | ✓ known |
| off R5 `modifies cur` | ✗ postcondition `ensures forall q :: 0 <= q < n ==> prev[q] == 2 * q` |

### Worked combination

**W1 · R5 + R2:** row `r` of Pascal's triangle, keeping only the previous row. The outer loop's
invariant says `row` holds Pascal row `i - 1`. The inner loop fills a new array `cur`: `cur[0]` is
written before it, `modifies cur` (R5) keeps `row`'s contents, and the R2 invariant says `cur` is
right left of `j`. Then `row := cur` moves one row down.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall q :: 0 <= q <= n ==> row[q] == Binom(i - 1, q)` | ✗ postcondition `ensures forall q :: 0 <= q <= n ==> row[q] == Binom(r, q)` · ✗ invariant maintained `invariant forall q :: 0 <= q < j ==> cur[q] == Binom(i, q)` |
| off W1 `modifies cur` | ✗ invariant maintained `invariant forall q :: 0 <= q < j ==> cur[q] == Binom(i, q)` |
| off W1 `invariant forall q :: 0 <= q < j ==> cur[q] == Binom(i, q)` | ✗ invariant maintained `invariant forall q :: 0 <= q <= n ==> row[q] == Binom(i - 1, q)` |

Without `modifies cur`, the error is on the `cur` invariant, not on `row`'s: the verifier no longer
knows what `row[j - 1] + row[j]` is.

## Part 3 · `LCSBound` (milestone)

Statement: `LCS(a, b, i, j) <= i && LCS(a, b, i, j) <= j`: a common subsequence is no longer than
either prefix. The lemma carries `{:induction false}`, so its proof is the calls you write.

### Induction on two arguments

**R6 · a recursive lemma call under `{:induction false}`** changes the **context**: the lemma's
`ensures` at the smaller arguments becomes known (an induction hypothesis). A function of two
arguments that unfolds to **several** smaller pairs needs one call per pair the unfolding mentions.
`Binom(i, q)` unfolds to `Binom(i - 1, q - 1)` and `Binom(i - 1, q)`: two calls. Without
`{:induction false}` Dafny would try the induction by itself. Placeholders: `i q: nat` with
`q > i`.

| Experiment | Verifier |
|---|---|
| probe `assert Binom(i - 1, q) == 0;` | ✗ unknown |
| off R6 `R6_binom_zero(i - 1, q - 1);` | ✗ postcondition `ensures Binom(i, q) == 0` |
| off R6 `R6_binom_zero(i - 1, q);` | ✗ postcondition `ensures Binom(i, q) == 0` |

Either call alone is not enough: each covers one of the two `Binom` terms of the unfolding. In the
exercise the cases of `LCS` play the role of `Binom`'s one recursive case: the equal case mentions
one smaller pair, the other case two.

## Traps

- **`LCS` is ghost** (for the specification only). `len := LCS(a, b, |a|, |b|);` is rejected before
  verification: "a call to a ghost function is allowed only in specification contexts". `Max` is
  compiled, so the code may call it.
- **The check does not see the table.** A compiled copy of `LCS` that ensures the same value also
  verifies, but it takes exponential time and skips every invariant of this problem.
- **"Out of resource"? Trigger the table invariants** with `{:trigger T[p, q]}` (R4). If `LCS(…)`
  terms trigger them too, every unfolding of `LCS` spawns new instances. This is why the GOAL asks
  for explicit triggers.
- **The effect is fragile.** On the reference solution, removing the trigger from both copies of
  the rows-above invariant runs out of resource, but removing it from only one still verifies, and
  so does the untriggered version that writes `T[i, j]` directly instead of through a local `v`.
  Keep the triggers on both copies rather than relying on luck.
- **The inner loop forgets the rows above** (R3). Repeat the outer invariant in the inner loop, or
  both the outer invariant and every fact about earlier cells are lost.
- **A new array's cells are arbitrary, not 0** (R1). Row 0 and column 0 must be written too, either
  by the main loops (start them at 0) or before them.
- **Off by one in the bounds.** The table has `|a| + 1` rows and `|b| + 1` columns; `for i := 0 to
  m + 1` covers `i = 0 … m`. The answer is `T[m, n]`.
- **`assert v == LCS(a, b, i, j);` is a check, not a step:** the verifier unfolds `LCS` one level by
  itself, so the solution still verifies without it. It turns a vague "invariant not maintained"
  into an error at the cell that is wrong.
- **Milestone: write `cur[0]` before the inner loop.** Without it the row invariant fails "on
  entry"; without `modifies cur` it is "not maintained" (R5).
- **Milestone `LCSBound`: `{ }` would verify without `{:induction false}`.** Dafny finds this
  induction by itself; the attribute turns that off so that the exercise is the calls (R6). One
  call per `LCS` term of the case: leaving out any one fails the `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (an invariant, a
  trigger, a frame), not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a 2-D table with r rows, c columns | `var T := new nat[r, c];` then `T[i, j]`, `T.Length0`, `T.Length1` | R1 |
| every cell written so far in row k is right | `invariant forall q :: 0 <= q < j ==> T[k, q] == …` | R2 |
| every row above i is right | `invariant forall p, q :: 0 <= p < i && 0 <= q <= n ==> T[p, q] == …` | R3 |
| keep outer facts about T inside an inner loop that writes T | repeat the outer invariant in the inner loop | R3 |
| stop "out of resource" from a table invariant | `forall p, q {:trigger T[p, q]} :: …` | R4 |
| a loop that writes only one array | `for j := 1 to n + 1 modifies cur invariant … { … }` | R5 |
| an array filled by a rule | `new nat[n](k => f(k))`, e.g. `new nat[n + 1](_ => 0)` | R5 |
| keep only the previous row | `prev := cur;` at the end of each pass, `modifies cur` on the inner loop | W1 |
| induction on (i, j) for a two-argument recursion | `lemma {:induction false} L(i, j) { if … { L(i - 1, j); L(i, j - 1); } }`, one call per smaller pair | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
