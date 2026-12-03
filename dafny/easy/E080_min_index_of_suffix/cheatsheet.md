# E080 · Index of the minimum of a suffix: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with an out-parameter, `requires`/`ensures`, `if`, arrays
(`a.Length`, `a[i]`), `for` loops with invariants (E007) and bounded `forall` quantifiers (E008).
**New here:** a scan that starts at a parameter `lo`, a result that is a position (an index), and
the "best so far" invariant about a candidate that moves.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E080` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the missing fact out of the loop |
| index out of range | `a[m]` with `m` not known to be in `0 .. a.Length - 1`; inside an invariant too | a range invariant on `m`, written before every invariant that reads `a[m]` (R2) |
| this loop invariant could not be proved on entry | the invariant is false at the first `j` | start values that make it true: `m := lo` and the scan from `lo + 1` (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | update the candidate in the body, or a stronger invariant |
| lower bound must not exceed upper bound | `for j := x to y` where `x <= y` is not known before the loop | a `requires` (or fact) giving `x <= y` (R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `m :\| P(m);` where the verifier cannot show some `m` satisfies `P` | compute `m` with a loop instead |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `MinIndex`

Statement: for an array `a` and a start index `lo` with `0 <= lo < a.Length`, return a position `m`
of a smallest element of the suffix `a[lo], …, a[a.Length - 1]`. The first `ensures` says `m` is a
position in the suffix (which also keeps `a[m]` in the second in range), the second that `a[m]`
is at most every element there. Together they pin `m` to a smallest position of the suffix.

### Scanning a suffix

**R1 · `for j := lo + 1 to n`** (a scan that starts at a parameter) changes the **goal list**.
Before the loop the verifier must know `lo + 1 <= n`; otherwise it reports "lower bound must not
exceed upper bound" (in the exercise the `requires` gives it). In the body it knows
`lo + 1 <= j < n` by itself. Each invariant is proved at the first `j`, which is `lo + 1`, so
element `lo` is handled before the loop (`c := 1` in the guide, `m := lo` in the exercise). After
the loop the invariants hold at `j = n`. Placeholders: `s: seq<int>`, `lo: nat` with `lo < |s|`,
the counter `c` of the suffix's elements.

| Experiment | Verifier |
|---|---|
| off R1 `invariant c == j - lo` | ✗ postcondition `ensures c == \|s\| - lo` |
| probe `assert lo + 1 <= j < \|s\|;` | ✓ known |
| probe `assert c == j;` | ✗ unknown |

The second probe fails because the scan does not start at 0: the counter is `j - lo`, not `j`.

### A position as the result

**R2 · a range invariant on an index variable** (`invariant lo <= p < j`) changes the **context**
of every pass. A loop forgets what it changes, so without it the verifier knows nothing about `p`
in the loop, and every `s[p]` is "index out of range", the ones inside later invariants included.
After the loop it gives `p`'s range at `j = n`. Invariants are checked in order: one that reads
`s[p]` may do so only because an earlier one bounds `p`, so the range invariant comes first.
Placeholders: `s: seq<int>`, `lo: nat`, `p` the position of the latest even element scanned.

| Experiment | Verifier |
|---|---|
| off R2 `invariant lo <= p < j` | ✗ postcondition `ensures lo <= p < \|s\| && Even(s[p])` · ✗ index `invariant Even(s[p])` |
| probe `assert p < \|s\|;` | ✓ known |

### The best so far

**R3 · "the candidate beats everything scanned"**, `invariant forall k :: lo <= k < j ==> R(k, best)`,
changes the **goal list**: proved at `j = lo + 1` (only `k = lo`, the start candidate itself), kept
by each pass, and the `ensures` at `j = n`. When the candidate moves to element `j`, the facts in
the invariant are about the old candidate; the verifier chains them by itself
(`|rows[k]| <= |old best| < |rows[j]|`), so no extra step is needed. Before the comparison it does
not know how element `j` relates to the candidate. Placeholders: `rows: seq<seq<int>>`, `lo: nat`,
`best` the longest row scanned so far.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: lo <= k < j ==> \|rows[k]\| <= \|best\|` | ✗ postcondition `ensures forall k :: lo <= k < \|rows\| ==> \|rows[k]\| <= \|best\|` |
| probe `assert \|rows[j]\| <= \|best\|;` | ✗ unknown |
| probe `assert forall k :: lo <= k < j ==> \|rows[k]\| < \|rows[j]\|;` | ✓ known |

The exercise combines R2 and R3: the candidate is a position `m` (R2), and the invariant compares
`a[m]` with every scanned element (R3), so it reads `a[m]` and needs R2's range first.

## Traps

- **Range invariant first.** The "best so far" invariant reads `a[m]`. Written above the range
  invariant, it fails with "index out of range", even though both are true.
- **Start the scan at `lo + 1`, with `m := lo`.** `m < j` must hold at the first `j`, and `m = lo`
  is already the candidate. Starting at `j := lo` or `j := 0` fails "on entry" on the range
  invariant; scanning from 0 would also let `m` leave the suffix.
- **`m :| lo <= m < a.Length && forall k :: …` does not work.** Dafny cannot show such an `m`
  exists ("cannot establish the existence of LHS values …"): that existence is what the loop
  proves.
- **`a[j] < a[m]` or `a[j] <= a[m]`** both verify: the spec allows any smallest position.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| scan a suffix after its first element | `m := lo;` then `for j := lo + 1 to a.Length invariant … { … }` | R1 |
| the loop's start must not exceed its end | `lo + 1 <= n` known before the loop (a `requires`) | R1 |
| a position that the loop moves | `invariant lo <= m < j`, before any invariant that reads `a[m]` | R2 |
| the candidate is at most every scanned element | `invariant forall k :: lo <= k < j ==> a[m] <= …` | R3 |
| move the candidate | `if a[j] < a[m] { m := j; }` (the verifier chains the old comparisons) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
