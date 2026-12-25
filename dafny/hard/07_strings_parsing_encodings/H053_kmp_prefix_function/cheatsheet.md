# H053 · KMP prefix function: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` and `while` loops with
invariants, arrays, sequences and slices. M020: an array-filling invariant
`forall k :: 0 <= k < i ==> p[k] == …`. M090: borders, `IsBorder`, `Extend`, a prefix of a prefix
`assert s[..j][..k] == s[..k];`, and the downward search with "nothing above works". **New here:**
lemmas called by frozen code (hooks) whose contracts you write, loop invariants written as the
bodies of predicates that the frozen loops name, an inner loop that forgets an array because it
calls a lemma, a search invariant restricted to candidates, and a `forall` statement over a named
slice.

**Words.** A **border** of a string `t` is a string that is both a prefix and a suffix of `t`;
`IsBorder(t, k)` says `t` has one of length `k`. A **proper** border is shorter than `t`.
`LongestProperBorder(t, v)`: `v` is the longest proper border's length. The **prefix function**
of `s` is `pi[i]` = the longest proper border length of `s[..i + 1]`. For `s = "aabaaab"`,
`pi = [0, 1, 0, 1, 2, 2, 3]`: `s[..7] = "aabaaab"` ends and starts with `"aab"`. **KMP** fills `pi`
left to right: the candidates for `pi[i]` are `j + 1` for the borders `j` of `s[..i]`, and those
borders, longest first, are `pi[i - 1]`, `pi[pi[i - 1] - 1]`, … (a border of a border is a border).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H053` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of a lemma or method, what the verifier knows does not imply that `ensures` | a lemma call or `assert` that supplies the fact (R1, R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at a call, often a frozen one, the caller does not know that `requires` of the hook | a conjunct of `Search` that supplies it, or a weaker `requires` (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | a hook `ensures` that gives it (R1), or the outer facts restated in the inner loop's invariant (R2) |
| this loop invariant could not be proved on entry | the invariant is false, or unknown, before the first pass | an outer invariant that implies it at the start |
| Related location: this proposition could not be proved | the invariant that failed is a predicate (`Filled`, `Search`): the error sits on the frozen `invariant` line, and this location is the conjunct of the predicate's body that failed | fix that conjunct, or the fact that should supply it |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary `k` | the lemma call per `k` (R4) |
| Warning: Could not find a trigger for this quantifier | a `forall` (statement or expression) has no term Dafny picks by itself, e.g. only `IsBorder(s[..i + 1], k)`: the automatic trigger selection skips terms that contain arithmetic such as `i + 1`. Warnings fail the file | name the slice: `ghost var t := s[..i + 1];` (R4), or give the trigger yourself: `{:trigger IsBorder(s[..i + 1], k)}` is accepted |
| cannot prove termination; try supplying a decreases clause for the loop | (the stub) Dafny guesses the measure `j` but cannot show `pi[j - 1] < j` | `Filled` restated in `Search` gives it; no `decreases` needed (none can be added: the loop is frozen) |
| upper bound below lower bound or above length of sequence | a slice such as `s[..q + 1]` or `s[..i]` in a predicate body is not known to fit in `s`. A predicate body must be well formed for every argument | a bounds conjunct in front of it (`i <= \|s\|`, `j < i < \|s\|`) |
| index out of range | an index such as `s[i]` or `pi[q]` is not known to be in bounds | a bounds conjunct in `Filled` or `Search` (`\|pi\| == \|s\|`, `j < i < \|s\|`) |

---

## Part 1 · `PrefixFunction` and its hooks

Statement: `PrefixFunction` returns `pi` with one entry per character, each the longest proper
border length of the prefix ending there. Its code is the frozen KMP loop, invariants included:
the outer loop's invariant is `Filled(s, pi[..], i)` and the inner loop's is
`Search(s, pi[..], i, j)`, two ghost predicates whose bodies you write (`pi[..]` is the array's
contents as a sequence). Write each body as the conjunction of the invariants you would put on
that loop, bounds first. The code also calls two lemmas you write, `Fallback` and `Final`. Every
proof step lives in those lemmas: the method's body takes no `assert`.

### Lemmas called by frozen code

**R1 · a hook: a lemma called by code you may not change** changes the **context** on both sides
of the call, and its contract is yours. Its `requires` is known inside the lemma (what the proof
may use) and is a **goal** at the call: the caller must know it there, from its invariants and
guard. Its `ensures` is what the caller learns after the call, and nothing else the lemma proved.
So write the `requires` from what the call site knows, and the `ensures` from what the code after
it needs (an invariant to keep, the next call's `requires`). Placeholders: `Spaces(w)`, the number
of spaces in `w`; the frozen caller `R1_count`, which counts spaces with a running count `c`; the
hook `R1_Step(s, i, c)`.

| Experiment | Verifier |
|---|---|
| off R1 `requires c == Spaces(s[..i])` | ✗ postcondition `ensures c + (if s[i] == ' ' then 1 else 0) == Spaces(s[..i + 1])` |
| off R1 `ensures c + (if s[i] == ' ' then 1 else 0) == Spaces(s[..i + 1])` | ✗ invariant maintained `invariant c == Spaces(s[..i])` · ✗ invariant maintained `invariant c == Spaces(s[..j])` |
| probe `assert c + (if s[i] == ' ' then 1 else 0) == Spaces(s[..i + 1]);` | ✗ assertion `assert c + (if s[i] == ' ' then 1 else 0) == Spaces(s[..i + 1]);` |

The second row also hits R2's two methods, which call the same hook: without its `ensures`, every
caller loses the fact. The probe sits just before the call: there the fact is not known yet.

### The inner loop

**R2 · a call inside an inner loop** changes the **context** of that loop: Dafny treats a loop whose
body calls a method or a lemma as one that may write the heap, so at its head it forgets every cell
of every array the method allocated, even one nothing writes. The outer loop's facts about that
array are gone after the inner loop, and the miss is reported on the outer invariant. Two fixes:
restate the outer invariant in the inner loop (`R2_restate`), or declare that the inner loop
writes nothing with `modifies {}` (`R2_frame`). Without the call, the inner loop keeps the array
by itself. Placeholders: an array `b` with `b[k] == Spaces(s[..k])`, filled by an outer loop whose
inner loop recounts with R1's hook.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < i ==> b[k] == Spaces(s[..k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> b[k] == Spaces(s[..k])` |
| off R2 `modifies {}` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> b[k] == Spaces(s[..k])` |

The failing line is the OUTER invariant in both rows: the inner loop is fine on its own, but the
outer loop can no longer show the old entries of `b` are still right. In the exercise the inner
loop calls `Fallback`, so it forgets `pi`, and `Fallback`'s own `requires` needs the entry
`pi[j - 1]`. The loop is frozen, so `modifies {}` is not available there: restate, by making
`Filled(s, pi, i)` a conjunct of `Search`. The frozen `invariant Search(s, pi[..], i, j)` passes
`pi[..]` for that purpose.

**R3 · a downward search that tests only candidates** changes the **goal list**. M090's search
stepped down by one, with the invariant "nothing above works". A search that jumps over positions
can only claim "every **candidate** above `j` has failed": the invariant is restricted to
candidates. It is kept because the candidate `j` failed the guard and the positions jumped over are
not candidates. Written for every position, it is false, and the probe shows the verifier rejects
it. Placeholders: the candidates are the even positions of `t`, the search jumps `j := j - 2`, and
fails when `t[j] != x`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: j < k < \|t\| && k % 2 == 0 ==> t[k] != x` | ✗ postcondition `ensures forall k :: j < k < \|t\| && k % 2 == 0 ==> t[k] != x` |
| probe `invariant forall k :: j < k < \|t\| && k >= 0 ==> t[k] != x` | ✗ invariant maintained `invariant forall k :: j < k < \|t\| && k >= 0 ==> t[k] != x` |

In the exercise the candidates are the lengths `k` with `IsBorder(s[..i], k)`, and the jump goes
from `j` to `pi[j - 1]`. Unlike R3's `j - 2`, the verifier cannot see by itself that the lengths
jumped over are not candidates: that is `Fallback`'s job (R4).

### Ruling out a range

**R4 · a `forall` statement `forall k | R(k) ensures Q(k) { … }`** changes the **context**: its
body proves `Q(k)` for one arbitrary `k` (here by one lemma call), and afterwards
`forall k :: R(k) ==> Q(k)` is known. That is how a lemma says "no length in this range is a
border". Name the slice first. A quantifier over `Sq(s[..n + 1], k)` gets no trigger by itself:
Dafny's automatic trigger selection skips terms that contain arithmetic such as `n + 1`, even
outside the bound variable. Dafny then warns "Could not find a trigger for this quantifier", and
warnings fail the file. With `ghost var t := s[..n + 1];` the term `Sq(t, k)` is a trigger. A
trigger you write yourself may contain the arithmetic: Dafny accepts it. Placeholders: `Sq(t, k)`, "t starts
with a block of k characters written twice"; the lemma `SqCut`; `NoSq(t, lo)`, "no size between
`lo` and `|t|` gives a square".

| Experiment | Verifier |
|---|---|
| off R4 `if 2 * k <= n + 1 { SqCut(s, n + 1, k); }` | ✗ forall postcondition `ensures !Sq(t, k)` |
| probe `forall k \| lo < k < n + 1 ensures !Sq(s[..n + 1], k) { if 2 * k <= n + 1 { SqCut(s, n + 1, k); } }` | ✗ unknown: no verification error, but the warning "Could not find a trigger for this quantifier" fails the file |

In the exercise: `Fallback` rules out the lengths strictly between `pi[j - 1]` and `j` with one
`BorderOfBorder` call per length (and one call for `pi[j - 1]` itself, which the `forall` does not
cover: that length is a border), and `Final` rules out the lengths above `r` with one `Extend` call
per length, over `ghost var t := s[..i + 1];`. `{:trigger IsBorder(s[..i + 1], k)}` on the `forall`
also works (measured).

## Part 2 · The MILESTONEs `BorderOfBorder` and `Extend`

Statement: `BorderOfBorder`: when `j` is a border length of `t` and `k <= j`, `k` is a border of
`t` exactly when it is a border of `t[..j]`. `Extend` is M090's lemma. Both are slice algebra from
M090 (a prefix of a prefix, a slice without its last character); no new entry. `BorderOfBorder`
needs a single prefix-of-a-prefix assert; the suffix sides are equal with no step.

## Traps

- **The inner loop forgets `pi`** (R2), although it writes nothing: it calls `Fallback`. Without
  `Filled(s, pi, i)` restated inside `Search`, the error appears on the OUTER invariant and at the
  `Fallback` call, not where the fact went missing.
- **The method is frozen whole, invariants included.** Your invariants are the bodies of `Filled`
  and `Search`. A step the method needs, such as an `assert`, has to be a hook's `ensures` (R1) or
  a conjunct of one of the two predicates.
- **Don't name `Filled`'s bound variable `i`.** Copying the second `ensures` into `Filled` as it
  stands gives `forall i :: 0 <= i < i ==> …`: the bound `i` shadows the parameter, Dafny accepts
  it silently, and the conjunct says nothing. Rename it (`q`).
- **A predicate body must be well formed for every argument.** `s[..q + 1]` and `pi[q]` in
  `Filled`, `s[..i]` and `s[i]` in `Search` need bounds conjuncts in front of them, although the
  frozen code never uses the predicates out of range.
- **A hook's contract has two failure modes.** A `requires` the call site cannot show: "a
  precondition for this call could not be proved" at the frozen call. An `ensures` too weak for
  what follows: invariant errors in the method. Write each from its call site (R1).
- **Only borders count** in the "what failed" invariant (R3): a length between `j` and `i` that is
  not a border of `s[..i]` was never tried.
- **`forall` over `s[..i + 1]` has no trigger.** Name the slice (`ghost var t := s[..i + 1];`) or
  give `{:trigger IsBorder(s[..i + 1], k)}` (R4). The warning fails the file, though nothing
  else is wrong.
- **No `decreases` is needed.** The stub's "cannot prove termination" disappears once `Filled`
  restated in `Search` gives `pi[j - 1] < j`.
- **Dafny reports at most five errors per method.** With `Filled` missing its entries conjunct,
  the inner invariant's entry errors and the `Fallback` precondition errors fill the five, and the
  postcondition error is not shown. Fix the errors you see first.
- **Dafny splits `&&`.** An invariant or `ensures` `A && B` is reported per half: two "on entry"
  errors on one line mean both halves fail.
- **`r == 0` is a real case.** When `j == 0` and `s[0] != s[i]`, `Final` must still show no length
  `1 … i` is a border of `s[..i + 1]`; `Extend` at `k == 1` uses `IsBorder(s[..i], 0)`.
- **No `{:induction}` attribute is involved.** Nothing here is recursive and no spec lemma is
  frozen, so Dafny's automatic induction has nothing to prove for you.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a hook's contract | `requires` = what the call site knows; `ensures` = what the code after it needs | R1 |
| invariants that a frozen loop names as a predicate | the predicate's body: the invariants joined by `&&`, bounds first | |
| keep outer facts about an array through an inner loop that calls a lemma | restate the outer invariant in the inner loop (here `Filled(s, pi, i)` inside `Search`), or `modifies {}` on it | R2 |
| "every candidate above `j` has failed" | `invariant forall k :: j < k < top && Cand(k) ==> !Ok(k)` | R3 |
| "nothing in this range is a border" | `forall k \| lo < k < hi ensures !P(t, k) { Lemma(…, k); }` | R4 |
| a trigger for a slice with arithmetic | `ghost var t := s[..i + 1];`, then quantify over `P(t, k)` | R4 |
| a border of a border | `assert t[..j][..k] == t[..k];` (M090's R1) | |
| grow a border by one character | `Extend(s, i, k)` (M090) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy: `tools/check-file <copy>` | |
