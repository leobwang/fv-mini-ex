# E035 · Integer range: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions with `ensures` (a body that is one expression); the type `seq<int>` of
finite sequences of integers, sequence literals `[1, 2]` and `[]`, length `|s|` and indexing `s[i]`
(valid for `0 <= i < |s|`). **New here:** the seq comprehension `seq(n, f)`, lambdas `i => e`, and
lambdas with a precondition `i requires P => e`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E035` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing at `seq` (+ related location: the `ensures`) | the sequence the body builds has the wrong length (first argument) or a wrong element (the lambda's body) | fix the length or the element expression |
| index out of range, pointing at an `s[…]` inside a lambda | the lambda's body indexes `s` with an index not known to be in `0 .. \|s\| - 1` | give the lambda a precondition: `i requires 0 <= i < n => …` |
| all sequence indices must be in the domain of the initialization function, pointing at `seq` | the lambda's `requires` is false for some index `i` with `0 <= i < n` that `seq(n, …)` uses | make the precondition `0 <= i < n` (or weaker) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Range`

Statement: `Range(lo, hi)` is the sequence `lo, lo + 1, …, hi - 1`: length `hi - lo`, element `i`
equal to `lo + i`.

### The seq comprehension

**R1 · `seq(n, f)` with a lambda `i => e`** changes the **context**: afterwards the verifier knows
the sequence has length `n` and, for every `k` with `0 <= k < n`, element `k` is `f(k)`. The lambda
`i => e` is an anonymous function: `i` is the index, `e` the element at that index.
`(i: int) => e` states the parameter's type, and a lambda is a value that can be applied like a
function. To probe inside a function body, put `assert F;` in front of the expression.
Placeholders: `n: nat`, the element `2 * i + 1` (the odd numbers 1, 3, 5, …),
`ensures forall k :: 0 <= k < n ==> R1_Odds(n)[k] == 2 * k + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert \|seq(n, i => 2 * i + 1)\| == n;` | ✓ known |
| probe `assert forall k :: 0 <= k < n ==> seq(n, i => 2 * i + 1)[k] == 2 * k + 1;` | ✓ known |
| probe `assert seq(3, i => 2 * i + 1) == [1, 3, 5];` | ✓ known |
| probe `assert ((x: int) => 2 * x + 1)(4) == 9;` | ✓ known |
| off R1 `+ 1` | ✗ postcondition `ensures forall k :: 0 <= k < n ==> R1_Odds(n)[k] == 2 * k + 1` |

## Part 2 · `Reversed`

Statement: `Reversed(s)` has the same length as `s`, and its element `i` is the element of `s` that
far from the end: `s[|s| - 1 - i]`.

### A lambda with a precondition

**R2 · `i requires P => e`** changes the **context** inside `e`: there `P` is known. Every index in
`e` must be provably in bounds. Without the `requires`, `i` is any `int`, and `s[i + 1]` may be out
of range. Inside `seq(n, …)` the precondition is usually `0 <= i < n`, which `seq` checks for every
index it uses. Both bounds matter (the probe drops the upper one). Placeholders: `s: seq<int>`
with `|s| >= 1`, the gaps `s[i + 1] - s[i]` between neighbours,
`ensures forall k :: 0 <= k < |s| - 1 ==> R2_Gaps(s)[k] == s[k + 1] - s[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert \|seq(\|s\| - 1, i requires 0 <= i => s[i + 1] - s[i])\| == \|s\| - 1;` | ✗ index `s[i + 1] - s[i]` |
| off R2 `requires 0 <= i < \|s\| - 1` | ✗ index `=> s[i + 1] - s[i])` · ✗ index `=> s[i + 1] - s[i])` |

Without the step there are two errors on the same line, one for `s[i + 1]` and one for `s[i]`:
neither index is known to be in bounds.

## Traps

- **Indexing inside a lambda needs bounds.** `seq(|s|, i => s[i])` is rejected with "index out of
  range": the lambda alone does not know that `seq` calls it only with `0 <= i < |s|`. Write
  `i requires 0 <= i < |s| => s[i]`.
- **The precondition must allow every index `seq` uses.** `seq(n, i requires 0 <= i < n - 1 => …)`
  is rejected with "all sequence indices must be in the domain of the initialization function".
- **The first argument is the length, not the last index.** `seq(n, f)` has the elements
  `f(0), …, f(n - 1)`; `seq(n + 1, f)` would add `f(n)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sequence of length `n` whose element `i` is `e` | `seq(n, i => e)` | R1 |
| a function value | `i => e`, or `(i: int) => e` with the type | R1 |
| what Dafny knows about `seq(n, f)` | length `n`; element `k` is `f(k)` for `0 <= k < n` | R1 |
| a lambda that indexes a sequence `s` | `seq(n, i requires 0 <= i < n => s[…])` | R2 |
| probe inside a function body | `assert F;` in front of the expression | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
