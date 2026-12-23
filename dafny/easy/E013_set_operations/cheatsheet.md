# E013 · Set filter and symmetric difference: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `ensures` (a body that is one expression), the type
`set<int>` of finite sets of integers, set literals `{1, 2}` and `{}`, and membership `x in A` /
`x !in A`. **New here:** the set comprehension `set x | R`, and the set
operators union `+`, intersection `*`, difference `-` and subset `<=`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E013` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing into a function body (+ related location: the `ensures`) | the set the body builds does not have exactly the members the `ensures` describes | add the missing filter or operator |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'x' | the range of `set x \| R` does not bound `x`, so the set could be infinite (a resolution error: nothing is verified) | add a bounding conjunct such as `x in s` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Positives`

Statement: `Positives(s)` holds exactly the elements of `s` that are greater than `0`.

### The set comprehension

**R1 · `set x | R`** changes the **context**: afterwards the verifier knows, for every `y`, that
`y` is in the set exactly when `R` holds with `x := y`. The range `R` must **bound** `x`
(`x in A`, `0 <= x < n`); otherwise the file does not resolve ("the result of a set comprehension
must be finite"). Further conjuncts joined with `&&` filter. The bound may sit in any conjunct
(`x % 2 == 0 && x in A` is accepted too). To probe inside a function body, put `assert F;` in
front of the expression. Placeholders: `A: set<int>`, the filter `x % 2 == 0`,
`ensures forall x :: x in R1_Evens(A) <==> x in A && x % 2 == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert forall y :: y in (set x \| x in A && x % 2 == 0) <==> y in A && y % 2 == 0;` | ✓ known |
| probe `assert (set x \| x in {1, 2, 3, 4} && x % 2 == 0) == {2, 4};` | ✓ known |
| probe `assert (set x \| x in A && x % 2 == 0) <= A;` | ✓ known |
| off R1 `&& x % 2 == 0` | ✗ postcondition `ensures forall x :: x in R1_Evens(A) <==> x in A && x % 2 == 0` |

## Part 2 · `SymDiff`

Statement: `SymDiff(a, b)` holds exactly the elements that are in one of `a`, `b` but not both.

### The set operators

**R2 · `A + B`, `A * B`, `A - B`, `A <= B`** change the **context**: for every `y` the verifier
knows `y in A + B <==> y in A || y in B` (union), `y in A * B <==> y in A && y in B`
(intersection), `y in A - B <==> y in A && y !in B` (difference), and `A <= B` (subset) means every element of `A` is
in `B`. They combine like arithmetic, with parentheses where needed. Sizes `|A|` are a different
matter (last probe). Placeholders: `A B C: set<int>`,
`ensures forall x :: x in R2_EitherNotC(A, B, C) <==> (x in A || x in B) && x !in C`.

| Experiment | Verifier |
|---|---|
| probe `assert forall y :: y in A + B <==> y in A \|\| y in B;` | ✓ known |
| probe `assert forall y :: y in A * B <==> y in A && y in B;` | ✓ known |
| probe `assert forall y :: y in A - B <==> y in A && y !in B;` | ✓ known |
| probe `assert A * B <= A + B;` | ✓ known |
| probe `assert \|A * B\| <= \|A\|;` | ✗ unknown |
| off R2 `- C` | ✗ postcondition `ensures forall x :: x in R2_EitherNotC(A, B, C) <==> (x in A \|\| x in B) && x !in C` |

### Worked combinations

**W1 · R1 + R2:** a set described by **cases**: in `A` but not in `C`, or an even element of `B`.
Write each case as its own set (here a difference `A - C` and a comprehension), then join the cases
with `+`: "or" between cases is union. The same set can be written in more than one way, and the
verifier proves two set expressions equal by comparing their members (probe: a union of
differences equals the difference of a union).

| Experiment | Verifier |
|---|---|
| probe `assert (A - C) + (B - C) == (A + B) - C;` | ✓ known |
| off W1 `+ (set x \| x in B && x % 2 == 0)` | ✗ postcondition `ensures forall x :: x in W1_TwoCases(A, B, C) <==> (x in A && x !in C) \|\| (x in B && x % 2 == 0)` |

## Traps

- **Bound the comprehension variable.** `set x | x > 0` is infinite, so Dafny rejects it before
  verifying anything: "the result of a set comprehension must be finite". Bound `x` by a set
  (`x in s`) or a range (`0 <= x < n`).
- **`!=` on booleans is exclusive or.** `(x in a) != (x in b)` holds when exactly one side is true.
- **Sizes need more than membership.** The verifier knows every membership fact about `+ * -` but
  not, say, `|A * B| <= |A|`; such a fact needs a step: `assert A == A * B + (A - B);`, which splits
  `A` into two disjoint parts, or a lemma (later problems).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the elements of `s` with property `P` | `set x \| x in s && P(x)` | R1 |
| a comprehension Dafny accepts | a conjunct that bounds `x`: `x in s` or `0 <= x < n` | R1 |
| in `A` or in `B` | `A + B` | R2 |
| in `A` and in `B` | `A * B` | R2 |
| in `A` but not in `B` | `A - B` | R2 |
| every element of `A` is in `B` | `A <= B` | R2 |
| a set given by cases ("this or that") | one set per case, joined with `+`: `(A - C) + (set x \| x in B && P(x))` | W1 |
| probe inside a function body | `assert F;` in front of the expression | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
