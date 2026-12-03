# M018 · Elements to set: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays, sets
(`{}`, `{x}`, `in`, `+` for union). **New here:** set comprehensions over an index range, building a
set in a loop, and the cardinality `|s|` of a set.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M018` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the missing fact through the loop (R2, R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body, or a stronger invariant |
| out-parameter 's', which is subject to definite-assignment rules, might be uninitialized at this return point (or: variable 's' … might be uninitialized here) | the method can return (or read `s`) before `s` is given a value | start with `s := {};` (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start value (`s := {};`), or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (for membership: a witness, R1) |

---

## Part 1 · `ToSet`

Statement: return the set `s` of all values `a[i]`, `0 <= i < a.Length` (the first `ensures`, a set
comprehension), and prove `|s| <= a.Length`: the set has at most as many elements as the array,
fewer when values repeat. Writing the comprehension directly meets the first `ensures` but not the
second; the size bound is the work.

### What a comprehension is

**R1 · `set k | 0 <= k < n :: F(k)`** is the set of the values `F(k)` for the indices `k` in the
range. What the verifier knows about it is **membership**: `x` is in it exactly when some `k` in the
range has `F(k) == x`. To show that a value is a member, the verifier needs that `k` (a
**witness**). A goal that names `F(2)` is not enough. A known fact that names `F(k)`, such as
`assert F(3) == 9;`, changes the **context** and gives it the witness `k = 3`. Placeholders:
`F = Sq` (`Sq(k) = k * k`), `n: nat` with `n > 3`.

| Experiment | Verifier |
|---|---|
| probe `assert Sq(2) in (set k \| 0 <= k < n :: Sq(k));` | ✗ unknown |
| off R1 `assert Sq(3) == 9;` | ✗ postcondition `ensures 9 in (set k \| 0 <= k < n :: Sq(k))` |

### Building the set in a loop

**R2 · `invariant t == set k | 0 <= k < i :: F(k)`** with `t := t + {F(i)}` in the body changes the
**goal list** (the loop's three goals: on entry, maintained, and the code after the loop). The
invariant is the comprehension of the postcondition with the bound `n` replaced by `i`. At `i = 0`
it is the empty comprehension, equal to `{}`. Sets are compared by their members automatically, so
the verifier sees by itself that adding `F(i)` turns the range `0 .. i - 1` into `0 .. i`: the body
needs no step. Placeholders: `n: nat`, the set `t`, `F = Sq`.

| Experiment | Verifier |
|---|---|
| probe `assert t == set k \| 0 <= k < 0 :: Sq(k);` | ✓ known |
| off R2 `invariant t == set k \| 0 <= k < i :: Sq(k)` | ✗ postcondition `ensures t == set k \| 0 <= k < n :: Sq(k)` |
| probe `assert t + {Sq(i)} == set k \| 0 <= k < i + 1 :: Sq(k);` | ✓ known |

### The size of the set

**R3 · `|t|` (cardinality) with `invariant |t| <= i`** changes the **goal list**. The verifier knows
`|{}| == 0` and `|t + {x}| <= |t| + 1`, with equality only when `x` is new (`x !in t`). It does
**not** know the size of a comprehension: `|set k | … :: F(k)|` is just a number to it. So a size
bound is built up by a loop: `invariant |t| <= i` holds at `i = 0`, and each pass adds at most one
element. Placeholders: `n: nat`, the set `t`, `F = Sq`.

| Experiment | Verifier |
|---|---|
| probe `assert \|set k \| 0 <= k < n :: Sq(k)\| <= n;` | ✗ unknown |
| probe `assert \|t\| == 0;` | ✓ known |
| off R3 `invariant \|t\| <= i` | ✗ postcondition `ensures \|t\| <= n` |
| probe `assert \|t + {Sq(i)}\| <= \|t\| + 1;` | ✓ known |
| probe `assert \|t + {Sq(i)}\| == \|t\| + 1;` | ✗ unknown |

The first probe is why the exercise needs a loop at all: the comprehension gives the set, not its
size. The last probe fails because `Sq(i)` may already be in `t` (here it never is, but the
verifier is not told that), which is exactly why the bound is `<=`.

### Worked combination

**W1 · R2 + R3:** collect the squares of the **even** indices only, and bound the set's size by the
number of even indices below `n`, `(n + 1) / 2`. Invariant 1 is the filtered comprehension over
`0 .. i - 1` (R2); invariant 2 bounds `|t|` by the number of passes that added something (R3). The
`if` in the body needs no step: on an odd `i` nothing changes and the even-index count stays the
same.

| Experiment | Verifier |
|---|---|
| off W1 `invariant t == set k \| 0 <= k < i && k % 2 == 0 :: Sq(k)` | ✗ postcondition `ensures t == set k \| 0 <= k < n && k % 2 == 0 :: Sq(k)` |
| off W1 `invariant \|t\| <= (i + 1) / 2` | ✗ postcondition `ensures \|t\| <= (n + 1) / 2` |

The exercise is W1 without the filter, on the array's values instead of `Sq`.

## Traps

- **The one-line answer is half an answer.** `s := set i | 0 <= i < a.Length :: a[i];` meets the
  first `ensures`, but `|s| <= a.Length` then fails: the verifier does not know the size of a
  comprehension (R3). The loop exists to carry the size bound.
- **Bound the size with `<=`, not `==`.** Values can repeat in the array, and even when they do not,
  the verifier does not know that `a[i]` is new: `|s + {a[i]}| == |s| + 1` is unknown (R3).
- **The contents invariant needs no step in the body.** It is kept by `s := s + {a[i]}` with
  nothing else in the body (R2). A membership-style invariant (`forall x :: x in s <==> …`) is not
  needed here.
- **Membership needs a witness.** If you ever assert `x in (set k | … :: F(k))`, first state a fact
  that names `F(k)` for the right `k` (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set of values at indices `0 .. n - 1` | `set k \| 0 <= k < n :: F(k)` | R1 |
| show `x` is in a comprehension | `assert F(k) == x;` for a witness `k`, then the membership | R1 |
| start an empty set | `s := {};` | R2 |
| add one element | `s := s + {x};` | R2 |
| "s holds the values scanned so far" | `invariant s == set k \| 0 <= k < i :: F(k)` | R2 |
| bound a set's size | `invariant \|s\| <= i`, kept by `\|s + {x}\| <= \|s\| + 1` | R3 |
| the size of a comprehension | not known: build the bound in a loop | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
