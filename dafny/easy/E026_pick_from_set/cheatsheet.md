# E026 · Pick from a set: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, arrays; sets with `x in s`, difference
`s - t`, the set literal `{x}` and the size `|s|`; maps with `k in m` and `m[k]`; `exists` in a
`requires`. **New here:** assign such that (`x :| P(x);`) and its existence obligation, and what the
verifier knows about the size of `s - {x}`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E026` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot establish the existence of LHS values that satisfy the such-that predicate | the verifier cannot show that some value satisfies the predicate after `:\|` | a `requires` that gives existence (a non-empty set, an `exists`), or an `assert` of a fact from which it follows (W1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | after `:\|` only the predicate is known: put the missing fact into the predicate |
| out-parameter 'rest', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns that out-parameter | assign it (`:\|` assigns it too) |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1` | in a `:\|` predicate, put the bounds first: `0 <= i < a.Length && a[i] > 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Extract`

Statement: from a non-empty set `s`, return some element `x` of `s` and the rest of the set,
`rest = s - {x}`, whose size is one less.

### Picking a value

**R1 · `k :| P(k);`** (assign such that) changes the **goal list** and the **context**. At that line
it adds the goal "some value with `P` exists" (`exists k :: P(k)`). Afterwards the verifier knows
`P(k)`, and nothing else about `k`: not which value it is, not what `k` held before. The existence
proof usually comes from a `requires`: a non-empty map has a key, a non-empty set has an element, and
a `requires exists j :: P(j)` is the existence proof itself. `k` may already exist (an
out-parameter), or be declared on the spot: `var k :| P(k);`. Placeholders: `m: map<int, int>`,
non-empty, the result `k` (set to `0` first).

| Experiment | Verifier |
|---|---|
| probe `assert exists z :: z in m;` | ✓ known |
| probe `assert exists z :: z in m && m[z] > 0;` | ✗ unknown |
| off R1 `k :\| k in m;` | ✗ postcondition `ensures k in m` |
| probe `assert k in m;` | ✓ known |
| probe `assert k == 0;` | ✗ unknown |

The second probe is the existence goal of `k :| k in m && m[k] > 0`: it is not known (the values
might all be negative), so that pick would fail with "cannot establish the existence …". The last
probe shows the forgetting: `k` was `0`, and after the pick it may be any key.

### The size of what is left

**R2 · `t := s - {y, z}`** changes the **context**: the verifier knows what is in `t`, and works out `|t|` from `|s|` when it knows which removed values were in `s`
and whether they differ. One element that is in `s`: `|s - {y}| == |s| - 1`, with no help. Two
different elements: `|s| - 2`. If `y == z` only one element goes, so `requires y != z` is needed.
For a value not known to be in `s`, nothing is known. Placeholders: `s: set<int>`,
`y z w: int` with `y in s && z in s`.

| Experiment | Verifier |
|---|---|
| off R2 `requires y != z` | ✗ postcondition `ensures \|t\| == \|s\| - 2` |
| probe `assert \|s - {y}\| == \|s\| - 1;` | ✓ known |
| probe `assert \|s - {w}\| == \|s\| - 1;` | ✗ unknown |
| probe `assert y !in t;` | ✓ known |

## Part 2 · `SomePositive`

Statement: an array `a` has a positive element; return the index `i` of one.

`SomePositive` uses R1 alone: the `requires exists k :: …` is the existence proof, and the predicate
after `:|` must say everything the `ensures` says, since nothing else about `i` is known.

### Worked combinations

**W1 · R1 + R2:** pick two different elements of a set `s` with `|s| >= 2`. The first pick needs `s`
non-empty. The second picks from `s - {x}`, and its existence goal is that `s - {x}` is not empty.
That follows from R2's size fact `|s - {x}| == |s| - 1`, but the verifier does not combine them by
itself: the size `assert` is the step. The size fact appears only where the term `|s - {x}|` is
written in something the verifier checks. In `Extract` the `ensures` mentions `|rest|`, so no help
is needed there; here nothing mentions `|s - {x}|` until the `assert` does. Writing the existence goal as an explicit
`assert s - {x} != {};` before the second pick makes it visible as an ordinary assertion.

| Experiment | Verifier |
|---|---|
| probe `assert s - {x} != {};` | ✗ unknown |
| off W1 `assert \|s - {x}\| == \|s\| - 1;` | ✗ assertion `assert s - {x} != {};` |

The exercise needs less than W1: one pick per method (R1), and in `Extract` the size of `s - {x}`
for an `x` known to be in `s` (R2, the first probe), which needs no help.

## Traps

- **After `:|` the verifier knows the predicate and nothing more.** `i :| 0 <= i < a.Length` gives no
  `a[i] > 0`; the `ensures` then fails with "a postcondition could not be proved".
- **Bounds first in the predicate.** `i :| a[i] > 0` gives "index out of range": the predicate is
  checked like any expression, and `a[i]` needs `0 <= i < a.Length` before it, joined with `&&`.
- **The verifier must prove that a value exists.** If it cannot show, from what it knows at that
  line (a `requires`, an earlier `assert`), that some value satisfies the predicate, `:|` fails with
  "cannot establish the existence of LHS values that satisfy the such-that predicate", even when
  one does exist. A predicate with an obvious witness, such as `x :| x == 5;`, needs nothing.
- **No loop needed.** Neither method searches: `:|` names a value the `requires` promises.
- **`./check` only verifies.** When compiled, Dafny turns `:|` into a search: through the elements of
  the set for `x in s`, through `0 .. a.Length - 1` when the predicate bounds `i` that way, and
  through all integers one by one for an `int` with no bound in the predicate.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| some element of a non-empty set | `x :\| x in s;` | R1 |
| a new variable with property P | `var k :\| P(k);` | R1 |
| a value the `requires exists j :: P(j)` promises | `i :\| P(i);` with the same `P` | R1 |
| an index whose element has property `Q` (`Q` a property of the element) | `i :\| 0 <= i < a.Length && Q(a[i]);` (bounds first) | R1 |
| the set without one element | `s - {x}` | R2 |
| its size | `\|s - {x}\| == \|s\| - 1`, known when `x in s` | R2 |
| the size after removing two | `\|s\| - 2`, known when both are in `s` and different | R2 |
| two different elements | `x :\| x in s;` then `y :\| y in s - {x};`, after the size `assert` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` (`F` any boolean fact) | |
