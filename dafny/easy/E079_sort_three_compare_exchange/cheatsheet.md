# E079 · Sort three by compare-exchange: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`/`modifies`, `old(e)`, arrays and the slice
`b[..]` (the sequence of all of `b`'s elements), sequence displays `[x, y, z]`; from E014, parallel
assignment `x, y := e1, e2;`, `multiset(s)` as "same elements, possibly reordered", and calling a
method as a statement. **New here:** an `if` with no `else` as two proof paths, an "either … or …"
`ensures` read by a caller, a call as one step of the proof (and what goes wrong inline), and the
all-pairs sorted predicate.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E079` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on the path that ends at the marked line (the end of an `if` branch, or the closing `}`), what the verifier knows does not imply that `ensures` | the statement that should supply it on that path (R1), or the callee `ensures` it relies on (R2) |
| … + related location: this proposition could not be proved (inside a predicate) | the failing `ensures` is a predicate call; the marked part of the predicate's body is what failed | supply the facts the body asks for, e.g. the neighbour pairs (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the arguments do not satisfy the callee's `requires`, e.g. `i < j` | pass arguments in the order and range it asks for |
| Verification out of resource (Name) | the verifier gave up on method `Name` within its budget; this is not a proof that something is false | split the work into calls of a method with a contract (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `CompEx`

Statement: given positions `i < j` of `a`, make `a[i] <= a[j]`: either both stay where they are, or
they trade places. Every other element keeps its value, and `a` holds the same elements as before.

### One branch, two paths

**R1 · `if c { S }` with no `else`** changes the **goal list**. The code after it is checked on two
paths: one where `c` held and `S` ran (inside `S`, `c` is known), one where `c` failed and nothing
ran. Every `ensures` must hold on both. An `ensures` of the form "`A || B`" lets each path supply its
own half. Placeholders: `b: array<int>`, a position `k`, a floor `m`; the method raises `b[k]` to
`m` if it is below.

| Experiment | Verifier |
|---|---|
| probe `assert b[k] < m;` | ✓ known |
| off R1 `b[k] := m;` | ✗ postcondition `ensures b[k] >= m` |
| probe `assert b[k] == m;` | ✗ unknown |
| probe `assert b[k] == old(b[k]);` | ✗ unknown |

The off row's error points at the line `if b[k] < m {`: the failing path is the branch, not the
fall-through. The two probes after the `if` both fail: each is true on one path only. The second
`ensures` (`b[k] == old(b[k]) || b[k] == m`) holds because each path gives one half.

In `CompEx`, the "out of order" path swaps and gives the second half of the either-or `ensures`;
the other path changes nothing and gives the first half.

## Part 2 · `Sort3`

Statement: sort an array of exactly three elements, so that `Sorted(a[..])` (every earlier element
is `<=` every later one) and `a` is a permutation of its old contents. Use `CompEx`.

### What a caller learns from an "either … or …" contract

**R2 · an `ensures` "`A || B`"** changes the caller's **context**: after the call, the caller knows
one of the two cases happened, but not which. That is enough to reason by cases. Here: whichever
case it was, the new `b[0]` is at least the old one. Without it the caller knows only
`b[0] >= b[1]`, which many other values satisfy. The step is a line of the guide object
`MaxFirst`'s contract, so the errors appear in its callers. Placeholders: `b: array<int>` of
length 2 (`R2_one`) or 3 (`W1_max_front`); `MaxFirst(b, p, q)` puts the larger of `b[p]`, `b[q]` at
`p`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures (b[p] == old(b[p]) && b[q] == old(b[q])) \|\| (b[p] == old(b[q]) && b[q] == old(b[p]))` | ✗ postcondition `ensures b[0] >= old(b[0])` · ✗ postcondition `ensures b[0] >= b[1] && b[0] >= b[2]` |
| probe `assert b[0] == old(b[0]) \|\| b[0] == old(b[1]);` | ✓ known |
| probe `assert b[0] == old(b[0]);` | ✗ unknown |

`CompEx`'s second `ensures` plays this role in `Sort3`: it is how the third call keeps
`a[1] <= a[2]`.

### A call is one step of the proof

**R3 · a call versus the same code inline.** At a call the verifier uses the callee's `ensures` as
facts and never looks at its body again. The same work written inline is re-proved on every path
through it: three `if`s make 8 paths of writes into `b`, and the multiset `ensures` over them can use
up the verifier's budget. Two inline lines verify; a third inline line runs out of resource, while a
call in its place verifies. The step is `MaxFirst`'s multiset `ensures`: without it, the caller
cannot get its own multiset fact from the other `ensures` (as in E014's W1). Placeholders:
`b: array<int>` of length 3; the guide object `MaxFirst`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures multiset(b[..]) == multiset(old(b[..]))` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| probe `if b[0] < b[1] { b[0], b[1] := b[1], b[0]; }` | ✗ out of resource `method R3_inline(b: array<int>)` |
| probe `MaxFirst(b, 0, 1);` | ✓ known |

The off row's error is in `W1_max_front`, the caller. The out-of-resource probe is the point of R3:
`Sort3` written with three inline `if`s runs out of resource in the same way.

### The sorted predicate

**R4 · an all-pairs predicate `Desc(b[..])`** in an `ensures` is a **goal** about every pair of
positions `x < y`: for three elements, `(0, 1)`, `(1, 2)` and `(0, 2)`. You supply the two neighbour
facts; the verifier gets `(0, 2)` from them by itself. `Sorted` in the exercise is the same shape
with `<=`. Placeholders: `b: array<int>` of length 3; `Desc(s)` is "descending".

| Experiment | Verifier |
|---|---|
| off R4 `requires b[1] >= b[2]` | ✗ postcondition `ensures Desc(b[..])` |
| probe `assert b[0] >= b[2];` | ✓ known |
| probe `assert Desc([5, 3, 3]);` | ✓ known |

Without the second neighbour fact, the error also names the proposition inside `Desc` that could not
be proved.

### Worked combinations

**W1 · R2 + R3:** move the largest of three to the front with two calls. The second call may replace
`b[0]`; `b[0] >= b[1]` survives because the new `b[0]` is either the old one or something larger
(R2). The multiset fact is chained through the two calls' multiset `ensures` (R3).

| Experiment | Verifier |
|---|---|
| probe `assert b[0] >= b[1];` | ✓ known |
| off W1 `MaxFirst(b, 0, 2);` | ✗ postcondition `ensures b[0] >= b[1] && b[0] >= b[2]` |
| probe `assert b[0] == old(b[0]) \|\| b[0] == old(b[1]) \|\| b[0] == old(b[2]);` | ✓ known |

The exercise mirrors W1: `CompEx` moves the larger value *right*, so two calls carry the largest of
three to position 2, and a third call orders the rest (R2). The two neighbour facts then give
`Sorted(a[..])` (R4), and each call's multiset `ensures` gives the permutation (R3).

## Traps

- **Inline swaps run out of resource.** Writing `Sort3` as three inline `if … { swap }` lines instead
  of `CompEx` calls gives "Verification out of resource (Sort3)": the multiset `ensures` over all 8
  paths is too expensive. Through `CompEx`, each call contributes one multiset fact and it verifies
  with no hints (R3).
- **A caller knows only the contract.** `Sort3` cannot see `CompEx`'s body. The "either … or …"
  `ensures` is what tells it that the third call leaves `a[1] <= a[2]` intact (R2).
- **Index order matters.** `CompEx` requires `i < j`; `CompEx(a, 1, 0)` fails with "a precondition
  for this call could not be proved".
- **The order of the three compares matters.** Pairs (0, 1), (0, 2), (0, 1) leave positions 1 and 2
  unordered; the `Sorted` `ensures` fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false**, and neither does "out of resource". The verifier did
  not find a proof with what it knows, or within its budget.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| do something only when needed | `if c { S }`: both paths must meet every `ensures` | R1 |
| promise "one of two outcomes" | `ensures A \|\| B`; each path gives one half | R1 |
| use an "either … or …" result | call it; the caller reasons by cases on what it knows | R2 |
| keep a proof small | put repeated work in a method with a contract and call it | R3 |
| permutation through calls | each callee needs its own multiset `ensures` | R3 |
| `Sorted`/`Desc` on three elements | prove the two neighbour pairs; `(0, 2)` follows | R4 |
| largest to one end | two compare-exchange calls that share that end position | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
