# M160 · Two-phase GROUP BY with AVG partials: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `if` in a lemma body, sequences and
slices `s[..k]`, maps and `k in m`, tuples `(a, b)` with `.0` and `.1`, recursive ghost functions.
**New here:** two-phase aggregation, a map comprehension over a key union with a default,
per-case `ensures` on a function, induction on the right operand of `x + y`, automatic
induction for a helper, proving map equality key by key with a `forall` statement, and proving
an `exists` by a witness.

**Two-phase aggregation.** `SELECT key, AVG(val) FROM t GROUP BY key` on a parallel engine runs
in two phases. Each worker scans its share of the rows and builds a *partial*: per group, the pair
(sum, count). A coordinator merges the partials group by group (a group one worker never saw
counts as (0, 0)) and divides only at the very end. PostgreSQL's parallel plans show exactly
this: a `Partial Aggregate` node under the `Gather`, a `Finalize Aggregate` above it, and
`avg`'s partial state is the pair (count, sum), merged by its combine function. The exercise
proves the merge is right for any split of the rows into two parts (`TwoPhase`; more workers
are repeated merges), and that the two per-worker *averages* alone are not enough
(`AvgNotDecomposable`): two inputs can agree on both partial averages and still differ in the
true average, so no combiner that sees only the averages can be right. A partial must carry the
count too: (sum, count), or equivalently (average, count). In the model a partial is `Agg(t)`, a
map from group to `(sum, count)`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M160` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not imply that `ensures` | the step or lemma call that supplies the missing fact |
| possible violation of postcondition of forall statement | the `forall` statement's `ensures` is not proved for every key | a lemma call in its body, per case (W1) |
| element might not be in domain | `m[k]` where `k in m` is not known | test `k in m` first, or use a default (R1) |
| assertion might not hold (+ related location: the part of a predicate) | the asserted fact is not known there | a lemma call before it (R5) |
| cannot prove termination | a lemma calls itself on an argument that is not smaller | call it on `b[..\|b\| - 1]`, not on `b` |
| Verification out of resource | the verifier gave up searching; the claim may well be true | state the per-key fact yourself (R4) |

---

## Part 1 · `Combine`

Statement: the coordinator's step. For every group in `a` or in `b`, add the two partials
component by component, `(sum, count) + (sum', count')`, with `(0, 0)` for a side that lacks the
group. The four `ensures` pin it down: the keys, then one per case (in `a` only, in `b` only, in
both). With a comprehension they need no step. Write `Combine` first: a caller assumes an
`ensures` even while it is unproved, and against a wrong body it lets anything be proved, so
`TwoPhase` shows no error with an empty body until `Combine` is right.

**R1 · `map k | k in a.Keys + b.Keys :: …`** changes the **context**: the result's keys are the
union (known with no step), and its value at `k` is the expression at `k`. Reading `a[k]` needs
`k in a` to be known at that point, so a side that may lack `k` is read with a default,
`if k in a then a[k] else 0`. Placeholders: `a b: map<int, nat>`, two doors' swipe counts per
badge; `Visits` adds them.

| Experiment | Verifier |
|---|---|
| probe `var bad := map j \| j in a.Keys + b.Keys :: a[j] + b[j];` | ✗ unknown |
| probe `assert Visits(a, b).Keys == a.Keys + b.Keys;` | ✓ known |
| probe `assert k in a && k !in b ==> Visits(a, b)[k] == a[k];` | ✓ known |
| probe `assert k in a && k in b ==> Visits(a, b)[k] == a[k] + b[k];` | ✓ known |

The `bad` probe fails twice, "element might not be in domain", once for `a[j]` and once for `b[j]`.
The last three probes are the shape of `Combine`'s per-case `ensures`: known with no step.

## Part 2 · `TwoPhase`

Statement: `Agg(x + y) == Combine(Agg(x), Agg(y))`. The proof rests on one per-group fact, the
sum and count of a concatenation (a helper by R2), plus "a group that is absent has `(0, 0)`" (a
helper by R3), joined key by key (R4, W1).

### Induction on the right operand

**R2 · induction on `b` in `a + b`**, for a function that peels the *last* element (`Total`
here, `SumCount` in the exercise). `if |b| == 0 … else …` changes the **goal list**: the
`ensures` is proved once per branch. Two asserts change the **context**: `a + b == a` when `b` is
empty, and "`a + b` without its last element is `a + b[..|b| - 1]`" otherwise. The verifier sees
neither by itself, and only after the second does `Total(a + b)` unfold one element. The call on
`b[..|b| - 1]` adds the induction hypothesis. Placeholders: `a b: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `assert a + b == a;` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| probe `assert Total(a + b) == Total(a + b[..\|b\| - 1]) + b[\|b\| - 1];` | ✗ unknown |
| off R2 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| off R2 `R2_total_concat(a, b[..\|b\| - 1]);` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| probe `R2_total_concat(a, b);` | ✗ termination `R2_total_concat(a, b);` |

In the exercise the helper has two `ensures`, one for the sum and one for the count, so each
missing step reports two postcondition errors.

**R3 · automatic induction** changes the **context**. A lemma *without* `{:induction false}` gets
Dafny's own induction: its `ensures` at smaller arguments is assumed, so a simple fact verifies
with an empty body (the probe lemma). With the attribute you write the call. The exercise's
helper "a group not in `Groups(t)` has `SumCount(t, g) == (0, 0)`" is that simple: leave the
attribute off. Placeholders: `s: seq<int>`, a badge `b` that never swiped.

| Experiment | Verifier |
|---|---|
| probe `assert b !in s[..\|s\| - 1];` | ✓ known |
| off R3 `R3_unseen(s[..\|s\| - 1], b);` | ✗ postcondition `ensures Swipes(s, b) == 0` |
| probe `lemma R3_auto(s: seq<int>, b: int) requires b !in s ensures Swipes(s, b) == 0 { }` | ✓ known |

### Map equality, key by key

**R4 · `forall k | k in K ensures m1[k] == m2[k] { L(k); }`** changes the **goal**. Two maps are
equal when they have the same keys and the same value at every key. The keys of two
comprehensions are usually known with no step; the values need a lemma per key. The `forall`
statement proves its `ensures` for every `k` in `K`, its body may call lemmas on `k`, and the map
equality then follows. Placeholders: `m: map<int, seq<int>>` (till rolls by till), extra amounts
`e`, `Takings` (each till's total), `Extend` (append `e` to every roll), `Bump` (add `d` to every
value).

| Experiment | Verifier |
|---|---|
| probe `assert Takings(Extend(m, e)).Keys == Bump(Takings(m), Total(e)).Keys;` | ✓ known |
| off R4 `forall k \| k in m ensures Takings(Extend(m, e))[k] == Bump(Takings(m), Total(e))[k] { R2_total_concat(m[k], e); }` | ✗ out of resource `lemma R4_extend(m: map<int, seq<int>>, e: seq<int>)` |

Out of resource is not "false": without the per-key `ensures` the verifier searched for the values
on its own and gave up.

### Worked combination

**W1 · R3 + R4:** counting swipes over more badges than were seen only adds zero entries. The
`forall` runs over the key union; in its body a badge outside `Seen(s)` needs R3's lemma, a seen
one nothing. This is the shape of `TwoPhase`: a group of `x + y` may be missing from `x` or from
`y`, and that side then counts as `(0, 0)`.

| Experiment | Verifier |
|---|---|
| off W1 `if x !in Seen(s) { R3_unseen(s, x); }` | ✗ forall postcondition `ensures Over(s, Seen(s) + extra)[x] == (Over(s, Seen(s)) + map x \| x in extra - Seen(s) :: 0)[x]` |

## Part 3 · `AvgNotDecomposable`

Statement: bare averages cannot be combined. `SameAvg(p, q)` says the pairs `p = (s, c)` and
`q = (s', c')` have the same average `s/c = s'/c'`, compared by cross-multiplying so everything
stays an integer: `s * c' == s' * c` (counts positive for every group in an `Agg`).
`AvgsHideTotal(x, y, x2, y2, g)` says: for group `g`, `x` and `x2` have the same average, `y` and
`y2` have the same average, but `x + y` and `x2 + y2` do not. A coordinator given only the two
averages sees the same input both times and gives the same answer, so it is wrong once. Find a
witness: `x2 := x`, and `y`, `y2` with the same average but different counts.

**R5 · `ensures exists a, b :: P(a, b)`** is proved by a witness: `assert P(w1, w2);` changes the
**goal list**, since the `exists` is then known for that witness. `P` is a named ghost predicate,
so the `exists` has a trigger. Before the assert, a fact the verifier cannot work out about the
concrete values comes from a lemma call: here `Total([1, 2] + [-3])` from R2, in the exercise
`Agg(x + y2)` from `TwoPhase`. Placeholders: `Cancels(a, b)`, two rolls with positive and negative
totals that sum to 0.

| Experiment | Verifier |
|---|---|
| off R5 `R2_total_concat(a, b);` | ✗ assertion `assert Cancels(a, b);` |
| off R5 `assert Cancels(a, b);` | ✗ postcondition `ensures exists a, b :: Cancels(a, b)` |

## Traps

- **The witness needs unequal counts.** If `y` and `y2` have the same average *and* the same
  count, their sums agree and so do the two totals; if `x` has `y`'s average, both totals have it
  too. Either way `assert AvgsHideTotal(x, y, x, y2, 0);` fails. Pick `y2` as `y` twice.
- **Call `TwoPhase` for each concatenation.** Without `TwoPhase(x, y2)` the assert fails; the
  two-row `x + y` happens to be worked out without its call, the three-row `x + y2` is not.
- **An unproved `ensures` is still assumed.** While `Combine`'s body is wrong, its `ensures`
  contradict it, and `TwoPhase` verifies with an empty body. Only `Combine`'s own error shows.
- **Automatic induction does not prove the concatenation helper.** Without `{:induction false}`
  and with an empty body it still fails on both `ensures`; it does prove `Absent` (R3). With the
  attribute on, a missing call or slice assert shows as an error.
- **Read a map only where the key is known to be in it.** `a[g]` in `Combine` without `g in a`
  gives "element might not be in domain". Combining over `a.Keys` only fails `Combine`'s first
  `ensures` (the keys).
- **Write the `forall` statement with its `ensures`.** A bare `forall k | k in m { L(k); }` leaves
  the verifier to find the map's values itself; in the guide's R4 it then runs out of resources.
- **`SumCount` peels the last row,** so the concatenation helper inducts on `y` (the right
  operand) and needs the step `(x + y)[..|x + y| - 1] == x + y[..|y| - 1]`.
- **`Agg`, `SumCount`, `Groups`, `SameAvg` and `AvgsHideTotal` are ghost.** `Combine` is compiled
  and cannot call them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a map over two maps' keys, missing side = default | `map g \| g in a.Keys + b.Keys :: (if g in a then a[g] else d) …` | R1 |
| `F(x + y)` for an `F` that peels the last element | induct on `y`: `assert x + y == x;` / `assert (x + y)[..\|x + y\| - 1] == x + y[..\|y\| - 1];` + call on `y[..\|y\| - 1]` | R2 |
| a simple helper by induction, for free | a lemma with no `{:induction false}` and an empty body | R3 |
| `m1 == m2` for two maps | `forall k \| k in K ensures m1[k] == m2[k] { L(k); }` | R4 |
| a key that one side lacks | `if k !in S { Absent(…, k); }` in the `forall` body | W1 |
| `ensures exists …` | lemma calls for the concrete values, then `assert P(witness);` | R5 |
| compare two averages as integers | `s * c' == s' * c` (`SameAvg`), never divide | |
| a function's result, case by case | one `ensures forall k :: case ==> F(a, b)[k] == …` per case | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
