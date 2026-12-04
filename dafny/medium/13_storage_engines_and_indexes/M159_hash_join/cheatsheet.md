# M159 · Hash join: build on S, probe with R: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[i..]`, datatypes, maps (`k in m`, `m[k]`). **New here:** the hash join, an
induction lemma with `{:induction false}`, an equation step that lets one function call stand for
another, the "what is left" invariant for functions defined from the front, a map lookup with a
default inside a `forall` invariant, and a lemma call on a `ghost` parameter.

**The hash join.** An equi-join pairs each row of R with each row of S that has the same key. A
nested-loop join rescans S for every row of R. A hash join reads S once to build a hash table from a
key to its *bucket*, the payloads of the S rows with that key (the build side, usually the smaller
table), then reads R once and looks each row's key up (the probe side): each R row costs one
lookup instead of a scan of S. PostgreSQL's Hash Join node works this way: its Hash child builds the
table from the inner relation, and the join probes it with each outer tuple. Real tables key by a
hash of the key and re-check the key on a hit; here the map is keyed by the join key itself, so
there are no false hits. The output order within a bucket is the bucket's order. PostgreSQL pushes
each tuple onto the front of its chain; this model appends, so every bucket keeps S order and the
probe's output is exactly `Join(R, S)`, the nested-loop order.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M159` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | an invariant, a lemma call or an `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a lemma call in the body (R5), or the "what is left" form (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| ghost variables such as S are allowed only in specification contexts | code reads the ghost parameter `S` | read `ht` instead; `S` may appear only in specs and lemma calls |
| return statement is not allowed in this context (because it is guarded by a specification-only expression) | code branches on a ghost value (`if \|S\| == 0 { return; }`) | branch on compiled values only |
| a call to a ghost function is allowed only in specification contexts | code calls `PayloadsOf`, `Matches` or `Join` | use `Get(ht, k)` and `Emit`, which are compiled |

---

## Part 1 · `MatchesFromBucket`

Statement: for any row `r` and relation `S`, the nested-loop matches of `r`, `Matches(r, S)`, are
`r` paired with each payload of its bucket, `Emit(r, PayloadsOf(S, r.key))`. This is the link
between the table and the relational spec. `{:induction false}` turns off Dafny's own induction,
so you write the induction.

### Induction

**R1 · a recursive lemma call `L(log[1..], r);`** changes the **context**: `L`'s `ensures` at the
rest of the list becomes known. That is the induction hypothesis. Without it the verifier can unfold
a front-defined function one level, but knows nothing about the rest. Placeholders:
`log: seq<Visit>`, `r: int`, the lemma `|MinsIn(log, r)| <= |log|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|MinsIn(log[1..], r)\| <= \|log[1..]\|;` | ✗ unknown |
| off R1 `R1_len(log[1..], r);` | ✗ postcondition `ensures \|MinsIn(log, r)\| <= \|log\|` |

The probe sits before the call: the fact about the rest is unknown until the call brings it in.

### One call standing for another

**R2 · `assert [] + t == t;`** changes the **context**. Dafny proves a sequence equation when you
ask (element by element), but it does not rewrite inside a function call by itself: `Sum([] + t)`
and `Sum(t)` are different terms to it. After the equation, every function of one side is the same
function of the other. In the exercise, a first row that does not match leaves `[] + …` in front of
the rest's bucket. Placeholders: `t: seq<int>`, `Sum` defined from the front.

| Experiment | Verifier |
|---|---|
| probe `assert Sum([] + t) == Sum(t);` | ✗ unknown |
| off R2 `assert [] + t == t;` | ✗ postcondition `ensures Sum([] + t) == Sum(t)` |

### Worked combination

**W1 · R1 + R2:** adding up room `r`'s minutes list gives its total time. Induction on the log
(R1). A first visit to room `r` needs no step: the list is `[mins]` + the rest and `Sum` unfolds.
A first visit elsewhere: assert that the list equals the rest's list (R2), and `Sum` of one is
`Sum` of the other. The exercise's lemma has the same shape, with `Emit` for `Sum`.

| Experiment | Verifier |
|---|---|
| off W1 `W1_time(log[1..], r);` | ✗ postcondition `ensures Sum(MinsIn(log, r)) == TimeIn(log, r)` |
| off W1 `assert MinsIn(log, r) == MinsIn(log[1..], r);` | ✗ postcondition `ensures Sum(MinsIn(log, r)) == TimeIn(log, r)` |

## Part 2 · `Build`

Statement: return `ht` with `Built(ht, S)`: for every key `k`, `Get(ht, k)` (the bucket, `[]` if
`k` is absent) is `PayloadsOf(S, k)`, the payloads of `S`'s rows with key `k` in `S` order. The
intended `Build` is one pass over `S`; the spec checks only the result, so a `Build` that rescans
`S` once per key also verifies, at nested-loop cost.

### The "what is left" invariant

**R3 · `invariant acc + F(xs[i..]) == F(xs)`** changes the **goal list**. For `F` defined from the
front, a forward loop says what is *left*: the result so far, combined with `F` of the part not
read yet, is the whole answer. `F(xs[i..])` unfolds by itself to `xs[i]` and `F(xs[i + 1..])`, so
one pass keeps the invariant with no step; at `i = 0` it is `F(xs)`, and after the loop
`xs[|xs|..]` is empty. The prefix form `acc == F(xs[..i])` is true but not kept: `F(xs[..i + 1])`
does not unfold at the back (that needs an append lemma). Placeholders: `xs: seq<int>`, `acc`,
`F = Sum`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant acc + Sum(xs[i..]) == Sum(xs)` | ✗ postcondition `ensures acc == Sum(xs)` |
| probe `invariant acc == Sum(xs[..i])` | ✗ invariant maintained `invariant acc == Sum(xs[..i])` |
| probe `assert Sum(xs[i..]) == xs[i] + Sum(xs[i + 1..]);` | ✓ known |

### A map with a default

**R4 · `m[k := v]` with a default lookup** changes the **context**, with no step: afterwards `k`
is a key with value `v`, and every other key keeps its lookup. A lookup with a default (`Or0`
here, `Get` in the exercise) never needs `k in m`, so it can sit in a `forall q ::` over *every*
key, which is how `Built` is written. Nothing is known about the old value at `k`. Placeholders:
`m: map<int, nat>`, `k: int`, `Or0(m, k)` = `m[k]` or `0`.

| Experiment | Verifier |
|---|---|
| probe `assert k in m2;` | ✓ known |
| probe `assert Or0(m2, k) == Or0(m, k) + 1;` | ✓ known |
| probe `assert forall q :: q != k ==> Or0(m2, q) == Or0(m, q);` | ✓ known |
| probe `assert Or0(m, k) == 0;` | ✗ unknown |

### Worked combination

**W2 · R3 + R4:** count the visits to every room in one pass. The invariant is over every room (R4)
and says what is left (R3): the count so far plus the visits still to read is the whole count.
`Build` is the same loop with a list for a count: the bucket so far, followed by the payloads still
to read, is the whole bucket, so a payload goes at the *end* of its bucket.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall r :: Or0(cnt, r) + VisitsTo(log[j..], r) == VisitsTo(log, r)` | ✗ postcondition `ensures forall r :: Or0(cnt, r) == VisitsTo(log, r)` |
| probe `invariant forall r :: Or0(cnt, r) == VisitsTo(log[..j], r)` | ✗ invariant maintained `invariant forall r :: Or0(cnt, r) == VisitsTo(log[..j], r)` |

## Part 3 · `Probe`

Statement: go through `R` and return exactly `Join(R, S)`, using only `ht`. `S` is a `ghost`
parameter: the code cannot read it, so it cannot fall back to a nested loop. The requires
`Built(ht, S)` says what `ht` holds.

### A lemma about a ghost parameter

**R5 · a lemma call on a `ghost` parameter** changes the **context**. Code may not read a ghost
parameter, but specs and lemma calls may: a lemma call is ghost code too, and its `ensures` at the
arguments becomes known. In `Probe` the loop is R3's (out, then the join of the rows left, is the
whole join), and the call `MatchesFromBucket(R[i], S)` in the body is what turns `Matches(R[i], S)`,
from the unfolded `Join(R[i..], S)`, into `Emit` of the bucket that `ht` holds. Placeholders:
`ghost log: seq<Visit>`, `b == MinsIn(log, r)`, R1's lemma.

| Experiment | Verifier |
|---|---|
| off R5 `R1_len(log, r);` | ✗ postcondition `ensures n <= \|log\|` |

## Traps

- **Prefix invariants need append lemmas.** `Matches`, `Join` and `PayloadsOf` are defined from
  the front. `Built(ht, S[..j])` or `out == Join(R[..i], S)` is true but "could not be proved to be
  maintained by the loop". Write what is left: `S[j..]`, `R[i..]` (R3).
- **Append, do not prepend.** `[S[j].val] + Get(ht, S[j].key)` reverses each bucket and
  `Emit(…) + out` reverses the rows of R: both fail the invariant. The spec fixes the order.
- **`[] + x` is not `x` inside a call.** In the lemma, a first row with another key leaves
  `[] + PayloadsOf(S[1..], r.key)`; `Emit` of it is not `Emit` of the rest until you assert the
  two buckets equal (R2).
- **`{:induction false}`.** Without it, Dafny's own induction plus the R2 step would prove
  `MatchesFromBucket`. With it, Dafny does not induct by itself: without your recursive call (R1)
  the ensures fails.
- **`S` is ghost in `Probe`.** Reading it in code gives "ghost variables such as S are allowed only
  in specification contexts"; `if |S| == 0 { return; }` gives "return statement is not allowed in
  this context (because it is guarded by a specification-only expression)". The lemma call
  `MatchesFromBucket(R[i], S)` is fine.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction hypothesis for the rest of a list | `if \|S\| > 0 { L(r, S[1..]); }` | R1 |
| let `F(x)` stand for `F(y)` | `assert x == y;` | R2 |
| loop invariant for a front-defined `F` | `invariant acc + F(xs[i..]) == F(xs)` | R3 |
| unfold `F` on a suffix | nothing: `F(xs[i..])` unfolds by itself | R3 |
| update a map, read with a default | `m[k := Or0(m, k) + 1]`, `Or0(m, k)` | R4 |
| an invariant over every key | `invariant forall k :: Get(ht, k) + … == …` | R4, W2 |
| use a fact about a ghost parameter | call a lemma on it: `L(R[i], S);` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
