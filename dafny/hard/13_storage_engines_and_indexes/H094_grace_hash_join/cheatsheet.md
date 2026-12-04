# H094 · Grace hash join: partition, then join each partition: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M158 (the relational join `Matches`/`Join`, an append lemma for a front-recursive
function, moving a lemma's fact onto a growing prefix, `s[..|s|]`), and Dafny basics: methods,
`requires`/`ensures`, `for` loops with invariants, sequences and slices, datatypes, tuples,
lemmas. **New here:** a front-recursive **filter** (`Part`) and its two unfolding cases, where
the "dropped" case needs a step and the "kept" case does not; a `forall` statement that calls a
lemma at **every** partition; a `forall` statement with an `ensures` and a case split in its
body; one update of a **sequence of sequences**; and **multisets**, where equality ignores
order.

**The grace hash join.** A hash join builds a hash table on one input and probes it with the
other; when the build input does not fit in memory, the **grace hash join** (named after the
GRACE database machine of the 1980s; PostgreSQL's multi-batch hash join and the "spill to
disk" path of most engines work the same way) first **partitions** both inputs by a hash of
the join key, writing partition `p` of `R` and partition `p` of `S` to their own files. Then it
joins each pair of partitions on its own, in memory. Here the hash is `P(k) = k % 4`, so there
are four partitions, and `Part(R, p)` is the rows of `R` in partition `p`, in `R`'s order. Two
rows that match have equal keys, so equal `P`: **no match crosses partitions**, which is why
the per-partition joins together find every match (`MatchesPart`, `JoinPart`). The price is the
**order**: the output is partition 0's join, then partition 1's, and so on, not `R`'s order. So
the spec pins the output's exact structure (the four per-partition joins, concatenated) and
says it equals `Join(R, S)` only as a **multiset**: the same triples with the same counts, in
some order. A real system joins each pair with an in-memory hash table; here `NLJoin` (M158's
nested-loop join) takes its place, is given, and joins each pair.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H094` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the missing step: an extensionality `assert` (R1, R4), a lemma call (R2), or the `forall` statement of R5 |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant at `i + 1` | in `Partition`: the `forall` statement calling `PartSnoc` (R2) or the `R[..i + 1]` step (W1) |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q` statement does not prove `Q` for an arbitrary value | a case split and the R4 step in the body (R5) |
| index out of range | `parts[p]` with `p` not known to be below `\|parts\|` | the invariant `\|parts\| == 4` (W1) |
| Verification out of resource (BagSplit) | the verifier gave up, here because the `forall` statement's body lacks the R4 step | add the step; do not raise the limit |
| a call to a ghost function is allowed only in specification contexts | code calls `Part`, `Join` or `Matches` | compute in code (`P`, `NLJoin`); keep the ghost functions in specs, invariants and asserts |

---

## Part 1 · `Partition`, with the milestone `PartSnoc`

Statement: `Partition(R)` returns four sequences, entry `p` being `Part(R, p)`: phase 1 of the
grace join, one pass over `R` that puts each row at the back of its partition. `PartSnoc` is
the "one more row at the back" lemma that the loop needs, because `Part` recurses from the
front.

### One more element at the back of a filter

**R1 · `assert (cs + [c])[1..] == cs[1..] + [c];`** changes the **context**. This is M158's
append lemma, now for a **filter**: `InLocker(cs, l)` (the guide's "coats of `cs` that go to
locker `l`") keeps or drops each coat. A loop adds at the back, the function recurses from the
front, so "one more coat at the back" is a lemma, by induction on `cs`. Dafny supplies the
induction itself (the lemma at `cs[1..]`); the hypothesis speaks of `cs[1..] + [c]`, while
unfolding `InLocker(cs + [c], l)` gives `(cs + [c])[1..]`, and the assert makes them one term.
In the exercise this is `PartSnoc`. Placeholders: `cs: seq<Coat>`, `c: Coat`, `l: int`.

| Experiment | Verifier |
|---|---|
| probe `assert (cs + [c])[0] == cs[0];` | ✓ known |
| off R1 `assert (cs + [c])[1..] == cs[1..] + [c];` | ✗ postcondition `ensures InLocker(cs + [c], l) == InLocker(cs, l) + (if Locker(c.ticket) == l then [c] else [])` |

### A lemma at every partition

**R2 · `forall l | 0 <= l < 3 { R1_snoc(cs, c, l); }`** changes the **context**. A `forall`
statement whose body is one lemma call proves the lemma at every `l` in the range, and then
`forall l :: 0 <= l < 3 ==> …` (the lemma's ensures at `l`) is known. A single call
`R1_snoc(cs, c, 0)` gives locker 0 only. The exercise needs this twice: `PartSnoc` at every
partition inside `Partition`'s loop, and `JoinPart` at every partition in `GraceJoin`.
Placeholders: `cs: seq<Coat>`, `c: Coat`.

| Experiment | Verifier |
|---|---|
| off R2 `forall l \| 0 <= l < 3 { R1_snoc(cs, c, l); }` | ✗ postcondition `ensures forall l :: 0 <= l < 3 ==>` |
| probe `assert InLocker(cs + [c], 3) == InLocker(cs, 3) + (if Locker(c.ticket) == 3 then [c] else []);` | ✗ unknown |

The probe asks about locker 3, outside the `forall`'s range: nothing is known there.

### One entry of a sequence of sequences

**R3 · `bins' := bins[b := bins[b] + [c]];`** changes the **context**: `bins'` has the same
length, entry `b` is the old entry `b` with `c` at its back, and every other entry is unchanged,
all with no step. The index must be valid, and `Locker(t) = t % 3` is in `0 .. 2` by itself,
even for a negative ticket (Dafny's `%` is Euclidean). The same holds for `P(k) = k % 4`.
Placeholders: `bins: seq<seq<Coat>>` with `|bins| == 3`, `c: Coat`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= b < 3;` | ✓ known |
| probe `assert bins'[b] == bins[b] + [c];` | ✓ known |
| probe `assert forall l :: 0 <= l < 3 && l != b ==> bins'[l] == bins[l];` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** hang every coat in its locker, one at a time, and prove each locker holds
`InLocker(cs, l)`. Invariants: `bins` keeps its 3 entries, and entry `l` is `InLocker` of the
coats already hung. Body: R1 at every locker (R2), then the step that turns `cs[..i + 1]` into
`cs[..i] + [cs[i]]` (R1's fact speaks of the second), then the update (R3). After the loop:
`cs[..|cs|]` is `cs`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant \|bins\| == 3` | ✗ postcondition `ensures \|bins\| == 3` · ✗ invariant maintained `invariant forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs[..i], l)` · ✗ index `invariant forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs[..i], l)` · ✗ index `bins := bins[b := bins[b] + [cs[i]]];` |
| off W1 `invariant forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs[..i], l)` | ✗ postcondition `ensures forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs, l)` |
| off W1 `forall l \| 0 <= l < 3 { R1_snoc(cs[..i], cs[i], l); }` | ✗ invariant maintained `invariant forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs[..i], l)` |
| off W1 `assert cs[..i + 1] == cs[..i] + [cs[i]];` | ✗ invariant maintained `invariant forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs[..i], l)` |
| off W1 `assert cs[..\|cs\|] == cs;` | ✗ postcondition `ensures forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs, l)` |

The length invariant is easy to forget, because it never changes: without it the loop forgets
it, and every `bins[l]` becomes an index the verifier cannot check. `Partition` is W1 with four
entries, `Part` for `InLocker` and `PartSnoc` for `R1_snoc`.

## Part 2 · `MatchesPart` and `JoinPart` (milestones)

Statement: `MatchesPart(r, S)` says `r`'s matches in `S` are its matches in `r`'s own partition
of `S`. `JoinPart(R, S, p)` lifts it to a whole partition: joining partition `p` of `R` with
all of `S` is the same as joining it with partition `p` of `S`. Both are inductions Dafny does by
itself, with a case split on whether the first row is in the partition.

### The dropped case of a filter

**R4 · `assert InLocker(cs, l) == InLocker(cs[1..], l);`** changes the **context**. When the
first coat does **not** go to locker `l`, `InLocker(cs, l)` unfolds to
`[] + InLocker(cs[1..], l)`. The verifier knows that form (the probe), but a function applied to
it, `Weight` here, `Matches` or `Join` in the exercise, does not see through the `[] +`. The
assert compares the two sequences; afterwards `Weight` of one is `Weight` of the other. When the
first coat **does** go to locker `l`, no step is needed: `InLocker(cs, l)` is `[cs[0]] + …`, and
`Weight` unfolds on it by itself. Placeholders: `cs: seq<Coat>`, `l: int`.

| Experiment | Verifier |
|---|---|
| probe `assert InLocker(cs, l) == [] + InLocker(cs[1..], l);` | ✓ known |
| off R4 `assert InLocker(cs, l) == InLocker(cs[1..], l);` | ✗ postcondition `ensures Weight(InLocker(cs, l)) == WeightIn(cs, l)` |

In `MatchesPart` the dropped case is `P(S[0].key) != P(r.key)`. Then `S[0].key != r.key` too
(equal keys have equal `P`; the verifier sees that by itself), so `Matches(r, S)` also drops
`S[0]`, and the R4 step for `Part(S, P(r.key))` is all that is missing. In `JoinPart` the
dropped case is the same step for `Part(R, p)`, and the kept case needs the fact
`Matches(R[0], S) == Matches(R[0], Part(S, p))`: that is `MatchesPart` at `R[0]`, since `R[0]`'s
key has partition `p` there.

## Part 3 · `BagSplit` (milestone)

Statement: the multiset of `Join(R, S)` is the sum of the multisets of the four
`Join(Part(R, q), S)`: each triple comes from one row of `R`, and that row is in exactly one
partition. By induction on `R`, done by Dafny: `Join(R, S)` unfolds to
`Matches(R[0], S) + Join(R[1..], S)`, and the proof needs the same unfolding for each of the four
partitions at once.

### A fact for every partition, proved case by case

**R5 · `forall l | 0 <= l < 3 ensures Q(l) { … }`** changes the **context**. A `forall`
statement with an `ensures` proves `Q(l)` for an arbitrary `l` in the range, with a body that
may split cases and assert, and then `forall l :: 0 <= l < 3 ==> Q(l)` is known. Here `Q(l)` is
one unfolding step of `Weight(InLocker(cs, l))`: the first coat counts in its own locker and
nowhere else. The step inside is R4's, for the lockers the first coat is not in. Placeholders:
`cs: seq<Coat>` with `|cs| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Weight(InLocker(cs, 0)) == (if Locker(cs[0].ticket) == 0 then cs[0].size else 0) + Weight(InLocker(cs[1..], 0));` | ✗ unknown |
| off R5 `assert InLocker(cs, l) == InLocker(cs[1..], l);` | ✗ forall postcondition `== (if Locker(cs[0].ticket) == l then cs[0].size else 0) + Weight(InLocker(cs[1..], l))` |
| probe `assert Weight(InLocker(cs, 0)) == Weight(InLocker(cs[1..], 0)) + (if Locker(cs[0].ticket) == 0 then cs[0].size else 0);` | ✓ known |

The first probe sits before the `forall` statement: even at the literal locker 0 the unfolding
is not known, since it would need the R4 step whenever coat 0 goes elsewhere. The second asks the
same question after it (the sum written the other way round) and is known: that difference is
what the `forall` statement adds. The `off R5` row toggles the step **inside** the body: the
statement then cannot prove its own `ensures` for an arbitrary `l`, and the error points at that
`ensures`, not at the lemma's.

### Multisets

**R6 · `multiset(s)`** changes the **goal**: an equation between multisets compares counts, not
positions. Known with no step: `multiset(a + b) == multiset(a) + multiset(b)` on a written
`a + b`, and `+` on multisets is commutative and associative, so regrouping a sum of four needs
nothing. Two sequences in different orders have equal multisets while the sequences differ:
that is exactly the grace join's output against `Join(R, S)`. Placeholders: `a b: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(a + b) == multiset(b) + multiset(a);` | ✓ known |
| probe `assert multiset(a + b) == multiset(b + a);` | ✓ known |
| probe `assert a + b == b + a;` | ✗ unknown |
| probe `assert multiset([1, 2] + [3]) == multiset([3] + [1, 2]) && [1, 2] + [3] != [3] + [1, 2];` | ✓ known |

### Worked combination

**W2 · R4 + R5 + R6:** the tickets of the cloakroom, as a bag, are the tickets of the three
lockers together: `multiset(Tags(cs))` is the sum over `l` of `multiset(Tags(InLocker(cs, l)))`.
Induction on `cs`, done by Dafny. `Tags(cs)` unfolds to `[cs[0].ticket] + Tags(cs[1..])`; a
`forall` statement (R5) gives the same unfolding for every locker, with the R4 step where the
first coat is not in it; the multiset sum regroups by itself (R6).

| Experiment | Verifier |
|---|---|
| off W2 `assert InLocker(cs, l) == InLocker(cs[1..], l);` | ✗ forall postcondition `== (if Locker(cs[0].ticket) == l then [cs[0].ticket] else []) + Tags(InLocker(cs[1..], l))` |

`BagSplit` is W2 with `Join(·, S)` for `Tags`, `Matches(R[0], S)` for `[cs[0].ticket]`, and four
partitions. In the exercise, leaving the step out of the `forall` body does not give a clean
error: the verifier runs out of resource on `BagSplit`.

## Part 4 · `GraceJoin`

Statement: phase 1 is two `Partition` calls, phase 2 four `NLJoin` calls, one per pair of
partitions, concatenated in partition order. The first `ensures` then needs no step at all:
`Partition`'s and `NLJoin`'s `ensures` give it term by term. The second `ensures` is the
soundness theorem: `JoinPart` at every partition (R2) turns each `Join(Part(R, p), Part(S, p))`
into `Join(Part(R, p), S)`, `BagSplit(R, S)` adds them up, and the multiset arithmetic needs no
step (R6). A plain `out := NLJoin(R, S)` satisfies the second `ensures` but fails the first: the
order differs. The first `ensures` pins the grace join's partition-order output, not the
algorithm: four full scans of `R` and `S` that each keep one partition would meet it too (with
more proof), but they would read each input four times.

## Traps

- **Only the dropped case needs a step.** In `MatchesPart`, `JoinPart` and `BagSplit`, the case
  where the first row is in the partition unfolds by itself; the case where it is not needs the
  R4 assert, because `[] + X` is not `X` to a function applied to it.
- **Every partition at once.** `PartSnoc(R[..i], R[i], P(R[i].key))` alone covers one entry; the
  invariant is about all four, and the other three also need the lemma (their "nothing added"
  case). Call it inside a `forall` statement (R2). The same goes for `JoinPart` in `GraceJoin`.
- **The length invariant.** `|parts| == 4` never changes, but the loop forgets it unless it is an
  invariant, and then every `parts[p]` is an "index out of range" (W1).
- **The output is not `Join(R, S)`.** Only its multiset is. Do not try to prove
  `out == Join(R, S)`: it is false whenever two rows of `R` in different partitions come in the
  other order. `R = [Row(1, 0), Row(0, 0)]`, `S = [Row(0, 5), Row(1, 6)]` gives
  `Join(R, S) == [(1, 0, 6), (0, 0, 5)]` but a grace output `[(0, 0, 5), (1, 0, 6)]`.
- **`BagSplit` out of resource.** "Verification out of resource (BagSplit)" with the `forall`
  statement in place means its body lacks the R4 step. Raising the limit is not the fix.
- **`P` is code, `Part` is not.** `Partition` must use `P(R[i].key)` to pick the entry;
  `parts := [Part(R, 0), …]` is rejected before verification ("a call to a ghost function is
  allowed only in specification contexts").
- **`NLJoin` is given.** Call it; its `ensures out == Join(R, S)` is all you need from it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `F(s + [x])` for a front-recursive filter `F` | lemma body `if \|s\| > 0 { assert (s + [x])[1..] == s[1..] + [x]; }` | R1 |
| a lemma at every partition | `forall p \| 0 <= p < 4 { L(…, p); }` | R2 |
| put `x` at the back of entry `b` | `parts := parts[b := parts[b] + [x]];` | R3 |
| the partition of a key in code | `P(k)`, already in `0 .. 3` | R3 |
| first element dropped by a filter `F` | `assert F(s, p) == F(s[1..], p);` | R4 |
| first element kept by a filter | no step | R4 |
| a case-split fact for every partition | `forall q \| 0 <= q < 4 ensures Q(q) { if … { assert …; } }` | R5 |
| split or regroup a multiset of a concatenation | no step, on a written `a + b` | R6 |
| the partition loop's invariants | `\|parts\| == 4` and `forall p :: 0 <= p < 4 ==> parts[p] == Part(R[..i], p)` | W1 |
| a multiset split over partitions | induction + R5's `forall` with the R4 step | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
