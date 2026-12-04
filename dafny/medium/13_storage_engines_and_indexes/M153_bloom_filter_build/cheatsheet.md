# M153 · Bloom filter: exact bits, no false negatives: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
arrays, sequences and slices `s[..k]`, `exists`; E114 (the filter as bits, `H`, `% M` positions).
**New here:** the Bloom filter as an array built from a key list with `k` hashes, an array
initializer, a nested loop and what it forgets, an invariant with an `exists` in it, a loop that
computes a ghost `forall`, the sequence constructor `seq(n, f)`, and the three tools for an
`exists` in a lemma: naming a witness (`:|`), supplying one (`assert`), and a `forall` statement
that does both for every bit.

**The Bloom filter.** A Bloom filter keeps a set of keys as `M` bits (here 16) and `k` hash
functions. The number `k` is fixed when the filter is built: RocksDB derives it from the
configured bits per key and stores it with the filter. Here the hashes come from a family of
`K = 3`, so `k <= 3`. Inserting a key sets its `k` bits; a query for `x` answers "maybe" when all
`k` bits of `x` are set and "no" otherwise. Bits are only ever set, so a key that was inserted
always finds its bits set: there are **no false negatives** (the frozen `NoFalseNegatives`). A key
that was not inserted may find its bits set by other keys: a **false positive**, which callers
accept in exchange for the small size. LSM-tree stores such as RocksDB and Cassandra keep one
filter per SST file (RocksDB can also partition it inside the file), so a read skips every file
whose filter says "no". `Exact` pins the filter to the key list: without it, all 16 bits true
would also have no false negatives. Compaction does not OR filters: it writes new files and builds
their filters again from the keys that survive, since an OR would keep the bits of keys it dropped.
OR-merge is for filters with the same `M`, `k` and hashes built separately over disjoint shards of
one key set (sharded or distributed filters; Hadoop's `BloomFilter.or`). That is `Union`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M153` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, or the step that supplies the missing fact |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | `new bool[M](_ => false)` (R1), or fix the invariant at `n = 0` / `i = 0` |
| this invariant could not be proved to be maintained by the loop | one pass does not keep it; on an outer invariant after a nested loop, usually the inner loop forgot it | restate it in the inner loop (R3); for an accumulator, fold with `r && …` (R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for some value | the missing case, or its witness `assert` (R6) |
| assertion might not hold | the asserted fact is not known there; for a witness, often the wrong index | in `s + t`, element `k` of `t` is at `\|s\| + k` |
| a call to a ghost predicate is allowed only in specification contexts | code calls `MayContain` (or `Exact`, `Hashed`) | compute the value from the array (R4) |

---

## Part 1 · `Build`

Statement: return a new array of 16 bits that is the exact filter of `keys` with `k` hashes: bit
`j` is true exactly when some hash `i < k` of some key is `j`. `k` is a parameter, so the writes
of one key are a loop over `i`. The method has no `modifies` clause; it may write
`bits` because it allocates it.

### Starting from all-false bits

**R1 · `new bool[n](_ => false)`** changes the **context**: every cell is known to be `false`. A
plain `new bool[n]` gives cells the verifier knows nothing about, so "nothing set at the start"
needs the initializer. Placeholders: `n: nat`, `b: array<bool>`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < n ==> !b[k];` | ✗ unknown |
| off R1 `b := new bool[n](_ => false);` | ✗ postcondition `ensures forall k :: 0 <= k < n ==> !b[k]` |

### An exact invariant with `exists`

**R2 · `invariant forall j :: … (b[j] <==> exists i' :: 0 <= i' < i && P(i', j))`** changes the
**goal list**: it says exactly which cells the passes so far have set. At `i = 0` the `exists` is
empty, so every cell is off (R1). One pass keeps it: the write `b[Lamp(i, x)] := true` puts the
term `Lamp(i, x)` into the proof, and that is the witness `i' = i` for the newly set cell. In the
exercise this is the inner loop's "hashes of `keys[n]` done so far". Placeholders: `x: int`, the
lamp positions `Lamp(i, x) = (x + 3i) % 8` for `i < 2`, and `c <= 2`, the number of lamps a badge
lights.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall j :: 0 <= j < 8 ==> (b[j] <==> exists i' :: 0 <= i' < i && Lamp(i', x) == j)` | ✗ postcondition `ensures forall j :: 0 <= j < 8 ==> (b[j] <==> exists i :: 0 <= i < c && Lamp(i, x) == j)` |

### A loop inside a loop

**R3 · a nested loop that writes an array** changes the **context**: at the inner loop's head
the verifier forgets every cell of the array, including the ones the outer invariant describes.
So the inner loop restates them as its own invariant. Without that, the miss is reported on the
**outer** invariant, which can no longer be shown after the inner loop. Placeholders: `m: nat`,
a power lamp `b[0]` switched on first; the passes write only lamps 1 .. 7.

| Experiment | Verifier |
|---|---|
| off R3 `invariant b[0]` | ✗ invariant maintained `invariant b[0]` |

### Worked combination

**W1 · R3 + nested invariants:** switch on the lamps of every badge in `xs` and prove the one-way
fact "every lamp a badge lights is on". The outer invariant covers `xs[..n]`; the inner loop
restates it (R3) and adds the lamps of the current badge done so far. No step is needed to turn
`xs[..|xs|]` into `xs`, or "`xs[..n]` plus all lamps of `xs[n]`" into `xs[..n + 1]`. The one-way
fact needs no initializer, since a lamp on by accident does not break it; `Exact` is two-way, and
that is why the exercise needs R1 and R2's `<==>`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: 0 <= j < 8 && Lit(xs[..n], j) ==> b[j]` | ✗ postcondition `ensures forall j :: 0 <= j < 8 && Lit(xs, j) ==> b[j]` · ✗ invariant on entry `invariant forall k :: 0 <= k < 8 && Lit(xs[..n], k) ==> b[k]` |
| off W1 `invariant forall k :: 0 <= k < 8 && Lit(xs[..n], k) ==> b[k]` | ✗ invariant maintained `invariant forall j :: 0 <= j < 8 && Lit(xs[..n], j) ==> b[j]` |
| off W1 `invariant forall i' :: 0 <= i' < i ==> b[Lamp(i', xs[n])]` | ✗ invariant maintained `invariant forall j :: 0 <= j < 8 && Lit(xs[..n], j) ==> b[j]` |

The exercise's inner invariant is R2's shape with W1's restatement inside it: the outer `<==>`,
with "or some hash `i' < i` of `keys[n]` gives `j`" added on the right.

## Part 2 · `Query`

Statement: return `MayContain(bits[..], x, k)`, computed by code. `MayContain` is ghost, and its
`forall` runs over `i < k` with `k` a parameter, so the code is a loop.

**R4 · `invariant r <==> forall i' :: 0 <= i' < i ==> P(i')`** (an accumulator) changes the
**goal list**: the loop folds `P(i)` into `r` with `&&`, and the invariant says what `r` holds
after `i` passes. At `i = 0` the `forall` is empty and `r` is `true`; at `i = c` it is the
`ensures`. The verifier knows `b[..][p]` is `b[p]` by itself. Placeholders: `b: array<bool>` of
length 8, `x: int`, `c <= 2`, the ghost predicate `AllOn(b, x, c)` = the first `c` lamps of `x`
are on.

| Experiment | Verifier |
|---|---|
| off R4 `invariant r <==> forall i' :: 0 <= i' < i ==> b[Lamp(i', x)]` | ✗ postcondition `ensures r == AllOn(b[..], x, c)` |
| probe `r := b[Lamp(i, x)];` | ✗ invariant maintained `invariant r <==> forall i' :: 0 <= i' < i ==> b[Lamp(i', x)]` |

## Part 3 · `Union`

Statement: if `a` is the exact filter of `keys1` and `b` of `keys2`, both with `k` hashes, the
bitwise OR `seq(M, j requires 0 <= j < M => a[j] || b[j])` is the exact filter of
`keys1 + keys2`. `seq(n, f)` is the sequence of length `n` whose element `j` is `f(j)`; here `f`
is a lambda `j => …` whose `requires 0 <= j < M` lets its body read `a[j]` and `b[j]`, and Dafny
checks that every index it is applied to meets it. Bit `j` of that `seq(…)` is `a[j] || b[j]`
with no step.

### Naming and supplying witnesses

**R5 · `var n, i :| P(n, i);`** changes the **context**: from a known `exists` (here `Lit`,
unfolded) it names one pair of witnesses. Afterwards `P(n, i)` is known and nothing else about
`n` and `i`. Placeholders: `xs: seq<int>`, `j: int` with `Lit(xs, j)`.

| Experiment | Verifier |
|---|---|
| probe `assert Lamp(i, xs[n]) == j;` | ✓ known |
| probe `assert n < \|xs\| && i < 2;` | ✓ known |
| probe `assert Lamp(0, xs[n]) == j;` | ✗ unknown |

**R6 · `assert P(t);` before an `exists m :: P(m)` goal** changes the **context**: the verifier
never invents a witness; it tries only terms already in the proof, and the `assert` puts `t` in.
In a concatenation `s + t`, element `k` of `s` keeps its index and element `k` of `t` is element
`|s| + k`. Placeholders: `s t: seq<int>`, `k: nat` with `k < |t|`, `j: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Lamp(0, (s + t)[k]) == j;` | ✗ unknown |
| off R6 `assert Lamp(0, (s + t)[\|s\| + k]) == j;` | ✗ postcondition `ensures exists m :: 0 <= m < \|s + t\| && Lamp(0, (s + t)[m]) == j` |

### One proof per bit

**R7 · `forall k | R(k) ensures Q(k) { … }`** (a `forall` statement) changes the **context**: it
proves `Q(k)` for an arbitrary `k` with `R(k)`, with proof steps about that `k` in the body
(`assert`, `:|`, `if`), and afterwards `forall k :: R(k) ==> Q(k)` is known. A goal that needs a
different witness for each `k` is proved this way. Placeholders: `s t: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R7 `assert (s + t)[\|s\| + k] % 8 == t[k] % 8;` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> exists m :: 0 <= m < \|s + t\| && (s + t)[m] % 8 == t[k] % 8` · ✗ forall postcondition `ensures exists m :: 0 <= m < \|s + t\| && (s + t)[m] % 8 == t[k] % 8` |

### Worked combination

**W2 · R5 + R6 + R7:** every lamp lit by the badges `xs` is lit by `xs + ys`. A `forall`
statement over the lamps (R7); in it, name the badge and the lamp (R5) and assert the witness in
`xs + ys` (R6). A badge of `xs` keeps its index. The other way, from `xs + ys` back to `xs` or
`ys`, needs no step (the probe). `Union` is this twice, once with `|keys1| + n` for the keys of
`keys2`.

| Experiment | Verifier |
|---|---|
| off W2 `assert Lamp(i, (xs + ys)[n]) == j;` | ✗ forall postcondition `ensures Lit(xs + ys, j)` |
| probe `assert forall j :: 0 <= j < 8 && Lit(xs + ys, j) ==> Lit(xs, j) \|\| Lit(ys, j);` | ✓ known |

## Traps

- **`new bool[M]` is not all false to the verifier.** Without the initializer the outer invariant
  fails "on entry" (R1).
- **The inner loop forgets `bits`.** An inner invariant without the outer part fails the outer
  invariant as "not maintained" (R3). Restating only the outer part fails both invariants: after
  one write, bit `H(i, keys[n])` is true but not yet `Hashed(keys[..n], …)`.
- **Three plain writes do not do.** `bits[H(0, keys[n])] := true;` and two more set 3 bits even
  when `k < 3`, so the outer invariant is not maintained. Three guarded writes `if 0 < k { … }`,
  `if 1 < k { … }`, `if 2 < k { … }` do verify, only because this family has `K = 3`; the inner
  loop with R2's invariant is the shape that works for any family.
- **`MayContain`, `Exact` and `Hashed` are ghost.** `maybe := MayContain(bits[..], x, k);` is
  rejected before verification. Fold the `k` bits in a loop (R4).
- **`maybe := bits[H(i, x)]` forgets the earlier bits.** The accumulator needs `maybe && …`; the
  plain read fails the invariant as "not maintained".
- **The witness index in `keys1 + keys2`.** A key of `keys2` at index `n` is at `|keys1| + n`; the
  witness at `n` fails "assertion might not hold" (R6).
- **Only one direction needs work.** `(a[j] || b[j]) ==> Hashed(keys1 + keys2, k, j)` needs the
  witnesses; `Hashed(keys1 + keys2, k, j) ==> a[j] || b[j]` needs no step (W2's probe).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new array, every cell false | `bits := new bool[M](_ => false);` | R1 |
| "exactly the cells set so far" | `invariant forall j :: 0 <= j < M ==> (bits[j] <==> … \|\| exists i' :: 0 <= i' < i && …)` | R2 |
| keep outer facts across an inner loop that writes the array | repeat them as inner invariants | R3 |
| a ghost `forall i :: 0 <= i < k ==> P(i)` in code | `r := true;` and a loop with `r := r && P(i);`, `invariant r <==> forall i' :: 0 <= i' < i ==> P(i')` | R4 |
| bitwise OR of two filters | `seq(M, j requires 0 <= j < M => a[j] \|\| b[j])` | Part 3 |
| name the witnesses of a known `exists` | `var n, i :\| 0 <= n < \|s\| && 0 <= i < k && …;` | R5 |
| prove an `exists` | `assert P(t);` at the witness `t` | R6 |
| element `k` of the second part of `s + t` | `(s + t)[\|s\| + k]` | R6 |
| prove a fact for every bit, each with its own witness | `forall j \| 0 <= j < M ensures Q(j) { … }` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
