# H030 · Hash table with chaining refines a map: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method, function or class
**Rn** there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, constructors, methods, `requires`/`ensures`, `modifies`,
`old(e)`, `fresh(o)`, `while` and `for` loops with invariants, sequences and slices `s[..j]`; and
M044/M045's dynamic-frames shape: a ghost footprint `Repr`, an invariant that reads only
`this, Repr`, ghost updates, and what a mutator's `fresh(Repr - old(Repr))` gives a client; and
M044's array swap (also in M047): a fresh array `nd`, then `data := nd; Repr := Repr + {nd};`. R8
reviews it.
**New here:** an array whose cells are sequences (`array<seq<T>>`) and its initializer, a ghost
`map` as the abstract state (`m[k := v]`, `m - {k}`, `map[]`), Euclidean `%` as an array index, a
search loop with a two-part guard, a recursive function whose `ensures` carries its own induction
hypothesis, a `modifies` clause on a loop, nested-loop invariants for "the part moved so far", and
`--isolate-assertions` to find what an "out of resource" hides.

**Terms.** A **bucket** is one cell of `buckets`: a sequence of **entries**. An entry `e` is a pair
`(k, v)` of type `(int, int)`; `e.0` is its **key** and `e.1` its **value**. **Chaining**: every
key's entry lives in one bucket, its **home bucket** `Hash(k, n)` for `n` buckets, and keys with the
same home share that bucket. `Hash(k, n)` is `k % n`, which for `n > 0` is in `0 .. n - 1` even for
negative `k` (Dafny's `%` is **Euclidean**: `-7 % 3 == 2`). The **abstract state** `Contents` is a
ghost `map<int, int>`: key `k` has value `Contents[k]`, and `k in Contents` says `k` is a key. The
**footprint** `Repr` is a ghost `set<object>`: the map object, its current array, and any old arrays
`Resize` left in it. `NoDupKeys(b)`: no two entries of `b` have the same key. **Rehash**: move every
entry into a new array with a different number of buckets, each to its new home. In `Resize`, a key
is **moved** when its entry is already in the new array. `fresh(X)` in an `ensures` means every object in `X` was allocated by the method.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H030` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one part of `Valid()`) | at the end of the method, that part of the invariant is false or unknown | the write or ghost update that re-establishes it: the right bucket contents (no-dup, soundness), `Contents := …` (soundness, completeness), `Repr := …` (footprint) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass; for an inner loop, the outer loop's invariants do not give it at `j = 0` | an outer invariant that says the same thing for the part already done |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a missing companion invariant (in `Resize`: soundness is what keeps no-dup), or a loop `modifies` clause so the loop does not forget the object's fields |
| function precondition could not be proved (+ related location: the function's `requires`) | a call such as `Hash(k, n)` where `n > 0` is not known | the fact that gives it: `Valid()`'s nonempty part, or `requires` (R3) |
| index out of range | an index is not known to be in bounds; in a loop, often because the loop forgot an array field (`buckets`, `slots`) | a loop `modifies` clause that leaves `this` out (R7) |
| Verification out of resource | the verifier gave up within the resource limit. The whole method is one proof attempt, so no error says what failed. In `Resize` it has two causes: a missing invariant, OR wrong code (a loop bound that skips a bucket, an entry appended to the wrong bucket, no loops yet). Both were measured | rerun with each assertion on its own budget (see *Finding what "out of resource" hides*, Part 5); it then names the failing invariant or `Valid()` part |
| out-parameter 'found', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub's `Get` returns without assigning its results | assign `found` and `v` on every path |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |

---

## Part 1 · the constructor

Statement: `ensures Valid() && fresh(Repr) && Contents == map[] && NumBuckets() == n`, with
`requires n > 0`. `Valid()` is frozen; its parts (used by every checkpoint) are the footprint
(`this` and `buckets` in `Repr`), nonempty (`buckets.Length > 0`), no-dup (every bucket
`NoDupKeys`), soundness (every entry sits in its home bucket and agrees with `Contents`) and
completeness (every key of `Contents` has its entry in its home bucket). Soundness and completeness
together say: the entries in the table are exactly the pairs `(k, Contents[k])`.

### Empty buckets

**R1 · `new seq<int>[n](_ => [])`** changes the **context**: every cell of the new array is known to
be the empty sequence. Without the initializer, the cells hold some sequence the verifier knows
nothing about, so "every bucket has no duplicate key" and "every entry agrees with the map" cannot
be proved for them. The lambda `_ => []` ignores its index. Placeholders: `a: array<seq<int>>`,
`n > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert a[0] == [];` | ✓ known |
| probe `assert forall h :: 0 <= h < a.Length ==> \|a[h]\| == 0;` | ✓ known |
| probe `var c := new seq<int>[n]; assert c[0] == [];` | ✗ unknown |

The last probe allocates without an initializer: the `assert` fails. In the exercise, that
constructor fails 2 postconditions, on no-dup and on soundness.

### The ghost map

**R2 · a ghost `map<int, int>` with `m[k := v]` and `m - {k}`** changes the **context**: the
verifier knows the result key by key. `m[k := v]` has key `k` with value `v`, and every other key
keeps its membership and value. `m - {k}` lacks `k` and keeps the rest. Two maps are equal when
they have the same keys and the same values; Dafny checks that key by key by itself, so equalities
between map literals and chains of updates need no step. `map[]` is the empty map. Placeholders:
`m: map<int, int>`, keys `k`, `j`, a value `v`.

| Experiment | Verifier |
|---|---|
| probe `assert k in m1 && m1[k] == v;` | ✓ known |
| probe `assert forall j :: j in m && j != k ==> j in m1 && m1[j] == m[j];` | ✓ known |
| probe `assert k !in m2 && m2 == m - {k};` | ✓ known |
| probe `assert map[][1 := 5][2 := 6] - {1} == map[2 := 6];` | ✓ known |
| probe `assert m2 == m;` | ✗ unknown |

`m1` is `m[k := v]` and `m2` is `m1 - {k}`. The last probe fails because `m` may have had the key
`k`. This is why the frozen `Client` can end with `b.Contents == map[1 := 11]`: it follows from the
contracts' `old(Contents)[k := v]` and `old(Contents) - {k}` with no step.

In the exercise: allocate `buckets` with the initializer `(_ => [])` (R1), set `Contents := map[];`
(R2) and `Repr := {this, buckets};`. Measured on the solution: without `Contents := map[];`, two
postconditions (completeness, and `Contents == map[]`); without the `Repr` assignment, three
(`this in Repr`, `buckets in Repr`, `fresh(Repr)`).

## Part 2 · `Get` and the milestone `BucketFind`

Statement: `ensures found <==> k in Contents` and `ensures found ==> v == Contents[k]`; `Get` is a
query, with no `modifies` clause. Look only in k's home bucket: `Valid()` says that is the only place
k's entry can be (soundness), and that it is there if k is a key (completeness).

### The home bucket as an index

**R3 · `requires a.Length > 0` before the home cell `a[Slot(x, a.Length)]`** changes the
**context**: `a.Length > 0` is known, so the call `Slot(x, a.Length)` meets `Slot`'s own
`requires n > 0`, and its result `x % a.Length` is an index. Dafny's `%` is Euclidean: for `n > 0`,
`x % n` is in `0 .. n - 1` even for a negative `x`, so it can be larger than `x`. Placeholders:
`a: array<seq<int>>`, `x: int`, the guide's function `Slot(x, n)` (`x % n`, `requires n > 0`), its
result `h`.

| Experiment | Verifier |
|---|---|
| off R3 `requires a.Length > 0` | ✗ precondition `var h := Slot(x, a.Length);` |
| probe `assert 0 <= h < a.Length;` | ✓ known |
| probe `assert Slot(-7, 3) == 2;` | ✓ known |
| probe `assert h <= x;` | ✗ unknown |

Without the step there is one error, "function precondition could not be proved" at the call, with
the related location `Slot`'s `requires n > 0`. No "index out of range" follows at `a[h]`: a failed
check is assumed afterwards. The last probe fails because `x` may be negative (`Slot(-7, 3) == 2`).
In the exercise, `Valid()`'s nonempty part gives `buckets.Length > 0`, so
`buckets[Hash(k, buckets.Length)]` is in range with no step.

### A search loop

**R4 · a search loop `while i < |s| && s[i] >= 0`** changes the **context** after the loop: the
guard is false, so either `i == |s|`, or `i < |s|` and `s[i] < 0`. The invariant "nothing scanned so
far matches" gives the `i == |s|` case its meaning: no element of `s` matches. Without it the
verifier knows only `i <= |s|` after the loop. Placeholders: `s: seq<int>`, the result index `i`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall j :: 0 <= j < i ==> s[j] >= 0` | ✗ postcondition `ensures i == \|s\| ==> forall y :: y in s ==> y >= 0` |
| probe `assert i < \|s\| ==> s[i] < 0;` | ✓ known |

`BucketFind` is this loop with the guard `i < |b| && b[i].0 != k`. Measured on the solution: without
its invariant, its last `ensures` fails; and with a `BucketFind` that lacks that `ensures`, `Get`
fails `found <==> k in Contents` (the not-found case knows nothing).

## Part 3 · `Put` and the milestone `BucketRemove`

Statement: the standard mutator contract (`requires Valid()`, `modifies Repr`,
`ensures Valid() && fresh(Repr - old(Repr))`) with `ensures Contents == old(Contents)[k := v]`.
Write bucket `h := Hash(k, buckets.Length)` once (R3): the old bucket without k's entry, then
`(k, v)` at the end (R5), and update the ghost map (R2). The new bucket has no duplicate key because
`BucketRemove`'s result has none and has no entry with key `k`.

### Writing one bucket

**R5 · writing one cell, `a[h] := a[h] + [x]`,** changes the **context**: cell `h` is the old
sequence with `x` at the end, and every other cell keeps its sequence. So a fact about every cell
("each value in row `h` has remainder `h`") survives the write with no step: the other rows are
unchanged, and in row `h` the old values keep it and `x` has it. The entry has no step to toggle;
its probes show what is known after the write. Placeholders: `a: array<seq<int>>`, `x: int`,
`h := x % a.Length`, and a `requires`/`ensures` pair saying "each value in row `h` has remainder
`h`".

| Experiment | Verifier |
|---|---|
| probe `assert a[h] == old(a[h]) + [x];` | ✓ known |
| probe `assert forall g :: 0 <= g < a.Length && g != h ==> a[g] == old(a[g]);` | ✓ known |
| probe `assert a[..] == old(a[..]);` | ✗ unknown |

The method's `ensures` (the fact about every row) verifies with no step. The last probe fails: cell
`h` did change. In the exercise, `Put` and `Remove` each write one bucket, so `Valid()`'s foralls
change only at that bucket.

### A filter whose `ensures` is its own induction hypothesis

**R6 · a membership `ensures` on a recursive function** changes the **context** of its own body: at
the recursive call `R6_Up(s[1..])`, the verifier knows every `ensures` of the shorter call (an
induction it does by itself). The second `ensures`, "no repeated id in, none out", needs the first:
`[s[0]] + R6_Up(s[1..])` repeats no id only if no card of `R6_Up(s[1..])` has `s[0]`'s id, and that
follows from "every card of `R6_Up(s[1..])` is a card of `s[1..]`" plus `Unique(s)`. Placeholders:
`Card(id, up)`, `s: seq<Card>`, `Unique(s)` (no two cards with the same id), the filter `R6_Up`
(keep the cards with `up`).

| Experiment | Verifier |
|---|---|
| off R6 `ensures forall c :: c in R6_Up(s) <==> c in s && c.up` | ✗ postcondition `ensures Unique(s) ==> Unique(R6_Up(s))` |

`BucketRemove` is the same shape with "`e.0 != k`" for "`c.up`". For the second `ensures` the `==>`
half is enough ("nothing else gets in"); the exercise also needs the `<==` half, "every entry with
another key stays", for completeness. Measured on the solution: without its first `ensures`, 6
errors, in `BucketRemove` itself and in `Put` and `Remove`; with only the `==>` half, 2 errors, `Put`
and `Remove` on completeness.

Measured on the solution's `Put`, one error each: without `Contents := Contents[k := v];`, on
soundness; appending without `BucketRemove`, on no-dup; without the appended `(k, v)`, on
completeness.

## Part 4 · `Remove`

Statement: the mutator contract with `ensures Contents == old(Contents) - {k}`. One write,
`BucketRemove` of k's home bucket (R3, R5, R6), and `Contents := Contents - {k};` (R2). Measured on the
solution: without the ghost update, a postcondition on completeness (a key with no entry); without
the write, one on soundness (an entry with no key).

## Part 5 · `Resize`

Statement: the mutator contract with
`ensures Contents == old(Contents) && NumBuckets() == 2 * old(NumBuckets())`. With `n` the old
number of buckets and `m == 2 * n`, allocate a fresh array of `m` empty buckets (R1), move every
entry of every old bucket to its new home `Hash(e.0, m)` in two nested loops, then swap the array
in. The loops are where the work is: their invariants are `Valid()`'s three table parts for the new
array, restricted to the moved keys.

### A loop that writes only the new array

**R7 · `modifies c` on a loop** changes the **goal list** and the **context**: the loop may write
only `c`, so at the loop head the verifier still knows every field of `this` and of every other
object. Without the clause, a loop in a method with `modifies this` (or `modifies Repr`) may write
anything the method may write, and at the loop head Dafny forgets all of it. `c` may be listed even
though the method's own `modifies` does not name it: it is fresh. Placeholders: class `R7_Box` with
field `w`, method `Fill`, a fresh array `c`.

| Experiment | Verifier |
|---|---|
| off R7 `modifies c` | ✗ postcondition `ensures fresh(c) && c.Length == n && w == old(w)` |
| probe `assert w == old(w);` | ✓ known |

In `Resize`, put `modifies nb` on the outer loop; the inner loop inherits it. Then `buckets`,
`Contents`, `Repr` and `Valid()` stay known in both loops with no invariant. Measured on the
solution: without it, 5 errors ("index out of range" at `buckets[i]`, and four invariants "not
maintained").

### Swapping in a fresh array (review of M044)

**R8 · `Repr := Repr + {c}` after `cell := c`** changes the **goal list**: the invariant asks for
`cell in Repr`, and the new array is not in `Repr` until it is added. Because `c` is fresh,
`fresh(Repr - old(Repr))` still holds: the only object that joined is new. The old array may stay in
`Repr`; an unused object in a footprint is harmless. Placeholders: class `R8_Box` with a one-slot
`cell: array<int>`, ghost `Val` and `Repr`, invariant `Inv()`, method `Renew`.

| Experiment | Verifier |
|---|---|
| off R8 `Repr := Repr + {c};` | ✗ postcondition `this in Repr && cell in Repr && cell.Length == 1 && cell[0] == Val` |
| probe `assert fresh(Repr - old(Repr));` | ✓ known |

### Worked combinations

**W1 · R1 + R3 + R5: sort cards into rows by `id % n`, one pass.** The invariants are the two halves of
"the rows describe the scanned part `s[..i]`": soundness (every card in row `h` belongs there and
comes from `s[..i]`) and completeness (every card of `s[..i]` is in its row). This is the shape of
`Resize`'s invariants, with "scanned" for "moved". The loop writes only the fresh `a`, so it needs no
`modifies` clause of its own.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall h, c :: 0 <= h < n && c in a[h] ==> c.id % n == h && c in s[..i]` | ✗ postcondition `ensures forall h, c :: 0 <= h < n && c in a[h] ==> c.id % n == h && c in s` |
| off W1 `invariant forall c :: c in s[..i] ==> c in a[c.id % n]` | ✗ postcondition `ensures forall c :: c in s ==> c in a[c.id % n]` |

**W2 · nested loops: collect every value of the rows of `a` into `out`.** The processed part is "the
rows before `i`" in the outer loop, and "the rows before `i`, plus `row[..j]`" in the inner loop. The
inner loop must restate the outer fact (it is about `out`, which the inner loop changes), and add
its own fact about the prefix. At `j == |row|` the prefix is the whole row, which gives the outer
fact at `i + 1` with no step.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall g, y :: 0 <= g < i && y in a[g] ==> y in out` | ✗ postcondition `ensures forall g, y :: 0 <= g < a.Length && y in a[g] ==> y in out` · ✗ invariant on entry `invariant forall r, y :: 0 <= r < i && y in a[r] ==> y in out` |
| off W2 `invariant forall r, y :: 0 <= r < i && y in a[r] ==> y in out` | ✗ invariant maintained `invariant forall g, y :: 0 <= g < i && y in a[g] ==> y in out` |
| off W2 `invariant forall y :: y in row[..j] ==> y in out` | ✗ invariant maintained `invariant forall g, y :: 0 <= g < i && y in a[g] ==> y in out` |

The first row is the pattern behind `Resize`'s "on entry" checkpoints: an inner invariant about the
rows before `i` is proved at `j = 0` from the outer one.

**W3 · R7 + R8 on a class: a shelf doubles its array.** A fresh array `c` of twice the length, a loop
that may write only `c` copies the old slots (R7), then `c` replaces the old array and joins the
footprint (R8).

| Experiment | Verifier |
|---|---|
| off W3 `modifies c` | ✗ postcondition `this in Repr && slots in Repr && Vals == slots[..]` · ✗ postcondition `ensures Inv() && fresh(Repr - old(Repr))` · ✗ postcondition `ensures Vals == old(Vals) + seq(\|old(Vals)\|, _ => 0)` · ✗ index `invariant forall k :: 0 <= k < i ==> c[k] == slots[k]` · ✗ index `c[i] := slots[i];` |
| off W3 `invariant forall k :: 0 <= k < i ==> c[k] == slots[k]` | ✗ postcondition `ensures Vals == old(Vals) + seq(\|old(Vals)\|, _ => 0)` |
| off W3 `Repr := Repr + {c};` | ✗ postcondition `this in Repr && slots in Repr && Vals == slots[..]` |

Without the loop's `modifies c`, the loop may write `this`, so at its head `slots` is forgotten
(both "index" errors) and so are `Repr` and `Vals` (the three postconditions).

### Putting it together

`Resize` combines W3's frame (R7, R8) with W1's soundness/completeness invariants, nested as in W2.
Each loop has three invariants, one per table part of `Valid()`, for `nb` with `m` buckets:

- no-dup: every bucket of `nb` has `NoDupKeys`;
- soundness: every entry of `nb[h]` has `Hash(e.0, m) == h`, agrees with `Contents`, **and is
  moved**;
- completeness: every moved key `k` of `Contents` has `(k, Contents[k])` in `nb[Hash(k, m)]`.

"Moved" is `Hash(k, n) < i` in the outer loop and `Hash(k, n) < i || (entry in b[..j])` in the inner
loop. The "and is moved" in soundness is what keeps no-dup: the entry `b[j]` being appended is not
moved yet (`NoDupKeys(b)` keeps its key out of `b[..j]`), so no entry of `nb` has its key. Measured
on the solution, deleting one invariant at a time: the outer soundness or completeness invariant
gives a postcondition on that part of `Valid()` plus "on entry" for the inner copy (as in W2's first
row); the inner soundness invariant gives "not maintained" on the outer soundness and inner no-dup
invariants; the outer no-dup, inner no-dup or inner completeness invariant gives "Verification out
of resource" (next section). Without `Repr := Repr + {nb};`, a postcondition on `buckets in Repr`;
without `buckets := nb;`, one on `NumBuckets() == 2 * old(NumBuckets())`.

### Finding what "out of resource" hides

By default Dafny proves all of `Resize` in one attempt, with one resource budget. When that attempt
gives up, the only message is `Verification out of resource (HashMap.Resize)`, and it has two
causes: a missing invariant, or wrong code with the right invariants. Rerun from the repo root with
each assertion (every invariant, every `ensures`, every index check) proved on its own budget:

`.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 --isolate-assertions dafny/hard/04_objects_and_dynamic_frames/H030_hash_table_chaining/problem.dfy`

The flag changes nothing in the file, so the spec stays frozen; the solution verifies with it too.
Measured at this limit, one change to the solution per row:

| Change to the solution | Default | With `--isolate-assertions` |
|---|---|---|
| outer loop `for i := 0 to n - 1` (skips the last bucket) | out of resource | ✗ postcondition on `Valid()`'s completeness |
| no loops at all (allocate `nb`, then swap it in) | out of resource | ✗ postcondition on `Valid()`'s completeness |
| inner loop replaced by `nb[i] := buckets[i];` (copy, no rehash) | out of resource | out of resource, now at the outer soundness and outer completeness invariants |
| outer no-dup invariant deleted | out of resource | out of resource at `ensures Valid() && …`, and ✗ invariant on entry on the inner no-dup invariant |
| inner no-dup invariant deleted | out of resource | out of resource at the outer no-dup invariant |
| inner completeness invariant deleted | out of resource | ✗ invariant maintained on the outer completeness invariant |

An out-of-resource that names one invariant says where to look: that invariant is missing a
companion, or the code that should keep it (the loop bound, the bucket the entry is appended to)
is wrong. An `assert` at the loop exit does not help on its own: it joins the same single attempt
and runs out with it.

The frozen `Client` never sees a method body: it verifies from the contracts alone. `b` and `s`
have disjoint footprints because each constructor's `Repr` is fresh, and each mutator's
`fresh(Repr - old(Repr))` keeps them disjoint, so `s.Remove(1)` and `b.Resize()` cannot touch the
other map.

## Traps

- **Read `Valid()` before writing code.** It is frozen, and every checkpoint names one of its parts
  (footprint, nonempty, no-dup, soundness, completeness). A method is done when all five hold again.
- **No search in `Resize`.** Appending each moved entry to its new bucket is enough: keys are unique
  across the whole table (`Contents` is a map, and each key has one home), so no entry of `nb` has
  the key being moved. The proof of that is the "and is moved" in the soundness invariant, not code.
- **`modifies nb` on the loop.** A loop inside a method with `modifies Repr` may write all of `Repr`
  by default, and then forgets `buckets` (even its length), `Contents` and `Valid()` at the loop head
  (R7). One clause on the outer loop fixes both loops.
- **Restate the outer facts in the inner loop.** The inner loop changes `nb`, so the outer
  invariants about `nb` must be repeated (with the prefix part added), or they are lost (W2).
- **"Out of resource" in `Resize` is a missing invariant OR wrong code.** Deleting the outer no-dup,
  inner no-dup or inner completeness invariant gives it, and so does correct invariants with a wrong
  loop bound (`0 to n - 1`), no loops yet, or entries copied without rehashing. Do not just compare
  invariants: rerun with `--isolate-assertions` (Part 5) to see which invariant or `Valid()` part
  fails.
- **Both directions in `BucketRemove`'s membership `ensures`.** With `==>` alone, its no-dup
  `ensures` still verifies, but `Put` and `Remove` fail on completeness: nothing says the other keys'
  entries survive (R6).
- **`%` is Euclidean, and `Hash` needs `n > 0`.** `Valid()`'s nonempty part supplies
  `buckets.Length > 0` in every method; in `Resize`, `m == 2 * n > 0` follows from it.
- **Ghost state cannot drive code.** `Contents` is ghost, so `Resize` cannot loop over its keys, and
  `Get` cannot read `Contents[k]`: both work on `buckets`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an array of n empty sequences | `new seq<(int, int)>[n](_ => [])` | R1 |
| set / remove a key of a ghost map | `Contents := Contents[k := v];` / `Contents := Contents - {k};` | R2 |
| the empty map | `map[]` | R2 |
| a home bucket, always in range | `Hash(k, buckets.Length)` (Euclidean `%`, `Valid()` gives `Length > 0`) | R3 |
| change one bucket, keep the others | `buckets[h] := … ;` (one write) | R5 |
| find the first match, or none | `while i < \|s\| && !match(s[i]) invariant forall j :: 0 <= j < i ==> !match(s[j])` | R4 |
| a recursive filter that keeps a property | `ensures forall x :: x in F(s) <==> x in s && keep(x)` before the property's `ensures` | R6 |
| a loop that writes only a new array | `for i := 0 to n modifies nb invariant …` | R7 |
| swap a fresh array into the footprint | `buckets := nb; Repr := Repr + {nb};` | R8 |
| rows that describe a scanned part | soundness `c in a[h] ==> … && c in s[..i]` + completeness `c in s[..i] ==> c in a[…]` | W1 |
| nested loops over rows | outer: rows `< i`; inner: rows `< i` again, plus `row[..j]` | W2 |
| rebuild an object's array | fresh array, loop `modifies c`, then swap and `Repr := Repr + {c}` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
| see what an "out of resource" hides | `dafny verify … --isolate-assertions problem.dfy` | Part 5 |
