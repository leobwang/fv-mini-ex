# M152 · Hash index refines `map<K, set<RowId>>`: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, tuples `(a, b)` with fields `.0` and `.1`, sets and the operators `+`, `<=`.
**New here:** a hash index and its abstraction (a nested set comprehension under a map
comprehension), why a comprehension needs a *witness term*, the `forall` statement with `:|` to
prove one set is inside another, a loop invariant that carries a membership fact, and a `ghost` parameter that keeps code from
reading the other buckets.

**The hash index.** A secondary index on a column maps a value to the rows that have it. A RowId
is a row's position in the table, and several rows may share a value, so the logical model is a
map from keys to *sets* of RowIds, `map<int, set<nat>>`. A hash index stores entries
`(key, rid)` in buckets and puts each entry in bucket `P(key) = key % 4`, so a lookup reads one
bucket and never the others. PostgreSQL's hash index works this way (its buckets are pages, and it
stores the key's 32-bit hash with the row pointer, then rechecks the row); here the bucket keeps the
key itself. `BucketsOk(b)` is the placement rule, and it is what lets Lookup ignore the other
three buckets. The exercise makes "reads one bucket" part of the signature: Lookup gets `bucket`,
which must equal `b[P(k)]`, and `b` only as a `ghost` parameter, which code cannot read. `Abs(b)` is the meaning of the buckets: refinement means each operation on buckets
does the matching operation on that map.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M152` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| possible violation of postcondition of forall statement | the body of a `forall x \| … ensures Q(x) { … }` does not prove `Q(x)` | a step inside the body (R2: the witness term at the new position) |
| assertion might not hold | the asserted fact is not known there; `assert x in Comprehension` usually fails like this | assert the witness term instead (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | the prefix step in the body (R3) |
| a call to a ghost function is allowed only in specification contexts | code calls `Filter`, `Entries`, `Abs`, … | compute the value in code; mention the ghost function only in invariants and asserts |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | code reads a ghost value (Lookup's `b`) and then assigns a real variable such as `out` | read only the non-ghost parameter `bucket` |
| out-parameter 'b'', which is subject to definite-assignment rules, might be uninitialized | the stub's empty body never assigns the result | assign it |

---

## Part 1 · `Insert`

Statement: return `b'`, the buckets with the entry `(k, rid)` added, such that the placement rule
still holds and, for every key `q`, the RowIds of `q` grow by `rid` when `q == k` and stay the same
otherwise. `Get(m, q)` reads a key that may be absent as `{}`, so one `ensures` covers new and old
keys alike. Appending to bucket `P(k)` is the whole code. The proof is that `Entries` grew by
exactly that entry; then the per-key `ensures` and `BucketsOk(b')` need no step.

### The new entry

**R1 · `assert t[r][n] == x;` (a witness term)** changes the **context**. The verifier knows a
member of `set i, j | … :: t[i][j]` only at a term `t[i][j]` that occurs in the proof; it never
guesses indices. So `assert x in Books(t);` fails, while writing down where `x` is (here: at index
`|sh[r]|` of shelf `r`, since it was appended) puts it in. In the exercise, the new entry sits at
`b'[P(k)][|b[P(k)]|]`. Placeholders: `sh: seq<seq<(int, int)>>` a bookcase, `r < |sh|` a shelf,
`x` a book, `t` the bookcase with `x` appended to shelf `r`.

| Experiment | Verifier |
|---|---|
| probe `assert x in Books(t);` | ✗ unknown |
| off R1 `assert t[r][\|sh[r]\|] == x;` | ✗ postcondition `ensures x in Books(t)` |

### The old entries

**R2 · `forall e | e in A ensures e in B { var i, j :| …; … }`** changes the **context**. It proves
the `ensures` for an arbitrary `e`, and afterwards `forall e :: e in A ==> e in B`, that is
`A <= B`, is known. Inside, `var i, j :| P(i, j);` turns "`e` is in the comprehension" into named
indices; R1 at the same position of the new bookcase then finishes. The other direction, "every
member of the new set is old or `x`", needs no step: there the indices come from the new
comprehension, and the verifier can rewrite the term `t[i][j]` by itself. Placeholders as in R1.

| Experiment | Verifier |
|---|---|
| probe `assert Books(sh) <= Books(t);` (before the `forall`) | ✗ unknown |
| probe `assert e in Books(t);` (after `:\|`) | ✗ unknown |
| off R2 `assert t[i][j] == e;` | ✗ forall postcondition `forall e \| e in Books(sh) ensures e in Books(t) {` |
| probe `assert Books(t) <= Books(sh) + {x};` | ✓ known |

### Worked combination

**W1 · R1 + R2:** put book `x` on shelf `r`; every author's titles grow by exactly `x`'s title.
This is step 2 of the Insert skeleton, on books instead of index entries: the per-author `ensures`
follows with no step once `Books(t) == Books(sh) + {x}` is known.

| Experiment | Verifier |
|---|---|
| off W1 `assert t[r][\|sh[r]\|] == x;` | ✗ postcondition `ensures forall a :: Titles(t, a) == Titles(sh, a) + (if a == x.0 then {x.1} else {})` |
| off W1 `assert t[i][j] == e;` | ✗ forall postcondition `forall e \| e in Books(sh) ensures e in Books(t) {` |
| probe `assert Books(t) == Books(sh) + {x};` | ✓ known |

## Part 2 · `Lookup`

Statement: given `bucket == b[P(k)]`, with `b` ghost so that no other bucket can be read, return
the RowIds of the bucket's entries with key `k`, in bucket order (`Filter(bucket, k)`). As a set,
that must be exactly what the abstract map says about all four buckets, `Get(Abs(b), k)`.
`Filter` is ghost, so the code builds `out` in a loop.

### The loop

**R3 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. To unfold
`Coats(s[..k + 1], g)` one element, the verifier needs "`s[..k + 1]` without its last element is
`s[..k]`", and it does not see that by itself; the assert makes it compare the two sequences
element by element (extensionality). After a loop, `assert s[..|s|] == s;` does the same job:
it turns facts about the scanned prefix into facts about `s`. Placeholders: `s: seq<(int, int)>` a
coat rail of hangers (guest, coat), `g` a guest, `k < |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures Coats(s[..k + 1], g) == Coats(s[..k], g) + (if s[k].0 == g then [s[k].1] else [])` |

**R4 · `invariant forall x :: x in c <==> (g, x) in s[..i]`** changes the **goal list**. The loop
carries the membership fact that the `ensures` needs, so no lemma about the recursive `Coats` is
needed. It holds at `i = 0` (both sides empty), and one pass keeps it: either `c` gains `s[i].1`
and the prefix gains `(g, s[i].1)`, or neither changes. In the exercise it is what turns `out` into
a set: with it, and `BucketsOk` placing every entry with key `k` in bucket `P(k)`, the set
`ensures` needs no step. Placeholders as in R3; `c` the coats found so far.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall x :: x in c <==> (g, x) in s[..i]` | ✗ postcondition `ensures forall x :: x in c <==> (g, x) in s` |

### Worked combination

**W2 · R3 + R4:** list guest `g`'s coats on rail `s`, keeping `c` in step with the scanned prefix.
This is the Lookup skeleton on a coat rail instead of a bucket.

| Experiment | Verifier |
|---|---|
| off W2 `invariant c == Coats(s[..i], g)` | ✗ postcondition `ensures c == Coats(s, g)` |
| off W2 `invariant forall x :: x in c <==> (g, x) in s[..i]` | ✗ postcondition `ensures forall x :: x in c <==> (g, x) in s` |
| off W2 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant c == Coats(s[..i], g)` |
| probe `assert c == Coats(s, g);` | ✗ unknown |
| off W2 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures c == Coats(s, g)` |

## Traps

- **Asserting the membership is not a witness.** `assert (k, rid) in Entries(b');` gives
  "assertion might not hold". Name the position: `b'[P(k)][|b[P(k)]|]`.
- **The position must be where the entry is.** Prepending (`[(k, rid)] + b[P(k)]`) moves the new
  entry to index 0 and shifts every old one, so the R1 step and the assert inside the R2 `forall`
  both fail ("assertion might not hold"). Append, or name the positions that match.
- **The right bucket.** Appending to bucket 0 instead of `P(k)` fails `BucketsOk(b')`, with the
  related location at the `forall` inside `BucketsOk`. With the R1 step left at bucket `P(k)`
  there are three more errors ("assertion might not hold", "index out of range") on that step.
- **Lookup cannot scan the table.** `b` is ghost, so a loop over `b[h]` for every `h` that appends
  to `out` is rejected: "assignment to non-ghost variable is not allowed in this context, because
  the statement is in a ghost context". Scan `bucket`.
- **Both directions of the membership invariant.** Writing only `r in out ==> (k, r) in
  bucket[..i]` fails the set `ensures`: a set equality needs `<==>`.
- **`Filter` and the other spec functions are ghost.** `out := Filter(bucket, k);` is rejected
  before verification: "a call to a ghost function is allowed only in specification contexts".
- **No step for the hash.** `P(k) = k % 4` is in `0 .. 3` even for negative `k` (Euclidean `%`),
  so `b[P(k)]` needs no bound check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append to one bucket of a `seq<seq<…>>` | `b[h := b[h] + [x]]` | |
| show `x` is in `set i, j \| … :: t[i][j]` | `assert t[i0][j0] == x;` at its actual position | R1 |
| show `A <= B` for comprehensions | `forall e \| e in A ensures e in B { var i, j :\| …; assert t[i][j] == e; }` | R2 |
| name the indices behind a comprehension member | `var i, j :\| 0 <= i < \|b\| && 0 <= j < \|b[i]\| && b[i][j] == e;` | R2 |
| new set ⊆ old set plus `x` after an append | no step | R2 |
| unfold a last-element recursive function on a growing prefix | `assert s[..i + 1][..i] == s[..i];` | R3 |
| from the scanned prefix to the whole sequence | `assert s[..\|s\|] == s;` | R3 |
| "out holds exactly the matches so far" | `invariant forall x :: x in out <==> (g, x) in s[..i]` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
