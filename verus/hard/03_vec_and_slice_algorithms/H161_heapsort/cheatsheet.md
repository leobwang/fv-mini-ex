# H161 · Heapsort on a slice: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and `decreases`,
`u64`, `usize`, `spec fn`, `proof fn`, `proof { }` blocks, slices with their view `s@` and writes
`s[i] = x`, `old(s)`/`final(s)` for a `&mut` parameter, `forall` with `#[trigger]`, and
`s@.to_multiset()`, the bag of the entries. **New here:** opaque predicates and `reveal`, a lemma about
one write, `loop` with `break` and its own `ensures`, an `ensures` quantified over a bound, frame
clauses for a prefix, a lemma that climbs an index to 0, countdown loops, and an invariant that relates
the unfinished part of a slice to the finished part.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H161` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied before loop | the invariant is not known at the start | for an opaque predicate: an assert with a local reveal (R2) |
| invariant not satisfied at end of loop body, on an opaque predicate | nothing says what the write did to it | the step lemma, called before the write (R3) |
| invariant not satisfied at end of loop body, on "the finished part is in order" | the new entry is not known to fit in front of the finished part | an invariant that relates the two parts (R9) |
| loop invariant not satisfied … at this loop exit | at that `break`, the loop's `ensures` (or an invariant) is not known | a fact just before the `break` (R4, W1) |
| postcondition not satisfied, on a clause about all entries after a call | the callee's `ensures` do not say it, or say it about a term that is not mentioned | the trigger term before the call (R5), or a frame clause (R6) |
| precondition not satisfied, on a call | the callee's `requires` is not known there. The clause is marked `failed precondition` | a bound restated in the invariant, or a guard such as `if end > 1` |
| precondition not met: index in bounds for this access | the index is not known to be `< s.len()` | the bound in the invariant (R8) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave `usize` | restate the bound on `s.len()` in the invariant |
| could not prove termination | a recursive lemma call whose `decreases` value is not shown to be smaller | guard it with `if i > 0` (R7) |
| loop must have a decreases clause | a `while` or `loop` without `decreases`. Verus stops before verifying | add one (R4) |
| note: recommendation not met | a spec term is used outside its normal range. It appears beside real errors and is not one itself | fix the error first |

In the trees `mut_ref_current(old(s))` is `old(s)`, `mut_ref_future(old(s))` is `final(s)`, `length(s)`
is `s.len()`, and `s.view().index(k)` is `s[k]`. `tmp%` is a temporary, for example the index being
checked.

---

## Part 1 · `build_heap`, with `lemma_sift_step` and `sift_down`

Statement: rearrange the slice into a max-heap and keep its multiset. The entry at `i > 0` has its
parent at `parent(i) = (i - 1) / 2`, so the children of `k` are `2k + 1` and `2k + 2`.

| Name | Meaning |
|---|---|
| `max_heap(s, end)` | in the first `end` entries, each parent is `>=` its child |
| `heap_from(s, lo, end)` | the same, only for edges whose parent index is `>= lo` |
| `heap_except(s, lo, k, end)` | `heap_from` without the edges from `k` to its children. If `k > lo`, the parent of `k` is `>=` the children of `k`. Opaque |
| `below(s, end, b)` | each of the first `end` entries is `<= b` |

**Sifting down:** the entry at `lo` may be smaller than its children; everything below it is in order.
Exchange it with its larger child, and go on from there. All that time exactly one position `k` may be
wrong, and `heap_except` says which.

### A predicate that stays closed

**R1 · `reveal(f);`** changes the **context**: `f` is an opaque `spec fn` (`#[verifier::opaque]`), so
`f(s, k)` is only a name until this line, and from here to the end of the block its body is known. An
opaque predicate keeps its quantifiers out of a proof that only passes it on, such as a long loop.
Placeholders: `s: Seq<u64>`, `calm_except(s, k)` = every reading except the one at `k` is `<= 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|i: int\| 0 <= i < s.len() && i != k ==> s[i] <= 100);` | ✗ unknown |
| off R1 `reveal(calm_except);` | ✗ postcondition `capped(s, s.len() as int, 100),` |

The probe is the body of `calm_except`, word for word, before the reveal.

**R2 · `assert(f(..)) by { reveal(f); }`** changes the **context** by one fact, `f(..)`. The reveal ends
at the closing brace, so below it `f` is a name again. Use it to establish an opaque invariant before a
loop. Placeholders: `s` with two readings, `s[1] <= 100` and `calm_except(s, 1)`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(calm_except(s, 0)) by { reveal(calm_except); }` | ✗ postcondition `calm_except(s, 0),` |
| probe `assert(s[0] <= 100);` | ✗ unknown |

The probed fact is true, and `calm_except(s, 1)` says it, but the reveal did not leave the braces.

### One write, one lemma

**R3 · a step lemma, called before the write,** changes the **context**. Its `requires` is about the
contents before the write, and its `ensures` about `s.update(..).update(..)`, the contents after it. The
call `proof { step(s@, …); }` comes first. Then the exchange makes `s@` equal to the updated sequence,
and the predicate is known for the new `s@`. Placeholders: positions `k` (the exception) and `c` (its
new place), `exchange(s, k, c)`.

| Experiment | Verifier |
|---|---|
| off R3 `proof { r3_step(s@, k as int, c as int); }` | ✗ postcondition `calm_except(final(s)@, c as int),` |
| probe `proof { r3_step(s@, k as int, c as int); }` | ✗ precondition `calm_except(s, k),` |

The probe makes the same call after the exchange. There `s@` is the new contents, whose exception is
at `c`, so the `requires` about `k` is not known.

### A loop that stops in the middle

**R4 · `loop invariant J ensures E decreases d { … break; … }`** changes the **goal list**: `J` holds
before the loop and after each pass, and both `J` and `E` at every `break`. After the loop the verifier
knows `J` and `E`. There is no guard whose negation it could use, so `E` is the only record of why the
loop stopped. Placeholders: `r`, the first reading above 100, or `s.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `r == s.len() \|\| s[r as int] > 100,` | ✗ postcondition `r < s.len() ==> s[r as int] > 100,` · ✘ `old(s).view().index(r) > 100` |
| off R4 `decreases s.len() - r,` | ✗ termination `loop` |
| probe `assert(r == s.len());` | ✗ unknown |

### Counting down

**R8 · `while i > 0` with `i = i - 1` first** changes the **goal list**: the claim covers the indexes
from `i` up, and a pass makes it cover one more. Start at the first `i` for which the claim says nothing,
so that it holds on entry by itself. At `i == 0` it covers everything. The bound on `i` keeps `s[i]` in
range. Placeholders: `n = s.len()`; the loop clears each cell `k` with `2 * k < n`.

| Experiment | Verifier |
|---|---|
| off R8 `i <= n - n / 2,` | ✗ precondition `s[i] = 0;` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| off R8 `forall\|k: int\| i <= k && 2 * k < n ==> s[k] == 0,` | ✗ postcondition `forall\|k: int\| 0 <= k && 2 * k < final(s).len() ==> final(s)[k] == 0,` |

In `build_heap` the claim is "the edges with parent index `>= i` are in order". An entry at `n / 2` or
later has no child, so that loop starts at `n / 2`.

### Worked combination

**W1 · R1 + R2 + R3 + R4, with the clauses of R5 and R6:** a line of readings falls from left to right,
except that the first may be too small. Move it right, one exchange at a time, until the line falls.
`falls_except(s, k, hi)` is the opaque invariant for the first `hi` readings: only the pair
`(k, k + 1)` may be wrong, and the neighbours of `k` are in order with each other. At a break the pair is
right, and `w1_done` turns the invariant into the loop's `ensures`. Before each exchange, `w1_step` moves
the exception to `k + 1`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(falls_except(s@, 0, hi as int)) by { reveal(falls_except); }` | ✗ invariant on entry `falls_except(s@, k as int, hi as int),` |
| off W1 `forall\|j: int\| hi <= j < s.len() ==> s[j] == old(s)[j],` | ✗ postcondition `forall\|j: int\| hi <= j < final(s).len() ==> final(s)[j] == old(s)[j],` · ✘ `(mut_ref_future(old(s))).view().index(j) == (mut_ref_current(old(s))).view().index(j)` |
| off W1 `forall\|b: u64\| #![trigger capped(old(s)@, hi as int, b)] capped(old(s)@, hi as int, b) ==> capped(s@, hi as int, b),` | ✗ postcondition `capped(old(s)@, hi as int, b) ==> capped(final(s)@, hi as int, b),` · ✘ `capped((mut_ref_future(old(s))).view(), old(hi), b)` |
| off W1 `proof { w1_step(s@, k as int, hi as int); }` | ✗ invariant maintained `falls_except(s@, k as int, hi as int),` |

`sift_down` is this walk on a tree. A position has up to two children instead of one neighbour, so the
exchange must take the larger one: the other child then hangs below it. The multiset is one more
invariant, and the `ensures` of `swap` keep it.

## Part 2 · `pop_max`, with `lemma_root_max`

Statement: the first `end` entries are a heap. Afterwards the old root sits at `end - 1`, it is `>=`
every entry in front of it, those are a heap again, and the entries from `end` on are as before.

### Bounds and frames across a call

**R5 · `ensures forall|b: u64| #![trigger P(old, b)] P(old, b) ==> P(new, b)`** says "every bound
survives", for a `b` that the caller picks later. It changes the caller's **context** only for a `b`
whose trigger term `P(old(s)@, …, b)` appears, where `old(s)@` is `s@` before the call. So the caller
asserts `P(s@, …, b)` before the call. Placeholders: `capped(s, end, b)`, the bound 100.

| Experiment | Verifier |
|---|---|
| off R5 `assert(capped(s@, s.len() as int, 100));` | ✗ postcondition `forall\|i: int\| 0 <= i < final(s).len() ==> final(s)[i] <= 100,` |
| probe `assert(capped(s@, s.len() as int, 100));` | ✓ known |

The `requires` of `r5_caller` says the same as the assert, but as a plain `forall`: the term
`capped(…)` does not occur in it, so the callee's `ensures` is never used. The probe comes after the
call.

**R6 · a frame clause, `forall|j: int| end <= j < final(s).len() ==> final(s)[j] == old(s)[j]`,** changes
the caller's **context**: the cells from `end` on are unchanged. After a call with `&mut s` the caller
knows only what the `ensures` say. Placeholders: `r6_lower(s, end, b)` caps the first `end` entries at
`b`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|j: int\| end <= j < final(s).len() ==> final(s)[j] == old(s)[j],` | ✗ postcondition `final(s)[4] == old(s)[4],` · ✗ invariant maintained `forall\|i: int, j: int\| end <= i < j < s.len() ==> s[i] <= s[j],` · ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < end <= j < s.len() ==> s[i] <= s[j],` |

The two invariants are W2's, which calls the same helper.

### From one link to the whole chain

**R7 · a recursive lemma that walks an index to 0** changes the **context** at each call: the predicate
gives one link, `s[half(i)] <= s[i]`, and the recursive call gives the rest, `s[0] <= s[half(i)]`. To
use the lemma at every index, call it inside `assert forall|i| R(i) implies Q(i) by { … }`: there `i` is
arbitrary and `R(i)` is known. Placeholders: `half(i) = i / 2`, `links(s)`, a value `a == s[0]`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[half(i)] <= s[i]);` | ✓ known |
| off R7 `r7_walk(s, half(i));` | ✗ postcondition `s[0] <= s[i],` |
| off R7 `r7_walk(s, i);` | ✗ assertion `assert forall\|i: int\| 0 <= i < s.len() implies a <= s[i] by {` |

In a heap the walk goes to `parent(i)`, and the inequality points the other way.

## Part 3 · `heapsort`

Statement: afterwards the slice is sorted and has the multiset it had before.

### The unfinished part and the finished part

**R9 · a cross invariant** changes the **goal list**: besides "the finished part is in order", the loop
keeps a relation between what it still works on and what it has finished. Without that relation, no new
entry can be put in front of the finished part. Placeholders: `end`, where the finished part begins; `m`,
the smallest value seen so far.

| Experiment | Verifier |
|---|---|
| off R9 `forall\|i: int, j: int\| end <= i < j < s.len() ==> s[i] <= s[j],` | ✗ postcondition `forall\|i: int, j: int\| 0 <= i < j < final(s).len() ==> final(s)[i] <= final(s)[j],` |
| off R9 `forall\|j: int\| end <= j < s.len() ==> m <= s[j],` | ✗ invariant maintained `forall\|i: int, j: int\| end <= i < j < s.len() ==> s[i] <= s[j],` |

The second row shows the typical symptom: the error is reported on the invariant about the finished
part, which is right. The missing one is the relation.

### Worked combination

**W2 · R6 + R9:** count `end` down. Each pass calls `r6_lower` on the entries in front of `end - 1`, with
the entry at `end - 1` as the cap, and then counts that entry as finished. The helper's frame keeps the
finished part. Its caps keep the relation between the two parts.

| Experiment | Verifier |
|---|---|
| off W2 `end <= s.len(),` | ✗ precondition `let b = s[end - 1];` · ✘ `tmp% < (length((mut_ref_current(s))))` |
| off W2 `forall\|i: int, j: int\| end <= i < j < s.len() ==> s[i] <= s[j],` | ✗ postcondition `forall\|i: int, j: int\| 0 <= i < j < final(s).len() ==> final(s)[i] <= final(s)[j],` |
| off W2 `forall\|i: int, j: int\| 0 <= i < end <= j < s.len() ==> s[i] <= s[j],` | ✗ invariant maintained `forall\|i: int, j: int\| end <= i < j < s.len() ==> s[i] <= s[j],` · ✗ postcondition `forall\|i: int, j: int\| 0 <= i < j < final(s).len() ==> final(s)[i] <= final(s)[j],` |
| off W2 `r6_lower(s, end - 1, b);` | ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < end <= j < s.len() ==> s[i] <= s[j],` |

`heapsort` has this shape with `pop_max` as the helper. It carries two more invariants: the front is a
heap, and the multiset is the one on entry.

## Traps

- **The multiset does not say which entries are in the front.** "Same multiset" is about the whole slice.
  That the front keeps its bound through `sift_down` needs the clause about `below` (R5).
- **`below` must be mentioned before the call.** "Every entry of the front is `<= b`" as a plain `forall`
  does not trigger the quantified `ensures` (R5).
- **`end == 1` in `pop_max`.** Then no entry is left in front of the root, and `sift_down(s, 0, 0)` breaks
  its `requires` `lo < end`. Guard the call.
- **Take the larger child.** If the smaller one moved up, the larger one would hang below a
  smaller parent. `lemma_sift_step` asks for `s[c] >=` both children, those that exist.
- **`2 * k + 1` can overflow** as far as the loop knows. The bound `s.len() <= usize::MAX / 2` from the
  `requires` must be in the invariant.
- **Decrement first in `build_heap`.** `sift_down(s, i, n)` needs the heap order from parent index `i + 1`
  up, which is the invariant before `i = i - 1`.
- **Name the root before the swap.** After `swap(s, 0, end - 1)`, `s[0]` may be another entry, and `s@` need
  not be a heap any more. The `requires` of `lemma_root_max` is then not known for it.
- **`s.swap(i, j)` is not supported** by Verus at this pin. Use the given `swap`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the body of an opaque predicate | `reveal(f);` | R1 |
| one fact about an opaque predicate, no more | `assert(f(…)) by { reveal(f); }` | R2 |
| keep an opaque predicate through a write | `proof { step(s@, …); }`, then the write | R3 |
| a loop with several exits | `loop invariant J, ensures E, decreases d { if … { break; } … }` | R4 |
| use "every bound survives" | `assert(P(s@, end, b));` before the call | R5 |
| "the rest of the slice is unchanged" | `ensures forall\|j: int\| end <= j < final(s).len() ==> final(s)[j] == old(s)[j]` | R6 |
| the root against every entry | a lemma with `decreases i` that calls itself on the parent, under `if i > 0` | R7 |
| a fact for every index, by a lemma | `assert forall\|i: int\| R(i) implies Q(i) by { lemma(s@, i); }` | R7 |
| a claim that grows downward | `while i > 0 invariant … decreases i { i = i - 1; … }` | R8 |
| put a new entry in front of a finished part | an invariant that relates the unfinished part to the finished one | R9 |
| the exception moves until it is gone | an opaque "in order except at `k`", a done lemma, a step lemma | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
