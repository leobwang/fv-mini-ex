# H154 · Spatial hash by counting sort: every particle in exactly one bucket: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u32`/`usize`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; `Vec::new`/`push`, `for` loops with loop isolation,
and `s =~= t`, equality of two sequences element by element (M037); `vec![x; n]` and `v.set(i, x)`
(M124); `old(p)`/`final(p)`, the value of a `&mut` parameter before and after the call (E024). R7 in
the guide also has ghost parameters, `Ghost(a): Ghost<int>`: spec values that exist only for the
proof (E040). The exercise needs none.
**New here:** lemmas about two recursive spec fns and about prefixes; what a list built by `push`
contains; `Vec::clone`; blocks `s.subrange(a, b)` of one array and writes that leave them alone;
choosing the trigger of a loop invariant; `assert forall … implies … by { … }`; a `proof fn` that
returns a witness.

**The algorithm.** Counting sort with cells as keys. *Count:* `size[c]` is the number of points in
cell `c`. *Scan* (exclusive: the size of `c` itself is left out): `starts[c]` is the sum of the sizes before
`c`, which is `count_below(ps, c)`.
*Scatter:* walk over the points in index order and write each index `i` at `cursor[c]`, the next
free position in the bucket of its cell, then move that cursor by one. The buckets lie side by side:

```
order:    | bucket of 0 | bucket of 1 | … | bucket of NC - 1 |
          ^             ^                                    ^
          starts[0]     starts[1]                            starts[NC] == ps.len()
bucket c: | filled part, equal to members(first i points, c) | still free |
          ^ starts[c]                                        ^ cursor[c]  ^ starts[c + 1]
```

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H154` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in a recursive `proof fn` | the case one step down is missing, or it does not match the terms of this case | the recursive call (R2), an `=~=` between prefixes (R3), the unfolding as an equation (R4) |
| postcondition not satisfied, on `grid_ok(ps@, g.0@, g.1@)` | the ✔/✘ tree names the clause; `✘` on the `subrange` clause means the buckets | the `assert forall` after the loop (R9) |
| precondition not satisfied, at `order.set(at, i)` | `at < order.len()` is not known | the size lemmas at `c` before the write (W1) |
| possible arithmetic underflow/overflow, on `at + 1` or `total + size[c]` | no upper bound is known | the same lemmas, and `lemma_count_ends` |
| invariant not satisfied before loop | the invariant is not known for the start values | an `assert forall` before the loop (R9); for a running total, the lemma about the count at 0 |
| invariant not satisfied at end of loop body | one pass is not shown to keep it | the prefix step (R1), or an `assert forall` that states it for `i + 1` (R9) |
| loop invariant not satisfied … at this loop exit | the invariant as known in the body does not give the one after the loop; in a `for` loop, look at its trigger | a trigger without the loop variable (R8) |
| assertion failed, on an `assert forall … by { }` | the block does not give the claim for an arbitrary element | a lemma call or a named term inside the block (R9, R11) |
| precondition not satisfied on `0 <= d`, at a recursive call | the case where the walk down should have stopped is not excluded | the fact that excludes the last case (R10) |
| could not prove termination | a recursive call's `decreases` is not shown to shrink and stay `>= 0` | the fact that excludes the last case (R10) |
| note: not all errors may have been reported | Verus stops after a few errors in one function or loop; others may be hidden | fix the first ones, then run again |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and
`s.take(i)` as `s.subrange(0, i)`. `old(x)` of a plain parameter is just `x`, `mut_ref_future(old(w))`
is `final(w)`, `tmp%` stands for an argument of a call, and constants print as calls (`NC()`).

---

## Part 1 · `lemma_bucket_size`, `lemma_room`, `lemma_members`

Statements. `lemma_bucket_size`: `count_below(ps, c + 1) == count_below(ps, c) + members(ps, c).len()`,
so a bucket is exactly as long as the gap between two starts. `lemma_room`: `members(ps.take(i), c)`
is at most as long as `members(ps, c)`, and shorter when point `i` belongs to `c`, so there is
still a free position for it. `lemma_members`: `members(ps, c)` holds only points of cell `c`, in
increasing order, and all of them.

### Two spec fns, one recursion

**R2 · a recursive call on `s.drop_last()`** changes the **context**: it supplies the lemma for the
shorter list. When both spec fns peel off the same last element, one step of each unfolds by itself
and the two sides move together. Placeholders: a ticket list `s: Seq<u32>`, its winning tickets
`wins(s)` (the multiples of 7), the number `blanks(s)` of losing ones.

| Experiment | Verifier |
|---|---|
| off R2 `r2_two_counts(s.drop_last());` | ✗ postcondition `wins(s).len() + blanks(s) == s.len()` |

### A prefix against the whole list

**R3 · recursion until the prefix is the whole list** changes the **context**. The claim compares
`s.take(i)` with `s`, and `s` shrinks. At `i == s.len()` the prefix is `s`. Before that, the prefix
of length `i` is also a prefix of `s.drop_last()`, which the recursive call is about. Verus notices
neither equality until you assert it, because each one is needed inside the argument of `wins`.
(Here `==` in place of `=~=` works too: written directly in an `assert`, it is also compared element
by element.)
Placeholders: `s: Seq<u32>`, `i: int`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.take(i) =~= s);` | ✗ postcondition `wins(s.take(i)).len() <= wins(s).len()` |
| off R3 `assert(s.take(i) =~= s.drop_last().take(i));` | ✗ postcondition `wins(s.take(i)).len() <= wins(s).len()` |
| off R3 `r3_prefix(s.drop_last(), i);` | ✗ postcondition `wins(s.take(i)).len() <= wins(s).len()` |

`lemma_room` has a second clause (strictly shorter when point `i` counts). The same body proves it.

### What a list built by `push` contains

**R4 · broadcast lemma, recursive call, unfolding as an equation.** All change the **context**.
`broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` makes
`s.push(x).contains(y) <==> s.contains(y) || y == x` known; without it, `contains` after a push is an
`exists` with no witness. The recursive call gives the claims for the shorter result. They are
about the entries of `wins(s.drop_last())`, and the goal is about `wins(s)[k]`: the equation "same
list, or the same list with one push" carries them over. Placeholders: `s: Seq<u32>`.

| Experiment | Verifier |
|---|---|
| off R4 `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` | ✗ postcondition `s.contains(x) && x % 7 == 0 ==> #[trigger] wins(s).contains(x)` · ✘ `wins(old(s)).contains(x)` |
| off R4 `r4_all_found(s.drop_last());` | ✗ postcondition `#[trigger] wins(s)[k] % 7 == 0` · ✗ postcondition `s.contains(x) && x % 7 == 0 ==> #[trigger] wins(s).contains(x)` |
| off R4 `assert(wins(s) == wins(s.drop_last()) \|\| wins(s) == wins(s.drop_last()).push(s.last()));` | ✗ postcondition `#[trigger] wins(s)[k] % 7 == 0` · ✗ postcondition `s.contains(x) && x % 7 == 0 ==> #[trigger] wins(s).contains(x)` |
| off R4 `assert(s =~= s.drop_last().push(s.last()));` | ✗ postcondition `s.contains(x) && x % 7 == 0 ==> #[trigger] wins(s).contains(x)` |

The last step is there because this claim starts from `s.contains(x)`. The exercise's third clause
starts from an index `i < ps.len()` instead, so it needs only the first three. There the pushed
entry is an index: `(ps.len() - 1) as usize`.

## Part 2 · `bucket_starts`

Statement: return `starts` with `NC + 1` entries and `starts[c] == count_below(ps@, c)` for
`0 <= c <= NC`.

### Unfolding on a prefix

**R1 · `assert(s.take(k + 1).drop_last() =~= s.take(k));`** changes the **context**. `s.take(k)` is
the prefix of length `k`, short for `s.subrange(0, k)`. A spec fn that peels off the last element
unfolds on `s.take(k + 1)` only once the verifier knows that this prefix without its last element is
`s.take(k)`. Placeholders: `s: Seq<u32>`, `k: int`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(s.take(k + 1).drop_last() =~= s.take(k));` | ✗ postcondition `wins(s.take(k + 1)) == wins(s.take(k)).push(s[k])` |

The first loop is a byte histogram with cells for bytes: `size[c]` counts the members of `c` among
the first `i` points, and `size[c] <= i` keeps `+ 1` safe. After it,
`assert(ps@.take(ps.len() as int) =~= ps@);` turns the counts into sizes of whole buckets. The second
loop is a running total. Its invariant is `total == count_below(ps@, c as int)`. At `c == 0` that
says `count_below(ps@, 0) == 0`, which Verus does not see by itself: `lemma_count_ends` must be called
before the loop. In the body, `lemma_bucket_size` moves the total to `c + 1`, and a second
`lemma_count_ends` bounds it: lemma calls before the exec line that needs them, inside
`proof { … }`, as in W1.

## Part 3 · `build_grid`

Statement: return `(starts, order)` with `grid_ok(ps@, starts@, order@)`.

### Copying a Vec

**R5 · `v.clone()`** on a `Vec` of integers changes the **context**: the copy has the view `v@`, and
the two are independent afterwards. Placeholders: `v: &Vec<u32>`, copies `a` and `b`.

| Experiment | Verifier |
|---|---|
| probe `assert(a@ == v@ && b@ == v@);` | ✓ known |
| off R5 `b.set(i, 0);` | ✗ postcondition `r.1@ == v@.update(i as int, 0)` |
| probe `assert(b@ == v@);` | ✗ unknown |

In the exercise `cursor` starts as a clone of `starts`. The scatter changes only `cursor`.

### Blocks of one array

**R6 · `s.subrange(a, b)`** is the block from `a` up to, not including, `b`. Its length `b - a` and
its entries `s[a + k]` enter the **context** only when `0 <= a <= b <= s.len()` is known.
Placeholders: `s: Seq<u32>`, bounds `a b`, an offset `k`.

| Experiment | Verifier |
|---|---|
| off R6 `b <= s.len(),` | ✗ postcondition `s.subrange(a, b).len() == b - a` · ✗ postcondition `s.subrange(a, b)[k] == s[a + k]` |

In the exercise the missing bound is `starts[c + 1] <= order.len()`: `lemma_count_ends(ps, c + 1)`.

**R7 · `row.set(at, x)` and a block** `[a, b)`: the block keeps its contents when `at` lies outside
it. The verifier needs that bound in the **context**, here `b <= at`; it then compares the two
blocks entry by entry without help, when the `==` is the claim itself. A block that ends exactly at
`at` grows by a push. Placeholders: `row: &mut Vec<u32>`, the ghost bounds `a b`.

| Experiment | Verifier |
|---|---|
| off R7 `b <= at,` | ✗ postcondition `final(row)@.subrange(a, b) == old(row)@.subrange(a, b)` |
| probe `assert(row@.subrange(a, at + 1) == old(row)@.subrange(a, at as int).push(x));` | ✓ known |

In the exercise one write meets `NC` blocks. For the cell `c` of the current point it is the push
case. For every other cell the block must be shown to end at or before `at`, or to start after it.

### The trigger of a loop invariant

**R8 · `#[trigger]` on a term without the loop variable.** A `forall` in the **context** is used only
at terms that match its trigger. In a `for` loop, a trigger that contains the loop variable `i`
does not work. Move `#[trigger]` in the guide from `w[k]` to `wins(v@.take(i as int))[k]`: the
invariant means the same, but now you get "invariant not satisfied at end of loop body" and "loop
invariant not satisfied … at this loop exit" on it, and the postcondition fails too. (With a
`while` loop and an ordinary variable `i`, that trigger works.) Placeholders: `v: &Vec<u32>`, the
result `w`.

| Experiment | Verifier |
|---|---|
| off R8 `forall\|k: int\| 0 <= k < w.len() ==> #[trigger] w[k] == wins(v@.take(i as int))[k],` | ✗ postcondition `w@ == wins(v@)` |

In the exercise put the trigger on `cursor[c]`, and state each block as one equation between
sequences, not entry by entry. Do write the trigger. With none at all, Verus picks
`members(ps@.take(i as int), c)`, which contains `i`, and the invariant fails in the same way. (In the
guide's `r8_copy` it happens to pick `w[k]`, so there the file verifies without `#[trigger]` too.)

### One claim for every cell

**R9 · `assert forall|d| R(d) implies Q(d) by { … }`** changes the **context**: afterwards
`forall|d| R(d) ==> Q(d)` is known. Inside the block `d` is arbitrary, `R(d)` is known and `Q(d)` is
the goal, so lemmas can be called at `d`. Placeholders: a staircase whose step `k` is `k` high,
its height `stair(k)` after `k` steps, a height `at` with `stair(c) <= at`.

| Experiment | Verifier |
|---|---|
| probe `assert(stair(d + 1) == stair(d) + d + 1);` | ✓ known |
| probe `assert(stair(d + 1) <= stair(c));` | ✗ unknown |
| off R9 `stair_mono(d + 1, c);` | ✗ assertion `implies #[trigger] stair(d) + d < at` |

`stair_mono` is about any two step numbers. The block chooses `d + 1` and `c`: step `d + 1` ends
where the next one starts, and that is at or below `stair(c)`.

### Filling one block

**W1 · R1 + R2 + R7:** copy the winners of `v` into `w` from position `lo` on, with a cursor `at`.
Invariants: `at` is `lo` plus the number of winners so far, and the block `[lo, at)` holds them.
Before the write, `r2_two_counts` bounds the number of winners by `i`, so `at` is inside `w`.

| Experiment | Verifier |
|---|---|
| off W1 `at == lo + wins(v@.take(i as int)).len(),` | ✗ postcondition `final(w)@.subrange(lo as int, lo + wins(v@).len()) == wins(v@)` · ✗ precondition `w.set(at, v[i]);` · ✗ overflow `at = at + 1;` |
| off W1 `w@.subrange(lo as int, at as int) == wins(v@.take(i as int)),` | ✗ postcondition `final(w)@.subrange(lo as int, lo + wins(v@).len()) == wins(v@)` |
| off W1 `assert(v@.take(i + 1).drop_last() =~= v@.take(i as int));` | ✗ invariant maintained `at == lo + wins(v@.take(i as int)).len()` · ✗ invariant maintained `w@.subrange(lo as int, at as int) == wins(v@.take(i as int))` |
| off W1 `r2_two_counts(v@.take(i as int));` | ✗ precondition `w.set(at, v[i]);` · ✗ overflow `at = at + 1;` |
| probe `assert(w@.subrange(lo as int, at as int) == wins(v@.take(i + 1)));` | ✓ known |
| off W1 `assert(v@.take(v.len() as int) =~= v@);` | ✗ postcondition `final(w)@.subrange(lo as int, lo + wins(v@).len()) == wins(v@)` |

The exercise fills all buckets in one loop. Both invariants get a `forall` over the cells, and the
second one needs an `assert forall` in the body, because each write must be shown to miss all the
other blocks.

## Part 4 · `lemma_find_bucket`

Statement: for a position `j` with `0 <= j < count_below(ps, d)`, return a cell `c < d` with
`count_below(ps, c) <= j < count_below(ps, c + 1) <= ps.len()`.

### A lemma that returns a witness

**R10 · `proof fn f(…) -> (k: int) ensures P(k)`** changes the **context** of its caller: after
`let k = f(…);`, `P(k)` is known, and nothing else about `k`. The body may recurse; the result of a
branch is its last expression. Placeholders: switches `b: Seq<bool>`, off at 0 and on at `d`; the
result `k` is a place where they change.

| Experiment | Verifier |
|---|---|
| off R10 `let k = r10_flip(b, b.len() - 1);` | ✗ postcondition `exists\|k: int\| 0 <= k < b.len() - 1 && !#[trigger] b[k] && b[k + 1]` |
| probe `assert(k == b.len() - 2);` | ✗ unknown |

In the exercise the walk down from `d` must stop before cell 0: `count_below(ps, 0) == 0`
(`lemma_count_ends`) excludes `d == 0`.

## Part 5 · `exactly_one_bucket`

Statement: from `grid_ok(ps, starts, order)`, `order` has no duplicates and contains every index
`i < ps.len()`.

### `contains` through a block

**R11 · naming the term `t.contains(x)`** changes the **context**. "`t` contains every `x < 10`" is a
`forall` with the trigger `t.contains(x)`, and the goal `s.contains(x)` does not mention that term.
Once it is named, its witness is an entry of the block `t`, so an entry of `s`. Placeholders:
`s: Seq<u32>` with the block `s.subrange(a, b) == t`.

| Experiment | Verifier |
|---|---|
| off R11 `assert(t.contains(x));` | ✗ assertion `implies #[trigger] s.contains(x)` |

In the exercise the block is the bucket of `c = cell_of(ps[i as int])`. It is a block of `order`
only when its bounds are known (R6).

### No duplicates across blocks

**W2 · R6 + R9:** a sequence `s` made of two blocks, `t` with even and `u` with odd entries, neither
with a repeat. For two positions `j1 != j2`, say which entry of which block each one is. The rest
follows: in one block by `no_duplicates`, across blocks by parity.

| Experiment | Verifier |
|---|---|
| off W2 `assert(if j1 < m { s[j1] == t[j1] } else { s[j1] == u[j1 - m] });` | ✗ assertion `implies s[j1] != s[j2]` |
| off W2 `assert(if j2 < m { s[j2] == t[j2] } else { s[j2] == u[j2 - m] });` | ✗ assertion `implies s[j1] != s[j2]` |

In the exercise there are `NC` blocks, so an `if` cannot name the block of `j1`:
`lemma_find_bucket` does. What tells two blocks apart is the cell of the points they list
(`lemma_members`).

## Traps

- **A trigger with the `for` variable** (R8). `#[trigger] members(ps@.take(i as int), c)` in the
  invariant fails with "loop invariant not satisfied" although nothing is wrong with the claim. The
  same happens if you write no `#[trigger]` there at all: Verus then picks that term itself.
- **`cursor[c]` is not `starts[c]`.** Writing at `starts[c]` puts every point of a cell in the same
  place. Verus reports "assertion failed" on the blocks claim for `i + 1` (and "precondition not
  satisfied" at `starts[c]` when the loop does not restate `starts.len()`).
- **The claim for the other cells is the hard part.** A write moves one block and must miss all the
  others. Treat `d < c` and `d > c` apart: `lemma_count_mono` needs its arguments in order.
- **A block with unknown bounds has unknown length** (R6). Even an empty block `[a, a)` needs
  `a <= order.len()`; this is why the blocks invariant needs a step before the loop.
- **`starts` has `NC + 1` entries.** The last one, `starts[NC] == ps.len()`, closes the last bucket.
- **Loop isolation:** a loop knows none of the `requires`. Restate that the points are in the
  world, and `ps.len() <= 0x10_0000` where a total is computed.
- **`usize` and `int`:** `lemma_room(ps@, i as int, c as int)`, but `c + 1` is already an `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element spec fn on a prefix | `assert(s.take(i + 1).drop_last() =~= s.take(i as int));` | R1 |
| the full prefix is the sequence | `assert(s.take(n as int) =~= s);` | R1 |
| relate two spec fns that peel the same element | `if s.len() > 0 { lemma(s.drop_last(), …); }` with `decreases s.len()` | R2 |
| a prefix against the whole | `if i == s.len() { assert(s.take(i) =~= s); } else { assert(s.take(i) =~= s.drop_last().take(i)); lemma(s.drop_last(), i); }` | R3 |
| `contains` after `push` | `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` | R4 |
| carry facts from `f(s.drop_last())` to `f(s)` | `assert(f(s) == f(s.drop_last()) \|\| f(s) == f(s.drop_last()).push(x));` | R4 |
| an independent copy of a Vec | `let mut b = v.clone();` | R5 |
| length and entries of a block | know `0 <= a <= b <= s.len()` | R6 |
| a write leaves a block alone | know `b <= at`, or `at < a` | R7 |
| the trigger of a `for` invariant | on a term without the loop variable | R8 |
| a claim for every cell | `assert forall\|d: int\| 0 <= d < NC implies … by { lemma(…, d); }` | R9 |
| find the block of a position | `let c = f(…);` for a `proof fn f(…) -> (c: int)` | R10 |
| `contains` from a block to the whole | `assert(t.contains(x));` | R11 |
| fill a block with a cursor | invariants on `at` and on `w@.subrange(lo as int, at as int)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
