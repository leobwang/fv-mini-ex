# H155 · Grid neighbour query is sound and complete: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `spec fn`, `proof fn`, `proof { }`, `forall` with `#[trigger]`. **New here:** working from the
contracts of a module whose fields are private, a cost bound, a list that holds *exactly* the hits,
`index_of`, a lemma that returns a value, a bound from a square, and a helper that appends to a list.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H155` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on the `cost()` clause | the code may read more points than allowed, or a loop has no cost invariant | the cost invariant (R2); then the range that is scanned |
| postcondition not satisfied, on an exact clause (`contains(j) <==> …`) | one direction is not known: something missed, or something extra | the lemma for the missing direction (R8), or the loop's exact invariant (W1) |
| assertion failed, on an `assert forall … <==> …` | the same, inside the join | call the lemma under an `if` with its hypothesis (R8) |
| invariant not satisfied at end of loop body, on an exact invariant | one pass changes the list in a way the invariant does not describe | the `broadcast use` line (R3); then the fact about position `k` (R4) |
| invariant not satisfied at end of loop body, on `no_duplicates()` | the verifier does not see that the pushed element is new | assert that it is not in the list, before the push (R3) |
| precondition not satisfied, on a call of a `World` method or of a helper | a `requires` of the callee is not known there | inside a loop: restate it in the invariant (R1); for "old entries come earlier": W1 |
| possible arithmetic underflow/overflow, on `x - 1` | `x` can be 0 | an `if` around it |
| field `…` of struct `…` is private | code outside the module used a field | call the module's methods (R1) |
| Resource limit (rlimit) exceeded | the solver gave up: too much in one function | move one part into a helper with its own contract |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | for a failed `<==>`, do not trust single marks: the tree marks many parts `✘` |

In the trees Verus writes `v@` as `v.view()`. For a `&mut` parameter `w`, `mut_ref_current(old(w))` is
`old(w)` and `mut_ref_future(old(w))` is `final(w)`; `mut_ref_current(w)` is `w` now. Constants look like
calls (`GH()` is `GH`), and `tmp%`, `tmp%%` are arguments and parts of a chain such as `a <= k < b`.

---

## Part 1 · `neighbors`

Statement: a particle engine asks which particles lie within `r` of particle `i`. The world is cut into
cells, and the grid lists the particles cell by cell. Search only the 3 x 3 block of cells around `i`.

| Name | Meaning |
|---|---|
| `ps`, `w.ps()` | the points, as a sequence of pairs `(x, y)`; `n` is its length |
| `CELL`, `GW`, `GH`, `NC` | side of a cell (16), cells per row (64), rows (48), number of cells (3072) |
| `cell_x(p)`, `cell_y(p)`, `cell_of(p)` | column and row of the cell of point `p`, and the cell's number, `row * GW + column` |
| `order`, `starts` | all indices sorted by cell; the bucket of cell `c` is `order[starts[c] .. starts[c + 1]]` |
| `is_grid(ps, starts, order)`, `w.wf()` | `starts` and `order` really are the grid of `ps`, and every point lies in the world |
| `in_cell(ps, order, k, c)` | the index at position `k` of `order` belongs to a point of cell `c` |
| `dist2(p, q)` | the square of the distance |
| `bucket_size`, `row_size`, `block_size` | number of indices in one bucket, in three neighbouring cells of a row, in the 3 x 3 block; cells outside the world count 0 |
| `slot(order, j)` | the position of `j` in `order` |

The `ensures` has two halves. *Sound and complete* is the `<==>`. *Not too expensive* is the bound on
`cost()`: without it, testing every point would be a correct answer.

### A module you see only from outside

**R1 · `pub closed spec fn` and private fields** change the **context** outside the module: `d.kg()` is
only a name, and the field behind it cannot be used. After `d.weigh(k)` you know exactly what the
`ensures` of `weigh` say about `final(d)`. A loop that calls it changes `d`, so the invariant has to say
that the weights are still the old ones. In the exercise that sentence is `w.same(old(w))`. With it, the other
invariants may speak about `d` or about `old(d)`: both verify, but if it is missing they fail in different
places. Placeholders: `d: &mut Depot`, a row of crates with weights `d.kg()`; positions `lo <= hi`.

| Experiment | Verifier |
|---|---|
| off R1 `d.kg() == old(d).kg(),` | ✗ precondition `let g = d.weigh(k);` · ✗ postcondition `final(d).kg() == old(d).kg(),` |
| probe `let raw = d.crates[k];` | ✗ unknown: rustc stops with error E0616, field `crates` of struct `depot::Depot` is private |

**R2 · a cost invariant** changes the **goal list**: the count now is at most the count at the start plus
the number of passes so far. At the end of `for k in lo..hi` that number is `hi - lo`. The count itself
is ghost, so it costs nothing at run time. Placeholders: `d.asked()`, the number of questions so far.

| Experiment | Verifier |
|---|---|
| off R2 `d.asked() <= old(d).asked() + (k - lo),` | ✗ postcondition `final(d).asked() <= old(d).asked() + (hi - lo),` |
| probe `let again = d.weigh(k); let more = d.weigh(k);` | ✗ invariant maintained `d.asked() <= old(d).asked() + (k - lo),` |

The probe asks more than once per pass, and the bound breaks.

### A list without duplicates

**R3 · two lines beside a push** change the **context**. `broadcast use vstd::seq_lib::group_seq_properties;`
makes `s.push(x).contains(y) <==> y == x || s.contains(y)` known. For `no_duplicates()` after the push, the
verifier needs that `x` is not in the list yet: assert it **before** the push. Placeholders: `w: &mut Vec<u32>`,
and `x` above every entry of `w`.

| Experiment | Verifier |
|---|---|
| off R3 `broadcast use vstd::seq_lib::group_seq_properties;` | ✗ postcondition `forall\|y: u32\| #[trigger] final(w)@.contains(y) <==> old(w)@.contains(y) \|\| y == x,` |
| off R3 `assert(!w@.contains(x));` | ✗ postcondition `final(w)@.no_duplicates(),` · ✘ `(mut_ref_future(old(w))).view().no_duplicates()` |

### Positions

**R4 · `s.index_of(x)`** changes the **context**: it names a position of `x` in `s`. It is one only when `s`
contains `x`, and the verifier uses that only once `s.contains(x)` is written down. In the other direction,
`s.index_of(s[k]) == k` is known by itself when `s.no_duplicates()`. So with no duplicates, a position
belongs to one entry and an entry to one position. Placeholders: `queue: Seq<u64>`, which holds exactly
the numbers below `n`; `x < n`.

| Experiment | Verifier |
|---|---|
| probe `assert(queue[queue.index_of(x)] == x);` | ✗ unknown |
| off R4 `assert(queue.contains(x));` | ✗ postcondition `0 <= queue.index_of(x) < queue.len(),` · ✗ postcondition `queue[queue.index_of(x)] == x,` · ✘ `old(queue).index(old(queue).index_of(old(x))) == old(x)` |
| probe `assert(queue.index_of(queue[k]) == k);` | ✓ known |

**R5 · a `forall` with a named predicate as its trigger** changes the **context** only where that predicate
is written down. Your goal usually speaks about what the predicate says, not about its name, so nothing
fires. Assert the predicate at the arguments you need. Placeholders: `plays(plan, song, day)` says
`plan[day] % 10 == song`; song `s` runs for the seven days from `7 * s`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(plays(plan, 1, 9));` | ✗ postcondition `plan[9] % 10 == 1,` |

**R6 · a `proof fn` that returns a value** changes the **context** of its caller: after `let d = l(x);` the
`ensures` of `l` are known for that `d`. This is how a lemma hands over "there is one, and here it is".
The body computes the value, often by recursion: test the last candidate, and if it is not the one,
search the smaller problem. The recursive call's `requires` must hold there. Placeholders: `mm`, the
rain per day; `rain(mm, n)`, the rain of the first `n` days; the lemma returns a day with rain.

| Experiment | Verifier |
|---|---|
| probe `assert(rain(mm, n - 1) > 0);` | ✓ known |
| off R6 `let d = r6_find(mm, mm.len() as int);` | ✗ postcondition `exists\|d: int\| 0 <= d < mm.len() && #[trigger] mm[d] > 0,` |

The probe is the recursive call's `requires`, at the call: the last day was dry, so the rain fell earlier.

### Distances

**R7 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved from `A` alone, with
products. That is what "a bound on a square bounds the number" needs, on both sides of 0. `A`
itself must be known at that line, so take its products over from the definition you have. Division by a
literal or a constant needs no help: a difference of at most 14 days is at most 2 calendar weeks.
Placeholders: `t, s: int` with `t * t <= s * s` and `0 <= s`; days `a <= b <= a + 14`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(-s <= t <= s) by (nonlinear_arith) requires t * t <= s * s, 0 <= s;` | ✗ postcondition `-s <= t <= s,` |
| probe `assert(b / 7 <= a / 7 + 2);` | ✓ known |
| probe `assert(b / 7 <= a / 7 + 1);` | ✗ unknown |

### Joining what was found

**R8 · `assert forall|y| A(y) <==> B(y) by { … }`** changes the **context**: the block proves both directions
for one arbitrary `y`, and afterwards the `forall` is known. Often one direction needs a lemma. Call it
under an `if` with that direction's hypothesis, because the lemma's `requires` must be known at the call.
Placeholders: `w: Seq<int>`, which holds exactly the `y` in `-9..=9` with `y * y <= 81`.

| Experiment | Verifier |
|---|---|
| off R8 `r7_square(y, 9);` | ✗ assertion `assert forall\|y: int\| #[trigger] w.contains(y) <==> y * y <= 9 * 9 by {` · ✘ `w.contains(y)` |

The lemma shows that `-9 <= y <= 9` is no extra condition: every `y` with a small square satisfies it.

**The same block with `implies`** proves a fact for every `x` that satisfies a condition. Inside the block
the condition is known (with `==>` it is not), and what works for one `x` goes there. `#[trigger]` marks the
term that brings the fact back later. Without the mark Verus looks for a term by itself, or stops with "Could
not automatically infer triggers for this quantifier" (it does here); then mark one.
Placeholders: `queue` as in R4, which holds exactly the numbers below `n`.

| Experiment | Verifier |
|---|---|
| probe `assert(queue.index_of(x) < queue.len());` | ✗ unknown |
| off R8 `assert(queue.contains(x));` | ✗ assertion `assert forall\|x: u64\| x < n implies 0 <= #[trigger] queue.index_of(x) < queue.len() by {` |

R4's assert, made for one `x`, now holds for all of them.

### Worked combinations

**W1 · R3 in a helper that appends to a given list:** add the multiples of 3 in `lo..hi` to `out`. The contract
describes the new list by the old one, `old(out)@.contains(y) || …`, so calls can be chained. The old list
must hold only numbers below `lo`. Then the number `k` of a pass is new: old entries are below `lo`, and this
call's entries are below `k`. The loop has to restate that fact about the old list.
Placeholders: `out: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|y: u32\| #[trigger] old(out)@.contains(y) ==> y < lo,` | ✗ assertion `assert(!out@.contains(k));` |
| off W1 `forall\|y: u32\| #[trigger] out@.contains(y) <==> old(out)@.contains(y) \|\| (lo <= y < k && y % 3 == 0),` | ✗ assertion `assert(!out@.contains(k));` · ✗ postcondition `final(out)@.contains(y) <==> old(out)@.contains(y) \|\| (lo <= y < hi && y % 3 == 0),` |

**W2 · W1 + R7 + R8:** all multiples of 3 at distance at most 5 from `c`, where the distance is given by its
square. The code looks at a small range only, cut off at 0. The proof has one line per direction: a number
with a small square lies in the range that was searched (complete), and a number in the range has a
small square (sound). Placeholders: `c <= 1000`.

| Experiment | Verifier |
|---|---|
| off W2 `r7_square(y - c, 5);` | ✗ assertion `assert forall\|y: u32\| #[trigger] out@.contains(y) <==> y % 3 == 0 && (y - c) * (y - c) <= 5 * 5 by {` · ✘ `out.view().contains(y)` |
| off W2 `assert((y - c) * (y - c) <= 5 * 5) by (nonlinear_arith) requires -5 <= y - c <= 5;` | ✗ assertion `assert forall\|y: u32\| #[trigger] out@.contains(y) <==> y % 3 == 0 && (y - c) * (y - c) <= 5 * 5 by {` · ✘ `(y - c) * (y - c) <= clip(nat, 5 * 5)` |

In W1 and W2 the numbers themselves are scanned. In the exercise the loop scans positions of `order`, the
list holds what stands there, and the distance speaks about cells in two dimensions. Getting from one
to the other is the exercise's own step.

## Traps

- **Scanning all of `order` is correct but too expensive.** With the matching proof, everything verifies
  except the cost clause of `neighbors`.
- **`x - 1` and `x + 1` at the edge of the world.** `x` is a `u32`, so `x - 1` underflows at column 0.
  Column `GW` does not exist, and an unguarded `x + 1` fails for two reasons. In the last row there is no
  such cell: "precondition not satisfied" on `w.start`. In every other row its number is the first cell of
  the *next* row, so nothing is out of bounds but one bucket too many is scanned: "postcondition not
  satisfied" on the cost clause of `scan_row`. A test on the column, `x + 1 < GW`, removes both.
- **The end of the last bucket is `starts[c + 1]`, not `starts[c]`.** With `starts[c]` the last cell is missed,
  and the join in `scan_row` fails.
- **Search the rows from the lowest up.** `scan_row` asks that `out` holds only points of earlier rows.
- **Skip `i` itself.** Its distance to itself is 0, so `within` would accept it.
- **`within` changes `w`** (the counter), so the loop forgets `w.wf()` and everything about `w.order()`. The
  invariant restates both `w.wf()` and `w.same(old(w))` (R1).
- **`old(out)` in the helper is the list at the start of the helper**, not at the start of `neighbors`.
- **Put `broadcast use` next to the push**, inside the loop body. The body does not see one written before
  the loop.
- **Do not put everything into one function.** A version of `neighbors` that computes the three ranges
  itself and joins them in positions needed 5 to 9 times the solver work of `scan_row`. It passed, but close
  to the limit: with another solver seed it ended in "Resource limit (rlimit) exceeded". Let one helper
  speak about rows.
- **Index casts:** `w.start` takes a `usize`, but `y * GW + x` is a `u32`. Write `(y * GW + x) as usize`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the module's data is unchanged in a loop | `invariant d.kg() == old(d).kg()` (in the exercise `w.same(old(w))`) | R1 |
| a bound on counted calls | `invariant d.asked() <= old(d).asked() + (k - lo)` | R2 |
| what `contains` says after a push | `broadcast use vstd::seq_lib::group_seq_properties;` in the same block | R3 |
| `no_duplicates` survives a push | `assert(!w@.contains(x));` before `w.push(x);` | R3 |
| the position of `x` in `s` | `assert(s.contains(x));` then `s[s.index_of(x)] == x` | R4 |
| use a `forall` behind a named predicate | `assert(plays(plan, 1, 9));` | R5 |
| a lemma that finds something | `proof fn l(…) -> (d: int) ensures …`, then `let d = l(…);` | R6 |
| a bound from a square | `assert(-s <= t <= s) by (nonlinear_arith) requires t * t <= s * s, 0 <= s;` | R7 |
| an equivalence for all `y` | `assert forall\|y: int\| #[trigger] w.contains(y) <==> B(y) by { if B(y) { lemma(y); } }` | R8 |
| a fact for every `x` with a condition | `assert forall\|x\| A(x) implies B(x) by { … }`, with the assert that works for one `x` inside | R8, R4 |
| a helper that appends | `ensures` over `old(out)@.contains(y) \|\| …`, `requires` that old entries come earlier | W1 |
| nothing outside the searched range qualifies | the lemma that turns "near" into "in the range" | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
