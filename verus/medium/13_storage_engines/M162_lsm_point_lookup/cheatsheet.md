# M162 · Point lookup across LSM levels: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u8`/`u32`/`u64`/`usize`, `Vec` and its view `v@`, tuples, `Option`, `match`, `spec fn`,
`exists`/`forall`. M042's binary search (window, midpoint, left and right regions) and E118's
`Entry` match.
**New here:** a recursive spec fn indexed from the front (`f(s, i)` defined from `f(s, i + 1)`) and
the loop invariant "the answer from `i` on is the whole answer"; a spec fn that uses `choose`, and
the strict order that pins its choice; a callee's not-found clause as the fact that lets a caller
step past a level; a `Vec` of `Vec`s with a `forall` about every inner `Vec`.

**The store (frozen in the exercise).** An LSM store (log-structured merge tree) never updates in
place: writes go to the newest level, and older levels sit below it. A level is a **run**, a
`Vec<(u64, Entry)>` of (key, entry) pairs whose keys strictly increase (`sorted(run)`). An `Entry` is
`Put(v)` (the key's value is `v`) or `Del` (a **tombstone**: the key was deleted). `levels[0]` is the
newest level.

- `level_entry(run, k)`: if some pair of `run` has key `k`, the `Entry` of the pair at the position
  `choose` picks; otherwise `None`. `choose|j: int| P(j)` is *some* `j` with `P(j)`: the verifier
  picks one and nothing says which. Strict order makes it the only such position (R3).
- `visible(e)`: `Some(v)` for `Some(Put(v))`; `None` for `Some(Del)` and for `None` (E118).
- `lsm_get(levels, k, i)`: the answer from level `i` on. Past the last level it is `None`. If level
  `i` holds `k`, it is `visible` of that entry: the level decides, even with a tombstone. Otherwise
  it is `lsm_get(levels, k, i + 1)`.

```
 level 0 (newest)   (3, Put 30) (8, Del)
 level 1            (3, Put 31) (5, Put 50) (8, Put 80)
 level 2 (oldest)   (5, Put 51) (9, Put 90)

 lsm_get(levels, 3, 0) == Some(30)    level 0 decides
 lsm_get(levels, 8, 0) == None        the tombstone in level 0 hides level 1's Put(80)
 lsm_get(levels, 5, 0) == Some(50)    level 0 does not hold 5; level 1 decides
 lsm_get(levels, 7, 0) == None        no level holds 7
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

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M162` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, `at this exit` under a `return` inside the loop | at that return, the invariant and the branch's facts do not give the `ensures` | the invariant that ties the loop's position to the whole answer (R2), or the fact that pins the found entry (R3) |
| postcondition not satisfied, `at the end of the function body` | after the loop (or after a `match` on a callee's answer), the `ensures` does not follow | the invariant at the exit value (R2), or the callee's not-found clause (R1) |
| precondition not satisfied at a call (`find(&levels[i], k)`), pointing at the callee's `requires` | the callee's `requires` is not known for that argument | inside a loop: restate the fact in the invariant (R4) |
| precondition not satisfied at `v[k]` (pointing into `std_specs/vec.rs`) | the index is not known to be in range | the bounds invariant (M042) |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant | a step or a stronger invariant; for get, a `Del` that goes on to the next level breaks R2's invariant |
| note: recommendation not met (at `run[j]` inside a `forall`) | not an error by itself: a spec index not known to be in range, printed beside a real error | it goes away with the real error's fix |
| ✘ `r is Some ==>` … `r.0 =~= f(…).0` under a failed `r == f(…)` on an `Option` | the tree splits an `Option` equality into "both `None`" and "both `Some` with equal payloads" (`.0`) | not a pointer to the bug: check each case with a probe |
| rustc E0004 "non-exhaustive patterns: `Entry::Del` not covered" | a `match` lacks an arm for that shape, found before verification | write the arm (E118) |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v[k]` as `v.view().index(k)`, a parameter as `old(x)`, an argument
already computed (such as `&ts[i]`) as `tmp%`, and `x.0` for the payload of an `Option` or the first
field of a tuple.

---

## Part 1 · `find`

Statement: given a strictly sorted run and a key `k`, return `Some(j)` with `run[j].0 == k`, or
`None` when no pair of the run has key `k`.

The loop is M042's binary search, with `run[mid].0` (the key of the middle pair) in place of
`v[mid]`: the window `[lo, hi)`, the overflow-safe midpoint `lo + (hi - lo) / 2`, `decreases hi - lo`,
and the four invariants (bounds, restated sortedness, left region, right region). A tuple field in
spec code reads the same way as in exec code: `run[j].0` is the key at position `j`. The left and
right regions prove find's None clause after the loop; get relies on that clause (R1, in Part 2).

## Part 2 · `get`

Statement: given levels, newest first, each strictly sorted, return `lsm_get(levels@, k, 0)`.

### Stepping past a level: find's None clause

**R1 · a not-found clause in the callee's `ensures`**, `r is None ==> forall|m| … t[m].0 != d`,
changes the caller's **context**. In the caller's `None` arm it rules out every position. So the
`exists` inside a spec fn such as `port_of` (or the exercise's `level_entry`) is false, and the
spec fn is `None`, with no step. Without the clause a `None` from the callee says nothing, and the
caller cannot tell "absent" from "not looked at". The step is in `scan`'s `ensures`, and the failure
shows in the callers `r1_port` and `w1_route`. You do not write this clause: it is find's frozen
`ensures`. You use it in get, where it is what lets the walk step from level `i` to level `i + 1`.
Placeholders: the routing table `t: &Vec<(u32, u8)>` of (dest, port) pairs, the dest `d: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `r is None ==> forall\|m: int\| 0 <= m < t.len() ==> t[m].0 != d,` | ✗ postcondition `p == port_of(t@, d),` · ✗ invariant maintained `route(ts@, d, i as int) == route(ts@, d, 0),` · ✘ `port_of(old(t).view(), old(d)) is None` |
| probe `assert(!exists\|m: int\| 0 <= m < t.len() && t[m].0 == d);` | ✓ known |

The second failure is W1's invariant: W1 calls `scan` too, and also needs the clause to go on past
a table.

### The walk over the levels

**R2 · `invariant first_some(s@, i as int) == first_some(s@, 0)`** changes the **goal list**: "the
answer from `i` on is the whole answer". `first_some(s, i)` is the first `Some` of `s` at or after
position `i`. It is recursive on `i + 1`, indexed from the front, like the exercise's `lsm_get`. The
invariant holds at `i = 0` trivially. A pass that goes on to `i + 1` keeps it: the verifier unfolds
`first_some(s@, i)` one level by itself (the term is in the invariant) and, where `s[i]` is `None`,
gets `first_some(s@, i + 1)`. A `return` inside the loop proves the `ensures` from the invariant
there. After the loop `i == s.len()`, and `first_some` is `None` there. Placeholders:
`s: &Vec<Option<u32>>`, the position `i: usize`. In spec code the bare `i` needs `i as int`;
`i + 1` is already an `int`.

| Experiment | Verifier |
|---|---|
| off R2 `first_some(s@, i as int) == first_some(s@, 0),` | ✗ postcondition `return Some(x);` · ✗ postcondition `None` (the final one) · ✘ `first_some(old(s).view(), 0) is Some` |
| probe `assert(first_some(s@, i as int) == first_some(s@, i + 1));` | ✗ unknown |
| probe `assert(first_some(s@, i + 1) == first_some(s@, 0));` | ✓ known |

The first probe sits at the top of the body, where `s[i]` may be `Some`, so the two answers can
differ. The second sits in the `None` arm, where the unfolding gives exactly that step.

### The entry find found is the one level_entry chooses

**R3 · strict order** changes the **context** for a `choose`. `choose|m| P(m)` is *some* position
with `P`, not necessarily the `j` the code found. The `exists` is known from `j` itself
(`t[j].0 == d`), but the chosen position equals `j` only when two positions cannot hold the same
key, and strict order gives that. The verifier uses it with no step. Without it, `port_of` may read
another pair with the same dest. In the exercise, get restates `sorted` for every level (R4), and
that same fact pins `level_entry` to find's `j`. Placeholders: `t`, `d` as in R1, a position
`j: usize` with `t[j as int].0 == d`.

| Experiment | Verifier |
|---|---|
| off R3 `strict(t@),` | ✗ postcondition `port_of(t@, d) == Some(p),` · ✘ `port_of(old(t).view(), old(d)).0 =~= p` |
| probe `assert(exists\|m: int\| 0 <= m < t.len() && t[m].0 == d);` | ✓ known |

### A Vec of Vecs

**R4 · `ts: &Vec<Vec<(u32, u8)>>` with `forall|q: int| 0 <= q < ts.len() ==> strict(#[trigger] ts[q]@)`**
changes the **context**. In exec code `ts[i]` is table `i`, passed to a function as `&ts[i]`. In spec
code `ts[q]@` is that table's `Seq` (the same as `ts@[q]@`). A `requires` about every table, with
the trigger `ts[q]@`, gives `strict(ts[i]@)` where the code passes `&ts[i]`. Inside a loop it is not
known (loop isolation): restate it in the invariant, `#[trigger]` included. Placeholders: the tables
`ts`, the callee `head`, which requires `strict` of its table.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|q: int\| 0 <= q < ts.len() ==> strict(#[trigger] ts[q]@),` | ✗ precondition `head(&ts[i])` · ✘ `strict(tmp%.view())` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a router consults its tables in order and uses the first table that
lists the dest: `route(ts, d, i)` is built like `lsm_get`, with `port_of` in place of `visible` of
`level_entry`. The loop restates `strict` for every table (R4) and keeps "the answer from table `i`
on is the whole answer" (R2). The body scans table `i`: `Some(j)` returns its port (R3 matches `j`
with the chosen position), and `None` means table `i` does not list `d` (R1), so the loop goes on to
`i + 1`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|q: int\| 0 <= q < ts.len() ==> strict(#[trigger] ts[q]@),` | ✗ postcondition `return Some(ts[i][j].1);` · ✘ `p.0 =~= route(old(ts).view(), old(d), 0).0` |
| off W1 `route(ts@, d, i as int) == route(ts@, d, 0),` | ✗ postcondition `return Some(ts[i][j].1);` · ✗ postcondition `None` (the final one) · ✘ `route(old(ts).view(), old(d), 0) is Some` |

Without the restated `strict`, `scan` can still be called (it requires nothing), but the found `j`
is no longer known to be the position `port_of` picks. The exercise is W1 with find's binary search
in place of `scan`, and with a second shape in the found entry: `Put(v)` returns `Some(v)`, and `Del`
returns `None` without looking at older levels.

## Traps

- **A tombstone decides.** In get's `Some(j)` arm both shapes return: `Del` returns `None`. A `Del`
  arm that goes on to the next level lets an older `Put` show through, and the walk's invariant is
  "not satisfied at end of loop body".
- **Restate the per-level sortedness** in get's invariant, `#[trigger]` included (R4). Without it the
  call `find(&levels[i], k)` fails its `requires`, and the `Some` arm's return fails too: strict order
  is also what makes `level_entry` choose find's `j` (R3).
- **find's None clause is not optional.** It is the fact that moves get from level `i` to `i + 1`
  (R1). A `find` that returns `None` without proving its regions fails find's own `ensures`.
- **Spec indexes are `int`.** Write `lsm_get(levels@, k, i as int)` and `run[j as int]` for a bare
  `usize`; `i + 1` in spec code is already an `int`.
- **Write each match arm out** (`Entry::Put(v)`, `Entry::Del`; `Some(j)`, `None`), so a missing shape is
  rustc's E0004 before verification instead of a silent fall-through.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| binary search a run on its keys | M042's loop with `run[mid].0`; regions `forall\|j: int\| 0 <= j < lo ==> run[j].0 < k` and `forall\|j: int\| hi <= j < run.len() ==> run[j].0 > k` | |
| a callee's "not found" a caller can use | `ensures r is None ==> forall\|m: int\| 0 <= m < t.len() ==> t[m].0 != d` | R1 |
| "the answer from `i` on is the whole answer" | `invariant f(s@, i as int) == f(s@, 0)` (`i as int` on the bare `usize`; no step to unfold `f` one level) | R2 |
| the found position is the one a `choose` picks | strict order on the keys, known at that point (restated in a loop) | R3 |
| a fact about every inner `Vec`, inside a loop | `invariant forall\|q: int\| 0 <= q < ts.len() ==> P(#[trigger] ts[q]@)` | R4 |
| pass inner `Vec` `i` to a function | `f(&ts[i])`; its view is `ts[i as int]@` | R4 |
| read the entry at a found position | `levels[i][j].1` (exec); in spec, `level_entry(levels@[i as int]@, k)` is that entry, wrapped in `Some` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
