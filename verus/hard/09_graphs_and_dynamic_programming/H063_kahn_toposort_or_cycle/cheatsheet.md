# H063 · Kahn's algorithm with a cycle certificate: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; the M037 constructs (`Vec::new`/`push`, `for`
loops, loop isolation); `vec![x; n]` and `v.set(i, x)`; `#[verifier::loop_isolation(false)]` and
the `is_topo` spec (M111); the `deep_view` bridge assert and the two-level in-degree loop (E104,
M110); `assert forall … implies … by { … }` and `choose` (H060).
**New here:** a lemma stated for every prefix bound and proved by a recursive call; an `exists`
witness inside a `<==>` lemma; counting the rest of a row with `drop_first`; `broadcast use` of
the push/contains lemma; `pop().unwrap()` and carrying a `contains` fact across it; a ghost `Set`
as a `decreases` measure; matching a `Vec`'s view against `Seq::new` with `=~=`.

**Kahn's algorithm.** A vertex is *alive* until it is removed. Its in-degree `d[v]` counts the
edges into `v` from alive vertices, repeats included (`indeg_alive` in the problem). A vertex
with `d[v] == 0` has nothing alive pointing into it, so it can come next in the order: remove it,
append it to `ord`, and lower `d` of each target of its row by one. Here the vertices waiting with
`d[v] == 0` sit on a stack (a `Vec`, pushed and popped at the end); any order of removal works.
When the stack is empty, either every vertex was removed (then `ord` is a topological order) or
some are still alive, each with `d[v] > 0`, so each has an alive vertex pointing into it: that
set is a **cycle certificate**. Following edges backwards inside it never stops, and with
finitely many vertices it must repeat one, which closes a cycle.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H063` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in a recursive `proof fn` | the case one step down, or the new index's fact, is missing | the recursive call (R1), and for an `exists` the witness term (R2) |
| postcondition not satisfied, on `r matches Err(rem) ==> …` | at `return Err(alive)` the certificate is not known | the certificate lemma call before the return |
| precondition not satisfied, at a call of a milestone | one of its `requires` is not known there | the `assert forall … by { }` that states it (R5, W1), or the bridge assert |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values, or the `=~=` that matches a view to `Seq::new` (R7) or the full rest to the row (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | the `drop_first` step (R3), `broadcast use` after a push (R4), or a lemma call |
| decreases not satisfied at end of loop | the ghost set may not have shrunk | the `remove`, and an invariant saying the removed item was in the set (R6) |
| possible arithmetic underflow/overflow, on `d[v] - 1` | `d[v] >= 1` is not known | the counts-the-rest invariant (W2) |
| assertion failed, on an `assert forall … by { }` | the block did not give the verifier what it needs for an arbitrary element | a witness (R5) or a lemma call (W1) inside the block |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`mut_ref_future(old(w))` is `final(w)`, and `old(x)` of a plain parameter is just `x`. At a call
whose precondition fails (such as `drop_vertex(g, u, &alive, &mut d, &mut stack)`), every
argument is printed as `tmp%`, and `mut_ref_current(tmp%)` is the value a `&mut` argument has at
the call, the callee's `old(d)` or `old(stack)`: in
`stack_ok(spec_vec_len(tmp%), tmp%.view(), (mut_ref_current(tmp%)).view(), (mut_ref_current(tmp%)).view()) ✘`
the arguments are, in order, `g`, `alive`, `d` and `stack`. `clip(nat, e)` is `e` read as a `nat`.

---

## Part 1 · `lemma_toggle`

Statement: two flag sequences `a` and `b` agree except at `u`, where `a[u]` is on and `b[u]` is
off. For every prefix bound `x` (`0 <= x <= n`), `indeg_alive(g, a, x, v)` equals
`indeg_alive(g, b, x, v)` plus `count(g[u], v)` when `u < x`, and plus nothing otherwise. So
removing `u` lowers the in-degree of `v` by the number of `u`'s edges into `v`.

### A lemma for every prefix

**R1 · a lemma stated for every prefix bound `x`, proved by a recursive call at `x - 1`**
changes the **context**. The recursive spec fn unfolds one level by itself (`marks(a, x)` from
`marks(a, x - 1)`). What is left, `marks(a, x - 1)` against `marks(b, x - 1)`, is the same lemma
one step down: the call supplies it. That is why the statement takes the bound `x` as a
parameter: stated only at `x = a.len()`, there would be no smaller case to call. Placeholders:
switches `a, b: Seq<bool>` that differ only at `y`, the count `marks(a, x)` of switches on below
`x`.

| Experiment | Verifier |
|---|---|
| probe `assert(marks(a, x) == marks(a, x - 1) + if a[x - 1] { 1nat } else { 0nat });` | ✓ known |
| off R1 `r1_flip(a, b, y, x - 1);` | ✗ postcondition `marks(a, x) == marks(b, x) + if y < x { 1nat } else { 0nat }` |

In the exercise the step is `lemma_toggle(g, a, b, u, x - 1, v);` inside `if x > 0`.

## Part 2 · `lemma_indeg_pos`

Statement: `indeg_alive(g, a, x, v) > 0` exactly when some alive `w < x` has `edge(g, w, v)`.
With `x = n` this links the counter to the graph in both directions: `d[u] == 0` means no alive
vertex points into `u`, and `d[v] > 0` gives an alive predecessor for the certificate.

### The witness of an `exists`

**R2 · `assert(P(w));` at the witness `w`** changes the **context**. When the goal is
`exists|y| … && #[trigger] P(y)`, the verifier does not search for `y`. It proves the goal only
when a term matching the trigger at some `w` is already in the context. The unfolded count
mentions `a[x - 1]`, not `on(a, x - 1)`, so the new index has to be named. Placeholders: the
count `marks(a, x)`, the trigger `on(a, y)`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|y: int\| 0 <= y < x && #[trigger] on(a, y));` | ✗ unknown |
| off R2 `assert(on(a, x - 1));` | ✗ postcondition `marks(a, x) > 0 <==> exists\|y: int\| 0 <= y < x && #[trigger] on(a, y)` |

In the exercise, three lines: the recursive call (R1), `lemma_count_pos(g[x - 1], v)` (given: the
count of `v` in a row is positive exactly when the row contains `v`), and, when row `x - 1` is
alive and contains `v`, `assert(edge(g, x - 1, v as int));`.

## Part 3 · `lemma_certificate`

Statement: if `d` is `indeg_alive` with flags `a` at every vertex, no flagged vertex has
`d[x] == 0`, and some vertex is flagged, then `cycle_certificate(g, a)`: every flagged `x` has a
flagged `w` with `edge(g, w, x)`.

### A lemma at every element

**W1 · R1 at every element:** `assert forall|x| R(x) implies Q(x) by { lemma(…, x); }` turns a
lemma about one `x` into a fact about all of them, the shape a `requires`, an `ensures` or a loop
invariant over every vertex needs.

| Experiment | Verifier |
|---|---|
| off W1 `r1_flip(a, a.update(y, false), y, x);` | ✗ assertion `marks(a, x) == marks(a.update(y, false), x)` |

In `lemma_certificate` the block has two lines: `assert(d[x] != 0);` (it brings the
`requires` about `d[x]` into play) and `lemma_indeg_pos(g, a, g.len() as int, x as usize);`. The
same shape calls `lemma_toggle` at every `x` in `in_degrees` and in `topo_sort`.

## Part 4 · `in_degrees`

Statement: return `d` with `d[x] == indeg_alive(g, all alive, n, x)` for every vertex, where
"all alive" is `Seq::new(n, |i| true)`.

### Counting the rest of a row

**R3 · `assert(s.subrange(k, len).drop_first() =~= s.subrange(k + 1, len));`** changes the
**context**. `count` (and `hits` in the guide) peels the **first** entry. So a loop over a row
keeps "what is still to count", the rest from `k`: `m + hits(rest from k, c) == hits(all, c)`.
Two `=~=` asserts make it work: before the loop, the rest from 0 is the whole sequence; in the
body, the rest from `k` without its first entry is the rest from `k + 1`, and then `hits` of the
rest from `k` unfolds onto it. Placeholders: tickets `v: &Vec<u32>`, a value `c`, the count `m`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ invariant on entry `m + hits(v@.subrange(k as int, v.len() as int), c) == hits(v@, c)` |
| off R3 `assert(v@.subrange(k as int, v.len() as int).drop_first() =~= v@.subrange(k + 1, v.len() as int));` | ✗ invariant maintained `m + hits(v@.subrange(k as int, v.len() as int), c) == hits(v@, c)` |
| probe `assert(hits(v@.subrange(k as int, v.len() as int), c) == (if v[k as int] == c { 1nat } else { 0nat }) + hits(v@.subrange(k + 1, v.len() as int), c));` | ✓ known |

In `in_degrees` the inner loop adds row `u` into `d`:
`d[x] + count(row u from k on, x) == indeg_alive(.., alive@, n, x)`, after `u` has been made
alive. The outer loop starts with nobody alive (every `indeg_alive` is 0, by `lemma_indeg_pos`) and
makes `0, 1, …, n - 1` alive in turn, with `lemma_toggle` at every `x` (W1) after each
`alive.set(u, true)`.

### Matching a view to `Seq::new`

**R7 · `assert(a@ =~= Seq::new(n as nat, |i: int| true));`** changes the **context**.
`vec![true; n]` describes `a@` entry by entry. Two applications of a spec fn, one to `a@` and one
to `Seq::new(…)`, are equal only once the two sequences are known equal, and an equality needed
inside a function argument is not proved element by element unless `=~=` asks for it.
Placeholders: switches `a = vec![true; n]`.

| Experiment | Verifier |
|---|---|
| probe `assert(marks(a@, n as int) == marks(Seq::new(n as nat, \|i: int\| true), n as int));` | ✗ unknown |
| off R7 `assert(a@ =~= Seq::new(n as nat, \|i: int\| true));` | ✗ postcondition `marks(a@, n as int) == marks(Seq::new(n as nat, \|i: int\| true), n as int)` |

`in_degrees` ends with this assert on its own `alive`, and `topo_sort` needs it right after
`alive = vec![true; n]`, because `in_degrees`' `ensures` speaks of `Seq::new(…)`.

## Part 5 · `drop_vertex`

Statement: `u` has just been marked removed in `alive`, and `d[x]` still includes `u`'s edges:
`d[x] == indeg_alive(.., alive@, n, x) + count(g[u], x)`. Afterwards `d[x]` is
`indeg_alive(.., alive@, n, x)`, and `stack_ok` holds for the new `d` and stack.

### `contains` after a push

**R4 · `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;`** changes the **context**:
`s.push(x).contains(y) <==> s.contains(y) || y == x` becomes known. Without it, `contains` after a
push is an `exists` with no witness. At module level (a line among the items inside
`verus! { }`) it covers every fn and every loop. Inside a fn body it covers the rest of that
body, and the body of a later loop only when that loop sees the fn's context, as under
`#[verifier::loop_isolation(false)]`. Loops are isolated by default: an isolated loop body starts
from its invariant alone and does not get the broadcast fact. Placeholders: `w: &mut Vec<u32>`,
the pushed `x`; in `r4_push_all`, a loop that pushes `0, 1, …, n - 1`.

| Experiment | Verifier |
|---|---|
| off R4 `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` | ✗ postcondition `final(w)@.contains(x)` · ✗ postcondition `forall\|y: u32\| old(w)@.contains(y) ==> final(w)@.contains(y)` · ✘ `(mut_ref_future(old(w))).view().contains(y)` |
| off R4 `#[verifier::loop_isolation(false)]` | ✗ invariant maintained `forall\|y: u32\| y < i ==> #[trigger] w@.contains(y)` |

The exercise needs it in three loops (step 1's push loop in `topo_sort`, the `ord.push(u)` of the
main loop, and `drop_vertex`), so put it once at module level. Writing it as the first line of
the bodies of `topo_sort` and `drop_vertex` works too, because both carry
`#[verifier::loop_isolation(false)]`; in `topo_sort`'s body alone it is not enough, since
`drop_vertex`'s loop then misses it.

### Counting down without underflow

**W2 · R3 counting down:** start from the full count and drop it by one at every match. The
invariant "the counter is the count of the rest" makes `m - 1` safe: when the current entry
matches, the rest starts with it, so `m >= 1`. And the counter reaches 0 exactly at the last
match.

| Experiment | Verifier |
|---|---|
| off W2 `m == hits(v@.subrange(k as int, v.len() as int), c),` | ✗ overflow `m = m - 1;` · ✘ `0 <= m - 1` |
| probe `assert(m >= 1);` | ✓ known |

In `drop_vertex` the counter is every `d[x]` at once:
`d[x] == indeg_alive(.., alive@, n, x) + count(row u from k on, x)`, with `stack_ok` as a second
invariant. Bridge `v = g[u][k]` to `g.deep_view()` first (so `wf` gives `v < n`), then the R3
step, then `d.set(v, d[v] - 1)` and, if `d[v] == 0`, `stack.push(v)`. The `requires` that every
target of row `u` is alive is what keeps `stack_ok`'s first clause true for the pushed `v`.

## Part 6 · `topo_sort`

Statement: return `Ok(ord)` with `is_topo(g.deep_view(), ord@)`, or `Err(rem)` with
`cycle_certificate(g.deep_view(), rem@)`.

### Carrying `contains` across a pop

**R5 · after `w.pop().unwrap()`**, `w@` is the old `w@` without its last entry, and the result is
that entry. A fact `old.contains(y)` does not carry over: `contains` is an `exists`, and its old
witness index is not named. Choose it, `let i = choose|i: int| 0 <= i < w0.len() && w0[i] == y;`
(it is not the last index, since `y != top`), and `assert(w@[i] == y);`: that term is the witness
of the new `contains` (a **context** change). Placeholders: `w: &mut Vec<u32>` with a snapshot
`w0`.

| Experiment | Verifier |
|---|---|
| probe `assert(w@ =~= w0.drop_last() && top == w0.last());` | ✓ known |
| off R5 `assert(w@[i] == y);` | ✗ assertion `w0.contains(y) && y != top implies w@.contains(y)` |

In the exercise the antecedent is "`x` alive with `d[x] == 0`", so the block first asserts
`s0.contains(x)` (from `stack_ok` before the pop), then chooses and names the index.

### A shrinking ghost set

**R6 · `decreases left.len()` on a ghost `Set`** changes the **goal list**: every pass must make
the set smaller. `left.remove(x)` is one smaller exactly when `left.contains(x)` is known, so an
invariant keeps "everything still to do is in `left`", and each pass removes the item it does.
`set_int_range(0, n)` (imported with `use vstd::set_lib::set_int_range;`) is the set
`{0, …, n - 1}`. Placeholders: the ghost set `left`, a counter `i`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|y: int\| i <= y < n ==> #[trigger] left.contains(y),` | ✗ termination `while i < n` |
| probe `assert(left.contains(i as int));` | ✓ known |
| off R6 `proof { left = left.remove(i as int); }` | ✗ termination `while i < n` |

The guide's loop could count with `i`; the exercise's cannot: the stack grows and shrinks. What
shrinks is the set of alive vertices: the invariant is "every alive `x` is in `live`", and each
pass removes the popped `u`, which was alive.

### The main loop's invariant

Six roles, as in the SKELETON. **counts:** every `d[x] == indeg_alive(.., alive@, n, x)`.
**stack:** `stack_ok(n, alive@, d@, stack@)`. **ord:** every entry is a removed vertex, no
duplicates, every removed `x` is in `ord`, and every edge between two entries goes forward.
**closed:** no edge from an alive vertex into a removed one. **termination:** every alive `x` is
in `live` (R6). **lengths.** In the body, three `assert forall … by { }` blocks state
`drop_vertex`'s `requires`: the popped stack (R5), the alive targets of row `u` (from "closed"
and `lemma_indeg_pos` at `u`), and `lemma_toggle` at every `x` (W1). The forward-edge invariant
needs no step of its own: `u` is appended last, and nothing removed earlier has an edge from `u`
("closed"), nor does `u` itself (`d[u] == 0`).

At the end, a `for v in 0..n` scan looks for an alive vertex, with the invariant
`forall|x: int| 0 <= x < v ==> !#[trigger] alive[x]` (every `x < v` is removed). `Ok(ord)` after
the scan needs coverage: by that invariant every vertex was removed, so by "every removed `x` is
in `ord`" it is in `ord`. Without the invariant, `postcondition not satisfied` on the `Ok`
clause, `✘` on `ord.view().contains(v)`. `Err(alive)` needs the certificate: an alive `x` with
`d[x] == 0` would be on the stack, which is empty, so `lemma_certificate` applies. Its `requires`
"every alive `x` has `d[x] != 0`" does not follow by itself from `stack_ok` and the empty stack:
`stack_ok`'s last clause has the trigger `stack.contains(x)`, and nothing mentions that term. So
state it in its own block whose body names the term (W1's shape, with a term instead of a lemma):

```rust
assert forall|x: usize| x < n && alive[x as int] implies #[trigger] d[x as int] != 0 by {
    assert(!stack@.contains(x));
}
```

Without the block, `precondition not satisfied` at the `lemma_certificate` call, `✘` on
`!(tmp%.index(x) == 0)` (that is `d[x] != 0`).

## Traps

- **A lemma stated only at `x = n` cannot be proved by induction** (R1): state it for every
  prefix bound and call it at `x - 1`.
- **`exists` goals need a named witness** (R2): `edge(g, x - 1, v as int)` is not in the context
  just because row `x - 1` contains `v`.
- **`count` peels the first entry, `indeg_alive` the last vertex.** Rows are counted from the
  front, so the inner loops keep the rest of the row (R3), not the scanned prefix as in M110. That
  also makes `d[v] - 1` safe in `drop_vertex` (W2).
- **`contains` after `push` or `pop` is not automatic.** Push: `broadcast use` (R4), simplest at
  module level; inside a fn it reaches that fn's loop bodies only under
  `#[verifier::loop_isolation(false)]` (loops are isolated by default). Pop: choose the old index
  and name it (R5).
- **`vec![true; n]` is not syntactically `Seq::new(n, |i| true)`** (R7): assert `=~=` before
  comparing spec fns applied to them.
- **A self-loop `u -> u`** keeps `d[u] >= 1` while `u` is alive, so `u` never reaches the stack and
  ends up in the certificate. Nothing special is needed, but "no edge from an alive vertex into
  `u`" at the pop includes `u` itself.
- **Isolated loops forget the `requires`.** `#[verifier::loop_isolation(false)]` above
  `topo_sort`, `in_degrees` and `drop_vertex` saves restating `wf` and the bounds in every loop.
  Forgotten on `drop_vertex` or `in_degrees`, the first error is `precondition not satisfied` at
  the read `g[u][k]` (or `g[u].len()`), `u < g.view().len()`: the loop no longer knows `u < n`.
- **One experiment at a time:** a passing `assert` is a known fact for the lines after it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive lemma over a prefix bound | `if x > 0 { lemma(…, x - 1); }` with `decreases x` | R1 |
| the witness of an `exists` goal | `assert(edge(g, x - 1, v as int));` (the trigger term at the witness) | R2 |
| count the rest of a row from `k` | `assert(s.subrange(k as int, len).drop_first() =~= s.subrange(k + 1, len));` | R3 |
| the rest from 0 is the row | `assert(s.subrange(0, len) =~= s);` before the loop | R3 |
| `contains` after `push` | `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` at module level (in a fn body: only with `loop_isolation(false)` for its loops) | R4 |
| `contains` after `pop` | `let i = choose\|i: int\| 0 <= i < s0.len() && s0[i] == x; assert(w@[i] == x);` | R5 |
| a loop measure that is not a counter | `let ghost mut live = set_int_range(0, n as int);` … `decreases live.len()` … `live = live.remove(u as int);` | R6 |
| a Vec view equals `Seq::new` | `assert(a@ =~= Seq::new(n as nat, \|i: int\| true));` | R7 |
| a lemma at every element | `assert forall\|x\| R(x) implies Q(x) by { lemma(…, x); }` | W1 |
| fire a `contains` clause at every `x` | `assert forall\|x\| … implies d[x] != 0 by { assert(!stack@.contains(x)); }` | W1 |
| decrement without underflow | invariant "counter == count of the rest" | W2 |
| loops that see the `requires` | `#[verifier::loop_isolation(false)]` above the fn | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
