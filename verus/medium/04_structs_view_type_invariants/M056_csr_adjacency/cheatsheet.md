# M056 · Compressed sparse row graph: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 marks
`r1_ground` and `r1_rise`). Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `Vec` and its view `v@`, `for`
loops with invariants, `spec fn`, `&mut self` with `old(self)`/`final(self)`, overflow checks;
`impl View` and `self@` (E088). **New here:** a validity `spec fn` written into each method's
contracts (a plain spec fn, not a `#[verifier::type_invariant]`) with `forall` conjuncts, a `Seq<Seq<…>>` view built with `Seq::new` from `subrange`s,
a copy loop whose invariant is a concatenation, and proving an equality of nested sequences row
by row.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M056` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the code, an invariant, or an `assert` that supplies the missing fact |
| a ✔/✘ tree under a failed `g.well_formed()` | the conjuncts of well_formed, `✘` on the one not proved for the value returned | make that conjunct true of the fields (R1) |
| a `✔` line below a `✘` line in the same tree | after a `✘` the tree assumes that fact and goes on, so a later `✔` may be false (in `new`'s stub, `g.view() =~= empty() ✔` while the error is on that clause) | fix the first `✘`, then rerun; trust the error lines over the `✔` |
| postcondition not satisfied, tree `… .view() =~= … .view().push(…) ✘` with `datatype is opaque here` | the outer sequences were compared entry by entry, and some row could not be shown equal | one `=~=` per row: an `assert forall` for the old rows, an `assert` for the new one (R4) |
| assertion failed on an `=~=` after a loop | the loop's invariant does not describe the Vec it changed | the concatenation invariant (R3) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave `usize`; for `b - a` the fact `a <= b` is not known | read both entries so the pairwise `forall` fires, under `requires well_formed` (R1) |
| precondition not satisfied (pointing into `std_specs/vec.rs`) | a Vec index is not known to be `< len` | the right index: entry `k` of `s.subrange(a, b)` is `s[a + k]` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `final(self)` as
`mut_ref_future(old(self))` and `old(self)` as `mut_ref_current(old(self))`; `tmp%` is an operand
that was already computed (in `x - y`, the two reads).

---

## Part 1 · `new`

Statement: a `Csr` stores a directed graph on the vertices `0 … n-1`. `adj` holds all the neighbor
lists back to back, and `offs` holds `n + 1` boundaries: vertex `v`'s list is `adj[offs[v]]`, …,
`adj[offs[v+1] - 1]`. `well_formed` (given) says `offs` is not empty, starts at `0`, ends at
`adj.len()`, and never decreases (pairwise: `i <= j` gives `offs[i] <= offs[j]`), and that every
entry of `adj` is a vertex: `adj[e] < n`, where `n == offs.len() - 1`. The view
`g@: Seq<Seq<u32>>` has one row per vertex, row `v` being `adj@.subrange(offs[v], offs[v+1])`.
`new` returns the graph with no vertices: `well_formed` and `g@` empty.

### A validity predicate in the contracts

**R1 · a validity `spec fn` written into `requires`/`ensures`** (a plain `spec fn`, not a type
invariant, so each method states it and nothing assumes it for you). In `ensures` it
changes the **goal list**: every conjunct is a goal on the value returned, here a struct literal,
and the ✔/✘ tree marks the conjunct that fails. In `requires` it changes the **context**: every
conjunct is known at the start. A pairwise conjunct
`forall|i: int, j: int| 0 <= i <= j < len ==> h[i] <= h[j]` is used only where the code mentions
both `h[i]` and `h[j]` (its trigger is the pair), and then it gives `h[i] <= h[j]` with no step.
A `forall` over single entries, `forall|e: int| 0 <= e < len ==> a[e] < b`, fires on one read of
`a[e]` (R2's last probe).
Placeholders: `Stairs { h: Vec<u64> }`, the heights of a staircase's steps, with
`valid`: `h.len() >= 1`, `h[0] == 0`, `h` never goes down; `r1_ground` builds the one-step
staircase `[0]`, `r1_rise(i)` returns `h[i + 1] - h[i]`.

| Experiment | Verifier |
|---|---|
| off R1 `h.push(0);` | ✗ postcondition `s.h.len() == 1` · ✗ postcondition `s.valid()` · ✘ `spec_vec_len(s.h) >= 1` |
| off R1 `self.valid(),` | ✗ overflow `self.h[i + 1] - self.h[i]` · ✘ `0 <= tmp% - tmp%` |
| probe `assert(self.h[i as int] <= self.h[self.h.len() - 1]);` | ✓ known |

Without the `requires`, nothing says the heights rise, so `h[i + 1] - h[i]` may underflow. With
it, the two reads `h[i + 1]` and `h[i]` fire the pairwise `forall`. The probe fires it on `h[i]`
and the last entry. In the exercise `new` is the first experiment: `offs` must hold `0`, which
makes the view's length `offs.len() - 1` equal to `0`.

## Part 2 · `degree`

Statement: `degree(v)`, for a vertex `v < self@.len()` of a well-formed graph, returns the length
of `v`'s list, `self@[v].len()`.

### Reading a view built from subranges

**R2 · a view `Seq::new(n, |c: int| s.subrange(a(c), b(c)))`** changes the **context**: `self@.len()`
is `n`, and for `0 <= c < n` (only there) `self@[c]` is `s.subrange(a(c), b(c))`. A subrange
`s.subrange(a, b)`, with `0 <= a <= b <= s.len()`, has length `b - a`, and its entry `k` is
`s[a + k]`. Inside the struct's own module the closed view's body is known, so all of this follows
with no step: the probes show it. Placeholders: `cartons(s, n)`, the first `n` cartons of eggs stored
flat in `s`, six to a carton (carton `c` is `s[6c] … s[6c + 5]`); `Crate { n: usize, eggs: Vec<u16> }`
with view `cartons(eggs@, n)` and `valid`: `eggs.len() == 6 * n`; `r2_weight(c, k)` reads egg
`k` of carton `c`.

| Experiment | Verifier |
|---|---|
| probe `assert(self@.len() == self.n);` | ✓ known |
| probe `assert(self@[c as int].len() == 6);` | ✓ known |
| probe `assert(self@[c as int][k as int] == self.eggs[6 * c + k]);` | ✓ known |
| probe `assert(self@[self.n as int].len() == 6);` | ✗ unknown |
| probe `assert(self.eggs[6 * c + k] < 1000);` | ✓ known |

The fourth probe asks about carton `n`, one past the end: `Seq::new` says nothing about an index
outside `0 … n-1`. The last probe is R1's single-entry `forall` (`valid` also says no egg
weighs 100 g or more), fired by the read `eggs[6c + k]`. In the exercise, row `v` runs from `offs[v]` to `offs[v + 1]`, so its length is
their difference, and R1's pairwise `forall` makes the subtraction safe.

## Part 3 · `neighbor`

Statement: `neighbor(v, k)`, for `k` below `v`'s degree, returns entry `k` of `v`'s list,
`self@[v][k]` (entry `0` is the first), and that entry is a vertex: `r < self@.len()`.

This is R2 again: entry `k` of `adj@.subrange(offs[v], offs[v + 1])` is `adj[offs[v] + k]`.
The sum cannot overflow and the read is in bounds, because `k < offs[v + 1] - offs[v]` and
`offs[v + 1] <= adj.len()` (R1's `forall` with `j` the last index). Reading `adj[offs[v + 1] + k]`
instead gives "possible arithmetic underflow/overflow" and "precondition not satisfied".
`r < self@.len()` needs no line: the read `adj[offs[v] + k]` fires `well_formed`'s last conjunct
(R1, as R2's last probe).

## Part 4 · `push_vertex`

Statement: `push_vertex(nbrs)` adds vertex `n` (the old number of vertices) with list `nbrs`:
`final(self)@ == old(self)@.push(nbrs@)`, and the graph stays well formed. The `requires` says
every entry of `nbrs` is a vertex of the new graph, at most `n` (`n` itself is an edge from the new
vertex to itself). `append` and
`extend_from_slice` are banned: copy `nbrs` with a loop.

### Copying with a loop

**R3 · a copy loop's invariant `w@ == old(w)@ + src@.subrange(0, i as int)`** changes the **goal
list**: "what `w` holds so far is the old `w` followed by the first `i` entries of `src`". A push
of `src[i]` keeps it, since the subrange grows by one entry; at `i == src.len()` the subrange is all
of `src`. `+` concatenates two sequences, and `old(w)` in a loop invariant is `w` at the start of
the function. Without the invariant, the loop forgets everything about `w`. Placeholders: `w`,
`src: Vec<u16>`; `r3_append` appends `src` to `w`.

| Experiment | Verifier |
|---|---|
| off R3 `w@ == old(w)@ + src@.subrange(0, i as int),` | ✗ postcondition `final(w)@ == old(w)@ + src@` |
| probe `assert(w@ == old(w)@ + src@.subrange(0, i + 1));` | ✓ known |
| probe `assert(src@.subrange(0, src.len() as int) == src@);` | ✓ known |

Both probes are `==` between sequences written in an `assert`, which Verus proves element by
element; the second is the step from the invariant at the end of the loop to the postcondition,
and Verus finds it without the line.

### Equality of nested sequences

**R4 · an equality between two `Seq<Seq<…>>`** changes the **goal**. Verus proves an `==` between
sequences written in an `ensures` element by element, but only one level deep: it compares the two
outer sequences entry by entry, and then needs each pair of entries, two rows, to be equal. It
does not compare two rows element by element on its own. So each row gets its own `=~=`
(or an `==` written directly in an `assert`): an `assert forall|c: int| … implies #[trigger] t[c] =~= s[c] by {}`
for the rows that stay, and an `assert(t[n] =~= x);` for the row that is new. A row that stays
lies inside the old part, so its subrange of `s + t` is a subrange of `s`. Placeholders:
`cartons(s, n)` from R2, a carton `t` of six eggs; `r4_keep` proves
`cartons(s + t, n + 1) == cartons(s, n).push(t)`.

| Experiment | Verifier |
|---|---|
| probe `assert(cartons(s + t, n + 1) =~= cartons(s, n).push(t));` | ✗ unknown |
| probe `assert forall\|c: int\| 0 <= c < n implies #[trigger] cartons(s + t, n + 1)[c] == cartons(s, n)[c] by {}` | ✓ known |
| off R4 `assert forall\|c: int\| 0 <= c < n implies #[trigger] cartons(s + t, n + 1)[c] =~= cartons(s, n)[c] by {}` | ✗ postcondition `cartons(s + t, n + 1) == cartons(s, n).push(t)` |
| off R4 `assert(cartons(s + t, n + 1)[n as int] =~= t);` | ✗ postcondition `cartons(s + t, n + 1) == cartons(s, n).push(t)` |

The first probe is the whole equality with `=~=` on the outside: it still fails, because the rows
are the hard part. The second shows that `==` written in the `assert forall` works as well as
`=~=`.

### Worked combination

**W1 · R3 + R4 (+ R1):** add a carton to a `Crate`, given as six weights in `src`. Copy `src` onto
the end of `eggs` with R3's invariant, count the carton (`n + 1`), then prove the view row by row
with R4: each old carton lies in the old part of `eggs`, and the new carton is `src`. `valid` in
the `ensures` (R1) follows from the invariant alone. `n` is not changed by the loop, and Verus
still knows its value after the loop without an invariant line (the probe), because the loop
body writes only `eggs`. `valid`'s weight bound also follows from the invariant: it says which
weights `eggs` holds, the old ones are under 1000, and so are those of `src` by the `requires`
(the second probe). Without that `requires`, the bound fails for the new eggs.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < src.len() ==> src[k] < 1000,` | ✗ postcondition `final(self).valid(),` · ✘ `(mut_ref_future(old(self))).eggs.view().index(e) < 1000` |
| off W1 `self.eggs@ == old(self).eggs@ + src@.subrange(0, i as int),` | ✗ assertion `self@[c] =~= old(self)@[c]` · ✗ assertion `assert(self@[old(self)@.len() as int] =~= src@);` |
| probe `assert(self.n == old(self).n);` | ✓ known |
| probe `assert(forall\|e: int\| 0 <= e < self.eggs.len() ==> self.eggs[e] < 1000);` | ✓ known |
| off W1 `assert forall\|c: int\| 0 <= c < old(self)@.len() implies #[trigger] self@[c] =~= old(self)@[c] by {}` | ✗ postcondition `final(self)@ == old(self)@.push(src@)` · ✘ `(mut_ref_future(old(self))).view() =~= (mut_ref_current(old(self))).view().push(old(src).view())` |
| off W1 `assert(self@[old(self)@.len() as int] =~= src@);` | ✗ postcondition `final(self)@ == old(self)@.push(src@)` · ✘ `(mut_ref_future(old(self))).view() =~= (mut_ref_current(old(self))).view().push(old(src).view())` |

The exercise is W1 with a second Vec: instead of counting the carton, push the new last boundary
`adj.len()` onto `offs`. Row `v`'s list ends at `offs[v + 1]`, which `well_formed` bounds by the
old `adj.len()`, so it lies in the old part of `adj`, as W1's cartons do. The vertex bound plays
the part of the weight bound: old entries are below the old `n`, entries of `nbrs` are at most the
old `n` (the `requires`), and after the push of a boundary the bound is the new `n == old n + 1`.

## Traps

- **The view's rows need their own `=~=`** (R4). `final(self)@ == old(self)@.push(nbrs@)` fails
  with a tree that only shows the whole clause `✘`; the fix is one `=~=` per old row (an
  `assert forall`) and one for the new row.
- **`Seq::new` says nothing outside `0 … n-1`** (R2). A fact about row `n` of the old view, or row
  `n + 1` of the new one, is unknown.
- **Read both boundaries.** The pairwise `forall` of `well_formed` fires only on a pair of terms
  `offs[i]`, `offs[j]` that both appear (R1; the last entry `offs[offs.len() - 1]` always does,
  since `well_formed` mentions it). `offs[v + 1] - offs[v]` reads both, so it is safe.
- **Without the copy loop's invariant the loop forgets `adj`** (R3), and every later assert about
  the view fails. `offs` and other fields the loop does not write stay known.
- **`subrange` and `Seq` indices take `int`.** Write `nbrs@.subrange(0, i as int)` and
  `self@[v as int]`; `i + 1` on a `usize` is already an `int` in spec code.
- **`append` and `extend_from_slice` are banned** here: the copy loop is part of the exercise.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a value that satisfies a validity predicate | build the fields so each conjunct holds, then the literal | R1 |
| `a[j] - a[i]` under a pairwise "never decreases" fact | read both entries: `a[j] - a[i]` (the `forall` fires on the pair) | R1 |
| a bound on every entry of a Vec, in a validity predicate | `forall\|e: int\| 0 <= e < a.len() ==> a[e] < b`; a read `a[e]` fires it | R1 |
| row `c` of a `Seq::new` view, and its length | `self@[c]` is the closure at `c` (only for `0 <= c < n`) | R2 |
| entry `k` of `s.subrange(a, b)` | `s[a + k]`; the length is `b - a` | R2 |
| append `src` to a Vec with a loop | `invariant w@ == old(w)@ + src@.subrange(0, i as int)` | R3 |
| prove `t == s.push(x)` for `Seq<Seq<…>>` | `assert forall\|c: int\| 0 <= c < s.len() implies #[trigger] t[c] =~= s[c] by {}` and `assert(t[s.len() as int] =~= x);` | R4 |
| add one row to a flat layout | copy loop (R3), update the count or boundary, then R4 | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
