# M228 · XY routing on a 4x4 mesh: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, loop isolation (restate a `requires` in the invariant), `u8`, `Vec` and its view
`v@`, `spec fn`, `match` on an enum. **Seen before, repeated here** so the sheet stands alone:
`Vec::push` of a struct literal (M223 R1), the invariant "the last piece ends at the cursor" that
carries contiguity (M223 R4). **New here:** a cursor that walks toward its target from either
side (the two-sided invariant), the first entry pinned through the length invariant, a property
over all pairs `i < j` kept by a bound "everything so far is below the next one", and a second
loop that must restate what held when the first loop ended.

**The model.** An InfiniBand (IB) fabric is a set of switches joined by links; IB Architecture
Vol 1 leaves the choice of paths to the **subnet manager** (SM), and OpenSM, the usual SM,
writes each switch's forwarding table from a routing engine. Its **DOR** (dimension-order
routing) engine is for switches cabled as a mesh: among the shortest paths it takes the one that
finishes one dimension before starting the next. The data traffic on top (RC, reliable
connected transport, with its packets and acknowledgements) plays no part here. On a 2D **mesh**
a node is a switch at `(x, y)`, here with `x, y < 4`. A **channel** is a one-way link out of a
node toward **E** (`x + 1`), **W** (`x - 1`), **N** (`y + 1`) or **S** (`y - 1`), the frozen
`Chan { x, y, dir }`. It ends at `(end_x(c), end_y(c))`, and `link(c)` says both its ends are on
the mesh. **XY routing** sends a packet first along X to the target's column, then along Y. IB
flow control is **credit-based**: a packet moves onto a channel only when the switch at its far
end has buffer space. So a packet that holds channel `c1` and waits for `c2` makes `c2` a
**dependency** of `c1`, and a cycle of channels whose buffers are full and wait on each other
never moves again: a **deadlock**. Dally and Seitz (1987) showed that routing cannot deadlock
when the graph of these dependencies has no cycle, and that a numbering of the channels that
strictly increases along every route proves it. The frozen `rank` is that numbering for XY
routes: E at `x` is `x`, W at `x` is `3 - x`, N at `y` is `10 + y`, S at `y` is `13 - y`. X ranks
are at most 3 and Y ranks at least 10, so the turn from X to Y also climbs. Proving that rank
increases is the medium version; finding a rank yourself is the hard ring problem later in this
topic.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M228` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body | the invariants plus the guard, then one pass of the body, do not give that invariant again: a fact about the cursor or the last entry is missing | the two-sided invariant (R1), the last-entry invariant (R3), the next-one bound (R4), or a restated exit fact (R5) |
| invariant not satisfied before loop | the invariant is not known when the loop starts; on the second loop it usually means the first loop did not carry that fact out | add the matching invariant to the first loop (R2, W2) |
| postcondition not satisfied, `failed this postcondition` under one `ensures` clause | after the loops, the invariants do not give that clause | the invariant that covers that clause |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | an invariant that bounds the value (R1) |
| `if` and `else` have incompatible types (expected `u8`, found `int`) | a spec `if` whose `then` branch is a bare `u8` and whose `else` branch is an `int` subtraction | write the `then` branch `as int` (R4) |
| loop must have a decreases clause | every exec `while` needs a measure | `decreases dist(x as int, tx as int)` |
| note: while loop: not all errors may have been reported | Verus stopped listing failures for that loop | harmless: fix the listed ones and rerun |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and a
by-value parameter `t` as `old(t)`.

---

## Part 1 · `route`

Statement: given the source `(sx, sy)` and the target `(tx, ty)`, all below 4, return the
channels of the XY route. Every channel is a mesh link; the first leaves the source; each one
starts where the previous one ends; the last ends at the target; there are
`dist(sx, tx) + dist(sy, ty)` of them, with `dist(a, b) = |a - b|`, so none when the source is
the target; no X hop (`axis` 0) comes after a Y hop (`axis` 1); and `rank` strictly increases
over every pair `i < j`. The length, start, end and contiguity clauses already force a shortest
path; the axis clause makes it the XY one, so the output is fully determined. The axis clause
needs no invariant of its own: it follows from the rank clause, because X ranks are at most 3
and Y ranks at least 10.

### A cursor that moves either way

**R1 · the two-sided invariant `s <= p <= t || t <= p <= s`** changes the **context**: it says
the cursor `p` lies between its start `s` and its target `t`, whichever is larger. A step toward
`t` then moves `p` one further from `s`, so a count tied to `p` by `gap(s, p)` grows by exactly
one, and it stays bounded. The one-sided `s <= p` is false on a downward walk, as the probe
shows. In the exercise the cursor is `x` (then `y`), and the route goes E or W (N or S).
Placeholders: the guide's floors `s t p: u8` and `gap(lo, hi)` = the floors between `lo` and
`hi`.

| Experiment | Verifier |
|---|---|
| off R1 `s <= p <= t \|\| t <= p <= s,` | ✗ overflow `n = n + 1;` · ✗ invariant maintained `n == gap(s as int, p as int),` · ✘ `n + 1 < 256` |
| probe `assert(s <= p);` | ✗ unknown |

### The first entry

**R2 · `v.len() > 0 ==> v[0].from == s`** is an invariant of its own. It changes the **goal
list**: the push into an empty `v` must put `s` first. What `p` is at that moment comes from the
length invariant: `v.len() == 0` gives `gap(s, p) == 0`, so `p == s`. No separate "empty case"
invariant is needed. Placeholders: the guide's `struct Ride { tower, from, way }`.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() > 0 ==> v[0].from == s,` | ✗ postcondition `v.len() > 0 ==> v[0].from == s,` |
| probe `assert(v.len() == 0 ==> p == s);` | ✓ known |

In the exercise the X loop's first-hop invariant is checked only when the Y loop starts: without
it the X loop still verifies, and the Y loop's copy fails "before loop".

### Contiguity

**R3 · "the last entry ends at the cursor"**, `v.len() > 0 ==> stop(v[v.len() - 1]) == p`,
changes the **context**: it carries contiguity. The pairwise clause
`forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].from == stop(v[k])` speaks only of pairs
already in `v`. The new entry starts at `p`, so the new pair (last, new) joins up only if the
verifier knows where the last one stopped. Placeholders: `stop(c)`, the floor a ride stops at.

| Experiment | Verifier |
|---|---|
| off R3 `v.len() > 0 ==> stop(v[v.len() - 1]) == p,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < v.len() - 1 ==> v[k + 1].from == stop(v[k]),` |

In the exercise the last hop ends at two coordinates: `(x, sy)` in the X loop and `(tx, y)` in
the Y loop.

### A rank that increases over all pairs

**R4 · the bound "everything so far is below the next one"**,
`forall|k: int| 0 <= k < v.len() ==> f(v[k]) < N`, where `N` is `f` of the entry the loop pushes
next, written from the cursor. It changes the **context** at the push. The invariant over all
pairs, `forall|i: int, j: int| 0 <= i < j < v.len() ==> f(v[i]) < f(v[j])`, gains the new pairs
`(k, new)` for every old `k`, and each one is an instance of the bound. The bound survives
because the new entry's `f` is the old `N`, below the next `N`. Neither the last entry's
direction nor its position is needed. Work out `N` from the definition of `f`: for an Up ride
from `p` the ticket is `p`, and for a Down ride it is `9 - p`. Write the `then` branch `as int`,
because the `else` branch is an `int` subtraction. Placeholders: `ticket(c)`, a ride's ticket.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p as int } else { 9 - p }),` | ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),` |
| probe `forall\|k: int\| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p } else { 9 - p }),` | ✗ unknown |

The probe is rejected before verification: "`if` and `else` have incompatible types", expected
`u8`, found `int`.

### Two loops in a row

**R5 · restating the first loop's exit fact** changes the **context** inside the second loop.
After `while p != t` the verifier knows `p == t`, but a second loop forgets it, exactly as a loop
forgets the `requires` (loop isolation). The invariant `p == t` holds on entry, and the second
loop never changes `p`. In the exercise the Y loop pushes hops at column `x`, and the
postconditions need that column to be `tx`. Placeholders: `w: Vec<u8>`, a counter `i`.

| Experiment | Verifier |
|---|---|
| off R5 `p == t,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < w.len() ==> w[k] == t,` |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** one lift trip in tower 0 from floor `s` to floor `t`, one ride per
floor. The rides number `gap(s, t)`, stay on floors 0..9, start at `s`, join up, end at `t`,
and their tickets strictly increase.

| Experiment | Verifier |
|---|---|
| off W1 `s <= p <= t \|\| t <= p <= s,` | ✗ invariant maintained `v.len() == gap(s as int, p as int),` · ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),` |
| off W1 `v.len() > 0 ==> stop(v[v.len() - 1]) == p,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < v.len() - 1 ==> v[k + 1].from == stop(v[k]),` · ✗ postcondition `v.len() > 0 ==> stop(v[v.len() - 1]) == t,` · ✘ `stop(v.view().index(spec_vec_len(v) - 1)) == old(t)` |
| off W1 `forall\|k: int\| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p as int } else { 9 - p }),` | ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),` |

Without the two-sided invariant the tickets fail too: the bound picks Up or Down from `s < t`,
and only the two-sided invariant says that the ride actually pushed goes that way.

**W2 · R4 across a turn:** a trip in two legs, tower 0 from `s` to `t`, then tower 1 from `a`
to `b`. The second loop restates the first loop's facts, with the length grown by `gap(a, q)`,
and has its own next-ticket bound. That bound already holds at the turn, because the first
loop's bound says every tower-0 ticket is at most 9, below every tower-1 ticket (20 to 29).

| Experiment | Verifier |
|---|---|
| off W2 `forall\|k: int\| 0 <= k < v.len() ==> ticket(v[k]) < (if s < t { p as int } else { 9 - p }),` | ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),` · ✗ invariant on entry `forall\|k: int\| 0 <= k < v.len() ==> ticket(v[k]) < (if a < b { 20 + q } else { 29 - q }),` |
| probe `assert(forall\|k: int\| 0 <= k < v.len() ==> ticket(v[k]) <= 9);` | ✓ known |
| off W2 `v.len() == gap(s as int, t as int) + gap(a as int, q as int),` | ✗ postcondition `v.len() == gap(s as int, t as int) + gap(a as int, b as int),` · ✘ `spec_vec_len(v) == gap(old(s), old(t)) + gap(old(a), old(b))` |
| off W2 `forall\|k: int\| 0 <= k < v.len() ==> ticket(v[k]) < (if a < b { 20 + q } else { 29 - q }),` | ✗ invariant maintained `forall\|i: int, j: int\| 0 <= i < j < v.len() ==> ticket(v[i]) < ticket(v[j]),` |

Without the first loop's bound, the second loop's bound fails "on entry": nothing else says that
the first leg's tickets are small. The exercise has the same effect at its turn, because the X
loop's bound is also what says every hop so far is an X hop.

The exercise is W1 for the X loop, W2's turn for the Y loop, plus R5's restated `x == tx` and the
path-shape invariants (first hop, last hop, contiguity, link) carried into the Y loop. The two
next-rank formulas are yours to work out from `rank`.

## Traps

- **The one-sided `sx <= x` is false on a westward route.** Keep
  `sx <= x <= tx || tx <= x <= sx` (R1); without it the length and the rank invariants are not
  kept.
- **Increasing over all pairs needs a bound on the next entry**, not only a fact about the last
  one. Keep "every hop so far ranks below the hop pushed next" (R4); its formula depends on
  whether the route goes E or W (N or S).
- **The bound is an `int` expression.** `(if sx < tx { x } else { 3 - x })` does not type-check;
  write `x as int` in the `then` branch.
- **The Y loop forgets the X loop's exit fact `x == tx`** (R5), along with every X-loop
  invariant. Restate the path-shape and rank invariants with the length grown by
  `dist(sy, y)`.
- **The first-hop invariant must already be in the X loop.** Without it the X loop verifies, and
  the failure shows up "before loop" on the Y loop's copy (R2).
- **The axis clause is free.** It follows from the rank clause, since X ranks are at most 3 and
  Y ranks at least 10. No invariant is needed for it.
- **`x + 1` and `x - 1` cannot overflow.** The branch condition `x < tx` or `x > tx`, with
  `tx < 4`, keeps both in `u8`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a cursor walking from `s` toward `t`, either way | `invariant s <= p <= t \|\| t <= p <= s`, `decreases gap(p as int, t as int)` | R1 |
| one entry per step so far | `invariant v.len() == gap(s as int, p as int)` | R1 |
| the first entry | `invariant v.len() > 0 ==> v[0].from == s` (the empty case comes from the length) | R2 |
| entries joined end to end | `invariant v.len() > 0 ==> stop(v[v.len() - 1]) == p` plus the pairwise `forall` | R3 |
| `f` increases over all pairs `i < j` | `invariant forall\|k: int\| 0 <= k < v.len() ==> f(v[k]) < N`, with `N` = `f` of the next entry | R4 |
| a spec `if` mixing `u8` and `int` | `(if c { p as int } else { 9 - p })` | R4 |
| a second loop after a first | restate the first loop's exit fact and every fact the second loop needs | R5, W2 |
| the bound at the turn | already true: the first loop's bound keeps its values below the second loop's | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
