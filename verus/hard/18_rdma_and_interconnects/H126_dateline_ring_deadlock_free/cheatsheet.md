# H126 · Dateline virtual channels break the ring cycle: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `spec fn` and `proof fn` with `requires`/`ensures`, `for` loops
with invariants, loop isolation (restate a `requires` in the invariant), `u32`/`u8`, `Vec` and its
view `v@`, structs, `Seq::new`, `forall`, and lemma calls in `proof { }` blocks. **Seen before,
repeated here** so the sheet stands alone: the `vstd::arithmetic::div_mod` lemmas for a variable
modulus (M036), `choose` on a known `exists` (H003, H004), a push loop whose "every entry pushed so
far is right" invariant proves an equation with a spec sequence (M037, M217), and a recursive
`proof fn` with `decreases`. **New here:** proving an `exists` with three bound variables by
mentioning its trigger term at a witness, a `choose` that names three values at once, induction
along a sequence with `drop_first`, an `exists` over a whole `Seq` proved with a `seq!` literal,
and inventing a ranking function (the Dally–Seitz argument).

**The model.** The topic's frame is InfiniBand (IB) Architecture Vol 1, RC (reliable connected)
transport only; this problem is the switch fabric under it. A *switch* forwards packets; here n
switches, called nodes `0 .. n - 1`, form a unidirectional *ring*: node `i` sends only to node
`(i + 1) % n`. A *virtual channel* (VC) is a separate buffer on a link: two VCs share one wire, but
a packet waiting for buffer space on VC 1 never blocks one on VC 0. IBA calls its VCs *virtual
lanes* (VLs) and picks one per hop with an SL-to-VL table; the model has 2 VCs and fixes the rule.
A *channel* `Chan { node: i, vc }` is VC `vc` of the link out of node `i`. A packet from `s` to `d`
moves forward `dist(n, s, d) = (d + n - s) % n` hops, and hop `k` uses the link out of node
`(s + k) % n`. The *dateline* is one chosen link, here `n - 1 -> 0`: a packet uses VC 0 up to and
including the dateline link and VC 1 after it, that is once `s + k >= n`. A packet holds its
current channel while it waits for the next one. The *channel dependency graph* (CDG) has an edge
`c1 -> c2` when some route uses `c2` right after `c1`. A cycle in the CDG allows a *deadlock*:
every packet on the cycle waits for a buffer that the next one holds, forever. Dally and Seitz
(1987) showed that a routing function is deadlock-free when its CDG is acyclic, and that a
numbering of the channels that every CDG edge increases proves it acyclic. The cycle that the
dateline breaks: with one VC, the 4 routes `0 -> 2`, `1 -> 3`, `2 -> 0`, `3 -> 1` make links
`0 -> 1 -> 2 -> 3 -> 0` wait on each other in a circle (`one_vc_ring4_cycle`). Links are reliable
and nothing crashes. The properties are safety only: no packet is ever stuck in a cycle of
dependencies, not "every packet arrives" (liveness). Node numbers are `u32`, so `n < 2^32`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H126` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

**The guide's objects** are not the exercise's (no ring, links, VCs or routes):

- `stairs(a, len)`: the squares of `a, a + 1, …, a + len - 1`, a `Seq<int>` of length `len`.
- `follows(x, y)`: on some staircase that starts at `a >= 0`, `y` comes right after `x`. It is
  `exists|a, len, j| …` with trigger `stairs(a, len)[j]`, the same shape as `cdg_edge`.
- `sq_grows(u)`: a lemma, for `u >= 0`, `u * u < (u + 1) * (u + 1)`.
- `Mark { at, turned }` and `countdown(m, a, len)`: a dial of `m` marks read counting down from
  mark `a`, the shape of `route`'s loop (W2).

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call or `assert` that supplies the missing fact |
| postcondition not satisfied under an `exists` | no known fact mentions the `exists`'s trigger term at a witness that works | assert facts about the trigger term at your witness (R3, R6) |
| invariant not satisfied before loop | the invariant is false at the start, or not known to be true there | a lemma call before the loop (here `lemma_wrap`) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `k + 1` | a lemma call in the body, or a missing invariant |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | reorder the operations so that each one stays in range |
| precondition not satisfied (at a lemma call, pointing to its `requires`) | the caller does not know that `requires` there | restate a fact in the loop invariant, or guard the call with an `if` (R5) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| note: while loop: not all errors may have been reported | Verus stopped listing failures for that loop. Harmless: fix the listed ones and rerun | |
| note: recommendation not met | information beside a real error (a spec index such as `r[j]` not known to be in range). Harmless | fix the real error |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`/`exists`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, a
by-value parameter `x` as `old(x)`, and an argument it has already computed as `tmp%`.

---

## Part 1 · `route`

Statement: for `2 <= n`, `s < n`, `d < n` (all `u32`), return a `Vec<Chan>` whose view is
`spec_route(n, s, d)`, exactly: its length is `dist(n, s, d)` and entry `k` is `hop(n, s, k)`.
The arithmetic must not overflow `u32`. The `%` in the spec has to be linked to an exec counter
that wraps from `n - 1` to `0`, and that link is `lemma_wrap` (a MILESTONE, also used in Part 2).

### Remainders by a variable

With a literal modulus (`x % 8`) the verifier knows everything about `%`. With a variable `n` it
knows only `0 <= x % n < n`: even `x < n ==> x % n == x` is unknown (measured: an empty-body lemma
`0 <= x < n ==> x % n == x` gives "postcondition not satisfied", and so does
`n <= x < 2n ==> x % n == x - n`). Two lemmas from `vstd::arithmetic::div_mod` cover one lap.

**R1 · `lemma_small_mod(x, m)`** changes the **context**: from `0 <= x < m` it gives `x % m == x`.
Its parameters are `nat`, so cast: `lemma_small_mod(x as nat, m as nat)`. Placeholders: `x m: int`
with `0 <= x < m`.

| Experiment | Verifier |
|---|---|
| off R1 `lemma_small_mod(x as nat, m as nat);` | ✗ postcondition `x % m == x,` |

**R2 · `lemma_mod_add_multiples_vanish(b, m)`** changes the **context**: for `m > 0` it gives
`(m + b) % m == b % m`. Adding one `m` does not change the remainder. The verifier matches it to
`(b + m) % m` as well. Placeholders: `b m: int` with `0 < m`.

| Experiment | Verifier |
|---|---|
| off R2 `lemma_mod_add_multiples_vanish(b, m);` | ✗ postcondition `(b + m) % m == b % m,` |

**W1 · R1 + R2:** two laps off. For `2m <= x < 3m`, `x % m == x - 2m`: R2 at `x - m` turns
`x % m` into `(x - m) % m`, R2 at `x - 2m` turns that into `(x - 2m) % m`, and R1 at `x - 2m`
finishes. `lemma_wrap` is the same with one lap, split on which side of `n` the number `x` lies.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mod_add_multiples_vanish(x - m, m);` | ✗ postcondition `x % m == x - 2 * m,` |
| off W1 `lemma_mod_add_multiples_vanish(x - 2 * m, m);` | ✗ postcondition `x % m == x - 2 * m,` |
| off W1 `lemma_small_mod((x - 2 * m) as nat, m as nat);` | ✗ postcondition `x % m == x - 2 * m,` |

### The loop

**W2 · a wrapping counter and a flag, building a spec sequence.** A dial of `m` marks is read
counting down from mark `a`: entry `j` is `Mark { at, turned }`, with `at` the mark `a - j`, or
`a + m - j` once the reading has passed mark 0, and `turned` true from then on. The loop keeps
`cur` (the current mark) and `turned`, each tied to `j` by an invariant, plus "every entry pushed
so far is right". The `ensures v@ == countdown(…)` then follows entry by entry, with no `=~=`
step. `len <= m` is restated, because the loop forgets the `requires`, and without it `cur == 0`
in the second half could not be ruled out. Placeholders: `m a len: u32`, `cur: u32`,
`turned: bool`, `v: Vec<Mark>`.

| Experiment | Verifier |
|---|---|
| off W2 `cur == if j <= a { a - j } else { a + m - j },` | ✗ invariant maintained `turned == (j > a),` · ✗ invariant maintained `forall\|i: int\| 0 <= i < j ==> v[i] == countdown(m as int, a as int, len as int)[i],` |
| off W2 `forall\|i: int\| 0 <= i < j ==> v[i] == countdown(m as int, a as int, len as int)[i],` | ✗ postcondition `v@ == countdown(m as int, a as int, len as int),` |

Without `cur`'s invariant, the pushed entry is not known to be right, and neither is the flag
after the wrap. In `route`, the counter
counts up and its invariant is `cur == (s + k) % (n as int)`, so the body needs `lemma_wrap` at
`s + k` (what `cur` is) and at `s + k + 1` (what it must become).

## Part 2 · `cdg_acyclic` and the milestones

Statement: for `2 <= n <= 0xFFFF_FFFF` and a sequence `p` of at least 2 channels in which every
step `p[j] -> p[j + 1]` is a CDG edge, `p[0] != p.last()`. Any cycle in the CDG would be such a
`p`, so the CDG has no cycle. The plan is Dally and Seitz's: a number `rank(n, c)` for every
channel that every CDG edge increases. The milestones, bottom-up: `lemma_wrap` (Part 1),
`lemma_hop` (hop `k` without `%`), `rank` (you invent it), `lemma_edge_increases`,
`lemma_path_increases`. `lemma_hop` needs only one `lemma_wrap` call, at `s + k`: `k < dist(n, s, d)`
and `dist(n, s, d) < n` (a remainder is below its modulus, which the verifier does know), so
`s + k < 2n`.

### Using an `exists`

**R4 · `let (a, len, j) = choose|a: int, len: int, j: int| P(a, len, j);`** changes the
**context**. When `exists|a, len, j| P(a, len, j)` is known (here it is the body of `follows`, from
`requires`), `choose` names one witness, three values at once, and `P` holds for them. Copy the
body of the `exists` with its trigger. The names are then ordinary values that you can pass to a
lemma: here `sq_grows(a + j)` compares the two squares, which the solver cannot do alone (it does not
multiply variables). In the exercise, `cdg_edge`'s witness is the route (`s`, `d`) and the hop `k`
behind the edge, and the lemma is `lemma_hop` at `k` and at `k + 1`. Placeholders: `x y: int` with
`follows(x, y)`.

| Experiment | Verifier |
|---|---|
| probe `assert(x < y);` | ✗ unknown |
| off R4 `sq_grows(a + j);` | ✗ postcondition `x < y,` |

The probe sits right after the `choose`: naming the witness alone does not give `x < y`.

### Induction along a sequence

**R5 · a recursive `proof fn` on `p.drop_first()`** changes the **context**: the recursive call
adds its `ensures` for the tail (`p` without its first entry) to the context, and
`decreases p.len()` makes it well founded. The call's `requires` are goals at the call: the tail
must still have at least 2 entries, hence `if p.len() > 2`. The tail's link facts are `p`'s own,
shifted by one, and the verifier sees that by itself. Placeholders: `p: Seq<int>` with every
`p[j] < p[j + 1]`.

| Experiment | Verifier |
|---|---|
| probe `r5_induct(p.drop_first());` | ✗ precondition `p.len() >= 2,` · ✘ `tmp%.len() >= 2` |
| off R5 `r5_induct(p.drop_first());` | ✗ postcondition `p[0] < p.last(),` |

The probe is the call without its `if`, placed before it: for a `p` of length 2 the tail has
length 1.

**W3 · R4 + R5:** along a chain of `follows`, the first number is smaller than the last: R4's lemma
for the first link, R5's recursive call for the rest. Then `p[0] != p.last()` in one call.

| Experiment | Verifier |
|---|---|
| off W3 `r4_choose(p[0], p[1]);` | ✗ postcondition `p[0] < p.last(),` |
| off W3 `w3_grows(p.drop_first());` | ✗ postcondition `p[0] < p.last(),` |
| off W3 `w3_grows(p);` | ✗ postcondition `p[0] != p.last(),` |

In the exercise the numbers compared are ranks: `rank(n, p[0]) < rank(n, p.last())`. Equal
channels have equal ranks, so `cdg_acyclic` follows. Finding `rank` is the part no entry gives
you: `lemma_hop` shows that a CDG edge either keeps its VC and moves one node on, or crosses the
dateline from node `n - 1` on VC 0 to node 0 on VC 1. The node alone fails at the crossing
(measured: `rank` as `c.node as int` gives "postcondition not satisfied" on
`lemma_edge_increases`, and so does `0`).

## Part 3 · `one_vc_ring4_cycle`

Statement: with one VC, on 4 nodes, some sequence of links `p` of length at least 2 starts and
ends at the same link, with every step `p[j] -> p[j + 1]` a `link_edge`. The routes are the same
`spec_route`; `link_edge` compares only `.node`, which is what dropping the VC means. This is one
instance, not the general fact: for every `n >= 3` the routes `i -> (i + 2) % n` give the cycle
`0 -> 1 -> … -> n - 1 -> 0`, but the problem proves only `n = 4`, with a literal witness.

### Proving an `exists`

**R3 · a goal `exists|a, len, j| P(a, len, j)`** is proved only when a known fact mentions a term
that matches its trigger, here `stairs(a0, len0)[j0]`, at a witness for which `P` holds. The
verifier never searches for witnesses. One assert about the trigger terms at your witness supplies
them. In the exercise the trigger of `link_edge` is `spec_route(n, s, d)[k]`: assert the nodes of
hops 0 and 1 of the route you pick. Placeholders: the guide's `stairs`/`follows`, witness
`a = 3, len = 2, j = 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(follows(9, 16));` | ✗ unknown |
| off R3 `assert(stairs(3, 2)[0] == 9 && stairs(3, 2)[1] == 16);` | ✗ postcondition `follows(9, 16),` |

**R6 · an `exists|p: Seq<int>|` with trigger `p.last()`** is proved with a literal witness:
`let p = seq![…];`, the facts its body needs (here two `follows`, each by R3), and an assert that
mentions `p.last()`. The length and the entries of a `seq!` literal are known, and the `forall`
over its steps follows from the facts about each step. Placeholders: the witness
`seq![9int, 16, 25]`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(stairs(4, 2)[0] == 16 && stairs(4, 2)[1] == 25);` | ✗ postcondition `exists\|p: Seq<int>\|` |
| off R6 `assert(p.last() == 25);` | ✗ postcondition `exists\|p: Seq<int>\|` |

In the exercise the witness is `seq![0int, 1, 2, 3, 0]`, its four steps come from the routes
`0 -> 2`, `1 -> 3`, `2 -> 0`, `3 -> 1` (hop 0 and hop 1 of each), and the closing assert can be
`assert(p[0] == p.last());`.

## Traps

- **`(d + n - s) % n` overflows `u32`** even though the result is below `n`: `d + n` comes
  first, and it can pass `2^32 - 1`. Dropping the `% n` is wrong as well as overflowing: for
  `d >= s`, `d + n - s` lies in `[n, 2n)`, so the length invariant also fails before the loop.
  Compute `d - s` when `d >= s`, else `n - s + d` (both stay below `n`).
- **`%` by a variable is almost unknown** (R1, R2): only `0 <= x % n < n` is free. That bound is
  what makes `k < dist(n, s, d) < n` automatic in `lemma_hop`.
- **The loop forgets the `requires`.** Without `s < n` in the invariant, the `lemma_wrap` calls in
  the body fail their precondition `0 <= x < 2 * n`.
- **`cur`'s invariant needs two remainders per pass**: `(s + k) % n` (what `cur` is) and
  `(s + k + 1) % n` (what it becomes). With only the second call, the `vc` invariant fails too.
- **`choose` promises only what its condition says.** Copy `cdg_edge`'s body exactly, with its
  `#![trigger …]`, or the names carry no facts.
- **The recursive call needs its `if`**: a tail of length 1 does not meet `p.len() >= 2`.
- **An `exists` is never proved by search** (R3, R6). For `link_edge`, mention
  `spec_route(4, a, b)[0]` and `[1]`; for the outer `exists`, mention `p.last()`.
- **`n <= 0xFFFF_FFFF` in the theorems** keeps the spec's `as u32` casts exact: a node number fits
  in `u32`, so `c.node as int` is the node.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x % m == x` for `0 <= x < m`, `m` a variable | `lemma_small_mod(x as nat, m as nat);` | R1 |
| take one `m` off: `(m + b) % m == b % m` | `lemma_mod_add_multiples_vanish(b, m);` | R2 |
| `x % n` for `0 <= x < 2n` | below `n`: R1 at `x`; else R2 at `x - n`, then R1 at `x - n` | W1 |
| a length `(d + n - s) % n` in `u32` | `if d >= s { d - s } else { n - s + d }` | |
| a counter that wraps at `n` | `if cur == n - 1 { cur = 0; vc = 1; } else { cur = cur + 1; }` | W2 |
| its invariant | `cur == (s + k) % (n as int)`, with `lemma_wrap` at `s + k` and `s + k + 1` in the body | W2 |
| `r@ == Seq::new(…)` after a push loop | `invariant r.len() == k, forall\|j: int\| 0 <= j < k ==> r[j] == spec[j]` | W2 |
| prove `exists\|a, b, c\| P` | `assert(<facts about the trigger term at a0, b0, c0>);` | R3 |
| use a known `exists\|a, b, c\| P` | `let (a, b, c) = choose\|a: int, b: int, c: int\| P;` then a lemma on them | R4 |
| a fact about a whole sequence | recursive proof fn: `if p.len() > 2 { f(p.drop_first()); }`, `decreases p.len()` | R5 |
| prove `exists\|p: Seq<int>\| …` (trigger `p.last()`) | `let p = seq![…];` facts per step, then `assert(p[0] == p.last());` | R6 |
| no cycle in a dependency graph | a rank that every edge increases, then induction along the chain | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
