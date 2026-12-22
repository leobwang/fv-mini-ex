# H165 · Abelian sandpile: every stabilization topples the same cells equally often: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics, recursive `spec fn`s that peel off the last entry (M037), `proof fn`s that call
themselves, `by (nonlinear_arith)` (E147). **New here:** a claim about every entry of a trace, flat indices
in both directions, the closed form of a replay, using a lemma about one index for every index, and
comparing two traces by their counts.

A **trace** is the sequence of steps taken, here the cells that toppled, in order. **Replaying** a trace is
doing its steps one after the other (`apply`). A **closed form** is an equation for the result that has no
replay in it. **Least action** is the principle that a legal trace never does more, at any cell, than a trace
that ends stable. `&&&` in a spec fn is "and" written as a list. In the spec, `give(g, n, r, c)` is the grid
`g` after one grain arrives at row `r`, column `c`. In the given part, `count_at(n, tr, r, c)` is the count of
the cell in that place, or 0 off the table, and `inflow(n, tr, k)` adds up `count_at` for the 4 neighbours of
`k`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H165` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in a recursive `proof fn` | the claim for the shorter trace is missing, or the last entry is not dealt with | the recursive call (R1, R3), or the one bad case (R5) |
| assertion failed, on an `assert forall … by` | the block does not prove the claim for an arbitrary index | one more lemma call in the block, at that index (R4, W1) |
| precondition not satisfied, at a lemma call | a `requires` of that lemma is not known there; the note `failed precondition` names it | an `if` around the call, or another lemma first |
| could not prove termination, at a recursive call | the trace may be empty, and then it does not get shorter | `if tr.len() > 0 { … }` around the call |
| warning: using ==> in `assert forall` … | inside the block the left side is not known | write `implies` (R4) |

In the trees Verus writes `v[k]` as `v.index(k)`, `old(x)` for the parameter `x` as passed in, and `tmp%`,
`tmp%%` for values it has not named.

---

## Part 1 · `abelian`

Statement: `tr1` and `tr2` are two legal traces from the same grid `g`, and both end in a stable grid. Then
the two final grids are equal, and every cell occurs equally often in `tr1` and in `tr2`. The four milestones
are the way there: legal traces stay on the table; what one arriving grain does; the closed form of a
replay; least action.

### Every entry of a trace

**R1 · the recursive call, and a line that connects the two sequences** change the **context**. The call gives
the claim for `log.drop_last()`. It is a `forall` about the terms `log.drop_last()[i]`, but the goal is about
`log[i]`, so the verifier does not use it by itself. The `assert` mentions `log.drop_last()[i]` and says that
it equals `log[i]`. The last entry needs nothing: the definition of `fair` speaks about it directly.
Placeholders: the log of a game, where entry 0 is a goal (3 points) and entry 1 is a foul (1 point less);
`fair(x, log)` says that each foul came at a score of at least 1.

| Experiment | Verifier |
|---|---|
| probe `assert(fair(x, log.drop_last()));` | ✓ known |
| probe `assert(known(log.drop_last()));` | ✗ unknown |
| off R1 `r1_every_entry(x, log.drop_last());` | ✗ assertion `assert forall\|i: int\| 0 <= i < log.len() implies` |
| off R1 `assert(log.drop_last()[i] == log[i]);` | ✗ assertion `assert forall\|i: int\| 0 <= i < log.len() implies` |

### Row and column of a flat index

**R2 · `lemma_fundamental_div_mod(k, w)` and `lemma_fundamental_div_mod_converse(z * w + d, w, z, d)`** change
the **context**, one for each direction. The first gives `k == w * (k / w) + k % w`. The second gives
`(z * w + d) / w == z` and `(z * w + d) % w == d`; it needs `0 <= d < w`. Together they answer when two flat
indices are equal: exactly when row and column are. Placeholders: a calendar with `w` days in a week, day `k`,
and weekday `d` of week `z`. In the exercise the given `lemma_split` and `lemma_flat` do these two jobs.

| Experiment | Verifier |
|---|---|
| off R2 `lemma_fundamental_div_mod(k, w);` | ✗ postcondition `z * w + d == k <==> z == k / w && d == k % w` |
| off R2 `lemma_fundamental_div_mod_converse(z * w + d, w, z, d);` | ✗ postcondition `z * w + d == k <==> z == k / w && d == k % w` |
| off R2 `assert(w * (k / w) == (k / w) * w) by (nonlinear_arith);` | ✗ postcondition `z * w + d == k <==> z == k / w && d == k % w` |

### A replay without the order

**R3 · a closed form** changes the **context** for everyone who calls it. It writes the result of a replay with
counts alone, so the order of the entries is gone. Its proof is an induction on the last entry: one step
changes the result and the counts, and both sides of the equation change in the same way. Its use: two logs
with the same counts have the same result. Placeholders: `score(x, log)`, the score after the game when it
started at `x`; `times(log, b)`, how often `b` occurs in `log`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_closed(x, log.drop_last());` | ✗ postcondition `score(x, log) == x + 3 * times(log, 0) - times(log, 1)` |
| probe `assert(score(x, a) == score(x, b));` | ✗ unknown |
| off R3 `r3_closed(x, a);` | ✗ postcondition `score(x, a) == score(x, b)` |
| off R3 `r3_closed(x, b);` | ✗ postcondition `score(x, a) == score(x, b)` |

### One lemma for every index

**R4 · `assert forall|b: int| P(b) by { lemma(b); }`** changes the **context**: inside the block `b` is
arbitrary, and after it `forall|b| P(b)` is known. The verifier does not call a lemma by itself, so a plain
`assert(forall…)` is not enough. With a condition, write `assert forall|b: int| A(b) implies P(b) by { … }`;
then `A(b)` is known in the block. Placeholders: `times_le_len(log, b)`, a lemma about one `b`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|b: int\| times(log, b) <= log.len());` | ✗ unknown |
| off R4 `times_le_len(log, b);` | ✗ assertion `assert forall\|b: int\| times(log, b) <= log.len() by {` |

### One more entry

**R5 · one more entry changes one count.** This is about the **goal**: in an induction that compares the counts
of `a` with those of `b`, the claim is known for `a.drop_last()`. The last entry of `a` raises one count by 1.
So the claim for `a` can fail at that entry only, and only if the two counts were equal before. In the guide
the step is a `requires` that excludes this case; in a proof you have to refute it. Placeholders: any two
logs `a` and `b`.

| Experiment | Verifier |
|---|---|
| off R5 `times(a.drop_last(), a.last()) != times(b, a.last()),` | ✗ postcondition `forall\|k: int\| times(a, k) <= times(b, k)` |
| probe `assert(forall\|k: int\| k != a.last() ==> times(a, k) <= times(b, k));` | ✓ known |
| probe `assert(times(a, a.last()) <= times(b, a.last()) + 1);` | ✓ known |
| probe `assert(times(a, a.last()) <= times(b, a.last()));` | ✗ unknown |

### Worked combinations

**W1 · R4 over several steps:** `raise(s)` is `s` with 1 added to every entry. After two steps every entry has
grown by 2. Take one arbitrary entry `k` and follow it: one call of the one-step lemma per step, each about
the sequence before that step, all at the same `k`.

| Experiment | Verifier |
|---|---|
| off W1 `raise_at(s, k);` | ✗ precondition `raise_at(s1, k);` · ✗ assertion `assert forall\|k: int\| 0 <= k < s.len() implies raise(raise(s))[k] == s[k] + 2 by {` |
| probe `assert(raise(s1)[k] == s1[k] + 1);` | ✗ unknown |
| off W1 `raise_at(s1, k);` | ✗ assertion `assert forall\|k: int\| 0 <= k < s.len() implies raise(raise(s))[k] == s[k] + 2 by {` |

The precondition error in the first row is about the length: the call for the first step also says that `s1`
is as long as `s`.

**W2 · R1 + R5, least action on an assembly line:** a part goes through stations `0, 1, …, m - 1`. A station may
work when it has a part, that is, when it has worked less often than parts have reached it (`feasible`). The
line is `idle` when no station has a part left. Claim: in a feasible log no station works more often than in
a log that leaves the line idle. The last entry of `a` is station `v`, and `p` is the log before it. After `p`,
station `v` had worked less often than parts had reached it. By the recursive call at least as many parts
reach it in `b`, and there it has worked on all of them. So the bad case of R5 cannot happen.

| Experiment | Verifier |
|---|---|
| probe `assert(times(p, v) < supply(w, p, v));` | ✓ known |
| probe `assert(supply(w, p, v) <= supply(w, b, v));` | ✗ unknown |
| off W2 `w2_least_work(w, m, p, b);` | ✗ postcondition `forall\|k: int\| times(a, k) <= times(b, k)` |
| probe `assert(times(p, v) < times(b, v));` | ✓ known |

On the assembly line, "may work" is already a statement about counts. In the exercise "may topple" is about
grains, so there is a translation in between (R3).

**W3 · W2 in both directions:** `<=` both ways is `==`. The lemma asks different things of its two logs, so both
logs must be feasible and both must leave the line idle.

| Experiment | Verifier |
|---|---|
| off W3 `w2_least_work(w, m, a, b);` | ✗ postcondition `forall\|k: int\| times(a, k) == times(b, k)` |
| probe `assert(forall\|k: int\| times(a, k) <= times(b, k));` | ✓ known |
| probe `assert(forall\|k: int\| times(a, k) == times(b, k));` | ✗ unknown |
| off W3 `w2_least_work(w, m, b, a);` | ✗ postcondition `forall\|k: int\| times(a, k) == times(b, k)` |

## Traps

- **Do not compare the two traces step by step.** They can have their topplings in a completely different
  order. Only the counts can be compared, and the grids follow from them (R3).
- **Do not split into corner, edge and middle cells.** `lemma_give` holds for a place off the table too: there
  no cell `k` has that row and column, so nothing changes. `count_at` is 0 there for the same reason.
- **`lemma_flat` needs a place on the table.** Its `requires` is `on(n, r, c)`. Call it under
  `if on(n, r, c) { … }`.
- **Two sets of neighbours.** The grains go to the neighbours of the toppled cell `u`. The equation for cell `k`
  counts the topplings of the neighbours of `k`. The two lemma families in `lemma_closed_form` use different
  rows and columns.
- **`implies`, not `==>`, in `assert forall`.** With `==>` Verus only warns, and then the lemma calls in the
  block fail with "precondition not satisfied", because `0 <= k < n * n` is not known there.
- **`legal` is about the grid before the last toppling.** For `v = a.last()` it says that
  `apply(g, n, a.drop_last())[v] >= 4`, not `apply(g, n, a)[v] >= 4`.
- **Induction on `a` alone.** `b` stays whole in the recursive call. A shorter `b` need not end stable.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim for every entry of a trace | the recursive call on `tr.drop_last()`, then `assert forall\|i: int\| …` | R1 |
| use a fact about `s.drop_last()[i]` for `s[i]` | `assert(s.drop_last()[i] == s[i]);` for `i < s.len() - 1` | R1 |
| connect `k` with `k / w` and `k % w` | `lemma_fundamental_div_mod(k, w);` (here: `lemma_split`) | R2 |
| `/` and `%` of `z * w + d` | `lemma_fundamental_div_mod_converse(z * w + d, w, z, d);` (here: `lemma_flat`) | R2 |
| the result of a replay from the counts | a closed form, by induction on the last entry | R3 |
| a lemma about one index, for every index | `assert forall\|k: int\| A(k) implies B(k) by { lemma(k); }` | R4 |
| compare counts after one more entry | `if` the two counts were equal, refute it | R5 |
| follow one entry through several updates | one lemma call per update, all at the same index | W1 |
| "no more than any finished trace" | induction on the first trace, the second stays whole | W2 |
| equality from `<=` | the same lemma twice, with the traces swapped | W3 |
| two Seqs are equal | `==` in the `ensures`; the verifier compares length and entries | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
