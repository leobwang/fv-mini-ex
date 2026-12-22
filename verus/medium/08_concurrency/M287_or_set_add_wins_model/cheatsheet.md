# M287 · OR-set: a concurrent add wins: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, structs, enums and `match`,
`forall`/`exists`, `Seq` (`s.len()`, `s[i]`, `s.update(i, x)`), `Set` (`contains`, `insert`), a proof fn
that calls itself with a `decreases`. `matches` and `..r` are explained just below. **New here:**
induction over the states of a run, also from the middle of it, a rule per step hidden in a `forall`, a
freshness invariant, a witness for `exists` that is a pair.

**Notation in the spec:**

- `v matches Pat { i, x } ==> P`: if `v` has the shape `Pat { i, x }`, then `P` holds, where `i` and `x` are
  the fields of `v`. For any other shape it says nothing. More in
  [E062](../../../easy/E062_result_and_errors/cheatsheet.md). `A ==> B ==> C` means `A && B ==> C`. So read
  `never_observed` as: for every step `k` strictly between `a` and `n`, if `steps[k]` is a `Remove` at some
  replica `i` of some element `x`, and `x` is the element of `e`, then replica `i` does not have `e` in
  state `tr[k]`, just before the remove.
- `Rep { adds: A, ..r }` is a copy of the struct `r` with `adds` replaced by `A`: `rems` is taken from `r`.
  In the same way `State { rep: R, ..s }` keeps the `clock` of `s`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M287` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | name the step (R2), add the induction hypothesis (R1, R5) or the invariant (R4) |
| precondition not satisfied, at a call of a proof fn | a `requires` clause of that proof fn is not known at the call | first make the call that gives this fact (R1), or put the call under the right `if` (R5) |
| could not prove termination | a recursive call does not make the `decreases` value smaller, or could make it negative | call for `k - 1`, under `if k > 0` (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts: they tell apart mistakes that give the same message |
| note: recommendation not met | an index in spec code is not known to be in range | information beside a real error: fix the error |

In the trees Verus writes `s[k]` as `s.index(k)`, `st.contains(e)` for a `Set` as
`st.to_iset().contains(e)`, and `old(n)` for a parameter `n`. Names like `tmp%` are the arguments of a
call.

---

The guide's objects are a cloakroom. A `Room` has two racks and a `ticket` counter. A coat is a pair
`(owner, ticket)`. A `Move` hangs a coat, fetches all coats of one owner from one rack, or shuts a rack.
`day(cs, ms)` says that `cs` are the rooms in order and that `ms[k]` leads from `cs[k]` to `cs[k + 1]`.
`good(c)` says that every coat's ticket is below the counter.

## Part 1 · `inv_at`

Statement: in a valid run `tr, steps`, every state `tr[k]` satisfies `inv`: there are 3 replicas, and
every tag in any `adds` or `rems` has a number below `clock`.

**R1 · induction over a run** changes the **context** in two steps. The recursive call for `k - 1` is
the induction hypothesis: the claim for the state before. The one-step lemma then carries the claim over
move `k - 1`. State 0 has no state before it, so both calls sit under `if k > 0`. Placeholders:
`cs: Seq<Room>`, `ms: Seq<Move>`, `k: int`, the claim `good`, its one-step lemma `good_kept`.

| Experiment | Verifier |
|---|---|
| probe `r1_good_at(cs, ms, k - 1);` | ✗ termination `r1_good_at(cs, ms, k - 1);` · ✗ precondition `0 <= k < cs.len(),` |
| probe `assert(good(cs[k - 1]));` | ✗ unknown |
| off R1 `r1_good_at(cs, ms, k - 1);` | ✗ precondition `good(c),` · ✘ `w.1 < tmp%.ticket` |
| off R1 `good_kept(cs[k - 1], cs[k], ms[k - 1]);` | ✗ postcondition `good(cs[k]),` · ✘ `w.1 < old(cs).index(old(k)).ticket` |

The first probe is the recursive call outside the `if`: at `k == 0` it asks for state `-1`.

## Part 2 · `alive_at`

Statement: `steps[a]` is `Add { i, x }`, so it makes the entry `e = (x, (i, tr[a].clock))`. No remove of
`x` between `a` and `n` runs at a replica that has `e`. Then in `tr[n]` replica `i` has `e`, and no
replica has a tombstone for `e`.

**R2 · naming a step: `assert(moves(cs[k - 1], cs[k], ms[k - 1]));`** changes the **context**. A run says
"every step is legal" as a `forall` with the trigger `ms[k]`: the verifier uses it only for a move that
some line mentions. The assert mentions `ms[k - 1]`, and afterwards that one move is known. In R1 the
call of `good_kept` did the same. Placeholders: `cs`, `ms` as in R1, `0 < k < cs.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(cs[k].racks.len() == 2);` | ✗ unknown |
| off R2 `assert(moves(cs[k - 1], cs[k], ms[k - 1]));` | ✗ postcondition `cs[k].ticket <= cs[k - 1].ticket + 1,` |

**R3 · a known step `d == Room { racks: c.racks.update(r, k1), ..c }`** changes the **context**: everything
about `d` follows with no text from you. The other rack is unchanged, `..k` keeps the other fields of a
rack, and membership in a `filter`, `difference` or `union` of sets is computed. So a proof about one
step needs no case split over the kinds of step. Placeholders: rooms `c d`, `r < 2`, an owner `who`, a
coat `w`, a set of coats `s`; the step is `Fetch { r, who }`.

| Experiment | Verifier |
|---|---|
| probe `assert(d.racks[1 - r] == c.racks[1 - r]);` | ✓ known |
| probe `assert(d.racks[r as int].open == c.racks[r as int].open);` | ✓ known |
| probe `assert(owned(c.racks[0], who).contains(w) == (c.racks[0].coats.contains(w) && w.0 == who));` | ✓ known |
| probe `assert(d.racks[r as int].coats.contains(w) == (c.racks[r as int].coats.contains(w) && w.0 != who));` | ✓ known |
| probe `assert(s.union(d.racks[0].coats).contains(w) == (s.contains(w) \|\| d.racks[0].coats.contains(w)));` | ✓ known |
| probe `assert(d.racks[1 - r].coats.contains(w) ==> w.0 != who);` | ✗ unknown |

The last probe is false: a fetch at rack `r` does nothing to the owner's coats on the other rack.

**R4 · a freshness invariant** changes the **context**. "This ticket is new" is not part of the
description of a move. It follows from the invariant at that state: every ticket in use is below the
counter, so no coat has the counter's value as its ticket. Placeholders: a state number `k`, a rack `q`,
an owner `who`; the invariant `good`, which R1 proved for every state.

| Experiment | Verifier |
|---|---|
| probe `assert(!cs[k].racks[q].coats.contains((who, cs[k].ticket)));` | ✗ unknown |
| off R4 `r1_good_at(cs, ms, k);` | ✗ postcondition `!cs[k].racks[q].coats.contains((who, cs[k].ticket)),` |

**R5 · an induction that starts in the middle of a run** changes the **context**. Something happens at
move `a`, and the claim is about every later state `n`. The base case is `n == a + 1`, the state right
after move `a`: it is proved from the move itself. For a larger `n` the recursive call gives the claim
for `n - 1`. Placeholders: `0 <= a < n < cs.len()`; move `a` shuts rack `r`, and the claim is that it
stays shut.

| Experiment | Verifier |
|---|---|
| off R5 `assert(moves(cs[n - 1], cs[n], ms[n - 1]));` | ✗ postcondition `!cs[n].racks[r as int].open,` |
| probe `r5_stays_shut(cs, ms, a, n - 1, r);` | ✗ precondition `0 <= a < n < cs.len(),` |
| probe `assert(!cs[n - 1].racks[r as int].open);` | ✗ unknown |
| off R5 `r5_stays_shut(cs, ms, a, n - 1, r);` | ✗ postcondition `!cs[n].racks[r as int].open,` |

The first probe is the recursive call outside the `if`: at `n == a + 1` it asks for state `a`, where the
rack may still be open. This time the error is the precondition, not termination: `n - 1` is still at
least 0.

**W1 · R2 + R3 + R4 + R5:** a coat hung on rack `r` at move `a` is on `r` and on no other rack in every
later state `n`, if nobody fetches the owner's coats from `r` in between. Right after move `a`, "on no
other rack" is freshness: the ticket was new in `cs[a]`. The hypothesis `not_fetched` for `n` gives the
one for `n - 1` by itself.

| Experiment | Verifier |
|---|---|
| off W1 `assert(moves(cs[n - 1], cs[n], ms[n - 1]));` | ✗ postcondition `only_on(cs[n], r, (who, cs[a].ticket)),` · ✗ postcondition `cs[a].ticket < cs[n].ticket,` · ✘ `old(cs).index(old(n)).racks.len() == 2` |
| off W1 `r1_good_at(cs, ms, a);` | ✗ postcondition `only_on(cs[n], r, (who, cs[a].ticket)),` · ✘ `!(old(cs).index(old(n)).racks.index(q).coats.to_iset().contains((old(who), old(cs).index(old(a)).ticket)))` |
| probe `assert(not_fetched(ms, a, n - 1, r, who));` | ✓ known |
| off W1 `w1_only_there(cs, ms, a, n - 1, r, who);` | ✗ postcondition `only_on(cs[n], r, (who, cs[a].ticket)),` · ✗ postcondition `cs[a].ticket < cs[n].ticket,` · ✘ `old(cs).index(old(n)).racks.index(old(r)).coats.to_iset().contains((old(who), old(cs).index(old(a)).ticket))` |

Compare the `✘` lines of the second row with the others: without freshness only "on no other rack" is
missing.

## Part 3 · `add_wins`

Statement: under the hypotheses of Part 2, `lookup(tr[n].rep[i], x)` holds, and `lookup(tr[n].rep[r], x)`
holds for every replica `r` whose `adds` contain `e`. `lookup(r, x)` is an `exists` over tags.

**R6 · a witness for `exists|t| s.contains((who, t))`** changes the **context** so that the **goal** can be
proved. The verifier does not search for a witness. It takes a `t` for which `s.contains((who, t))`
already appears in the context, with the pair written out. Here the known fact is about a variable `w`,
so the assert writes `w` as a pair. Placeholders: `s: Set<Coat>`, `who: int`, `w: Coat` with
`w.0 == who`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.contains((who, w.1)));` | ✗ postcondition `exists\|t: nat\| #[trigger] s.contains((who, t)),` |

**W2 · R6 + W1:** the owner still has some coat on rack `r`. W1's result names one, and it has the pair
written out, so the call is the whole proof.

| Experiment | Verifier |
|---|---|
| probe `r1_good_at(cs, ms, n); assert(exists\|t: nat\| #[trigger] cs[n].racks[r as int].coats.contains((who, t)));` | ✗ unknown |
| off W2 `w1_only_there(cs, ms, a, n, r, who);` | ✗ postcondition `exists\|t: nat\| #[trigger] cs[n].racks[r as int].coats.contains((who, t)),` |

The probe tries the invariant instead: it bounds the tickets of coats that are there, and does not say
that any coat is there.

## Traps

- **Freshness is needed at state `a`, not at state `n`** (R4). In `tr[a]` the clock is the new tag's
  number, so nobody has that tag yet. In `tr[n]` the clock has moved on, and `inv` no longer rules out a
  tombstone for `e`.
- **A `forall` over steps does nothing until a step is mentioned** (R2). `valid_trace(tr, steps)` in
  `requires` does not by itself tell the verifier what happened between `tr[n - 1]` and `tr[n]`.
- **`steps[k]` leads from `tr[k]` to `tr[k + 1]`.** So the last step before `tr[n]` is `steps[n - 1]`, and
  the first state after the add is `tr[a + 1]`.
- **"The add wins" only against concurrent removes.** A remove at a replica that already has `e` deletes
  `e`, also at replica `i` itself. The hypothesis `never_observed` rules exactly these out. Without it
  `alive_at` is false.
- **A remove at a replica without `e` may still delete older entries for `x`.** That does not matter:
  they have other tags. This is what the tags are for.
- **Parentheses around a struct-like enum value after `==`:** write `steps[a] == (Step::Add { i, x })`.
  In a `requires` clause, leaving them out gives "struct literals are not allowed here".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim for every state of a run | `if k > 0 { this_fn(cs, ms, k - 1); one_step(cs[k - 1], cs[k], ms[k - 1]); }` | R1 |
| what the last step did | `assert(moves(cs[n - 1], cs[n], ms[n - 1]));` | R2 |
| the effect of a step on fields, sets, other entries | nothing, once the step is known | R3 |
| "this tag or ticket was never used" | the invariant at the state before it is given out | R4 |
| a claim for every state after move `a` | `if n > a + 1 { this_fn(cs, ms, a, n - 1, …); }`, and prove `n == a + 1` from move `a` | R5 |
| a goal `exists\|t\| s.contains((x, t))` | a fact `s.contains((x, t0))` with the pair written out | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
