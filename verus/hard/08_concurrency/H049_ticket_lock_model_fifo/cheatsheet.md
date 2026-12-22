# H049 · Ticket lock model: exclusion and FIFO entry: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, structs with `..s`, `int`, `nat` and `bool`,
`spec fn`, `proof fn`, lists of `&&&` lines, `Seq` (`s[i]`, `len`, `push`, `update`, and `take(n)`,
the first `n` entries) and reading a `forall` with `#[trigger]`. No knowledge of threads or locks in
Verus is needed. **New here:** an invariant that you find yourself for any number of threads, ghost
lists that record history, a prefix equation inside a spec fn (`=~=`), induction over a run, and
induction over the part of a run between two moments.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H049` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in `inv_init` | some start state does not satisfy `inv` | a fact in `inv` is too strong, or its prefix equation uses `==` (R2) |
| postcondition not satisfied, in `inv_step` | from some old state that `inv` allows, a step leads to a state that `inv` forbids; the `✘` lines are the facts that break | if a run can reach that old state, the ✘ fact is false: weaken it. If no run can, add the fact that rules it out (R1) |
| postcondition not satisfied, in `inv_safe` | `inv` allows a state that is not safe | a fact is missing |
| postcondition not satisfied, in a lemma about states `a` and `b` | what is known at `b - 1`, with one step, does not give the `ensures` at `b` | a stronger `ensures` (R6), or a missing call or `assert` in the body (W3) |
| precondition not satisfied, at a lemma call | the `requires` of the lemma are not known there | call the lemma that supplies them first (W2) |
| could not prove termination | a recursive call is not on a smaller `k` or `b - a` | put it under `if k > 0` or `if a < b` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its facts; `✘` is one that was not proved | look at the `✘` lines only |
| note: recommendation not met | an index is not known to be inside its sequence; printed only beside a real error | the lengths (R3) |

In the trees Verus writes `s.pc[k]` as `old(s).pc.index(k)`, `s.take(n)` as `s.subrange(0, n)`, and a
chain such as `0 <= i < n` or `x <= y <= z` as `tmp%% <= tmp%%`. `old(t)` is just the parameter `t`,
not an earlier state.

---

## Part 1 · `inv`

Statement: write `inv(s)`, a fact about one state of the ticket lock that holds in every state of a
run. `next` is the next ticket to hand out, `serving` the ticket that may go in, `pc[i]` says where
thread `i` is (0 outside, 1 waiting, 2 critical, 3 releasing), `my[i]` is its ticket and `seen[i]`
the value of `serving` that it loaded in the release. The ghost list `taken` has, at index `k`, the
thread that drew ticket `k`; the ghost list `entered` has the threads in the order they went in.

**R1 · an invariant of a transition system, and strengthening it** change the **goal list**. There
are two goals: the invariant holds at the start, and every step keeps it. In the second one the
verifier knows of the old state only what the invariant says. So a fact can be true in every state
that a run reaches and still fail. The repair is a second fact that rules out the bad old state,
which no run reaches. Placeholders: `s t: Hands` with fields `x` and `y`, which start at 0 and 1; a
move adds 2 to one of them.

| Experiment | Verifier |
|---|---|
| off R1 `&&& s.x % 2 == 0 && s.y % 2 == 1` | ✗ postcondition `r1_apart(t)` |
| probe `assert(!(s.x == 2 && s.y == 4));` | ✓ known |

**R2 · `=~=` between sequences** changes the **context**: the verifier compares the two entry by
entry (extensionality). It does this by itself for an `==` that stands directly in an `assert` or
`ensures`, but not for an `==` inside a spec fn, which is where an invariant is. Write the spec fn
with `=~=`, or prove the `=~=` form first; afterwards `==` is known as well. Placeholders:
`played(done, songs)`, "`done` is a prefix of `songs`" with `==`; `played_ext`, the same with `=~=`.

| Experiment | Verifier |
|---|---|
| probe `assert(played(done.push(songs[done.len() as int]), songs));` | ✗ unknown |
| off R2 `assert(played_ext(done.push(songs[done.len() as int]), songs));` | ✗ postcondition `played(done.push(songs[done.len() as int]), songs)` |

**R3 · one fact for every thread, `forall|k: int| 0 <= k < n && … ==> …`,** when a step changes the
entries of thread `i` and a shared variable. The **goal** is the same `forall` about the new state.
Verus splits it by itself into the new entry and all the others. For the new entry it must know that
`i` is inside the sequence, so the lengths belong to the facts. For the others the old fact must
survive the change of the shared variable: `high[k] <= top` does, because `top` only grows.
Placeholders: climber `k` is up if `on[k]`, at height `high[k]`; `top` is the largest height so far;
climber `i` goes to a new record `h`.

| Experiment | Verifier |
|---|---|
| off R3 `high.len() == on.len(),` | ✗ postcondition `forall\|k: int\| 0 <= k < on.len() && #[trigger] on.update(i, true)[k] ==> high.update(i, h)[k] <= h` |
| off R3 `forall\|k: int\| 0 <= k < on.len() && #[trigger] on[k] ==> high[k] <= top,` | ✗ postcondition `forall\|k: int\| 0 <= k < on.len() && #[trigger] on.update(i, true)[k] ==> high.update(i, h)[k] <= h` |
| probe `assert(forall\|k: int\| 0 <= k < on.len() && #[trigger] on.update(i, true)[k] ==> high.update(i, h)[k] <= top);` | ✗ unknown |

**R4 · a table that leads back from a number to its owner** changes the **context**: two owners
cannot have the same number, because the table has only one entry there. It is one `forall` over
single owners, so no `forall` over pairs is needed. Placeholders: guest `k` sleeps in `room[k]`, and
`book[r]` is the guest in room `r`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < room.len() ==> book[#[trigger] room[k]] == k,` | ✗ postcondition `room[g] != room[h]` |
| probe `assert(book[room[h]] == h);` | ✓ known |

**W1 · R1 + R3:** a complete invariant with a shared variable that one person at a time reads and
later writes. `total == adds` (no coin is lost) needs "the copy is still right", and that needs "only
the person with the baton is between grab and put". Placeholders: `s: Pot`; `at[k] == 1` means that
person `k` has read the total into `copy[k]` and not yet written it back; `adds` is ghost.

| Experiment | Verifier |
|---|---|
| off W1 `&&& forall\|k: int\| 0 <= k < s.at.len() && #[trigger] s.at[k] == 1 ==> s.baton == k` | ✗ postcondition `w1_good(t)` · ✘ `old(t).copy.index(k) == old(t).total` · ✗ postcondition `ps[b].total == ps[a].total` |
| off W1 `&&& forall\|k: int\| 0 <= k < s.at.len() && #[trigger] s.at[k] == 1 ==> s.copy[k] == s.total` | ✗ postcondition `w1_good(t)` · ✘ `old(t).total == old(t).adds` |

The second error of the first row is in W3, which uses this invariant. In the exercise no field names
the thread that is in. Its ticket and the length of `entered` have to say it.

## Part 2 · `lock_safe`

Statement: the last state of every run is safe. At most one thread is critical or releasing, and
`entered` is a prefix of `taken`.

**R5 · induction over a run** changes the **context**: the recursive call at `k - 1` adds the fact
about the previous state. The step from there to state `k` is one instance of the `forall` in the
definition of a run. The verifier uses it only when its trigger term, here `by[k - 1]`, is written
somewhere, so assert the step or call a lemma that mentions it. Placeholders: `tally(vs, by)`: the
counter values `vs` start at 0, and `by[k] >= 0` is added between `vs[k]` and `vs[k + 1]`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_total_ok(vs, by, k - 1);` | ✗ postcondition `vs[k] >= 0` |
| off R5 `assert(added(vs[k - 1], vs[k], by[k - 1]));` | ✗ postcondition `vs[k] >= 0` |
| probe `assert(vs[k] >= vs[k - 1]);` | ✗ unknown |

**W2 · R5 + W1:** the invariant of the pot holds at every index of a run: the call at `k - 1`, then
the step lemma for the step in between. The step lemma's arguments mention `by[k - 1]`, so no
`assert` is needed.

| Experiment | Verifier |
|---|---|
| off W2 `w2_good_at(ps, by, k - 1);` | ✗ precondition `w1_good(s)` |
| off W2 `w1_keeps(ps[k - 1], ps[k], by[k - 1]);` | ✗ postcondition `w1_good(ps[k])` |

## Part 3 · `no_overtaking`

Statement: if thread `i` waits in every state from `a` to `b`, and thread `j` is outside in state
`a`, then `j` is neither critical nor releasing in state `b`.

**R6 · induction on the distance `b - a`,** for a claim about two moments of a run, changes the
**context**: with `a` fixed, the call at `b - 1` adds the `ensures` at `b - 1`, and nothing else. So
the `ensures` must be something that every step keeps, as in R1. A true claim about `b` that does
not say why it holds is not kept: state the reason in the `ensures` as well. Placeholders: `vs` and
`by` as in R5.

| Experiment | Verifier |
|---|---|
| off R6 `vs[a] <= vs[b],` | ✗ postcondition `vs[b] != vs[a] - 1` |
| off R6 `r6_grows(vs, by, a, b - 1);` | ✗ postcondition `vs[a] <= vs[b]` · ✗ postcondition `vs[b] != vs[a] - 1` |

**W3 · R6 + R5 + W2:** while person `i` stays between grab and put, the total does not change. The
step from `b - 1` to `b` needs three things: the lemma at `b - 1`, the invariant at `b - 1` (nobody
but `i` can put), and the step itself. A hypothesis about every moment from `a` to `b` also covers
`a` to `b - 1`, so the recursive call needs no preparation. The number of people is one more
`ensures`: it says that `i` is still a person at `b - 1`.

| Experiment | Verifier |
|---|---|
| off W3 `ps[b].at.len() == ps[a].at.len(),` | ✗ postcondition `ps[b].total == ps[a].total` |
| off W3 `w3_undisturbed(ps, by, a, b - 1, i);` | ✗ postcondition `ps[b].at.len() == ps[a].at.len()` · ✗ postcondition `ps[b].total == ps[a].total` |
| off W3 `w2_good_at(ps, by, b - 1);` | ✗ postcondition `ps[b].total == ps[a].total` |
| off W3 `assert(act(ps[b - 1], ps[b], by[b - 1]));` | ✗ postcondition `ps[b].at.len() == ps[a].at.len()` · ✗ postcondition `ps[b].total == ps[a].total` |

## Traps

- **True is not enough.** `inv_step` starts from any state that `inv` allows, also one that no run
  reaches. `safe` is true in every state of a run, and as `inv` it fails there (R1).
- **`==` in the prefix fact of `inv` fails although it is true.** `inv_init` and `inv_step` both
  report it. Write `=~=` (R2).
- **`serving` does not say whether somebody is in.** It is the same just before and just after
  a thread goes in. The length of `entered` changes there, so compare waiting tickets with that.
- **A releasing thread still blocks the others.** With `pc[i] == 3` the store has not happened, so the
  facts about a critical thread must hold for it as well.
- **The release is a load and then a store.** That `seen[i]` is still `serving` at the store is a
  fact of `inv`, not something the model promises.
- **Tickets are `nat`, and an index is an `int`:** write `s.taken[s.my[i] as int]`. Without the cast it
  is rustc error E0308, "mismatched types".
- **State ticket facts only for threads that are not outside.** `my[i]` of a thread outside is an old
  ticket, or the arbitrary number that it had at the start.
- **`no_overtaking` is not a consequence of `lock_safe`.** That one is about one state, and this one
  compares two. Its lemma needs `inv` as well.
- **A model, not a lock you can ship.** Real tickets wrap around, and real code needs an acquire load
  and a release store. That a waiting thread gets in at all is not proved.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a true fact that a step does not keep | add the fact that rules the bad old state out | R1 |
| "this list is a prefix of that one", in a spec fn | `xs =~= ys.take(xs.len() as int)` | R2 |
| a fact for every thread that is waiting | `forall\|i: int\| 0 <= i < s.pc.len() && #[trigger] s.pc[i] == 1 ==> …` | R3 |
| the entry that `update` writes is known | the lengths as a fact of `inv` | R3 |
| no two threads have the same number | a list that leads back from the number to its thread | R4 |
| a copy of a shared variable is still right | say so, and say why nobody else can write | W1 |
| a fact in every state of a run | induction on `k`: the call at `k - 1`, then the step lemma | R5, W2 |
| the step from state `b - 1` to `b` | `assert(step(tr[b - 1], tr[b], who[b - 1]));` | R5 |
| a claim about two moments `a <= b` | a lemma with `decreases b - a`, `ensures` that every step keeps | R6, W3 |
