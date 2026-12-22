# M107 · Sense-reversing barrier: nobody leaves early: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `requires`/`ensures`, structs, `forall`, `Seq`
(`len`, indexing, `update`, `drop_last`, `last`), recursive spec fns, and recursive proof fns with
`decreases`. **New here:** a transition system written as spec fns, an inductive invariant that
contains a recursive count, and the lemmas that connect the count with the single entries.

**Terms.** A **transition system** describes a concurrent program without running it. A **state** is
one snapshot of all variables, `init(s)` says which states a run can start in, and `step(s, t, i)`
says that thread `i` can take the system from `s` to `t` in one atomic action. A **run** is a start
state followed by any number of steps, by any threads in any order, so every interleaving is
covered. The memory model is **sequentially consistent**: the actions happen one at a time, in one
order that all threads see, and a read gets the latest value written. An **inductive invariant** is
a predicate `inv` that holds in every start state and is kept by every step. By induction on the
length of the run it then holds in every state of every run. That induction is not written in this
exercise: you prove its two cases.

**The barrier.** `differ(ls, sense)` counts the threads that have arrived in the current episode and
are not released yet. One episode for `N = 2` (`f` is false, `t` is true):

| Action | `count` | `sense` | `ls` | `pc` | `ep` | `phase` |
|---|---|---|---|---|---|---|
| start | 0 | f | f f | 0 0 | 0 | 0 0 |
| thread 0 arrives | 1 | f | t f | 1 0 | 0 | 1 0 |
| thread 1 arrives, last | 0 | t | t t | 1 0 | 1 | 1 1 |
| thread 1 arrives again, before thread 0 has left | 1 | t | t f | 1 1 | 1 | 1 2 |
| thread 0 leaves | 1 | t | t f | 0 1 | 1 | 1 2 |

The last two rows are the reason for the reversed sense. Thread 0 can still leave although the next
episode has begun, because `sense` cannot flip again before thread 0 itself arrives again.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M107` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `inv(t)`, with a ✔/✘ tree | some clauses of `inv(t)` are not proved; `✘` marks them | read which clauses: a count clause needs a lemma about the count (R1, R2), a clause about each entry needs a fact about each entry (R3) |
| postcondition not satisfied on a lemma about a recursive spec fn | the verifier unfolds one level and is stuck at the shorter sequence | the recursive call (R1), or a `=~=` that says which sequence it is (R2) |
| precondition not satisfied at a lemma call | the lemma's `requires` is not known there. Verus then assumes it and goes on | put the call under the case where it holds (R6), or first call the lemma that gives it (W2) |
| assertion failed on an `assert forall … by { … }` line | the block does not prove the claim for an arbitrary index | name the term that the hypothesis is about (R3) |
| could not prove termination | the recursive call is reached with an argument that is not smaller, here an empty sequence | put the call under `if s.len() > 0` (R1) |
| E0283 `type annotations needed` on `if c { 1 } else { 0 }` | bare literals inside `if` in the middle of a sum have no fixed type | write `1int` and `0int` |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results::` line counts | nothing |

In the trees Verus writes `old(t)` for the parameter `t`, `s.ls.index(j)` for `s.ls[j]`,
`clip(nat, e)` for `e as nat`, and `tmp%` for an argument that was already computed. Below a failed
`forall` or `if` it can mark several lines `✘`: look for the outermost clause.

---

## Part 1 · `inv_init`

Statement: a start state satisfies the invariant. `init(s)` says that `count` and `ep` are 0, every
flag equals `sense`, nobody waits and nobody has arrived yet.

### Induction on a sequence

**R1 · a recursive call `l(s.drop_last());`** changes the **context**: it is the induction
hypothesis, the lemma's own `ensures` for the shorter sequence. The verifier unfolds the recursive
spec fn one level by itself, so the shorter sequence is all that is left. The call has two goals of
its own: the lemma's `requires` for `s.drop_last()`, and a smaller `decreases`. An empty `s` has
nothing shorter, so the call sits under `if s.len() > 0`. Placeholders: `s: Seq<nat>` with every
entry 0, `total(s)` = the sum of `s`, peeled off at the last element.

| Experiment | Verifier |
|---|---|
| probe `assert(total(s) == total(s.drop_last()) + s.last());` | ✓ known |
| probe `assert(total(s.drop_last()) == 0);` | ✗ unknown |
| off R1 `r1_all_zero(s.drop_last());` | ✗ postcondition `total(s) == 0` |
| probe `r1_all_zero(s.drop_last());` | ✗ termination `r1_all_zero(s.drop_last());` · ✗ precondition `r1_all_zero(s.drop_last());` |

The last probe is the same call above the `if`, where `s` may be empty.

---

## Part 2 · `inv_step`

Statement: if `inv(s)` holds and thread `i` takes one step from `s` to `t`, then `inv(t)` holds. The
step is `arrive` (not the last arriver), `arrive` (the last arriver) or `leave`.

### A recursive function after one update

**R2 · `assert(s.update(i, x).drop_last() =~= …);`** changes the **context**. Unfolding `total` on an
updated sequence leaves `total(s.update(i, x).drop_last())`, and the verifier does not see by itself
which sequence that is. At the last index the update is dropped again, so it is `s.drop_last()`. At
an earlier index `update` and `drop_last` can be swapped, so it is `s.drop_last().update(i, x)`.
`=~=` compares the two sequences entry by entry; afterwards they are known to be equal.
Placeholders: `s: Seq<nat>`, `i: int` with `0 <= i < s.len()`, `x: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `i == s.len() - 1 ==> total(s.update(i, x).drop_last()) == total(s.drop_last())` |
| off R2 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `i < s.len() - 1 ==> total(s.update(i, x).drop_last()) == total(s.drop_last().update(i, x))` |
| probe `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ unknown |

The probe is the first equation without its case: it is false for an earlier `i` with `x != s[i]`.

### From the number back to the entries

**R3 · `assert forall|k| A(k) implies B(k) by { … }`** changes the **goal**: prove `B(k)` for one
arbitrary `k`, with `A(k)` known in the block. It is needed when the induction hypothesis is itself
a `forall`. That hypothesis is about `s.drop_last()[k]`, and the verifier uses it only where such a
term appears; a goal about `s[k]` does not mention one. An assert that names the term brings it in.
It covers `k < s.len() - 1`, and the last entry comes from unfolding `total(s)` once. Placeholders:
`s: Seq<nat>` with `total(s) == 0`; the claim is that every entry is 0.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.drop_last()[k] == 0);` | ✗ assertion `assert forall\|k: int\| 0 <= k < s.len() implies #[trigger] s[k] == 0 by {` |
| probe `assert(s[k] == 0);` | ✗ unknown |

**R4 · an extra `ensures` clause that the induction needs** changes the **goal list** (one more
thing to prove) and, through the recursive call, the **context** (one more thing known about the
shorter sequence). "The total is the largest possible" says something about the last entry only if
the other entries cannot make up for it. The bound on `total(s.drop_last())` rules that out.
Placeholders: `s: Seq<nat>` with every entry `<= 3`, so the largest possible total is `3 * s.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `total(s) <= 3 * s.len(),` | ✗ postcondition `s.len() > 0 && total(s) == 3 * s.len() ==> s.last() == 3` |
| probe `assert(total(s.drop_last()) <= 3 * (s.len() - 1));` | ✓ known |

### Using a step of the model

**R5 · a step `q == Pool { … , ..p }`** in the **context** gives every field of `q` by itself. For an
updated `Seq` field it also gives the entries: the new value at `i`, the old one everywhere else. It
gives nothing about a recursive spec fn of that field. Placeholders: `p` and `q` are the pool before
and after worker `i` takes one token: `free` tokens are in the pool, `held[k]` with worker `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(q.free == p.free - 1);` | ✓ known |
| probe `assert(q.held[i] == p.held[i] + 1);` | ✓ known |
| probe `assert(total(q.held) == total(p.held) + 1);` | ✗ unknown |

**R6 · `if c { l(x); }`** changes the **context** in one case only. A lemma call adds the **goal**
that the lemma's `requires` hold at that point. When they hold only in some case, put the call under
that case; afterwards the verifier knows `c ==>` (the lemma's `ensures`). Placeholders:
`s: Seq<nat>`, `done: bool` with `done ==> total(s) == 0`, and the lemma of R3.

| Experiment | Verifier |
|---|---|
| probe `r3_zero_total(s);` | ✗ precondition `total(s) == 0` |
| off R6 `r3_zero_total(s);` | ✗ postcondition `done ==> forall\|k: int\| 0 <= k < s.len() ==> #[trigger] s[k] == 0` |

### Worked combinations

**W1 · R1 + R2:** the total after changing one entry, `total(s.update(i, x)) == total(s) - s[i] + x`.
Two cases for `i` (R2). At an earlier index the change lies inside `s.drop_last()`, so the induction
hypothesis is about the same `i` in the shorter sequence (R1).

| Experiment | Verifier |
|---|---|
| off W1 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x` |
| off W1 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x` |
| off W1 `w1_total_after_update(s.drop_last(), i, x);` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x` |

**W2 · R3 + R5 + R6 + W1:** every step keeps the pool's invariant `good`: no token is lost
(`free + total(held) == cap`), and in a closed pool every `held[k]` is 0. W1 gives the first clause for both
kinds of step. When the pool closes, `free == cap`, so `total(q.held)` is 0, and R3 turns that number
into a fact about every worker.

| Experiment | Verifier |
|---|---|
| off W2 `w1_total_after_update(p.held, i, q.held[i]);` | ✗ postcondition `good(q)` · ✗ precondition `r3_zero_total(q.held);` · ✘ `clip(nat, old(q).free + total(old(q).held)) == old(q).cap` |
| off W2 `r3_zero_total(q.held);` | ✗ postcondition `good(q)` · ✘ `old(q).held.index(k) == 0` |

The exercise's last arriver has the same shape: a number reaches its largest value, and that says
something about every thread.

---

## Part 3 · `no_early_exit`

Statement: thread `i` takes a step and is outside the barrier afterwards (`t.pc[i] == 0`). Then every
thread has arrived at least as often as `i`. The step is either `leave`, or the arrival of the last
thread, which never waits.

**W3 · a fact about the state after a step.** `good(p)` is about the state before the step. The
lemma "every step keeps `good`" puts `good(q)` into the **context**, and the claim is one of its
clauses. Placeholders: the pool of W2, with `q.closed`; the claim is `q.held[k] == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(good(q));` | ✗ unknown |
| off W3 `w2_good_kept(p, q, i);` | ✗ postcondition `q.held[k] == 0` |

## Traps

- **Old sense or new sense.** Before the step the count is about `s.sense`, and in `inv(t)` it is
  about `t.sense`. For the last arriver these are different. Follow the number: it goes from `N - 1`
  to `N` for `s.sense`, and `N` flags that differ from the old sense are 0 flags that differ from the
  new one.
- **`s.count == s.ls.len() - 1` alone does not mean "last arriver".** While `N - 1` threads wait, a
  thread left over from the previous episode can take a `leave` step. Keep `s.pc[i] == 0` in the
  condition.
- **A lemma with `requires differ(ls, b) == ls.len()` cannot call itself.** For `ls.drop_last()` the
  verifier does not know the matching fact ("precondition not satisfied" at the recursive call). Put
  the condition into the `ensures`, left of `==>`, next to the bound (R4).
- **Verus does not search for inductions.** Every fact about `differ` on a whole sequence needs its
  own lemma with a recursive call (R1), however obvious it looks.
- **Safety, not progress.** The model has no fairness: a waiting thread may never take its `leave`
  step, and nothing in this exercise says that it does.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence | `proof fn l(s: Seq<T>) … decreases s.len(), { if s.len() > 0 { l(s.drop_last()); … } }` | R1 |
| which sequence is `s.update(i, x)` without its last entry | `assert(s.update(i, x).drop_last() =~= …);`, two cases for `i` | R2 |
| use a `forall` hypothesis about `s.drop_last()` for `s[k]` | `assert forall\|k: int\| … implies … by { if k < s.len() - 1 { assert(… s.drop_last()[k] …); } }` | R3 |
| "the number is the largest possible" | also prove the upper bound in the same lemma | R4 |
| the fields and entries of the state after a step | nothing: known from `t == State { … }` | R5 |
| a lemma whose `requires` hold in one case | `if c { l(x); }` | R6 |
| a 0-or-1 summand | `(if c { 1int } else { 0int })` | |
| a fact about the state after a step | call the lemma "every step keeps the invariant" first | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
