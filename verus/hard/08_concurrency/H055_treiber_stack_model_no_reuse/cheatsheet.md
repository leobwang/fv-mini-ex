# H055 · Treiber stack without address reuse: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `requires`/`ensures`, structs, enums and `matches`,
`forall`/`exists` with triggers, `Seq` (`len`, indexing, `update`, `drop_first`), `Map` (`insert`,
indexing, `dom`), recursive spec fns, and recursive proof fns with `decreases`. **New here:** an
invariant about who may write which address, a frame lemma for a linked list in a `Map`, and an
induction over a run.

**Terms.** A **transition system** describes a concurrent program without running it. A **state** is
one snapshot of all variables, `init(s)` says which states a run can start in, and `step(s, t, i)`
says that thread `i` can take the system from `s` to `t` in one atomic action. A **run** is a start
state followed by any number of steps, by any threads in any order, so every interleaving is covered.
An **inductive invariant** is a predicate that holds in every start state and is kept by every step,
so it holds in every state of every run. A **linearization point** is the one action at which an
operation takes effect: here a successful CAS, or the read of `head` that finds 0. A node is
**private** while only the thread that allocated it has its address, and **published** afterwards.
A **frame lemma** says that something does not change when the memory it depends on does not.

**The stack.** Thread 0 pushes 7 and then thread 1 pops it. `head`, `mem` (address: value, next) and
`abs` change like this:

| Action | `head` | `mem` | `abs` | thread's `loc` afterwards |
|---|---|---|---|---|
| start | 0 | | | `Idle` |
| 0: `push_alloc` | 0 | 1: 7, 0 | | `PushNew { node: 1, v: 7 }` |
| 0: `push_link` | 0 | 1: 7, 0 | | `PushLinked { node: 1, v: 7, seen: 0 }` |
| 0: `push_cas` | 1 | 1: 7, 0 | 7 | `Idle` |
| 1: `pop_read` | 1 | 1: 7, 0 | 7 | `PopSeen { h: 1 }` |
| 1: `pop_next` | 1 | 1: 7, 0 | 7 | `PopNext { h: 1, n: 0 }` |
| 1: `pop_cas` | 0 | 1: 7, 0 | | `Done { ret: Some(7) }` |

A popped node stays in `mem`, and another popping thread may still hold its address. That is harmless
for two reasons: nobody writes the node any more, and no new node gets its address.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H055` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `inv(t)`, with a ✔/✘ tree | some clauses of the invariant are not proved for the new state; `✘` marks them | ask which fact about the OLD state is missing, and add it to `inv` (R1); or mention a term (R4, R6) |
| precondition not satisfied at `list_frame` | the lemma's `requires` is not known there: a node on the list might have changed | `inv` must say that nodes on the list are not private and not new (R2, R3) |
| precondition not satisfied at `inv_step`, `✘` on `step` | the step between the two states was not mentioned in the trigger's form. The parts of `step` get `✘` too (the bounds on `i`, `pop_return`), because nothing at all is known about it: they are not separate mistakes | `t[k - 1 + 1]` (R7) |
| assertion failed on an `assert forall … by { … }` line | the block does not prove the claim for an arbitrary value | mention the term that the hypothesis is about (R5, W3) |
| could not prove termination | the recursive call is not on something smaller | pass `s.drop_first()`, or `k - 1` |
| note: function body check: not all errors may have been reported | Verus stopped listing errors for this fn | fix the listed ones and run again |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results::` line counts | nothing |

In the trees Verus writes `old(t)` for the parameter `t`, `m.index(a)` for `m[a]`, `clip(nat, e)` for
`e as nat`, `to_iset().contains(a)` for `dom().contains(a)`, and `tmp%` for a value that was already
computed (an argument of a lemma call, for example).

A chained comparison is split into its parts, and every operand gets the same name `tmp%%`. The tree
prints one `let` line per operand and then the comparisons, both in the order of your code. In the
guide, without the W1 step `&&& d.next >= 1`, the clause `0 < bin < d.next` of `kept` is printed like
this (the leading `|` and spaces are cut):

```
let tmp%% = 0;
    let tmp%% = bin;
        let tmp%% = old(e).next;
            tmp%% < tmp%% ✘
            tmp%% < tmp%% ✔
```

So `0 < bin` is not proved, and `bin < d.next` is. To see names in the tree, write such a clause as
`0 < bin && bin < d.next`.

---

## Part 1 · `inv`

Statement: write a predicate on `State` that every start state satisfies, that every step keeps, and
that implies `safe`.

### What an invariant has to say

**R1 · a clause of an invariant** changes the **goal list** and the **context** of the lemma "every
step keeps the invariant": the clause is known before the step and has to be proved after it. A claim
that is true in every run may still not be kept by a step, because the lemma starts from any state
that satisfies the invariant, also from one that no run reaches. Look at the step that breaks the
claim, and ask what rules out the state it starts from. Placeholders: a cell `c` with a value `val`,
written only while `open`, read into `saw` only when closed; the claim is `saw == Some(val)` after a
read.

| Experiment | Verifier |
|---|---|
| off R1 `&&& c.saw is Some ==> !c.open` | ✗ postcondition `cell_ok(d)` |

Without the clause, the lemma has to consider a cell that is open and was already read. A write breaks
the claim there.

**R2 · "no two workers hold the same bin"** in the **context**: a write to worker `i`'s bin leaves
worker `j`'s bin alone. The clause is written with `held(crew[j])`, a function of one worker's state,
and the trigger `crew[j]`. That term occurs in every goal about worker `j`, so the verifier uses the
clause by itself, also after `crew.update(i, …)`. Placeholders: `bins: Map<nat, int>`,
`crew: Seq<Crew>`, `held(c)` = the bin that a worker in state `c` is filling, 0 if none.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int, k: int\| 0 <= j < k < crew.len() && held(#[trigger] crew[j]) == held(#[trigger] crew[k]) ==> held(crew[j]) == 0,` | ✗ postcondition `bins.insert(held(crew[i]), x)[held(crew[j])] == bins[held(crew[j])]` |
| probe `assert(held(crew[i]) != held(crew[j]));` | ✓ known |
| probe `assert(held(crew.update(i, Crew::Free)[j]) == held(crew[j]));` | ✓ known |
| probe `assert(held(crew.update(i, Crew::Free)[i]) == 0);` | ✓ known |

**R3 · a write to a `Map`, `m.insert(a, x)`,** in the **context**: the entry at `a` is `x`, and the
entry at every `b` known to be different from `a` is unchanged. `Stop { to: q, ..m[a] }` changes one
field and keeps the other. Placeholders: `m: Map<nat, Stop>` with the fields `km` and `to`,
`a b q: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `a != b,` | ✗ postcondition `m.insert(a, Stop { to: q, ..m[a] })[b] == m[b]` |
| probe `assert(m.insert(a, Stop { to: q, ..m[a] }).dom().contains(b));` | ✓ known |
| probe `assert(m.insert(a, Stop { to: q, ..m[a] })[a].km == m[a].km);` | ✓ known |

### A whole invariant

**W1 · R1 + R2 + R3:** a depot. A worker takes a new bin (its number is `next`), fills it as often as it
likes, and ships it. Another worker looks into a shipped bin and notes what it saw. The claim
`notes_right` is that a note stays right. Only the holder of a bin writes it, so the invariant says
that a noted bin is shipped, that nobody holds a shipped bin, and, so that shipping leaves a bin with
no holder, that no two workers hold the same one. The bounds by `next` make a new bin different from all
others. Every clause is needed, and with all of them the lemma's body is empty.

| Experiment | Verifier |
|---|---|
| off W1 `&&& d.next >= 1` | ✗ postcondition `kept(e)` |
| off W1 `&&& forall\|b: nat\| #[trigger] d.out.contains(b) ==> 0 < b < d.next` | ✗ postcondition `kept(e)` · ✘ `notes_right(old(e))` · ✘ `!(held(old(e).crew.index(j)) == b)` |
| off W1 `&&& forall\|j: int\| 0 <= j < d.crew.len() ==> (#[trigger] d.crew[j] matches Crew::Fills { bin } ==> 0 < bin < d.next)` | ✗ postcondition `kept(e)` · ✘ `held(old(e).crew.index(j)) == 0` |
| off W1 `&&& forall\|j: int, k: int\| 0 <= j < k < d.crew.len() && held(#[trigger] d.crew[j]) == held(#[trigger] d.crew[k]) ==> held(d.crew[j]) == 0` | ✗ postcondition `kept(e)` · ✘ `!(held(old(e).crew.index(j)) == b)` |
| off W1 `&&& forall\|j: int, b: nat\| 0 <= j < d.crew.len() && #[trigger] d.out.contains(b) ==> held(#[trigger] d.crew[j]) != b` | ✗ postcondition `kept(e)` · ✘ `notes_right(old(e))` |
| off W1 `&&& forall\|j: int\| 0 <= j < d.crew.len() ==> (#[trigger] d.crew[j] matches Crew::Checks { bin, .. } ==> d.out.contains(bin))` | ✗ postcondition `kept(e)` · ✘ `notes_right(old(e))` |

A dropped clause is no longer a goal either, so its `✘` lands on the clauses that it supported.

---

## Part 2 · `treiber_safe` and its milestones

Statement: the last state of every run is safe: the list from `head` holds exactly `abs`, and no pop
has returned a wrong result.

### Facts about a chain in a memory

**R4 · `assert(passes(m, p, n, p));`** changes the **context**: it mentions a term. The hypothesis is a
`forall` with the trigger `passes(m, p, n, a)`, so it says nothing about the stop `p` until the term
`passes(m, p, n, p)` appears. The assert itself is proved by unfolding `passes` once. Placeholders:
two road maps `m`, `m2`, a start `p`, and `n > 0` legs; `passes(m, p, n, a)` says that `a` is one of the
first `n` stops from `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(m2[p] == m[p]);` | ✗ unknown |
| off R4 `assert(passes(m, p, n, p));` | ✗ postcondition `m2[p] == m[p]` |

**R5 · `assert forall|a| A(a) implies B(a) by { … }`** changes the **goal**: prove `B(a)` for one
arbitrary `a`, with `A(a)` known in the block. Here `A(a)` is about the trip that starts one stop
later, and the hypothesis is about the whole trip. The assert in the block mentions the hypothesis's
trigger for this `a`, and unfolding `passes` once proves it. Placeholders: as in R4.

| Experiment | Verifier |
|---|---|
| probe `assert(m2[a] == m[a]);` | ✗ assertion `assert(m2[a] == m[a]);` |
| off R5 `assert(passes(m, p, n, a));` | ✗ assertion `assert forall\|a: nat\| #[trigger] passes(m, m[p].to, (n - 1) as nat, a) implies m2[a] == m[a] by {` |

**R6 · `assert((seq![x] + q).drop_first() =~= q);`** changes the **context**. A spec fn that peels off
the first element, unfolded on `seq![x] + q`, leaves the same fn on `(seq![x] + q).drop_first()`. The
verifier does not see by itself that this is `q`. `=~=` compares the two entry by entry; afterwards
they are known to be equal. Placeholders: `q: Seq<int>`, `x: int`, `sum(q)` = the sum of `q`.

| Experiment | Verifier |
|---|---|
| probe `assert(sum(seq![x] + q) == x + sum((seq![x] + q).drop_first()));` | ✓ known |
| off R6 `assert((seq![x] + q).drop_first() =~= q);` | ✗ postcondition `sum(seq![x] + q) == x + sum(q)` |

### Facts about a run

**R7 · `assert(hop(t[k - 1], t[k - 1 + 1]));`** changes the **context**. A run is a `Seq` with
`forall|k| … #[trigger] hop(t[k], t[k + 1])`. To use this for the step from `t[k - 1]` to `t[k]`, write
the term exactly as the trigger builds it, with the index `k - 1 + 1`. Afterwards the verifier knows by
itself that this index is `k`. Placeholders: `t: Seq<int>`, `hop(a, b)` = `a < b`.

| Experiment | Verifier |
|---|---|
| probe `assert(hop(t[k - 1], t[k]));` | ✗ unknown |
| off R7 `assert(hop(t[k - 1], t[k - 1 + 1]));` | ✗ postcondition `hop(t[k - 1], t[k])` |

### Worked combinations

**W2 · R4 + R5 and an induction:** a frame lemma. A trip has the same length on a new map that agrees
with the old one on every stop the trip passes. R4 gives the first leg, R5 gives the hypothesis for
the rest of the trip, and the recursive call does the rest.

| Experiment | Verifier |
|---|---|
| off W2 `assert(passes(m, p, n, p));` | ✗ postcondition `trip(m2, p, n) == trip(m, p, n)` |
| off W2 `assert(passes(m, p, n, a));` | ✗ assertion `assert forall\|a: nat\| #[trigger] passes(m, m[p].to, (n - 1) as nat, a) implies m2[a] == m[a] by {` |
| off W2 `w2_same_trip(m, m2, m[p].to, (n - 1) as nat);` | ✗ postcondition `trip(m2, p, n) == trip(m, p, n)` |

The exercise's `list_frame` has the same shape. Its second `ensures` relates two trips, as W3 does.

**W3 · R4 + R5 on two trips:** a fact about every stop, after the start has moved. The new trip starts
at `q`, and one leg later it is the old trip. So a stop on it is `q`, or it was on the old trip. Say
exactly that in the block.

| Experiment | Verifier |
|---|---|
| off W3 `assert(a == q \|\| passes(m, p, n, a));` | ✗ assertion `assert forall\|a: nat\| #[trigger] passes(m, q, n + 1, a) implies paved.contains(a) by {` |

**W4 · R6 + R7 and an induction:** a claim about every state of a run. A state is a queue, and one step
puts a customer with `x >= 0` items in front; the claim is `sum(t[k]) >= 0`. For `k > 0` it takes three
things: the claim for the state before, the step between the two (R7), and the lemma for one step.

| Experiment | Verifier |
|---|---|
| off W4 `w4_whole_run(t, xs, k - 1);` | ✗ postcondition `sum(t[k]) >= 0` |
| off W4 `assert(joins(t[k - 1], t[k - 1 + 1], xs[k - 1]));` | ✗ postcondition `sum(t[k]) >= 0` |
| off W4 `r6_add_in_front(t[k - 1], xs[k - 1]);` | ✗ postcondition `sum(t[k]) >= 0` |

## Traps

- **`safe` is not inductive.** It is true in every state of every run (that is the theorem), but not
  every step keeps it (R1). It says nothing about nodes that are not on the list, and nothing about
  what a popping thread remembers. With `inv = safe(s)`, a step may write a node of the list.
- **A published node may be off the list.** A popping thread can hold the address of a node that
  another thread has already popped. So "the remembered `h` is on the list" is false in some runs. Say
  that `h` is published, which stays true.
- **`n` is right even if `h` has been popped.** The clause for `PopNext` is about the memory (next of
  `h` is `n`), not about the list. It becomes a fact about the list only when `head == h`.
- **Address 0 is the end of the list, not a node.** `inv` must say that 0 is never allocated.
  Otherwise "this thread has no private node" (0) looks like a private node at address 0.
- **The trigger of a clause decides whether it is used.** A clause with the trigger `s.loc[j]` is used
  in every goal about thread `j`. A clause with the trigger `owns(s, j, a)`, for a predicate `owns` of
  your own, is used only where that term is mentioned, and you have to mention it.
- **`t.mem` or `s.mem`.** For the new state, the list has to be described in `t.mem`. `list_frame`
  carries the old list over to `t.mem`; after it, compare lists in `t.mem` only.
- **`step(t[k - 1], t[k], who[k - 1])` is not known by itself** (R7). The trigger needs `t[k - 1 + 1]`.
- **No reuse is an assumption of this model.** With a memory that hands out popped addresses again, a
  published node becomes private once more, and the clause for `PopNext` is lost: the ABA problem.
- **Safety, not progress.** Nothing here says that a push or a pop ever finishes.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim that a step does not keep | add the fact about the old state that rules the bad step out | R1 |
| "each private address has one owner" | a spec fn of one thread's state, and `forall\|i: int, j: int\| 0 <= i < j < … ==> …` with the triggers `s.loc[i]`, `s.loc[j]` | R2, W1 |
| the memory after one write | nothing: known from `m.insert(a, x)`, if `b != a` is known | R3 |
| use a `forall` hypothesis for the first address | assert its trigger term for that address | R4 |
| a `forall` hypothesis for the rest of the chain | `assert forall\|a: nat\| … implies … by { assert(<the term for the whole chain>); }` | R5, W2 |
| `abs` after a push, without its first value | `assert((seq![x] + q).drop_first() =~= q);` | R6 |
| the chain after a new first node | `assert(a == q \|\| <a is on the old chain>);` in the block | W3 |
| the step between `t[k - 1]` and `t[k]` | `assert(step(t[k - 1], t[k - 1 + 1], who[k - 1]));` | R7 |
| a claim about every state of a run | induction on `k`: the call for `k - 1`, the step, the lemma for one step | W4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
