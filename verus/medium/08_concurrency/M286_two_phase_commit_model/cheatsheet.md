# M286 · Two-phase commit is atomic: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `requires`/`ensures`, structs, enums and `match`,
`forall`, `Seq` (`len`, indexing, `update`), `Set` (`contains`, `insert`, `len`), and recursive proof
fns with `decreases`. **New here:** a protocol written as a transition system with a `Step` enum, a
network that is a set of messages, the way from a set's size to its members, and induction over a run.

**Terms.** A **state** is one snapshot of the whole system: the memory of every node, and the
network. `init(s)` says which states a run can start in. `next(s, t, st)` says that the single step
`st` takes the system from `s` to `t`. A **run** is a start state followed by any number of steps, by
any nodes in any order; `valid_trace(tr, steps)` says that `tr` is one. An **inductive invariant** is
a predicate `inv` that holds in every start state and is kept by every step. By induction over the
run it then holds in every state of every run.

**The protocol.** One run in which everybody votes yes and participant 0 learns the result
(`-` is `None`, `T` is `Some(true)`):

| Step | `vote` | `yes` | `coord` | `dec` | new in `net` |
|---|---|---|---|---|---|
| start | - - - | {} | - | - - - | |
| `CastVote` by 0, 1 and 2 | T T T | {} | - | - - - | three `Vote` messages |
| `CountYes` of 0 and 1 | T T T | {0, 1} | - | - - - | |
| `CountYes` of 1 again (the same message arrives twice) | T T T | {0, 1} | - | - - - | |
| `CountYes` of 2 | T T T | {0, 1, 2} | - | - - - | |
| `Commit` | T T T | {0, 1, 2} | T | - - - | `Decision { commit: true }` |
| `Learn` by 0 | T T T | {0, 1, 2} | T | T - - | |

The coordinator may take `Abort` at any time before it decides, for example because a vote never
arrives. A participant that voted no may take `GiveUp` at once: with its no vote, a commit is
impossible.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M286` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `inv(t)`, with a ✔/✘ tree | some clause of `inv(t)` is not proved; `✘` marks it | find the kind of step that touches this clause, and treat it in its own case (R3) |
| precondition not satisfied at `lemma_subset_equality`, `✘` on `tmp%.len() == tmp%.len()` | the two sizes are not known to be equal there | call it only where the count is known (R3), with the right range (R1) |
| assertion failed on an `assert forall … by { … }` line | the block does not prove the claim for an arbitrary index | name the term that the hypothesis is about (R2) |
| assertion failed on an assert that a set contains `x` | the verifier knows the set's size, not its members | `lemma_subset_equality` first (R1) |
| could not prove termination, and precondition not satisfied, at a recursive call | the call is also reached at position 0, which has nothing before it | put it under `if k > 0` (R5) |
| precondition not satisfied at a lemma about one step | the state before the step is not known to satisfy the invariant, or it is the wrong step | the recursive call first (R5); step number `k - 1` (R6) |
| E0308 `mismatched types`, expected `nat`, found `int` | a `Set<nat>` is asked about an `int` | cast: `p as nat` |

In the trees Verus writes `old(t)` for the parameter `t`, `tr.index(k)` for `tr[k]`,
`s.to_iset().contains(x)` for `s.contains(x)` on a set, `clip(nat, p)` for `p as nat`, and `tmp%` for
an argument that was already computed. A chained comparison is printed with such names too:
`let tmp%% = 0 in let tmp%% = p in let tmp%% = 3 in tmp%% <= tmp%% && tmp%% < tmp%%` is just
`0 <= p < 3`. Below a failed `forall` or `match` it can mark several lines `✘`: look for the
outermost clause.

---

## Part 1 · `inv_step`

Statement: if `inv(s)` holds and the step `st` takes the system from `s` to `t`, then `inv(t)` holds.

### From a number to the members

**R1 · `lemma_subset_equality(a, b);`** (from `vstd::set_lib`) changes the **context**: when `a` is a
subset of `b` and both have the same size, then `a == b`, so every member of `b` is in `a`. Its two
`requires` are **goals** at the call. The verifier compares members by itself, but it never goes from
a size to the members. `Set::range(0, 4)` is the set {0, 1, 2, 3}, and its size is known.
Placeholders: `a: Set<nat>` with `a.len() == 4` and every member `< 4`; the claim is `a.contains(2)`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.subset_of(Set::range(0, 4)));` | ✓ known |
| probe `assert(Set::<nat>::range(0, 4).len() == 4);` | ✓ known |
| off R1 `lemma_subset_equality(a, Set::range(0, 4));` | ✗ postcondition `a.contains(2)` |
| probe `assert(a == Set::<nat>::range(0, 4));` | ✓ known |
| probe `lemma_subset_equality(a, Set::range(0, 5));` | ✗ precondition `lemma_subset_equality(a, Set::range(0, 5));` · ✘ `a.len() == tmp%.len()` |

**R2 · `assert forall|i| A(i) implies B(i) by { … }`** changes the **goal**: prove `B(i)` for one
arbitrary `i`, with `A(i)` known in the block. Here the fact that gives `B` is a `forall` about the
members of a set. The verifier uses it only for an `x` for which a term `a.contains(x)` appears, and
a goal about `v[i]` has no such term. An assert that names the term brings it in. Placeholders:
`a: Set<nat>` equal to {0, 1, 2, 3}, `v: Seq<u8>` with `v[x] == 7` for every member `x` of `a`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(a.contains(i as nat));` | ✗ assertion `assert forall\|i: int\| 0 <= i < 4 implies #[trigger] v[i] == 7 by {` |
| probe `assert(v[i] == 7);` | ✗ unknown |

### Using a step of the model

**R3 · `if a is Leave { … }`** changes the **context** inside the block: `a` is that variant, so the
`match` in the step relation is reduced to one arm, and its conditions are known. A lemma whose
`requires` hold for one kind of step only is called there. The other kinds need no code when the
verifier proves them alone. Placeholders: a bus with the seats 0 to 3; `b` and `c` are the bus
before and after the step `a`, `taken` is the set of taken seats, and the bus may `Leave` only when
`taken.len() == 4`.

| Experiment | Verifier |
|---|---|
| probe `assert(b.taken.len() == 4);` | ✓ known |
| off R3 `r1_full(b.taken);` | ✗ postcondition `a is Leave ==> b.taken.contains(2)` |
| probe `r1_full(b.taken);` | ✗ precondition `r1_full(b.taken);` · ✘ `tmp%.len() == 4` |

The last probe is the same call above the `if`, where `a` can be any kind of step.

**R4 · a set that only grows, `t == s.insert(m)`**, in the **context**: `m` is in `t`, everything
that was in `s` still is, and nothing else is. This is how a network of sent messages is modeled:
nothing is ever taken out. Inserting `m` again changes nothing, so the size grows by one only if `m`
is new. Placeholders: `s t: Set<nat>`, the new member `m`.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|x: nat\| #[trigger] t.contains(x) ==> x == m \|\| s.contains(x));` | ✓ known |
| probe `assert(t.insert(m) == t);` | ✓ known |
| probe `assert(t.len() == s.len() + 1);` | ✗ unknown |

### Worked combination

**W1 · R1 + R3 + R4:** every step keeps the bus's invariant `good`: only the seats 0 to 3 are taken,
and a bus that has left has no free seat. `Sit` and `Stand` need nothing. `Leave` turns the number 4
into "no seat is free".

| Experiment | Verifier |
|---|---|
| off W1 `lemma_subset_equality(b.taken, Set::range(0, 4));` | ✗ postcondition `good(c)` · ✘ `old(c).taken.to_iset().contains(x)` |

The bus's claim is about the set itself. The exercise's claim is about the votes of its members, so
it also needs R2.

---

## Part 2 · `inv_at`

Statement: in a run `tr` with steps `steps`, `inv(tr[k])` holds at every position `k`.

**R5 · a recursive call `l(h, k - 1);`** changes the **context**: it is the induction hypothesis, the
lemma's own `ensures` one position earlier. It has two goals of its own: the lemma's `requires` at
`k - 1`, and a smaller `decreases`. Position 0 has nothing before it, so the call sits under
`if k > 0`. Placeholders: `h: Seq<int>` starts at 0 and never goes down; the claim is `h[k] >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(h[k - 1] >= 0);` | ✗ unknown |
| off R5 `r5_never_negative(h, k - 1);` | ✗ postcondition `h[k] >= 0` |
| probe `r5_never_negative(h, k - 1);` | ✗ termination `r5_never_negative(h, k - 1);` · ✗ precondition `0 <= k < h.len()` |

The last probe is the same call above the `if`, where `k` may be 0.

**R6 · the step before position `k` has the number `k - 1`.** A fact about every step,
`forall|j| … #[trigger] acts[j]`, is used only for a `j` for which `acts[j]` appears. Naming
`acts[k - 1]`, in an assert or as an argument of a lemma call, changes the **context**: the fact
about that step is known. Placeholders: `bs` are the states of the bus during a day, and `acts[j]`
takes it from `bs[j]` to `bs[j + 1]`. A bus that has left takes no more steps, so if there is a step
after `bs[k - 1]`, the bus had not left there.

| Experiment | Verifier |
|---|---|
| off R6 `assert(moves(bs[k - 1], bs[k], acts[k - 1]));` | ✗ postcondition `!bs[k - 1].left` |
| probe `assert(moves(bs[k - 1], bs[k], acts[k]));` | ✗ unknown |

### Worked combination

**W2 · R5 + R6 + W1:** `good` holds at every moment of every day. At `k == 0` the verifier proves it
alone. Later, the recursive call gives it one step earlier, and W1 carries it over that step. The
arguments of the W1 call name `acts[k - 1]`, so no extra assert is needed.

| Experiment | Verifier |
|---|---|
| off W2 `w2_good_always(bs, acts, k - 1);` | ✗ precondition `w1_good_kept(bs[k - 1], bs[k], acts[k - 1]);` · ✘ `good(tmp%)` |
| off W2 `w1_good_kept(bs[k - 1], bs[k], acts[k - 1]);` | ✗ postcondition `good(bs[k])` |

---

## Part 3 · `atomic_commit`

Statement: the last state of every run is `safe`. A reachable state is the last state of some run, so
this is a statement about all reachable states.

**W3 · a claim about the last state of a run.** The invariant is known nowhere until W2 is called:
the call puts it into the **context** for one position. The last position is `bs.len() - 1`.
Placeholders: a day at whose end the bus has left; the claim is that seat 3 is taken.

| Experiment | Verifier |
|---|---|
| probe `assert(good(bs.last()));` | ✗ unknown |
| off W3 `w2_good_always(bs, acts, bs.len() - 1);` | ✗ postcondition `bs.last().taken.contains(3)` |
| probe `w2_good_always(bs, acts, bs.len() as int);` | ✗ precondition `0 <= k < bs.len()` |

## Traps

- **A size says nothing about members.** `s.yes.len() == 3` and "every member is `< 3`" do not give
  the verifier `s.yes.contains(0)`. `lemma_subset_equality` closes that gap (R1).
- **`Set::range(0, 3)`, not `(0, 2)`.** The upper end is not included: `range(0, 3)` is {0, 1, 2}.
- **After the lemma, `inv(t)` still fails** until some line mentions `s.yes.contains(..)` for the
  participant in question (R2). There are only three, so naming 0, 1 and 2 one by one also works.
- **`p as nat`.** `vote` is indexed by `int`, but `yes` is a `Set<nat>`: without the cast it is E0308.
- **`steps` is one shorter than `tr`.** `steps[k]` leads out of `tr[k]`; the step into `tr[k]` is
  `steps[k - 1]`.
- **A set of voters, not a counter.** Messages can arrive twice. In the table above a counter would
  reach 3 before participant 2's vote had arrived.
- **Safety, not progress.** Nothing here says that a run ever reaches a decision.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "it has `n` members, all `< n`, so it is everything" | `lemma_subset_equality(a, Set::range(0, n));` | R1 |
| use a fact about the members of a set for an index | `assert forall\|i: int\| … implies … by { assert(a.contains(i as nat)); }` | R2 |
| one kind of step needs help | `if st is V { … }` | R3 |
| what is in the network after a send | nothing: known from `net.insert(m)` | R4 |
| induction over a run | `if k > 0 { l(tr, steps, k - 1); … }` with `decreases k` | R5 |
| the step into position `k` | `steps[k - 1]`, from `tr[k - 1]` to `tr[k]` | R6 |
| the invariant in the last state | the lemma about every position, at `tr.len() - 1` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
