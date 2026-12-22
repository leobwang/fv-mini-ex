# M106 · Reader-writer lock on one atomic word: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, recursive spec fns with
`decreases`, `assert`, `forall`, `&&&`/`|||` lists, `int`/`nat`, `Seq` (`s[i]`, `s.len()`,
`s.last()`). **New here:** a state machine as spec fns with an inductive invariant, `drop_last` and
`update` on a `Seq`, induction by a lemma that calls itself, what one `update` does to a recursive
total, and bounds that follow because a `nat` is never negative.

**Terms.** A **state machine** here is a type of states, a predicate `init` for the start states and
a relation `step(s, t, i)`: "one action of thread `i` can turn `s` into `t`". An action is **atomic**:
no other thread can act in the middle of it. A thread's **program counter** `pc[i]` says which part
of its code it is in. A **compare-and-swap** (CAS) is one atomic action on a word: if the word holds
the expected old value, write the new one, otherwise change nothing. The memory model is
**sequentially consistent**: all threads see one common order of the actions. So one sequence of
steps describes a whole run. An **inductive invariant** is a predicate that holds in every start
state and that every step keeps. So it holds in every reachable state, whatever order the threads act
in. A property that follows from it (here: exclusion) then holds in every reachable state too.

**Why count.** Every clause of the invariant except the range of `pc` is about the *number* of
readers or writers, because the word `w` stores a number and no names. Lemmas about that
number after one thread moves are the whole work here.

**The two `Seq` operations.** `v.update(k, y)` is `v` with entry `k` replaced by `y`: the same length,
every other entry unchanged. `v.drop_last()` is `v` without its last element, one shorter.

**`#[trigger]` in `inv`.** A **trigger** is the term that makes the verifier use a `forall` fact.
`#[trigger] s.pc[i]` marks that term: the range `0 <= s.pc[k] <= 2` becomes known for an index `k`
when `s.pc[k]` appears in what the verifier is working on. You do not need to write one here.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M106` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a lemma call (R1, W2) or an `=~=` assert (R2, R3) that supplies the missing fact |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known for these arguments | check the index range, or put the call under the `if` that makes it true |
| could not prove termination, at a call of the lemma inside itself | the argument is not known to be shorter | call it on `v.drop_last()`, only where `v.len() > 0` is known (R1) |
| recursive function must have a decreases clause | the lemma calls itself and has no `decreases`; Verus stops before verifying | add `decreases v.len()` |
| assertion failed | the asserted fact is not known there | for `=~=`: some entry or the length differs, often because an index range is missing |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` lines: they name the count for which a lemma call is missing |
| error[E0283]: type annotations needed, on a literal | the type of a bare `1` in `if … { 1 } else { 0 }` is not known | write `1int` |

In the trees Verus writes `v[k]` as `v.index(k)`, `old(s)` for a parameter `s` (its value never
changes here), and `-1` as `0 - 1`.

---

## Part 1 · `inv_init`

Statement: in a start state (`w == 0`, every thread idle) the invariant holds. The part that is not
automatic: `count(s.pc, 1)` and `count(s.pc, 2)` are 0, for any number of threads.

**R1 · a lemma that calls itself** changes the **context**: the call gives the lemma's `ensures` for
the shorter sequence. This is the induction hypothesis. The recursive spec fn unfolds one level by
itself, which links the two lengths. `decreases v.len()` adds the **goal** that the argument gets
shorter, and the call's `requires` is a goal too: a `forall` over all entries of `v` gives it for
`v.drop_last()` without help. The empty sequence needs no step. Verus never does an induction by
itself. Placeholders: `v: Seq<nat>` with every entry 3, `total(v)` the sum of its entries.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| 0 <= k < v.drop_last().len() ==> v.drop_last()[k] == 3);` | ✓ known |
| probe `assert(total(v.drop_last()) == 3 * (v.len() - 1));` | ✗ unknown |
| off R1 `r1_induction(v.drop_last());` | ✗ postcondition `total(v) == 3 * v.len()` |

## Part 2 · `inv_step`

Statement: if `inv(s)` holds and one action of thread `i` turns `s` into `t`, then `inv(t)` holds.
The action changes one entry of `pc`, so you need the count of an updated sequence.

### One update, seen from the end of the sequence

**R2 · `assert(v.update(v.len() - 1, y).drop_last() =~= v.drop_last());`** changes the **context**.
Unfolding `total` of the updated sequence produces `total(v.update(..).drop_last())`. The verifier
does not see by itself that this shorter sequence is `v.drop_last()`. `=~=` makes it compare the two
element by element (extensionality), and afterwards they are equal. Placeholders: `v: Seq<nat>`, not
empty, and the new last entry `y`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.update(v.len() - 1, y).last() == y);` | ✓ known |
| off R2 `assert(v.update(v.len() - 1, y).drop_last() =~= v.drop_last());` | ✗ postcondition `total(v.update(v.len() - 1, y)) == total(v) - v.last() + y` |

**R3 · `assert(v.update(k, y).drop_last() =~= v.drop_last().update(k, y));`** changes the **context**
in the same way when `k` is not the last index: the last entry stays, and the shorter sequence is
itself an update, of `v.drop_last()`. That is the form in which a lemma about updates can be called
again. Placeholders: `v: Seq<nat>`, `0 <= k < v.len() - 1`, the new entry `y`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.update(k, y).last() == v.last());` | ✓ known |
| off R3 `assert(v.update(k, y).drop_last() =~= v.drop_last().update(k, y));` | ✗ postcondition `total(v.update(k, y)) == total(v.drop_last().update(k, y)) + v.last()` |

### A step that may be one of several actions

**R4 · a step relation in `requires`** changes the **context**: it is a disjunction, so the verifier
knows that one of the actions happened and not which one. What every action gives is known without a
case split. In particular, the new entry can be read from the next state, `q.held[k]`, whichever
action it was. There is no step to toggle. Placeholders: a pool `p` with `free` pages, where worker
`k` holds `held[k]`; `grab` takes two pages, `give_back` returns all; `q` is the next pool.

| Experiment | Verifier |
|---|---|
| probe `assert(q.held == p.held.update(k, q.held[k]));` | ✓ known |
| probe `assert(q.held == p.held.update(k, 0));` | ✗ unknown |
| probe `assert(grab(p, q, k) ==> q.held[k] == p.held[k] + 2);` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3:** what one update does to the total, `total(v) - v[k] + y`. If `k` is the last
index, one unfolding and R2 are enough. Otherwise R3 turns the shorter sequence into an update, and
the lemma's call to itself gives its total.

| Experiment | Verifier |
|---|---|
| off W1 `assert(v.update(k, y).drop_last() =~= v.drop_last());` | ✗ postcondition `total(v.update(k, y)) == total(v) - v[k] + y` |
| off W1 `assert(v.update(k, y).drop_last() =~= v.drop_last().update(k, y));` | ✗ postcondition `total(v.update(k, y)) == total(v) - v[k] + y` |
| off W1 `w1_total_update(v.drop_last(), k, y);` | ✗ postcondition `total(v.update(k, y)) == total(v) - v[k] + y` |

In your lemma an entry adds 1 or 0 to the count, not its own value. So where W1 subtracts `v[k]` and
adds `y`, you subtract and add an `if … { 1int } else { 0 }`.

**W2 · R4 + W1:** every action keeps the invariant `free + total(held) == cap`. One lemma call covers
both actions, because its new value is `q.held[k]`. A call with the literal `0` helps only for
`give_back`, so `balanced(q, cap)` is still unknown after it.

| Experiment | Verifier |
|---|---|
| probe `assert(total(q.held) == total(p.held) - p.held[k] + q.held[k]);` | ✗ unknown |
| probe `w1_total_update(p.held, k, 0); assert(balanced(q, cap));` | ✗ assertion `assert(balanced(q, cap));` |
| off W2 `w1_total_update(p.held, k, q.held[k]);` | ✗ postcondition `balanced(q, cap),` · ✘ `old(q).free + total(old(q).held) == old(cap)` |

The exercise's invariant has two counts, so it needs one call for each.

## Part 3 · `exclusion`

Statement: in a state with `inv(s)`, if thread `i` writes and `j` is another thread, then `j` is idle.
`inv` leaves three values for `pc[j]`; the counts rule out two of them.

**W3 · W1 twice:** from the total to single entries. The lemma says what the total becomes when an
entry is set to 0, and that total is a `nat`, so it is `>= 0`. Hence the entry was at most the old
total. For a second entry, start the second update from the sequence in which the first is already 0:
then both have left the total. Two updates that both start from `v` say something about each entry
alone, and nothing about the two together. Placeholders: `v: Seq<nat>` with `total(v) <= 5`,
`v[i] == 3`, `i != j`; the goal is `v[j] <= 2`.

| Experiment | Verifier |
|---|---|
| off W3 `w1_total_update(v, i, 0);` | ✗ postcondition `v[j] <= 2` |
| probe `assert(total(v) >= 3);` | ✓ known |
| probe `assert(v.update(i, 0)[j] == v[j]);` | ✓ known |
| probe `assert(v[j] <= 2);` | ✗ unknown |
| off W3 `w1_total_update(v.update(i, 0), j, 0);` | ✗ postcondition `v[j] <= 2` |

In the exercise, this proof takes no step of the lock: the updated sequences are only arguments that
make the lemma say what you need. You may still read the first one as a state: `s.pc.update(i, 0)` is
the `pc` after the writer `i` releases the lock.

## Traps

- **A literal in `if … { 1 } else { 0 }`** in your lemma's `ensures` gives E0283 "type annotations
  needed". Write `1int` in the first branch.
- **The lemma needs `0 <= i < pc.len()`** in its `requires`. Without it, both `=~=` asserts fail, and
  so does the termination check.
- **Do not write one call per action.** `t.pc[i]` is the new value in all four (R4). Literal values
  work only inside a case split on the action.
- **One call per count.** `inv` mentions `count(.., 1)` and `count(.., 2)`, and a call about one says
  nothing about the other. The `✘` lines show which one is missing.
- **In `exclusion`, the second call starts from `s.pc.update(i, 0)`.** On `s.pc` it only repeats that
  there is at least one writer (W3).
- **An `=~=` assert speaks about sequences, not counts.** Write it on `drop_last()` of the updated
  sequence, exactly as the unfolding of `count` produces it.
- **`-1` is not a number of readers.** In `inv`, `w == -1` and `w >= 0` are separate cases; the
  counts are `nat`s and can never equal -1.
- **This is a model.** The proofs say nothing about compiled code, weak memory, or whether a waiting
  writer ever gets in: a stream of readers can keep it out forever.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a recursive spec fn for every length | `proof fn l(v: ..) … decreases v.len() { if v.len() > 0 { l(v.drop_last()); } }` | R1 |
| an update of the last entry, unfolded | `assert(v.update(v.len() - 1, y).drop_last() =~= v.drop_last());` | R2 |
| an update further left, unfolded | `assert(v.update(k, y).drop_last() =~= v.drop_last().update(k, y));` | R3 |
| the new entry, whichever action happened | `q.held[k]`, read from the next state | R4 |
| what one update does to a total | case split on `k == v.len() - 1`, then R2, or R3 and the lemma itself | W1 |
| an invariant kept by a step | one call of the update lemma per total in the invariant | W2 |
| a bound on one entry from the total | the update lemma with new value 0; the result is a `nat` | W3 |
| a bound on two entries together | a second call, on `v.update(i, 0)` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
