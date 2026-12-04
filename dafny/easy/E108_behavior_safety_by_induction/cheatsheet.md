# E108 · Safe on every behavior: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `if`, sequences, `ghost predicate`,
and `opaque` with `reveal`. **New here:** induction along a sequence by a recursive lemma call at
`k - 1`, calling given lemmas as the only facts about an opaque predicate, a `forall` statement with
`ensures`, and the framework every problem of the distributed-protocols topic shares: a protocol as
a state machine (`State`, `Init`, named steps, `Next`), a safety property, an inductive invariant
with its three facts, and a behavior as a `seq<State>`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E108` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on the branch the error points to, the context does not give that `ensures` | the lemma call that supplies it on that branch (R1, R2) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | the fact the called lemma needs is not known at the call | an earlier call that supplies it, such as the recursive call (R1) or a given lemma (R2) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary `k` | the missing lemma call inside the body (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement with no `ensures` and more than one statement in its body: nothing is concluded. Warnings fail the check | add `ensures Q(k)` (R3) |

---

## Part 1 · `BehaviorSafe`

Statement: a lock server for `N = 3` clients is a state machine. A `Node` is a client id `0`, `1`
or `2`. A `State` has `free` (the server still has the lock) and `held: seq<bool>` (`held[i]`:
client `i` has it); `WF(s)` says `held` has one entry per client. `Init`: `free`, and no client
holds. Two steps, each a `ghost predicate` over the state before (`s`), the state after (`s'`) and
the client `i`: `Acquire(s, s', i)`, enabled when `free`, gives the lock to `i`; `Release(s, s',
i)`, enabled when `held[i]`, gives it back. `Next(s, s')` holds when some client takes one of the
two steps. There are no messages here: a step reads and writes the server's state directly. Later
problems of the topic add a network. `Safety(s)`: at most one client holds the lock (any two
holders are the same client).

A **behavior** is a finite run of the machine: `b: seq<State>` with `IsBehavior(b)`, which says
`b` is nonempty, `b[0]` satisfies `Init`, and `Next(b[k], b[k + 1])` for every `k` from `0` to
`|b| - 2`. `BehaviorSafe` says every state of every behavior is safe. That is what "the protocol
is safe" means.

`Safety` alone does not carry from one state to the next: a state where `free` is true but client
`0` already holds is safe, and `Acquire(1)` from it gives two holders. Such a state is unreachable,
and the invariant `Inv` says why: it adds "`free` exactly when nobody holds". `Inv` is given with
its three facts, already proved: `InitInv` (`Init(s) ⇒ Inv(s)`), `InvStep` (`Inv(s)` and
`Next(s, s')` `⇒ Inv(s')`) and `InvSafe` (`Inv(s) ⇒ Safety(s)`). `Inv` is `opaque`, so the
verifier knows nothing about it outside those lemmas: the proof combines the three facts and never
looks inside the protocol. The same proof works for any protocol with these three facts; the
medium problems of the topic ask for the three facts themselves.

### Induction along the behavior

**R1 · a recursive lemma call at a smaller index, `L(r, k - 1);`** changes the **context**: `L`'s
`ensures` at `k - 1` becomes known (the induction hypothesis), and the call must prove `L`'s
`requires` at `k - 1`. Behind `if k > 0`, `k - 1` is a valid index and smaller than `k`, so the
call terminates with no `decreases`. The `forall` in `Up2` (like the one in `IsBehavior`) already
gives the link between `r[k - 1]` and `r[k]`, with no step. Dafny's automatic induction does not
supply this hypothesis: it comes only from the call. Placeholders: `r: seq<int>` with `Up2(r)`
(every value is the one before plus 2), `0 <= k < |r|`, the lemma `R1_GrowsAt(r, k)` with
`ensures r[k] >= r[0]`.

| Experiment | Verifier |
|---|---|
| probe `assert r[k] == r[k - 1] + 2;` | ✓ known |
| probe `assert r[k - 1] >= r[0];` | ✗ unknown |
| off R1 `R1_GrowsAt(r, k - 1);` | ✗ postcondition `ensures r[k] >= r[0]` |

The first probe is the step relation at `k - 1`, known from the `requires` alone. The second is
the induction hypothesis, unknown until the call.

### Facts about an opaque predicate

**R2 · calling a given lemma, `EvenPlus2(x);`,** changes the **context**: its `requires` at `x`
is a goal at the call, and its `ensures` at `x` is known after it. For an `opaque` predicate such
calls are the only source of facts, even about a literal such as `Even(0)`, so the `requires` of
each call must come from an earlier call. Placeholders: the guide's `opaque ghost predicate
Even(x)` (`x` is even) and its lemmas `EvenZero()` (`Even(0)`), `EvenPlus2(x)` (`Even(x) ⇒
Even(x + 2)`), `EvenNotOne(x)` (`Even(x) ⇒ x != 1`), in the role of `InitInv`, `InvStep` and
`InvSafe`.

| Experiment | Verifier |
|---|---|
| probe `assert Even(0);` | ✗ unknown |
| off R2 `EvenZero();` | ✗ precondition `requires Even(x)` |
| off R2 `EvenPlus2(0);` | ✗ precondition `requires Even(x)` |

Each missing call shows up at the next call, whose `requires` it was to supply.

### From every index to the `forall`

**R3 · `forall k | R(k) ensures Q(k) { … }`** (a `forall` statement) changes the **context**: its
body proves `Q(k)` for an arbitrary `k` with `R(k)`, with any lemma calls at that `k`, and
afterwards `forall k :: R(k) ==> Q(k)` is known. With more than one statement in the body, the
`ensures` is what names the fact to conclude. Placeholders: `r: seq<int>` whose every element is
`Even`, the goal `r[k] + 2 != 1` for every index.

| Experiment | Verifier |
|---|---|
| off R3 `EvenPlus2(r[k]);` | ✗ precondition `requires Even(x)` |
| off R3 `EvenNotOne(r[k] + 2);` | ✗ forall postcondition `forall k \| 0 <= k < \|r\| ensures r[k] + 2 != 1 {` |

### Worked combination

**W1 · R1 + R2 + R3:** a counter that starts at `0` and adds `2` at every tick is never `1`. "Never
1" does not carry from one value to the next (`-1` is not `1`, and `-1 + 2` is), so the induction
carries `Even` instead. `W1_EvenAt(r, k)`: `Even(r[k])` by induction on `k` (R1), with `EvenZero`
at `k == 0` and `EvenPlus2` after the recursive call (R2). `W1_NeverOne`: one `forall` statement
calling `W1_EvenAt` and then `EvenNotOne` at `k` (R3).

| Experiment | Verifier |
|---|---|
| off W1 `EvenZero();` | ✗ postcondition `ensures Even(r[k])` |
| probe `assert Even(r[k - 1]);` | ✗ unknown |
| off W1 `W1_EvenAt(r, k - 1);` | ✗ precondition `requires Even(x)` |
| off W1 `EvenPlus2(r[k - 1]);` | ✗ postcondition `ensures Even(r[k])` |
| off W1 `W1_EvenAt(r, k);` | ✗ precondition `requires Even(x)` |
| off W1 `EvenNotOne(r[k]);` | ✗ forall postcondition `forall k \| 0 <= k < \|r\| ensures r[k] != 1 {` |

`BehaviorSafe` is W1 with `State` for `int`, `IsBehavior` for `Run0`, `Inv` for `Even`, and
`InitInv`, `InvStep`, `InvSafe` for `EvenZero`, `EvenPlus2`, `EvenNotOne`. The step lemma takes
the pair `b[k - 1], b[k]`, and `IsBehavior` supplies `Next` between them.

## Traps

- **Safety is not inductive.** Recursing on `BehaviorSafe` itself, with
  `if |b| > 1 { BehaviorSafe(b[..|b| - 1]); }`, gives "a postcondition could not be proved on this
  return path": `Safety` at the earlier states says nothing about the last one. The induction must
  carry `Inv`, and `InvSafe` converts at the end.
- **`Inv` is opaque.** `assert Inv(b[0]);` fails even though `b[0]` satisfies `Init`; call
  `InitInv(b[0])`. You may `reveal Inv();` yourself, but then you are redoing the given proofs.
- **The `forall` statement needs its `ensures`.** With two calls in the body and no `ensures`,
  Dafny warns "the conclusion of the body of this forall statement will not be known outside the
  forall statement" (plus "Could not find a trigger"), and warnings fail the check.
- **Call order inside the induction step.** The recursive call must come before `InvStep`: it
  supplies `Inv(b[k - 1])`, which `InvStep`'s `requires` needs. Without it the error is "a
  precondition for this call could not be proved" at `InvStep`.
- **`Next(b[k - 1], b[k])` needs no step.** `IsBehavior`'s `forall` gives it at `k - 1` as soon as
  `b[k - 1]` and `b[k]` appear in the proof, as they do in the call `InvStep(b[k - 1], b[k])`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a protocol | `datatype State`, `ghost predicate Init(s)`, one `ghost predicate` per step `(s, s', params)`, `Next(s, s') = (exists i: Node :: StepA(s, s', i)) \|\| …` | |
| a behavior | `b: seq<State>` with `IsBehavior(b)`: `Init(b[0])` and `Next(b[k], b[k + 1])` for all `k` | |
| the invariant's three facts | `InitInv` (Init ⇒ Inv), `InvStep` (Inv ∧ Next ⇒ Inv'), `InvSafe` (Inv ⇒ Safety) | R2 |
| Inv at index k | helper lemma, `if k == 0 { InitInv(b[0]); } else { …(b, k - 1); InvStep(b[k - 1], b[k]); }` | R1, R2, W1 |
| the induction hypothesis | a recursive call `L(b, k - 1);` behind `if k > 0` | R1 |
| facts about an opaque predicate | call the lemmas that reveal it; `assert` alone does not see inside | R2 |
| a fact at every index | `forall k \| 0 <= k < \|b\| ensures Q(k) { L1(b, k); L2(b[k]); }` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
