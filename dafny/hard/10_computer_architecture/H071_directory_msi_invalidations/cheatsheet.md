# H071 · Directory MSI with invalidation messages: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** the snooping MSI medium (M123: an inductive invariant, strengthened until it is
inductive, with a ghost `last`), behaviors and an invariant at every index of a run, proved by
induction on the index and lifted by a `forall` statement (E108), and Dafny basics: lemmas, datatypes and datatype update `d.(f := v)`, `match`, sets and set
operators. **New here:** a protocol with transient states and messages in flight, an invariant
that ties the network to the caches and the directory, a counter that must equal the size of a
set (set comprehensions, set equations, sizes), and one lemma per action, dispatched by `match`.

**Symbols.** The model is a textbook directory protocol (Sorin, Hill and Wood, *A Primer on
Memory Consistency and Cache Coherence*, ch. 8) cut down to one memory word, N = `|st|` caches,
one write request at a time, and a reliable, unordered network.

| Name | Meaning |
|---|---|
| `st[j]` | cache `j`'s state: `I` (no copy), `S` (a read-only copy), `M` (the only copy, writable), `IM` (transient: it asked for M and waits for the grant; it may not read) |
| `data[j]` | cache `j`'s copy of the word; meaningless in `I` and `IM` |
| `mem` | memory's copy |
| `last` | a `ghost` field: the value of the most recent store. No hardware holds it; it says what "the right value" is |
| `dir.sharers` | the caches the directory counts as `S` |
| `dir.owner` | `Some(j)` when cache `j` holds `M`, else `None` |
| `dir.busy` | `Some(c)` while the directory serves a write request from `c`; `GetS`, `GetM` and `Evict` wait meanwhile |
| `dir.acks` | how many acknowledgements the directory still waits for |
| `net` | the set of messages in flight: `Inval(j)` ("cache j, drop your copy") and `Ack(j)` ("cache j has dropped it"). A set: at most one copy of each message |
| `WF(s)` | `data` and `st` have the same length, and the directory's indices are below `\|st\|` |
| `GetS`, `GetM`, `Evict`, `DeliverInv`, `DeliverAck`, `Grant`, `Store` | the actions, each a predicate on the state before (`s`) and after (`s'`); see the GOAL |
| `Next(s, s', step)` | one action, chosen by `step` |
| `CanRead(s, c)` | `c` is in `S` or `M`: a load hits and returns `data[c]` |
| `Safe(s)` | SWMR (single writer, many readers: if some cache is M, every other cache is I) and every load returns `last` |
| `IsBehavior(b, steps)` | `b` is a run: `b[0]` satisfies `Init`, and `b[i]` steps to `b[i + 1]` by `steps[i]` |

An **inductive invariant** `Inv` holds at `Init`, is kept by every action, and implies `Safe`.
Then every state of every behavior is `Safe` (`AlwaysSafe`). Here only `Init`, the actions and
`Safe` are given: `Inv` is yours, and the milestones are the obligations over it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H071` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, with related locations "this is the postcondition that could not be proved" (`ensures Inv(s')`) and "this proposition could not be proved" (a line inside `Inv`) | that **conjunct** of `Inv` fails after the action of the milestone it is reported in. Inside a `match` or an `if`, the error sits at the case or branch it belongs to | a conjunct that holds it up (a counterexample to induction shows which), or a set equation in that action's lemma (R2, R3) |
| possible violation of postcondition of forall statement (related location: a part of `Safe` or `WF`) | the `forall` statement's body does not give its `ensures` at an arbitrary index: `Inv` is too weak to imply that part of `Safe`, or the lemma call is missing | strengthen `Inv`, or call the lemma in the body (R7) |
| assertion might not hold | the asserted set equation (or membership) is not known: `Inv` lacks a fact it needs, often that every message names a real cache | the missing conjunct |
| value does not satisfy the subset constraints of 'nat', at `Inval(j)` or `Ack(j)` inside a `forall` | the bound variable `j` has no type, and a use such as `j < \|s.st\|` made it an `int`; the fields of `Inval` and `Ack` are `nat` | write `forall j: nat ::` (R4) |
| a precondition for this call could not be proved (related location: a conjunct of `Inv`) | the caller does not know `Inv` of the state it passes | the recursive call that gives it (R6) |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'j' | a comprehension over `nat` with no bound such as `0 <= j < \|s.st\|` or `j in A` | add the bound |
| Verification out of resource | the goal is too big for the budget | split the lemma, one lemma per action |

---

## Part 1 · `Inv`

Statement: yours. A predicate that holds at `Init`, is kept by every action, and gives `Safe`.
The SKELETON lists five roles. Four are like the snooping medium's (well-formedness, the
directory agreeing with the caches, the modes excluding each other, the values). The new one is
the count: `acks` must equal the number of caches whose ack is still owed, and a number of caches
is the size of a set you define.

### The counted set

**R1 · `set k | k in A :: F(k)`** (a set comprehension with a term) changes the **context**: `y`
is a member exactly when `y == F(k)` for some `k` in `A`. The membership of `F(x)` for a given
`x` in `A`, and facts about every member, are known by themselves. The **size** is not: the
verifier has no rule for the size of a comprehension, even when `F` is a constructor (so it
cannot see that `F` is one-to-one). The exercise's `GetM` sends such a set of messages.
Placeholders: `A: set<nat>`, `x in A`, `T` the set of `Ask(k)` for `k` in `A`.

| Experiment | Verifier |
|---|---|
| probe `assert Ask(x) in T;` | ✓ known |
| probe `assert Reply(x) !in T;` | ✓ known |
| probe `assert forall m :: m in T ==> m.Ask? && m.k in A;` | ✓ known |
| probe `assert \|T\| == \|A\|;` | ✗ unknown |

The last probe is why `Inv` should count **caches**, not messages: `acks == |s.net|` is true, but
`GetM` would then need the size of its set of `Inval`s, which takes an induction over `A`.

## Part 2 · `GetMOk` (milestone)

Statement: `Inv(s)` and `GetM(s, s', c)` give `Inv(s')`. `GetM` writes `acks := |others|`, the size
of a set built with `-`, while your count is the size of a comprehension.

**R2 · `assert A == B;` on sets** changes the **context**. The verifier proves a set equation
member by member, and afterwards `A` and `B` are interchangeable: every fact about `|B|` is a fact
about `|A|`. It is how a size reaches a comprehension, whose size is otherwise unknown (R1).
Placeholders: `A: set<nat>` with every member below `n`.

| Experiment | Verifier |
|---|---|
| off R2 `assert (set k \| 0 <= k < n && k in A) == A;` | ✗ postcondition `ensures \|set k \| 0 <= k < n && k in A\| == \|A\|` |

## Part 3 · `DeliverOk` (milestone)

Statement: either delivery keeps `Inv`. `DeliverInv` changes a message's kind and leaves the count;
`DeliverAck` counts down by one.

**R3 · sizes of `A + {x}` and `A - {x}`** change the **context**: they are known by themselves
once the verifier knows whether `x` is in `A`, and `|A| == 0` gives `A == {}`. So when a counted
set gains or loses one element, write it as a set equation and the size follows. The guide counts
**up** (a reply arrives, the count grows); the exercise's `DeliverAck` counts down: write the set
equation the other way round. Placeholders: `A: set<nat>`, `x: nat`; desks `d`, `d'` where `d'`
has exactly one more `Reply`, for ticket `k`.

| Experiment | Verifier |
|---|---|
| probe `assert x !in A ==> \|A + {x}\| == \|A\| + 1;` | ✓ known |
| probe `assert x in A ==> \|A - {x}\| == \|A\| - 1;` | ✓ known |
| probe `assert \|A\| == 0 ==> A == {};` | ✓ known |
| probe `assert \|A + {x}\| == \|A\| + 1;` | ✗ unknown |
| off R3 `assert Answered(d') == Answered(d) + {k};` | ✗ postcondition `ensures \|Answered(d')\| == \|Answered(d)\| + 1` |

## Part 4 · `GrantOk` (milestone)

Statement: `Grant` keeps `Inv`. After it the directory is not busy (`busy == None`, and the
requester is the owner), so whatever your `Inv` says about the network while the directory is not
busy must follow from `acks == 0`.

**R4 · mentioning a membership term, `assert forall k: nat :: P(k) ==> k in A;`,** changes the
**context**. From a zero count the verifier knows `A == {}` (R3). To rule out one particular
element it must see that element as a candidate member of `A`, and it never invents that term.
The assert puts `k in A` in front of it for every `k` with `P(k)`. Give the bound variable its
type: with no type, Dafny takes it from the variable's uses, and `k < d.n` makes `k` an `int`,
so `Reply(k)` (whose field is a `nat`) fails "value does not satisfy the subset constraints of
'nat'" (the second probe). Placeholders: a desk `d` with `DOk(d)` and a zero count.

| Experiment | Verifier |
|---|---|
| probe `assert Answered(d) == {};` | ✓ known |
| probe `assert forall k :: Reply(k) in d.notes ==> k < d.n;` | ✗ unknown (the error is "value does not satisfy the subset constraints of 'nat'", at `Reply(k)`) |
| probe `assert forall k: nat :: Reply(k) in d.notes ==> k < d.n;` | ✓ known |
| off R4 `assert forall k: nat :: Reply(k) in d.notes ==> k in Answered(d);` | ✗ postcondition `ensures forall k :: Reply(k) !in d.notes` |

The guide's goal names one kind of note. In the exercise the goal is `s.net == {}` (if that is
how your not-busy conjunct reads), a fact about **every message**: quantify the assert the same
way, over `m in s.net`, and name the cache each message belongs to (`m.dst` or `m.src`). The
GrantOk SKELETON gives the measured cases.

## Part 5 · `InvStep` (milestone)

Statement: every action keeps `Inv`. Each action that needs a step has its own milestone; this
lemma dispatches.

**R5 · `match a { case C(x) => … case _ => }` in a lemma** changes the **goal list**: one goal per
case, each knowing `a == C(x)`, so the action's predicate unfolds to that case only. A failing
`ensures` is reported at the case it belongs to. A lemma call in one case adds its `ensures` to
that case only; `case _ =>` collects every constructor not listed. Placeholders: desks `d`, `d'`,
a step `a` that is not `Open`.

| Experiment | Verifier |
|---|---|
| off R5 `R3_grow(d, d', k);` | ✗ postcondition `case Answer(k) =>` |
| probe `assert d' == d;` | ✓ known |

### Worked combination

**W1 · R2 + R3 + R5: every desk step keeps `DOk`.** One case per step that changes the notes, each
naming the new counted set as a set equation: unchanged by `Open` (R2), one element more after
`Answer` (R3). `Look` needs nothing.

| Experiment | Verifier |
|---|---|
| off W1 `assert Answered(d') == Answered(d);` | ✗ postcondition `case Open(k) =>` |
| off W1 `assert Answered(d') == Answered(d) + {k};` | ✗ postcondition `case Answer(k) =>` |

The exercise puts each case's steps in a milestone of its own and calls it from the case.

## Part 6 · `BehaviorInv` (milestone)

Statement: `Inv` holds at every state of a behavior. `{:induction false}` is on it, so the
recursive call is the proof.

**R6 · a recursive lemma call at `i - 1`** changes the **context**: the lemma's `ensures` at `i - 1`
is known, an induction hypothesis you wrote. `{:induction false}` turns off Dafny's own induction,
so the call is the whole proof. Placeholders: a run `r` of desks with actions `acts`, an index
`i < |r|`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_count(r, acts, i - 1);` | ✗ postcondition `ensures r[i].n == r[0].n` |

W2 (in Part 7) runs this induction with W1 across the last step, as `BehaviorInv` does with
`InvStep`.

## Part 7 · `AlwaysSafe`

Statement (frozen): every state of every behavior is `Safe`.

**R7 · `forall i | R(i) ensures Q(i) { L(i); }`** changes the **context**: it proves `Q(i)` for an
arbitrary `i` from the lemma call, then `forall i :: R(i) ==> Q(i)` is known. It turns a lemma
about one index into a fact about every index. Placeholders: a run `r` with actions `acts`.

| Experiment | Verifier |
|---|---|
| off R7 `R6_count(r, acts, i);` | ✗ forall postcondition `forall i \| 0 <= i < \|r\| ensures r[i].n == r[0].n {` |

### Worked combination

**W2 · R6 + R7 + R4 + W1: the desk's invariant along a run, then a consequence.** `W2_ok` is the
induction (R6), with W1 across the last step. `W2_quiet` lifts it to every index (R7), and at each
index R4 turns `DOk` and a zero count into "no `Reply` in flight".

| Experiment | Verifier |
|---|---|
| off W2 `W2_ok(r, acts, i - 1);` | ✗ precondition `forall m :: m in d.notes ==> m.k < d.n` · ✗ precondition `d.answered == \|Answered(d)\|` |
| off W2 `W1_step(r[i - 1], r[i], acts[i - 1]);` | ✗ postcondition `ensures DOk(r[i])` |
| off W2 `W2_ok(r, acts, i);` | ✗ precondition `forall m :: m in d.notes ==> m.k < d.n` · ✗ precondition `d.answered == \|Answered(d)\|` |
| off W2 `R4_none(r[i]);` | ✗ forall postcondition `forall i \| 0 <= i < \|r\| && r[i].answered == 0 ensures forall k :: Reply(k) !in r[i].notes {` |

In the exercise, `Inv ==> Safe` needs no step once `Inv` is right, so `AlwaysSafe`'s body is the
`forall` statement with the `BehaviorInv` call.

## Traps

- **`Inval`, not `Inv`.** The message that drops a copy is `Inval(j)`, because `Inv` is the
  invariant.
- **Count caches, not messages.** `acks == |s.net|` is true in every reachable state, but `GetM`
  adds a comprehension of messages whose size the verifier cannot compute (R1's last probe): with
  it, `GetMOk` fails at that conjunct, and fixing it takes an induction over the set of sharers.
  The size of a set of cache indices transfers by one set equation (R2).
- **Bound a comprehension.** The guide's `Answered` without its bound, `set k | Reply(k) in
  d.notes`, is rejected before verification: "the result of a set comprehension must be finite,
  but Dafny's heuristics can't figure out how to produce a bounded set of values for 'k'". A
  membership in a set of messages does not bound the index; a range such as `0 <= k < d.n` does.
  A bound of your own then needs `Inv` to say every message names an index inside it.
- **Type the bound variable: `forall j: nat ::`.** With no type, a quantified variable gets its
  type from its uses. `forall j :: Inval(j) in s.net ==> j < |s.st|` makes `j` an `int` (the
  comparison with `|s.st|`), and then `Inval(j)` fails "value does not satisfy the subset
  constraints of 'nat'". Every `forall` whose variable is passed to `Inval`, `Ack` (or the
  guide's `Reply`) should say `j: nat` (R4's probes).
- **Quantify the GrantOk assert like its goal.** `s.net == {}` is about every message, so an
  assert over `m in s.net` covers it whatever else your `Inv` says. An assert over `j: nat` per
  kind was measured to fail `s.net == {}` when the bound on messages is also written per kind,
  and whether an Inval-only assert suffices depends on the rest of `Inv`. Cover both kinds.
- **`<==>` binds more loosely than `==>`.** `forall k :: 0 <= k < n ==> P(k) <==> Q(k)` parses as
  `(0 <= k < n ==> P(k)) <==> Q(k)`, which also speaks about every `k` out of range (there it says
  `Q(k)`). Parenthesise the equivalence: `0 <= k < n ==> (P(k) <==> Q(k))`.
- **The sharers set is not the S caches.** `GetM` empties `sharers` at once, but a sharer stays S
  until its `Inval` arrives. A conjunct "S exactly at the sharers" fails at `GetM`.
- **One ack at a time.** Nothing in `Inv` says a cache cannot have an `Inval` and an `Ack` in flight
  together until you say it, and without it `DeliverAck` could count down while the cache still
  owes the ack.
- **An error in `GrantOk` is often about the count.** Without the count conjunct, the only error
  is the not-busy conjunct in `GrantOk`: `Grant` cannot know the network is empty.
- **`{:induction false}` on `BehaviorInv`.** It turns off Dafny's automatic induction, so the
  recursive call is the proof. Keep it on any recursive lemma you add.
- **Milestones are optional.** They fit an `Inv` with a counted set of caches. If yours differs,
  change or delete them; only `AlwaysSafe` is frozen.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: a missing `Inv` conjunct, a missing set equation, or a missing lemma call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a set of indices with a property | `set j \| 0 <= j < n && P(j)` (bounded) | R1 |
| a set of messages | `set j \| j in A :: Inval(j)` (members known, size not) | R1 |
| a counter equals a set's size | `d.answered == \|Answered(d)\|`, `Answered` a ghost function | R1 |
| move a size onto a comprehension | `assert (set k \| 0 <= k < n && k in A) == A;` | R2 |
| a set gained (or lost) one element | `assert Answered(d') == Answered(d) + {k};` | R3 |
| known sizes | `\|A + {x}\| == \|A\| + 1` when `x !in A`; `\|A - {x}\| == \|A\| - 1` when `x in A`; `\|A\| == 0 ==> A == {}` | R3 |
| empty count, so no such note | `assert forall k: nat :: Reply(k) in d.notes ==> k in Answered(d);` | R4 |
| a quantified index passed to a `nat` field | `forall j: nat :: Inval(j) in s.net ==> …` (no type: a `j < n` makes it `int`) | R4 |
| empty count, so an empty set of messages | quantify over `m in s.net`, as the goal `s.net == {}` does | R4 |
| one lemma per action | `match step { case C(x) => COk(s, s', x); … case _ => }` | R5 |
| an invariant at every state of a run | `lemma {:induction false} L(b, steps, i) … { if i > 0 { L(b, steps, i - 1); Step(…); } }` | R6 |
| a lemma at every index | `forall i \| 0 <= i < \|b\| ensures Q(b[i]) { L(b, steps, i); }` | R7 |
| find the conjunct an action breaks | read "this proposition could not be proved" in the milestone of that action | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
