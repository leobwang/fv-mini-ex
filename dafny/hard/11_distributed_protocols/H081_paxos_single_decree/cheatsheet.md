# H081 · Single-decree Paxos agreement: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1 is the
predicate `GarageInv` and the lemma after it; W1 and W2 are the machines `Lanes` and `Jumper` with
their step lemmas). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequence update `s[i := v]`, sets, `exists` and `forall`, forall statements; a
protocol as a ghost state machine (`Init`, named steps, `Next`) and the three obligations of an
inductive invariant (M127, M130); the induction over a behavior (E108); two majorities of three
meet (E110); and H073's `Blocks`, `NoneChoosable`, `SafeAt` and its case split on the highest
reported ballot. **New here:** designing a Paxos invariant yourself, by strengthening it at each
counterexample to induction; a summary predicate "the highest vote below a bound" over an
`Option`, used at two bounds; carrying a nested quantified fact (`SafeAt`) across a step by
mentioning its old instance; splitting on an `exists` and naming its witnesses with a typed `:|`
so a lemma can be called at them; and ending a case by contradiction by mentioning the right
instance of a `forall` fact.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H081` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `InvStep` (+ related location "this proposition could not be proved" at one conjunct of `Inv`) | some step, from a state your `Inv` allows, breaks that conjunct. The state may be one no run reaches: a counterexample to induction | find the step and the bad old state; add a conjunct that rules the state out (R1) |
| a precondition for this call could not be proved, at `SafeAtStays` or `QuorumBlocks` in `ProposeSafe` (+ related location at its `requires`) | `Inv` does not give the reported vote's `SafeAt`, or does not rule out a vote of a member of `q` at `bb` | the report and vote conjuncts (roles 2, 3, 6 of the SKELETON) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary bound values | a term that makes a known `forall` fact fire (R3, R5), or a lemma call (W1) |
| the same, with related location the forall line of `NoneChoosable` | the verifier never connected the goal to an old `NoneChoosable` or `SafeAt` fact | mention the old instance: `assert NoneChoosable(s, bb, w);` (R3) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` whose `exists` is not known, e.g. naming a `Propose` step's parameters when `Next` may be another step | put the `:\|` inside `if exists … { }` (R4) |
| five errors, and more after fixing them | Dafny lists at most five errors per lemma | fix those, re-run, read the next ones |

---

## Part 1 · `Inv`

Statement: three acceptors `0, 1, 2`. Acceptor `a` has `maxBal[a]` (the highest ballot it
promised or voted at) and `lastVote[a]` (`None`, or `Some(Vote(k, w))`: its latest vote, value `w` at ballot
`k`). `net` is the set of every message ever sent: promises `OneB(a, b, r)` (phase 1b, `r` the
reported `lastVote`), proposals `TwoA(b, v)` (phase 2a) and votes `TwoB(a, b, v)` (phase 2b).
`Promise`, `Propose` and `Accept` are the three steps; `Safety` says two chosen values are equal.
`Inv` is yours: its body is `true` in the stub. `Safety` holds on every run but is not inductive,
so `Inv` is `Safety`'s reason (every proposal is `SafeAt`) plus the facts that make it inductive.

**R1 · a strengthening conjunct** changes the **context** and the **goal** of the step lemma. The
lemma may assume the conjunct of the old state (context), and must prove it again of the new state
(goal). A property that holds on every run can still fail the step lemma: from a state the
invariant allows but no run reaches, one step breaks it. That state is a counterexample to
induction, and the error's related location names the conjunct that broke. The fix is a fact about
the old state that rules the bad state out, written as a new conjunct; it must itself be kept by
every step. Placeholders: the guide's `Garage(next, tickets, paid)`, with steps `Print` (prints
ticket `next`) and `Pay(t)` (pays a printed ticket); the wanted property is "every paid ticket is
below `next`".

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall t :: t in g.tickets ==> t < g.next)` | ✗ postcondition `&& (forall t :: t in g.paid ==> t < g.next)` |
| probe `assert Pay(Garage(0, {5}, {}), Garage(0, {5}, {5}), 5);` | ✓ known |
| probe `assert GarageInv(Garage(0, {5}, {}));` | ✗ assertion `&& (forall t :: t in g.tickets ==> t < g.next)` |

The first probe is the counterexample to induction: from `Garage(0, {5}, {})` (nothing paid, so the
wanted property holds) `Pay` pays ticket 5, which is not below `next = 0`. The second shows the
strengthened invariant excludes that state, at the new conjunct. In the exercise, "every vote is at
most its voter's `maxBal`" (role 4) plays "every printed ticket is below `next`".

**R2 · a summary predicate at a bound** changes the **goal** when the bound moves.
`TopBelow(xs, bound, o)` says `o` is the largest member of `xs` below `bound`, and `Nothing` when no
member is below it: one conjunct per case of `o`, the `Just` case reading `o.get` only under
`o.Just?`. Moving the bound up from `top + 1` to a `bound` above `top` is safe only when nothing in
`xs` lies in between: without "nothing in `xs` is above `top`" both conjuncts fail. The `Just`
case's own bound moves up by itself (the first probe). Placeholders: `xs: set<int>`, `top`,
`bound`, `o: Maybe<int>` (the guide's option type, `Nothing | Just(get)`).

| Experiment | Verifier |
|---|---|
| off R2 `requires forall x :: x in xs ==> x <= top` | ✗ postcondition `o == Nothing ==> forall x :: x in xs ==> x >= bound` · ✗ postcondition `o.Just? ==> o.get < bound && o.get in xs` |
| probe `assert o.Just? ==> o.get < bound;` | ✓ known |
| probe `assert o == Nothing ==> xs == {};` | ✓ known |

In the exercise the summary is "`r` is acceptor `a`'s highest vote below `bound`" (H3 calls it
`HighestBelow`). It is used at two bounds: one with `r = lastVote[a]` (role 5), and `b` with the
report `r` of a promise `OneB(a, b, r)` (role 6). A `Promise` to `b` moves role 5's bound to role
6's: R2's situation, with role 4 as the "nothing above" fact.

### Worked combination

**W2 · R1 + R2:** an invariant built on a summary predicate. A high jumper `Jumper(bar, jumps,
last)`: `Raise(h)` sets the bar higher; `Clear(h)` clears a height `h` at or above the bar, which
moves the bar to `h` and makes `last` `Just(h)`. "`last` is the highest jump" is `TopBelow` at
bound `bar + 1`. `Raise` moves that bound up, which (R2) needs "no jump is above the bar": a
strengthening conjunct (R1). With it, `W2_step` needs no body.

| Experiment | Verifier |
|---|---|
| off W2 `&& (forall x :: x in J.jumps ==> x <= J.bar)` | ✗ postcondition `o == Nothing ==> forall x :: x in xs ==> x >= bound` · ✗ postcondition `o.Just? ==> o.get < bound && o.get in xs` |
| probe `assert Raise(Jumper(0, {5}, Nothing), Jumper(6, {5}, Nothing), 6);` | ✓ known |
| probe `assert JumperInv(Jumper(0, {5}, Nothing));` | ✗ assertion `&& (forall x :: x in J.jumps ==> x <= J.bar)` |

The jumper is one acceptor: `bar` plays `maxBal[a]`, `Raise` plays `Promise`, `Clear` plays
`Accept` (at a ballot `>= maxBal[a]`), and `last` plays `lastVote[a]`. With roles 4 to 6 in your
`Inv`, `Promise` and `Accept` keep them with no help, and `InitInv` needs no body.

## Part 2 · `ProposeSafe`

Statement: a `Propose(b, v, q, r)` step's new proposal is `SafeAt(s', b, v)`. This is H073's
`ValueSelection`, with each member's report `r[a]` read from its promise `OneB(a, b, r[a])` in
`net`, which role 6 turns into facts about its votes. One `(bb, w)` at a time, split on whether the
highest reported ballot `k` is above `bb`.

**R3 · `assert Beaten(t, d);` inside a forall statement** changes the **context**. A known fact
`BeatenBelow(t, b)` is a `forall` whose trigger is `Beaten(t, d)`: it is used only at a term
`Beaten(t, _)` already in the proof. The goal `Beaten(t', d)` is about `t'`, so nothing fires and
the verifier never learns which lane beats `d` (the probe). Mentioning `Beaten(t, d)` fires the fact
at `d`; that names a lane, and `Grows` carries its record over to `t'`. The forall statement proves
the goal for an arbitrary `d` below `b`, so the whole `BeatenBelow(t', b)` follows. Placeholders:
race records `t, t': seq<int>`, `Beaten(t, d)` (some record is above `d`), `BeatenBelow(t, b)`
(every `d` below `b` is beaten), `Grows(t, t')` (no record went down).

| Experiment | Verifier |
|---|---|
| probe `assert Beaten(t', d);` | ✗ unknown |
| off R3 `assert Beaten(t, d);` | ✗ forall postcondition `ensures Beaten(t', d)` |

In the exercise, `SafeAt` plays `BeatenBelow`, `NoneChoosable` plays `Beaten`, and "no step undoes
a `Blocks`" plays `Grows`: your `SafeAtStays` is `R3_stays`, with `assert NoneChoosable(s, bb, w);`.
`ProposeSafe`'s outer forall statement over `(bb, w)` has the same shape.

**R4 · `if exists k: nat :: P(k) { var k: nat :| P(k); L(k); }`** changes the **context**. The
branch condition is a fact with no name for its witness; `:|` names one, with its type written
(several at once: `var a: Node, k: Ballot :| …`), and the lemma call `L(k)` adds a fact about it.
Here the goal's `exists` needs `Pow2(n) <= Pow2(k)`, which only `Pow2Mono` gives (the probe), and
only at a `k` it is called on. The `else` branch knows the negation with no step. Placeholders:
`A: set<nat>`, `Pow2(k) = 2^k` and its monotonicity lemma `Pow2Mono(j, k)`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k: nat :: k in A && Pow2(n) <= Pow2(k);` | ✗ unknown |
| off R4 `Pow2Mono(n, k);` | ✗ postcondition `if exists k: nat :: k in A && n <= k {` |

In `ProposeSafe` the condition is "some member `a` of `q` reported `Vote(k, v)` at a highest
ballot `k` with `bb < k`", and the call is `SafeAtStays(s, s', k, v)`: role 7 gives `SafeAt(s, k,
v)`, which covers `(bb, w)`, but in `s`. The `else` branch is H073's: every member of `q` blocks
`(bb, w)`, which a good `Inv` gives with no step, and `QuorumBlocks(s', q, bb, w)` finishes.

## Part 3 · `InvStep`

Statement: from `Inv(s)` and one `Next` step, prove `Inv(s')`. With roles 1 to 6 right, the
verifier keeps them for all three steps by itself. Role 7 needs two things: every OLD proposal
stays `SafeAt` (no step undoes a `Blocks`; `SafeAtStays`), and the NEW proposal of a `Propose` step
is `SafeAt` (`ProposeSafe`).

### Worked combination

**W1 · R3 + R4:** a step lemma for a two-step machine. `Lanes(t, marks)` keeps each mark `m` with
`BeatenBelow(t, m)` (`LaneInv`). `Bump` raises one record; `Mark` adds the mark `Pow2(j)` when some
record is at least `Pow2(k)`, with `j <= k`. First, every old mark stays `BeatenBelow` whatever the
step: a forall statement over the old marks calls `R3_stays` at each. Then the new mark of a `Mark`
step: branch on it, name the step's three parameters with a typed `:|`, and call the lemma that
makes the new mark `BeatenBelow` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `R3_stays(L.t, L'.t, m);` | ✗ forall postcondition `ensures BeatenBelow(L'.t, m)` |
| off W1 `Pow2Mono(j, k);` | ✗ postcondition `ensures LaneInv(L')` |

`InvStep` is `W1_step` with proposals for marks: `SafeAtStays` plays `R3_stays`, `Propose` (four
parameters) plays `Mark`, and `ProposeSafe` plays the lemma about the new mark.

## Part 4 · `InvSafe`

Statement: from `Inv(s)`, prove `Safety(s)`: `Chosen(s, b1, v1)` and `Chosen(s, b2, v2)` give
`v1 == v2`. Equal ballots need nothing: each majority's vote answers a proposal (role 2), and there
is one proposal per ballot (role 3). For `b1 < b2` and `v1 != v2`, the proposal at `b2` is
`SafeAt`, so `(b1, v1)` is `NoneChoosable`: every majority, the one that chose `v1` at `b1` too, has
a member that never votes `v1` at `b1`, yet all its members did.

**R5 · `assert Clean(p, x1);`** changes the **context**, and here it ends a case by contradiction.
`Hit(p, x2)` gives `ClearBelow(p, x2)`, a `forall` with the trigger `Clean(p, _)`. For `x1 < x2` the
assert fires it at `x1`, so `x1` occurs nowhere in `p`, while `Hit(p, x1)` says it occurs: the case
is impossible, so `ensures x1 == x2` holds in it. An `if` picks the smaller of the two, so each case
mentions the right instance. Placeholders: `p: seq<int>`, `Hit(p, y)` (`y` occurs in `p`),
`Clean(p, y)` (it does not), `ClearBelow(p, x)` (no number below `x` occurs).

| Experiment | Verifier |
|---|---|
| off R5 `assert Clean(p, x1);` | ✗ forall postcondition `ensures x1 == x2` |
| off R5 `assert Clean(p, x2);` | ✗ forall postcondition `ensures x1 == x2` |

In the exercise `NoneChoosable` plays `Clean`, `SafeAt` at the later ballot plays `ClearBelow`,
and `Chosen` plays `Hit`. The instance to mention is the earlier ballot's pair, so there is one case
per order of the two ballots.

## Part 5 · `Agreement`

Statement: for every behavior `b` (`IsBehavior(b)`: `Init` at `b[0]`, `Next` between neighbours),
every state is safe. This is E108's proof with your `Inv`, with no new construct: the milestone
`InvAt` proves `Inv` at every index by induction on `k`, and `Agreement` is a forall statement over
the indices that uses `InvAt` and `InvSafe`.

## Traps

- **Strengthen, do not weaken.** When `InvStep` fails at a conjunct, the fix is almost never to
  drop it: `InvSafe` needs role 7, and role 7 needs the others. Add the fact about the old state
  that the failing step needs (R1).
- **Role 5's bound must count a vote AT `maxBal[a]`.** An `Accept` votes at ballot
  `m.bal >= maxBal[a]` and sets `maxBal[a]` to it, so the latest vote is at `maxBal[a]`, not below
  it. With `maxBal[a]` itself as the bound, `InvStep` fails at that conjunct ("a postcondition could
  not be proved on this return path" at the `if exists` line).
- **Role 6 has two parts.** "The promise is kept" (`maxBal[a]` is at least `b`) is what lets `QuorumBlocks`
  use `maxBal[a] > bb`; without it, the `QuorumBlocks` call fails its precondition, and `InvStep`
  fails at role 6 itself (an `Accept` could vote below an older promise).
- **`Blocks` needs `maxBal[a] > bb`, strictly.** An acceptor may vote AT its promised ballot, so
  with `>=` an `Accept` breaks a blocker, and `SafeAtStays` fails ("possible violation of
  postcondition of forall statement"). The given `Blocks` is right; keep it.
- **`SafeAt` is known but does not fire** (R3). It is a `forall` over `NoneChoosable(s, _, _)`
  terms, and the goal is about `s'`. Mention `NoneChoosable(s, bb, w)` in an `assert`.
- **Name a step's parameters only inside `if exists`** (R4). `Next` is an `||` of three
  `exists`: a bare `var b: Ballot, v: Value, q: set<Node>, r: seq<Option<Vote>> :| Propose(…);`
  gives "cannot establish the existence of LHS values", because the step may be another one.
- **Phase 1a is not modelled.** An acceptor may promise any higher ballot at any time. That only
  adds behaviors, so a proof here covers real Paxos runs too.
- **`InitInv` needs no body, and `InitInv` in `InvAt` needs no call.** With a good `Inv`, `Init`
  unfolds into it by itself. A failing `InitInv` means a conjunct is false at `Init`.
- **Five errors at a time.** Dafny reports at most five errors per lemma. After fixing them, the
  next ones appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. In `InvStep` and `ProposeSafe` the missing fact is usually a conjunct of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property that holds on every run but fails `InvStep` | find the step and the old state that break it; add a conjunct that rules the state out | R1 |
| read which conjunct broke | the related location of the `InvStep` or `ProposeSafe` error | R1 |
| "the highest item below a bound" over an option | one conjunct per case: `r == None ==> …` and `r.Some? ==> … r.val …` | R2 |
| move a summary's bound up | also know "nothing lies between the old and the new bound" | R2, W2 |
| carry a nested `forall` fact from `s` to `s'` | `forall x \| R(x) ensures G(s', x) { assert G(s, x); }` | R3 |
| use the witness of an `exists` | `if exists x: T :: P(x) { var x: T :\| P(x); L(x); } else { … }` | R4 |
| keep a fact about every old item across a step | `forall x \| x in old_items ensures G(s', x) { Stays(s, s', x); }` | W1 |
| handle the one step that adds an item | `if exists params :: Step(s, s', params) { var params :\| …; Lemma(…); }` | W1 |
| close a case by contradiction | `if x1 < x2 { assert Clean(p, x1); }`: mention the instance that fires | R5 |
| `Inv` at every state of a behavior | induction on the index `k`: at `0` the init obligation, else the hypothesis at `k - 1` and the step obligation at `(b[k - 1], b[k])` | E108 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
