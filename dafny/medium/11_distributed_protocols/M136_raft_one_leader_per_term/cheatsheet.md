# M136 · Raft-lite election safety: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sets and their size `|s|`, maps, `exists` and `forall`. From M127: a protocol as a
ghost state machine with the obligations `InitInv`, `InvStep`, `InvSafe`; a witness `assert` for
an `exists` goal; naming a known `exists` with `:|`; splitting `Next` with
`if exists … { var … :| …; }`. From E109: two majorities of 3 meet, by bounding their union.
**New here:** an invariant whose `exists` sits inside a `forall` (one witness per leader),
carrying each witness to the next state with a `forall` statement, a witness taken from a step's
parameter, and quorum intersection inside a `forall` statement.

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M136` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at the "every leader was elected" conjunct) | some leader of `s'` has no quorum term at `s'` in the proof | a witness assert at `s'`: the old quorum (R1) or the step's quorum (R2) |
| the same, reported at an `if` line | that branch's path, or the path that skips it, ends without the witness | the missing assert on that path; for old leaders, the `forall` statement before the `if` |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary bound variable | the step that body is missing (an assert at `s'`, or the union bound) |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement without `ensures` whose body is not one lemma call; warnings fail the check | add `ensures` |
| assertion might not hold (+ related location at one conjunct of `Elected`) | the asserted `Elected` fails at that conjunct for the arguments you gave | another witness, or a `:\|` that actually names one |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists, such as a step's parameters before the split on `Next` | split first: `if exists … :: BecomeLeader(…) { var … :\| …; }` |
| value of expression (of type '`set<int>`') is not known to be an instance of type '`set<Node>`' | an untyped `var q1 :\| …` whose later uses (`SubsetCard(q1, {0, 1, 2})`) make it a `set<int>` | write the type: `var q1: set<Node> :\| …` |

---

## Part 1 · `InvStep`

Statement: a state has `voted` (one ballot per node, a map from a term to a candidate; `WF` says
there are 3), `net` (every message ever sent) and the ghost set `leaders`. `Inv` has three
conjuncts. `WF` and the vote conjunct ("every `Vote` in the network is the voter's recorded vote
for that term") the verifier keeps by itself: `GrantVote` writes the ballot and sends the
matching `Vote` in one step, and only for a term with no vote yet. The third, "every leader was
elected by some majority", is `forall l :: … ==> exists q :: Elected(s, q, …)`: one witness `q`
per leader, and that is the work. Every step keeps the old leaders' quorums good (`Elected` reads
only `net`, which only grows), and only `BecomeLeader` adds a leader, whose quorum is the step's
own parameter `q`.

**R1 · `forall x | R(x) ensures exists k :: P'(x, k) { var k :| P(x, k); assert P'(x, k); }`**
changes the **context**: afterwards `forall x :: R(x) ==> exists k :: P'(x, k)` is known. Here
`P` is the predicate at the old state and `P'` the same predicate at the new state. The old
witness still works, but the verifier does not move an `exists` from the old state to the new one
by itself: the goal at the new state needs the term `P'(x, k)`, and only an assert at the new
state puts it in. The `forall` statement proves it for one arbitrary `x` in its body, which then
holds for all of them. Placeholders: the guide's `Shelf(items, labels)`, `Fits(b, k, lab)`
(`k` is an item above `lab`), `Good(b)` (every label has a fitting item), the step
`Put(b, b', x)` that adds an item.

| Experiment | Verifier |
|---|---|
| probe `assert Good(b');` | ✗ unknown |
| probe `assert k in b'.items;` | ✓ known |
| off R1 `assert Fits(b', k, lab);` | ✗ forall postcondition `ensures exists k :: Fits(b', k, lab)` |

The first probe sits before the `forall` statement: `Good(b')` is true, but nothing in the proof
names a fitting item at `b'`. The second shows that every fact the witness needs is known at
`b'`; only the term `Fits(b', k, lab)` is missing.

**R2 · `assert P'(t);` at the new state, with `t` a parameter of the step** changes the
**context**. A step whose guard holds at the old state gives the witness for the new one, but the
assert must name the predicate at the new state. The guard's own fact at the old state is already
known, and it does not help: the goal is about the new state. Placeholders: `Tag(b, b', lab, k)`,
which needs `Fits(b, k, lab)` and adds `lab` to the labels.

| Experiment | Verifier |
|---|---|
| probe `assert Fits(b, k, lab);` | ✓ known |
| off R2 `assert Fits(b', k, lab);` | ✗ postcondition `ensures exists j :: Fits(b', j, lab)` |

### Worked combination

**W1 · R1 + R2:** `Step` keeps `Good`. One `forall` statement before any split carries every old
label's witness to `b'` (it works for both kinds of step, since neither removes an item). Only
`Tag` adds a label, so split on `Tag` alone and give the new label its witness at `b'`. In the
exercise this is the whole of `InvStep`: the old leaders' quorums, then the `BecomeLeader` branch.

| Experiment | Verifier |
|---|---|
| off W1 `assert Fits(b', k, lab);` | ✗ forall postcondition `ensures exists k :: Fits(b', k, lab)` |
| off W1 `assert Fits(b', j, l);` | ✗ postcondition `if exists l: int, j: int :: Tag(b, b', l, j) {` |

The second row is reported at the `if` line, with related locations `ensures Good(b')` and the
body of `Good`: the path through the `Tag` branch ends without a witness for the new label.

## Part 2 · `InvSafe`

Statement: from `Inv(s)`, two leaders of the same term are the same node. Each leader has a
quorum (a majority of the 3 nodes, every member of which sent a `Vote` for it in that term). Two
majorities of 3 share a node `n`. `n` sent `Vote(n, c1, t)` and `Vote(n, c2, t)`, and the vote
conjunct says both equal `n`'s recorded ballot entry for `t`, so `c1 == c2`. The verifier does
the last two sentences by itself once it knows the two quorums meet.

**R3 · `CardMono(a + c, {0, 1, 2, 3});`** changes the **context**: `|a + c| <= 4`. The verifier
never counts the members of a set, so it does not know that sets of seats have at most 4 members
between them. With the call, `|a + c| + |a * c| == |a| + |c|` (known with no step) gives
`|a * c| >= 1`. Call it on the union: a bound on each set says nothing about the overlap. In the
exercise the call is `SubsetCard(q1 + q2, {0, 1, 2})`. Placeholders: `Seat` (0 .. 3), two sets
of at least 3 seats, the guide's given lemma `CardMono` (a subset is no larger).

| Experiment | Verifier |
|---|---|
| probe `assert \|a + c\| <= 4;` | ✗ unknown |
| off R3 `CardMono(a + c, {0, 1, 2, 3});` | ✗ postcondition `ensures a * c != {}` |

### Worked combination

**W2 · R3 inside a `forall` statement:** on a `Board` where each seat picks one colour, every
chosen colour is backed by a block of at least 3 of the 4 seats, so there is only one chosen
colour. Take two colours in a `forall` statement, name a block for each with a typed `:|`, and
bound the union (R3). The verifier finds a shared seat and reads its one pick by itself, as it
reads the shared voter's one ballot entry in the exercise.

| Experiment | Verifier |
|---|---|
| off W2 `CardMono(w1 + w2, {0, 1, 2, 3});` | ✗ forall postcondition `ensures c1 == c2` |

## Traps

- **Empty bodies fail though no fact is hard.** Every quorum that `InvStep` needs is already
  there; what is missing is the term `Elected(s', q, …)`. The error points at the "every leader
  was elected" conjunct of `Inv`, at the `exists` inside it.
- **Assert at `s'`, not `s`.** `assert Elected(s, q, c, t);` in the `BecomeLeader` branch passes
  but leaves the postcondition error at the `if` line: the goal is about the next state (R2).
- **A `forall` statement needs `ensures`.** Without it Dafny warns "the conclusion of the body of
  this forall statement will not be known outside the forall statement", and warnings fail the
  check.
- **Name a step's parameters inside its branch.** `var c: Node, t: nat, q: set<Node> :|
  BecomeLeader(s, s', c, t, q);` before any `if` gives "cannot establish the existence of LHS
  values that satisfy the such-that predicate" (the step may be `Campaign` or `GrantVote`), plus
  one "assertion might not hold" per conjunct of `Elected`.
- **Bound the union, and type the quorums.** `SubsetCard(q1, {0, 1, 2}); SubsetCard(q2, {0, 1,
  2});` leaves "possible violation of postcondition of forall statement". With untyped
  `var q1 :| …` those two calls also make `q1` a `set<int>`: two "value of expression (of type
  '`set<int>`') is not known to be an instance of type '`set<Node>`'" errors and two failed
  preconditions. With the one union call an untyped `:|` happens to verify, but write
  `var q1: set<Node> :| …` so a wrong first try does not bury its real error under type errors.
- **Do not change `InitInv`, `SubsetCard` or `Inv`.** They are frozen; the work is `InvStep` and
  `InvSafe`. You may add helper lemmas outside the spec regions (a `QuorumsIntersect` as in E109,
  say), but the one `SubsetCard` call is enough.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the usual missing fact is a witness at the new state.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| carry `forall x :: … ==> exists k :: P(s, k, x)` to `s'` | `forall x \| x in S ensures exists k :: P(s', k, x) { var k :\| P(s, k, x); assert P(s', k, x); }` | R1 |
| a witness from a step's parameter | `assert P(s', t);` with `t` the step's parameter, at `s'` | R2 |
| the step that adds something, alone | `if exists a: A :: StepA(s, s', a) { var a: A :\| StepA(s, s', a); … }`, no `else` | W1 |
| two majorities of 3 share a node | `SubsetCard(q1 + q2, {0, 1, 2});` on the union | R3 |
| a property of every pair | `forall a, b \| R(a, b) ensures Q(a, b) { … }` | W2 |
| name a quorum from a known `exists` | `var q1: set<Node> :\| Elected(s, q1, c, t);` (typed: untyped can become `set<int>`) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
