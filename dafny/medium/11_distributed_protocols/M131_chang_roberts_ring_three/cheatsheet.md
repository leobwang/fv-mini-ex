# M131 · Chang-Roberts on a 3-ring: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M127's moves: a protocol as a ghost state machine with the obligations `InitInv`,
`InvStep` and `InvSafe`, a witness `assert P(t);` for an `exists` goal, naming a known `exists`
with `:|`, and splitting `Next` with `if exists … { var … :| …; }`. Also lemma calls, sets and
sequences. **New here:** an invariant that is a `forall` over the network with an `exists`
inside (one witness per message), a witness for the one new member of a set, naming the witness
of a known member, `else if` for a three-way split with one lemma per step, a `forall` statement
with `ensures`, and mentioning terms so that a quantified fact fires.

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M131` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at `forall m :: m in s.net ==> exists o: Node :: …`) | some message of the next state has no owner the verifier can see: the new one | `assert Carried(s.ids, newMsg, o);` at its owner `o` (R1) |
| assertion might not hold (+ related location at one conjunct of `Carried`) | the owner you gave fails that conjunct; one error per failing conjunct | a different owner: the one whose id the message carries |
| cannot establish the existence of LHS values that satisfy the such-that predicate (+ a note that no trigger was found) | a `:\|` must prove that its value exists, and that `exists` is not a known fact: a step's parameter before the split, or the owner of the new message. The verifier does not invent the witness, even when one is in plain sight | split first (W1); for the new message, `assert` its witness (R1) instead of naming it |
| a postcondition could not be proved, reported at an `if` or `} else if` line | that branch's path ends without the `ensures` | the lemma call (or witness) missing in that branch |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | a step in the body; often an `assert` that mentions the terms a known fact needs (R3) |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement without `ensures` whose body is not a single lemma call; warnings fail the check | add `ensures` |

---

## Part 1 · `StartStep`

Statement: the protocol is a ghost state machine. A state has `ids` and `leader` (one entry per
node; `WF` says both have length 3 and the ids are distinct) and `net`, the set of every `Msg(id,
dst)` ever sent. The ring is `0 -> 1 -> 2 -> 0`: `Succ(i)` is the node after `i`, `Dist(a, b)` the
number of hops forward from `a` to `b` (1 to 3, a full turn when `b == a`), and `Between(a, b, c)`
says `b` comes strictly after `a` and strictly before `c` (every node but `a` when `c == a`). The
frozen invariant says every message `m` has an **owner** `o` with `Carried(s.ids, m, o)`: `m`
carries `o`'s id, and every node between `o` and `m.dst` has a smaller id (each of them forwarded
`m`). It also says a leader's id is the largest. Duplicates are harmless: a message sent twice is
one element of the set, and the invariant is about which messages exist, not how often they are
received. `StartStep`: one `Start(i)` step keeps `Inv`. It adds one message, and that message
needs an owner.

**R1 · `assert P(y, t);` for the one new member `y`** changes the **context**. The goal is a
`forall` over the bigger set. The old members keep their witnesses with no step, because the
predicate does not read the set (in the exercise, `Carried` reads only `s.ids`, and no step
changes `ids`). The new member has none until a term `P(y, t)` is in the proof: the verifier never
invents the `t` inside the `exists`. A wrong `t` fails at the conjunct it breaks. Placeholders:
`Tri(x, k)` (`x == 3 * k`), `AllTri(b)` (every member of `b` has such a `k: nat`), the new member
`3 * n`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k: nat :: Tri(3 * n, k);` | ✗ unknown |
| probe `assert Tri(3 * n, n + 1);` | ✗ assertion `x == 3 * k` |
| off R1 `assert Tri(3 * n, n);` | ✗ postcondition `forall x :: x in b ==> exists k: nat :: Tri(x, k)` |

The first probe is the stub's situation: the `exists` is true, but nothing names a `k`. In the
exercise, ask what lies between a node and its successor.

## Part 2 · `ForwardStep`

Statement: one `Forward(m)` step keeps `Inv`. `m` is in the network and `m.id` is above
`ids[m.dst]`; the step adds `Msg(m.id, Succ(m.dst))`. It carries the same id as `m`, so its owner
is `m`'s owner, which you first have to name.

**R2 · `k :| Tri(x, k);` for a member `x`** changes the **context**. A `:|` first has to prove
that such a `k` exists. Here that `exists` is already a known fact: a `forall` over a set with an
`exists` inside gives that `exists` at every value known to be a member, so from `AllTri(b)` and
`x in b`, `exists k: nat :: Tri(x, k)` is known and `:|` can name the `k`. Nothing else about `k`
is known. The new member's witness is then built from the name (the R1-style assert after the
step, `assert Tri(x + 3, k + 1);`). In the guide `k` is declared first (as `0`) only so that the
file still resolves with the step commented out; usually you write `var k: nat :| Tri(x, k);`.
Placeholders: `b: set<int>` with `AllTri(b)`, the member `x`, `ensures AllTri(b + {x + 3})`.

| Experiment | Verifier |
|---|---|
| off R2 `k :\| Tri(x, k);` | ✗ assertion `x == 3 * k` |
| probe `var j: nat :\| Tri(x + 3, j);` | ✗ "cannot establish the existence of LHS values that satisfy the such-that predicate" |
| probe `assert x == 3 * k;` | ✓ known |

Without the step, `k` is still `0` and the assert after it fails at the conjunct `x == 3 * k`.
The first probe comes after the step, so `Tri(x, k)` is known and `j = k + 1` plainly works, yet
it fails with "cannot establish the existence of LHS values that satisfy the such-that
predicate" and a note that no trigger was found. This is R1's lesson again: the verifier does
not invent a witness, so it cannot prove the `exists` that the `:|` needs. Put
`assert Tri(x + 3, k + 1);` before it and the same `:|` verifies, but by then you have the
witness already. In the exercise, `Carried`'s second conjunct for the new message is
the ring fact "between the owner and `Succ(m.dst)` means between the owner and `m.dst`, or
`m.dst` itself"; the verifier does that arithmetic by itself.

## Part 3 · `InvStep`

Statement: any `Next` step keeps `Inv`. `Next` has three kinds of step. Split it, name each step's
parameter, and call the lemma for that kind. The `Elect` branch needs nothing: from `m`'s owner
(the verifier finds the `exists` itself here, since `m in s.net` is known), distinct ids make the
owner `m.dst`, and every other node is between `m.dst` and `m.dst`, so its id is below `m.id`.

### Worked combination

**W1 · split + lemma calls:** `Step` keeps `AllTri`. Split `Step` into its three kinds with
`if exists … { var … :| …; … } else if exists … { … } else { … }`, name each step's parameter, and
call the lemma for that kind (R1's or R2's): a lemma call `L(x);` adds `L`'s `ensures` at `x` to
the context. `Drop` needs nothing, since removing members keeps a `forall` over the members.
Placeholders: `Put(b, b', n)`, `Bump(b, b', x)`, `Drop(b, b', x)` and `Step(b, b')`, their
disjunction.

| Experiment | Verifier |
|---|---|
| off W1 `R1_put(b, n);` | ✗ postcondition `if exists n: nat :: Put(b, b', n) {` |
| off W1 `R2_bump(b, x);` | ✗ postcondition `} else if exists x: int :: Bump(b, b', x) {` |
| probe `assert exists x: int :: Drop(b, b', x);` | ✓ known |

A missing call is reported at the branch whose path ends without it. In the last branch both
earlier conditions are false, so the last disjunct of `Step` is known (the probe).

## Part 4 · `InvSafe`

Statement: `Inv ==> Safety`. "A leader's id is the largest" is a conjunct of `Inv` already.
"At most one leader" is not: two leaders `i` and `j` each have an id at least every id, so their
ids are equal, and distinct ids make `i == j`. The verifier does not take that path by itself.

**R3 · `forall i, j | R(i, j) ensures Q(i, j) { assert F; }`** changes the **context**. The
statement proves `Q` for arbitrary `i` and `j` with `R`, and afterwards
`forall i, j :: R(i, j) ==> Q(i, j)` is known. A quantified fact in the context fires only at
terms the proof mentions: here the goal `i == j` mentions no element of `a`, so the requires about
`a[i]` and `a[k]` is never used. The assert in the body mentions `a[i]` and `a[j]`; then the
requires gives both inequalities and `Distinct` gives `i == j`. Placeholders: `a: seq<int>` with
`Distinct(a)`, `low: seq<bool>` (entries marked lowest: `a[i] <= a[k]` for every `k`).

| Experiment | Verifier |
|---|---|
| probe `assert i == j;` | ✗ unknown |
| probe `assert a[i] <= a[j];` | ✓ known |
| off R3 `assert a[i] == a[j];` | ✗ forall postcondition `ensures i == j` |

The second probe passes: once `a[i]` and `a[j]` are mentioned, the requires fires at them. That
is all the step does.

## Traps

- **Old messages need nothing.** `Carried` takes `s.ids`, not the whole state, and no step changes
  `ids`, so every old message keeps its owner in the next state with no step. Only the new
  message needs a witness. (Had `Carried` taken the state `s`, even `Elect`, which changes only
  `leader`, would fail at "every message has an owner": a fact about `s` says nothing about `s'`
  until the two are related.)
- **`:|` names a witness that is known to exist; it does not find one.**
  `var o: Node :| Carried(s.ids, m, o);` works in `ForwardStep` because `Forward` says
  `m in s.net`, so `Inv` states that `m` has an owner. For the new message the same `:|` fails
  ("cannot establish the existence of LHS values …"), even right after `o` is named: nothing
  states that the new message has an owner, and the verifier does not try `o`. The owner of the
  new message is what you must supply, with an `assert`.
- **One `:|` per step, inside its branch.** A `:|` for a step's parameter before the split, such
  as `var i0: Node :| Start(s, s', i0);`, fails with "cannot establish the existence of LHS
  values that satisfy the such-that predicate": `Next` is only a disjunction there.
- **The `Elect` branch is empty.** It is the step where the protocol's idea lives (a node that sees
  its own id again is the largest), but the verifier proves it from the invariant alone.
- **A `forall` statement needs `ensures`.** Without it Dafny warns "the conclusion of the body of
  this forall statement will not be known outside the forall statement", and warnings fail the
  check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the missing fact is usually a witness, or a term that makes a fact fire.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a witness for the one new member of a `forall … exists` over a set | `assert P(y, t);` at the new member `y` | R1 |
| name the witness of a known member | `var o: T :\| P(m, o);` (needs `m in set` known) | R2 |
| a witness built from an old one | `assert P(y, o);` with the name from R2 | R2 |
| one goal per kind of step (three kinds) | `if exists a :: A(…) { var a :\| A(…); LA(…); } else if exists b :: B(…) { … } else { … }` | W1 |
| use a per-step lemma | call it in its branch: `StartStep(s, s', i);` | W1 |
| prove `forall i, j :: R ==> Q` | `forall i, j \| R ensures Q { … }` | R3 |
| make a quantified fact fire at `i` and `j` | mention the terms: `assert a[i] == a[j];` | R3 |
| at most one element with property P, from distinct values | two such elements have equal values, then `Distinct` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
