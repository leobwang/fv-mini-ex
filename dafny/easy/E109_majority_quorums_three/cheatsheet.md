# E109 · Two majorities of three meet: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires` and `ensures`, `assert`, sets `set<T>` with `in`,
literals `{a, b}`, union `+`, intersection `*`, subset `<=` and size `|s|`, and subset types
`type T = x: int | P(x)`. **New here:** the topic's fixed instance (`N`, `Node`, majority quorums),
what the verifier knows about set sizes and what it does not, calling a given lemma to bound a
size, and `:|` to pick a witness and return it.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E109` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; for `n in q1 && n in q2` it reports each conjunct | a lemma call or `:\|` that supplies the missing fact (R1, R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | the called lemma's `requires`, at your arguments, is not known | check the argument order: `SubsetCard(small, big)` (R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the goal `exists x :: P(x)` of a `:\|` is not known | first make it known, here by a size bound that makes the set nonempty (R3, W1) |
| out-parameter 'n', which is subject to definite-assignment rules, might be uninitialized at this return point | a lemma's out-parameter was never assigned | assign it, here with `n :\| …` (R3) |

---

## Part 1 · `QuorumsIntersect`

Statement: the cluster has `N = 3` nodes, `type Node = i: int | 0 <= i < N` (the integers 0, 1,
2). A quorum is a `set<Node>`; `IsMajority(q)` is `2 * |q| > N`, more than half of the nodes, so
at least 2 of the 3. For two majorities `q1` and `q2`, return a node `n` that is in both. The
given lemma `SubsetCard(a, b)` says `a <= b ==> |a| <= |b|`; it is proved and frozen. This fact,
two majorities always share a node, is what later protocol proofs (Raft, Paxos, quorum reads) use
to pass information from one quorum to the next. The lemma is not recursive, so there is no
induction and no `{:induction false}`.

### Calling a given lemma

**R1 · a lemma call `CardMono(s, t);`** changes the **context**: the lemma's `requires` at
`(s, t)`, here `s <= t`, becomes a goal at the call, and its `ensures`, `|s| <= |t|`, becomes known
after it. The verifier knows that every booking `b: set<Seat>` is a subset of all five seats
`{0, 1, 2, 3, 4}` (every `Seat` is one of them), and it knows that literal's size. It never counts
the members of `b`, though, so `|b| <= 5` needs the call. Placeholders: `Seat = i: int | 0 <= i < 5`,
`CardMono` (the guide's copy of `SubsetCard`), `b: set<Seat>`.

| Experiment | Verifier |
|---|---|
| probe `assert b <= {0, 1, 2, 3, 4};` | ✓ known |
| probe `assert \|{0, 1, 2, 3, 4}\| == 5;` | ✓ known |
| probe `assert \|b\| <= 5;` | ✗ unknown |
| probe `CardMono({0, 1, 2, 3, 4}, b);` | ✗ precondition `requires s <= t` |
| off R1 `CardMono(b, {0, 1, 2, 3, 4});` | ✗ postcondition `ensures \|b\| <= 5` |

The probe with the arguments swapped asks for `{0, 1, 2, 3, 4} <= b`, which is false in general.

### Sizes of union and intersection

**R2 · `|a + b|` and `|a * b|`** change nothing by themselves: the **context** already holds
`|a + b| + |a * b| == |a| + |b|` for any two sets (a common element is counted once in the
union and once in the intersection), with no step. Size facts that come from a subset are not
known: `a * b <= a` is, `|a * b| <= |a|` is not, and needs a step such as a `CardMono` call. (One
assert that splits the bigger set also does it: `assert a == a * b + (a - b);`.) Placeholders:
`a b: set<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|a + b\| + \|a * b\| == \|a\| + \|b\|;` | ✓ known |
| probe `assert \|a + b\| <= \|a\| + \|b\|;` | ✓ known |
| probe `assert a * b <= a;` | ✓ known |
| probe `assert \|a * b\| <= \|a\|;` | ✗ unknown |

### Picking a witness

**R3 · `x :| P(x);` (assign such that)** changes the **goal**, then the **context**. First it is
the goal `exists x :: P(x)`. A set with `|s| >= 1` has a member, so `exists y :: y in s` is known
from the size. Then `x` names a value with `P(x)` known, and nothing else about it. Assigning a
lemma's out-parameter this way returns the witness. The entry has no step: without its one line
the out-parameter is never assigned (the last row of *Reading the verifier output*).
Placeholders: `s: set<int>` with `|s| >= 1`, out-parameter `x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert exists y :: y in s;` | ✓ known |
| probe `var z :\| z in s && z > 0;` | ✗ unknown |
| probe `assert x > 0;` | ✗ unknown |

The second probe fails with "cannot establish the existence of LHS values": nothing says `s` has
a positive member. The third shows that after the pick only `x in s` is known.

### Worked combinations

**W1 · R1 + R2:** two bookings `a`, `b` overlap in at least `|a| + |b| - 5` seats. The union
`a + b` is a set of seats, so `CardMono` bounds it by 5 (R1), and the union/intersection identity
(R2) turns that into the overlap bound. Bounding `a` and `b` separately says nothing about how
they overlap. Placeholders: `a b: set<Seat>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|a + b\| <= 5;` | ✗ unknown |
| off W1 `CardMono(a + b, {0, 1, 2, 3, 4});` | ✗ postcondition `ensures \|a * b\| >= \|a\| + \|b\| - 5` |
| probe `lemma W1_each(a: set<Seat>, b: set<Seat>) ensures \|a * b\| >= \|a\| + \|b\| - 5 { CardMono(a, {0, 1, 2, 3, 4}); CardMono(b, {0, 1, 2, 3, 4}); }` | ✗ unknown |

The exercise is W1 on three nodes, followed by R3: with two majorities the overlap is at least
`2 + 2 - 3 = 1`, so the intersection has a member to pick.

## Traps

- **The verifier does not count.** It knows that `q1 + q2 <= {0, 1, 2}` and that the literal has
  3 members, but not `|q1 + q2| <= 3`. A size bound from a subset needs a step: here the given
  lemma, `SubsetCard` (R1). In general `assert b == a + (b - a);` gives `|a| <= |b|` from `a <= b`
  too.
- **Bound the union, not each quorum.** `SubsetCard(q1, {0, 1, 2})` and the same for `q2` give
  `|q1| <= 3` and `|q2| <= 3`, which say nothing about the overlap (W1's `W1_each` probe).
- **Argument order.** `SubsetCard(a, b)` needs `a <= b`: the smaller set first. Swapped, the call
  fails with "a precondition for this call could not be proved".
- **`:|` needs its exists first.** `n :| n in q1 && n in q2;` before the size bound fails with
  "cannot establish the existence of LHS values that satisfy the such-that predicate", although
  the statement is true.
- **Assign the out-parameter.** An empty body, or a body with the size bound but no `:|`, also
  reports "out-parameter 'n' … might be uninitialized" next to the postcondition errors.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a given lemma's `ensures` at some arguments | `L(x, y);` as a statement; its `requires` at `(x, y)` must hold there | R1 |
| a size bound from a subset `a <= b` | `SubsetCard(a, b);` then `\|a\| <= \|b\|` is known | R1 |
| at most `N` members in a set of nodes | `SubsetCard(s, {0, 1, 2});` (every `Node` is in the literal) | R1 |
| sizes of union and intersection | nothing: `\|a + b\| + \|a * b\| == \|a\| + \|b\|` is known | R2 |
| `\|a * b\| <= \|a\|` | `SubsetCard(a * b, a);` (not automatic) | R2 |
| two sets overlap | bound the union by the whole set, then the identity above | W1 |
| name a member of a nonempty set | `x :\| x in s;` (needs `\|s\| >= 1` or `s != {}` known) | R3 |
| return a witness from a lemma | `returns (x: T)` and `x :\| P(x);` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
