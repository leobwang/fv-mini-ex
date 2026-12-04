# H074 · Chang-Roberts for any ring size: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M131's moves: a protocol as a ghost state machine with the obligations `InitInv`,
`InvStep` and `InvSafe`; a witness `assert P(y, t);` for the one new member of a
`forall … exists` over a set; naming a known member's witness with `:|`; splitting `Next` with
`if exists … { var … :| …; } else if …`; a `forall` statement with `ensures`. E108's induction
over a run (`InvAt`). **New here:** designing the inductive invariant yourself; a ring of any
size given by `Constants` and `WF`, with no `Node` type, so every index carries its bound; a
linear hop count around the ring with a full turn; a witness predicate whose bound sits inside
it (`exists o: nat :: P(c, m, o)` with `o < c.n` in `P`); the announcement round (two more
conjuncts about the largest id); and an invariant carried along a run to prove `Safety` at
every state.

**Chang-Roberts.** Every node sends its own id clockwise. A node passes on a candidate larger
than its own id and swallows a smaller one. Only the largest id survives a full turn, so the
node that receives its own id back is the one with the largest id: it becomes leader and sends
an announcement round, from which every node learns the winner. The network here may lose,
duplicate and reorder messages, and nodes may stop (crash), so nothing guarantees that a leader
is ever elected. Safety only says nothing goes wrong.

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H074` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at one conjunct of your `Inv`) | after this step, that conjunct is not known for the next state | in a per-step lemma: the witness or the `:\|` that conjunct needs; at `InvStep`'s last `} else {`: a conjunct missing from `Inv` (the step that makes a leader or a learner needs a fact about the message it receives) |
| the same, reported at an `if` or `} else if` line | that branch ends without the conjunct | the lemma call missing in that branch |
| assertion might not hold (+ related location at one conjunct of your owner predicate) | the owner you gave fails that conjunct; one error per failing conjunct | the owner whose id the message carries |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists | name owners only of messages in the network; name a step's parameter inside its branch (W1) |
| a precondition for this call could not be proved (at `InvStep(c, b[k - 1], b[k])`, related location `requires Inv(c, s) && Next(c, s, s')`) | `Inv(b[k - 1])` is not known | the induction hypothesis: the recursive call at `k - 1` (R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | the lemma call that gives it (W2) |
| index out of range (in a predicate body) | a predicate is checked on its own: it does not know `WF` | put the bounds it indexes with (`o < c.n`, `\|c.ids\| == c.n`) inside the predicate |
| Verification out of resource (InvStep) | one lemma holds too many quantified facts at once | move each step's proof into its own lemma and call it (per-step lemmas) |

---

## Part 1 · `BehaviorSafe` and its milestones

Statement: every state of every run is safe. The run starts in `Init` and each state follows
from the one before by `Next` (`IsBehavior`). `Safety` is not inductive: a node becomes leader
when its candidate comes home, and `Safety` says nothing about candidates in flight. So you
design `Inv`, prove `InitInv`, `InvStep` and `InvSafe`, carry `Inv` along the run (`InvAt`), and
end with `Safety` at each index. The milestones below `BehaviorSafe` are these lemmas; their
order in the SKELETON is the order to prove them.

### Hops around the ring

The candidate conjunct speaks of the nodes a message has **passed**: strictly after its owner
and strictly before its destination, going forward. In M131 this was the frozen `Between`.
Here you write it for any `c.n`.

**R1 · a linear hop count with a full turn** changes the **context**. `Hops(d, a, p)` (in the
exercise, your `Dist(c, a, p)`) counts the hops (single moves) forward from `a` to `p`, from 1
to `d.size`; going once round the whole dial, `p == a`, is `d.size` hops. It is linear (an
`if`, no `%`), so the verifier does its arithmetic by itself: moving `p` on by one position
adds one hop, except when `p` leaves `a` itself (from `d.size` hops back to 1). "Strictly between `a` and `p`" is then `Hops(d, a, k) < Hops(d, a, p)`:
it never includes `a`, and when `p == a` it includes every other position. Placeholders:
`Dial(size)`, `Turn(d, p)` (the position after `p`), positions `a`, `p` below `d.size`.

| Experiment | Verifier |
|---|---|
| off R1 `requires p != a` | ✗ postcondition `ensures Hops(d, a, Turn(d, p)) == Hops(d, a, p) + 1` |
| probe `assert Hops(d, a, a) == d.size;` | ✓ known |
| probe `assert Hops(d, a, Turn(d, a)) == 1;` | ✓ known |

In the exercise the excluded case never happens: a candidate is forwarded only by a node whose
id is smaller, never by its owner. You never call a hop lemma: the assert of the forwarded
message's owner (R2, R3) makes the verifier do this arithmetic.

### Owners of candidates

**R2 · `assert P(bx, y, t);` for the one new member `y`, with the bound inside `P`** changes the
**context**. The goal is a `forall` over the bigger set. Old members keep their witnesses with no
step, because `Odd` does not read the set (in the exercise, the owner predicate reads only `c`
and the message, and no step changes `c`). The new member has none until a term `Odd(bx, y, t)`
is in the proof: the verifier never invents the `t` inside the `exists`. There is no `Node`
type here, so the witness's bound (`t < bx.cap`; in the exercise `o < c.n`) is a conjunct of
the predicate, and the binder is a plain `nat`. Placeholders: `Box(cap)`, `Odd(bx, x, t)`
(`t < bx.cap` and `x == 2 * t + 1`), `AllOdd(bx, b)` (every member has such a `t`).

| Experiment | Verifier |
|---|---|
| probe `assert exists u: nat :: Odd(bx, 2 * t + 1, u);` | ✗ unknown |
| off R2 `assert Odd(bx, 2 * t + 1, t);` | ✗ postcondition `ensures AllOdd(bx, b + {2 * t + 1})` |

In the exercise, `StartStep` is R2: who owns the candidate node `i` sends, and which nodes lie
strictly between `i` and `Succ(c, i)`?

**R3 · `u :| Odd(bx, x, u);` for a member `x`** changes the **context**. `AllOdd(bx, b)` and
`x in b` give `exists u: nat :: Odd(bx, x, u)`; `:|` names that `u`, and then everything `Odd`
says about it is known, its bound included. The new member's witness is built from the name.
In the guide `u` is declared first (as `0`) only so that the file still resolves with the step
commented out; usually you write `var u: nat :| Odd(bx, x, u);`. Placeholders: `Mirror` adds
`2 * cap - x` for a member `x`, whose witness is `cap - 1 - u`.

| Experiment | Verifier |
|---|---|
| off R3 `u :\| Odd(bx, x, u);` | ✗ assertion `x == 2 * t + 1` |
| probe `assert u < bx.cap;` | ✓ known |

In the exercise, `ForwardStep` is R3 then R2: name the owner of `m`; it also owns the forwarded
message, whose passed nodes are `m`'s plus `m.dst` (Forward's guard: `m.id` is above
`c.ids[m.dst]`).

### One goal per kind of step

**W1 · split + R2/R3 lemmas:** `Step` keeps `AllOdd`. One branch per kind of step: name the
step's parameter with `:|` inside its branch and call the lemma for that kind. A lemma call adds
its `ensures` to the context; a missing call is reported at its branch. Placeholders: `Put(t)`,
`Mirror(x)`, `Step` their disjunction.

| Experiment | Verifier |
|---|---|
| off W1 `R2_put(bx, b, t);` | ✗ postcondition `if exists t: nat :: Put(bx, b, b', t) {` |
| off W1 `R3_mirror(bx, b, x);` | ✗ postcondition `} else {` |

The exercise has four kinds of step: `if … else if … else if … else`, or stop after the two
kinds that need a call. With a good `Inv`, `Elect` and `Learn` need nothing: the verifier names
the owner of the received message by itself (distinct ids make the owner of a candidate that
came home its receiver). While `Inv` lacks a fact, they fail at the last `} else {`, and the
related location is the conjunct not known for the next state: ask what `Inv` must say about
the received message to give it.

### From the invariant to every state of a run

**R4 · induction on a run index** changes the **context**. The recursive call at `j - 1` is the
induction hypothesis, a fact about `r[j - 1]`; the run's `forall` fires at `j - 1` and links it
to `r[j]`. `{:induction false}` turns off Dafny's own induction, so the step is visible. (In the
exercise Dafny's own induction does not prove `InvAt`, so the recursive call is needed there
too.) Placeholders: `Steady(r)`, a counter run from 0 that adds 3 at each step.

| Experiment | Verifier |
|---|---|
| off R4 `R4_at(r, j - 1);` | ✗ postcondition `ensures r[j] % 3 == 0` |
| probe `assert r[j] == r[j - 1] + 3;` | ✓ known |

**W2 · R4 + W1 + a forall statement:** every set of every run is `Good`. `W2_at` carries the
invariant `AllOdd` along the run: the induction hypothesis at `j - 1`, then W1's step lemma at
`(r[j - 1], r[j])`. `W2_good` is a `forall` statement over the indices whose body calls
`W2_at`; `Good` then follows from `AllOdd` (in the exercise, `InvSafe` turns `Inv` into
`Safety`). `Good` (every member odd and below `2 * cap`) alone is not kept by a step: the set
`{-1}` is `Good`, but `Mirror` adds `2 * cap + 1`, which is not below `2 * cap`. `AllOdd` rules
out `-1` (every member is `2t + 1` for a `nat` `t`), so it is kept. That is the exercise's
situation, with `AllOdd` for `Inv` and `Good` for `Safety`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_at(bx, r, j - 1);` | ✗ precondition `requires AllOdd(bx, b) && Step(bx, b, b')` |
| off W2 `W1_step(bx, r[j - 1], r[j]);` | ✗ postcondition `ensures AllOdd(bx, r[j])` |
| off W2 `W2_at(bx, r, j);` | ✗ forall postcondition `ensures Good(bx, r[j])` |

## Traps

- **`Inv` := `Safety` is the natural first try, and it fails.** With `StartStep` and
  `ForwardStep` emptied: four postcondition errors at `InvStep`'s last `} else {`, one per
  conjunct of `Safety` after `WF`. From `Safety` alone the verifier cannot tell that a candidate
  coming home carries the largest id. (With their owner proofs kept, `ForwardStep` adds four
  more: "cannot establish the existence of LHS values" at its `:|`, and three "assertion might
  not hold" at its assert.) `Inv` must say what every message in flight guarantees.
- **Count a full turn as `c.n` hops, not 0.** With `if d >= a then d - a else d + c.n - a`, the
  owner itself counts as passed: `StartStep`'s owner assert fails at the passed-nodes conjunct,
  and the `Elect` step fails (`} else {`, at the announcement conjunct), since a candidate back
  home has then "passed" nobody.
- **A predicate body is checked on its own.** It does not know `WF`. The owner predicate
  indexes `c.ids[o]`, so it needs `o < c.n` and `|c.ids| == c.n` among its own conjuncts;
  without the length, "index out of range" twice. `Inv` puts `WF(c, s)` first for the same
  reason: the later conjuncts index `leader` and `elected`.
- **"One of the ids" is part of `Safety`.** A learned winner must be some node's id, not only
  at least every id. Drop `v in c.ids` and `InvSafe` fails at Safety's
  `s.elected[i].v in c.ids`.
- **Keep the per-step lemmas.** Pasting `StartStep`'s and `ForwardStep`'s proofs into
  `InvStep`'s branches verifies under `./check` (resource limit 10M), but runs out of resource
  at 5M, the limit the reference solution meets: "Verification out of resource (InvStep)". The
  margin is thin: with one more (unneeded) conjunct `m.dst < c.n` in the owner predicate, the
  pasted version ran out at 10M as well when that line came first or last in the predicate,
  and verified when it came right after `o < c.n && |c.ids| == c.n`. Resource use depends on
  the order of conjuncts.
- **One `:|` per step, inside its branch.** A `:|` for a step's parameter before the split
  fails with "cannot establish the existence of LHS values that satisfy the such-that
  predicate": `Next` is only a disjunction there. The same message comes from naming an owner
  of a message that is not known to be in the network.
- **Duplicates are harmless.** A message sent twice is one element of the set, and `Inv` is
  about which messages exist, not how often they are received. The announcement is forwarded
  forever; that does not matter for safety either.
- **A `forall` statement needs `ensures`.** Without it Dafny warns, and warnings fail the check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Here the missing fact is usually a witness, a
  conjunct of `Inv`, or the induction hypothesis.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hops forward from `a` to `p` on the dial, once round = `d.size` hops | `Hops(d, a, p)`: `if a < p then p - a else p - a + d.size` | R1 |
| "strictly between `a` and `p`, going forward" | `Hops(d, a, k) < Hops(d, a, p)` | R1 |
| an owner per message, under a `forall` over the network | a named predicate `P(c, m, o)` with `o < c.n` inside; `exists o: nat :: P(c, m, o)` | R2 |
| the owner of the one new message | `assert P(c, newMsg, o);` at that owner | R2 |
| the owner of a message in the network | `var o: nat :\| P(c, m, o);` (needs `m in s.net` known) | R3 |
| one goal per kind of step | `if exists i: nat :: A(…) { var i: nat :\| A(…); LA(…); } else if … else { }` | W1 |
| "`v` is the largest element of the sequence `q`" | `v in q && forall k :: 0 <= k < \|q\| ==> q[k] <= v` | |
| `Inv` at every index of a run | induction on `k`: nothing at 0 (`InitInv` optional); `InvAt(c, b, k - 1); InvStep(c, b[k - 1], b[k]);` | R4, W2 |
| `Safety` at every index | `forall k \| 0 <= k < \|b\| ensures Safety(c, b[k]) { InvAt(c, b, k); InvSafe(c, b[k]); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
