# M221 · Dateline virtual lanes break the ring cycle: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and lemmas, `requires`/`ensures`, datatypes, sequences,
recursive functions, `forall` and `exists`. **New here:** a ranking function written as a
two-level key, a helper lemma whose statement is more general than the one it serves (any start
lane, plus a side condition), induction with `{:induction false}`, `:|` on two variables at once,
and witnesses for an `exists` with another `exists` inside.

**The domain in one paragraph.** InfiniBand links are lossless: a switch sends a packet over a
link only when the buffer at the other end has room (credit-based flow control). So a packet that
sits in the buffer of one channel (a link and a virtual lane, VL) holds that buffer while it waits
for room in the next channel of its route. If channel a can wait on channel b, b on c, and so on
back to a, every buffer in that circle can fill with packets waiting on each other, and nothing
moves again: a routing deadlock. The channel dependency graph has an edge a -> b when some route
uses b right after a. Dally and Seitz: if this graph has no cycle, routing cannot deadlock. On a
unidirectional ring with one lane and N >= 3 switches, the graph has the cycle link 0 -> link 1 ->
... -> link N - 1 -> link 0 (with N = 2 every route is one hop, so there are no edges at all). The
dateline fix uses two lanes, and the lane is part of the routing function: every packet starts on
VL0, crosses link N - 1 (the dateline) on VL0, and takes every later hop on VL1. (Real InfiniBand
switches choose the VL per hop from the packet's service level and the in/out port pair, through
SL-to-VL tables; how a subnet manager encodes the dateline rule that way is not modeled.) A route
is shorter than the ring, so it crosses the dateline at most once. Proving "no cycle" means
finding a number for each channel that goes up along every edge: a cycle would have to come back
to a smaller number. Queue pairs, buffers and credits are not modeled: this is the static
argument.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or `✗ out of resource` (the verifier gave up) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M221` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| … related location: this proposition could not be proved, pointing at an `exists` | the `exists` inside a predicate in the goal has no witness among the terms of the proof | mention the witness terms (R5) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, that `requires` of the callee is not known | a stronger `requires` on the caller, or a fact before the call |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `s[j]` with `j` not known to be below `\|s\|` | a length fact (an `ensures \|s\| == k`) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` a `:\|` needs is not known | `:\|` exactly the body of the predicate in the `requires` |
| verification out of resource | the verifier gave up, often on nonlinear arithmetic (a product of two variables) | split cases so the product has a known factor, or use an `if` |

---

## Part 1 · `Rank`

Statement: give each channel `Chan(link, vl)` an `int`. DepRank (Part 2) then demands that every
dependency goes from a lower rank to a higher one. Along a route the link goes up by 1 per hop,
except at the dateline, where it drops from N - 1 to 0, and that is the hop where the lane goes
from 0 to 1. So the rank must order by lane first and by link second.

**R1 · a two-level key `row * W + col`** changes the **context**: when `0 <= col < W`, a higher
row beats every column of a lower row, so the pair is ordered row first, column second, as one
int. `row * W` multiplies two variables (nonlinear arithmetic). With the row known to be 0 or 1
the verifier handles it; with a symbolic row it can run out of resources. Placeholders: theater
seats `Seat(row, col)`, `W` seats per row, `Key(p, W) = p.row * W + p.col`.

| Experiment | Verifier |
|---|---|
| probe `assert Key(Seat(1, 0), W) > Key(Seat(0, W - 1), W);` | ✓ known |
| probe `assert p.row == 0 && q.row == 1 ==> Key(p, W) < Key(q, W);` | ✓ known |
| probe `assert p.row < q.row ==> Key(p, W) < Key(q, W);` | ✗ out of resource `method R1_key(W: int, p: Seat, q: Seat)` |
| probe `assert Key(Seat(0, W), W) < Key(Seat(1, 0), W);` | ✗ unknown |

The third probe is true but fails: it is the symbolic-row case, and the verifier runs out of
resources on it. The fourth is false: a column equal to `W` is the next row's first seat.

## Part 2 · `DepRank`

Statement: if some route has channel b right after channel a, then `Rank(a, N) < Rank(b, N)`.
`Dep` is an `exists` over the route's two ends; `Follows` inside it is an `exists` over an index.
A route is `Hops(src, Back(dst, src, N), 0, N, true)`, and `Hops` is built one hop at a time from
the front, so the proof is an induction on the hop count, in a helper lemma.

### Induction on the hop count

**R2 · `{:induction false}` plus a recursive lemma call** changes the **context**. With the
attribute Dafny does not induct by itself: the lemma's own ensures at `k - 1` is known only after
the recursive call. Call it at the arguments of the function's own recursive call, so the
hypothesis is about exactly the tail the sequence is built from. State the ensures for every index
`j` at once, and state the length too (indexing needs it). Placeholders:
`Climb(x, k) = [x, x + 1, ..., x + k - 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert k > 0 ==> Climb(x, k)[0] == x;` | ✓ known |
| off R2 `R2_climb(x + 1, k - 1);` | ✗ postcondition `ensures \|Climb(x, k)\| == k` · ✗ postcondition `ensures forall j :: 0 <= j < k ==> Climb(x, k)[j] == x + j` |

The probe: one level of the function unfolds by itself. Everything deeper needs the call.

### The statement the induction needs

**R3 · a `requires` that rules out the reset** changes the **context**. A dial that counts
`x, x + 1, ...` and goes back to 0 after `top` has the closed form `x + j` only on a run that never
passes `top`. The `requires` says so, and it holds again at the recursive call (`x + 1`, `k - 1`),
so the induction goes through. Without it the closed form is false: `Dial(top, 2, top)` is
`[top, 0]`. Placeholders: `Dial(x, k, top)`, with `0 <= x`.

| Experiment | Verifier |
|---|---|
| off R3 `requires x + k <= top + 1` | ✗ postcondition `ensures forall j :: 0 <= j < k ==> Dial(x, k, top)[j] == x + j` |

In the exercise the helper is about `Hops(s, k, vl, N, true)` for any start `s` and any start
lane `vl`: one hop after the dateline the tail is a `Hops` on VL1, so a statement about lane 0
only would not be inductive. On VL0 the hops may cross the dateline (once). On VL1 they must not
cross it again: that is the R3-style `requires`, written as an implication from `vl == 1`.

### Naming the witnesses of an `exists`

**R4 · `x, k :| P(x, k);`** changes the **context**. From a known `exists x, k :: P(x, k)` it picks
one pair and names it; afterwards `P(x, k)` is known and nothing else about `x` and `k`. Then a
lemma can be called at `x` and `k`. Usually you write `var x: int, k: nat :| P(x, k);`. In the
guide the variables are declared first only so the file still resolves with the step commented
out. Placeholders: `SomeRun(v, top)`, "v is a reading on some run that never resets".

| Experiment | Verifier |
|---|---|
| off R4 `x, k :\| 0 <= x && x + k <= top + 1 && v in Dial(x, k, top);` | ✗ postcondition `ensures v <= top` |
| probe `assert v in Dial(x, k, top);` | ✓ known |

### Worked combination

**W1 · R4 + R3:** one dial reading comes right before another on some run that never resets, so
the first is smaller. Name the run with `:|`, call R3's lemma on it. Its closed form covers every
index, so the index inside `Then` needs no name: the verifier finds it by itself.

| Experiment | Verifier |
|---|---|
| probe `assert a < b;` | ✗ unknown |
| off W1 `R3_no_reset(x, k, top);` | ✗ postcondition `ensures a < b` |

DepRank is W1 with routes for runs, `Rank` for the readings, and your helper for R3's lemma.

## Part 3 · `Cycle`

Statement: with one lane and N = 4, the four dependencies (0,VL0) -> (1,VL0) -> (2,VL0) ->
(3,VL0) -> (0,VL0) all hold. Each is a `DepOneVL` fact: an `exists` over a route's ends, with
`Follows`, an `exists` over an index, inside.

**R5 · `assert s[i] == a && s[i + 1] == b;` before a nested `exists` goal** changes the
**context**. The verifier never invents a witness: it tries only terms already in the proof.
Indexed terms of one concrete sequence give both witnesses at once: the sequence (so the outer
variables) and the index. Knowing the whole sequence is not enough, and neither is asserting the
inner predicate alone. Placeholders: `Then(s, a, b)`, "b comes right after a in s", and the goal
`exists x :: 0 <= x < 10 && Then(Climb(x, 3), 5, 6)`.

| Experiment | Verifier |
|---|---|
| probe `assert Climb(4, 3) == [4, 5, 6];` | ✓ known |
| probe `assert Then(Climb(4, 3), 5, 6);` | ✗ unknown |
| off R5 `assert Climb(4, 3)[1] == 5 && Climb(4, 3)[2] == 6;` | ✗ postcondition `ensures exists x :: 0 <= x < 10 && Then(Climb(x, 3), 5, 6)` |

The first probe passes and still does not help: the terms `Climb(4, 3)[1]` and `[2]` are missing.

### Worked combination

**W2 · R5 on the reset:** without R3's `requires`, a dial run can go from `top` back to 0. The
witness is a run of two readings that is exactly that step.

| Experiment | Verifier |
|---|---|
| off W2 `assert Dial(top, 2, top)[0] == top && Dial(top, 2, top)[1] == 0;` | ✗ postcondition `ensures exists x: int, k: nat :: 0 <= x && Then(Dial(x, k, top), top, 0)` |

Cycle is four W2s: for each edge, a two-hop route that is exactly that edge.

## Traps

- **A helper about `Route` alone is not inductive.** One hop later the rest of a route is a
  `Hops` that may already be on VL1, and the rank formula must hold there too. State the helper
  for any start lane (R3's lesson).
- **On VL1 the rank drops at the dateline.** Hop `N - 1` on VL1 followed by hop 0 on VL1 would go
  from rank `2N - 1` down to `N`. The helper's `requires` must forbid it, and routes satisfy it
  because they are shorter than the ring (`k <= N`).
- **Your helper may verify with an empty body.** Dafny inducts on a lemma's parameters by itself
  unless the lemma says `{:induction false}`. The attribute is not needed for the proof; the
  solution writes it and the recursive call so the induction is visible, and the DepRank
  checkpoints assume it. (The spec lemmas DepRank and Cycle fail with an empty body, so
  they need no attribute.)
- **`c.vl * N` is nonlinear.** It verifies here, because the helper knows `vl <= 1`. A rank over
  many lanes with a symbolic lane can run out of resources (R1's third probe);
  `if c.vl == 0 then c.link else N + c.link` is the linear way to write the same key.
- **Asserting the whole route does not give the witness.** `assert RouteOneVL(0, 2, 4) ==
  [Chan(0, 0), Chan(1, 0)];` verifies and leaves the ensures unproved. Name the route at indexes 0
  and 1 (R5).
- **`Fwd`/`Back` use one `if`, never `% N`.** The verifier proves the ring facts the helper needs
  (`Fwd(N - 1, 1, N) == 0`) by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| order pairs (row, col) with `0 <= col < W` as one int | `row * W + col`, or `if row == 0 then col else W + col` for two rows | R1 |
| induction on a count, written out | `lemma {:induction false} L(…, k: nat) decreases k { if k > 0 { L(…, k - 1); } }` | R2 |
| a fact about every element of a recursively built sequence | `ensures \|F(…, k)\| == k` and `ensures forall j :: 0 <= j < k ==> F(…, k)[j] == …` | R2 |
| an induction whose statement changes after a switch | generalize the fixed argument to a parameter, plus `requires mode == 1 ==> (no second switch)` | R3 |
| use an `exists` from a `requires` | `var x: int, k: nat :\| <the predicate's body>;` then a lemma call at `x, k` | R4, W1 |
| prove a nested `exists` on concrete values | `assert s[i] == a && s[i + 1] == b;` for one concrete `s` | R5, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
