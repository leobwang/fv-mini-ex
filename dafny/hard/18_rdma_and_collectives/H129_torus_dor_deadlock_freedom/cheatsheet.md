# H129 · Deadlock freedom on a 2D torus with dimension-order routing: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and lemmas, `requires`/`ensures`, datatypes, sequences,
recursive functions, `forall` and `exists`. M221 (the dateline ring) helps but is not required.
**New here:** a ranking function you design yourself, written as a three-level key; closed forms
along recursively built sequences, by induction with `{:induction false}`; facts about a
concatenation `s + t`; `:|` on four variables at once; induction on a sequence by its tail; and
witnesses for an `exists` over a sequence, with a `forall` and another `exists` inside.

**The domain in one paragraph.** InfiniBand links are lossless: a switch sends a packet over a link
only when the buffer at the other end has room (credit-based flow control). So a packet in the
buffer of one channel (a link and a virtual lane, VL) holds that buffer while it waits for room in
the next channel of its route. The channel dependency graph has an edge a -> b when some route uses
b right after a. If the graph has a cycle, every buffer on it can fill with packets waiting on each
other, and nothing moves again: a routing deadlock. Dally and Seitz: with no cycle there is no
deadlock. A k x k torus has a unidirectional ring in every row (X links, x -> x + 1, wrapping k - 1
-> 0) and every column (Y links). Dimension-order routing (DOR) sends every packet along X first,
then along Y, so a route never turns from Y back to X. For k >= 3 each ring alone still has a cycle
(at k = 2 a route makes at most one hop per dimension); the dateline fix gives each dimension two
lanes: a packet enters a dimension on VL0 and moves to VL1 after crossing that dimension's link out
of coordinate k - 1 (the dateline). A route crosses each dateline at most once, because it is
shorter than the ring in each dimension. The same two lanes are reused in both dimensions: the turn
X -> Y orders the dimensions, so they need no lanes of their own. Proving "no cycle" means finding
a number for each channel that goes up along every edge: a cycle would have to come back to a
smaller number. The traffic is RC, but nothing here depends on QPs (RC QP states RESET, INIT, RTR,
RTS, ERR; ModifyQP edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET,
any->ERR; PostSend only in RTS, PostRecv in INIT, RTR or RTS). Buffers and credits are not modeled:
this is the static argument.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H129` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| … related location: this proposition could not be proved, pointing at an `exists` or a `forall` inside a predicate | that part of the predicate's body is what is missing: an `exists` has no witness among the terms of the proof, or one case of a `forall` is not known | mention the witness terms (R8), or prove the missing case |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, that `requires` of the callee is not known | a stronger `requires` on the caller, or a fact before the call |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `s[j]` with `j` not known to be below `\|s\|` | a length fact (an `ensures \|s\| == n`, from a lemma call) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` a `:\|` needs is not known | `:\|` exactly the body of the predicate in the `requires` |
| verification out of resource | the verifier gave up, often on nonlinear arithmetic (a product of two variables) | write each level of a key as an `if`, not a product |

---

## Part 1 · `Rank`

Statement: give each channel `Chan(dim, x, y, vl)` an `int`. DepRank (Part 2) then demands that
every dependency goes from a lower rank to a higher one. Along a route: X hops (x up by 1 per
hop, except at the X dateline, where x drops from k - 1 to 0 and the lane goes from VL0 to VL1),
then the turn (X to Y, lane back to VL0), then Y hops (the same along y). So the rank orders by
dimension first, lane second, and the coordinate along the channel's own dimension third.

**R1 · a three-level key, each level an `if`** changes the **context**: when the middle level is
0 or 1 and the last level is in `0 .. W - 1`, the first level beats everything below it, and the
second beats the third. Each `if` adds a constant, so the arithmetic is linear and the verifier
compares keys of symbolic values with no help. Placeholders: garage spots `Spot(deck, half,
slot)`, `W` slots per half, `Key(p, W) = (if p.deck == Upper then 2 * W else 0) + (if p.half == 1
then W else 0) + p.slot`.

| Experiment | Verifier |
|---|---|
| probe `assert Key(Spot(Upper, 0, 0), W) > Key(Spot(Lower, 1, W - 1), W);` | ✓ known |
| probe `assert p.deck == Lower && q.deck == Upper ==> Key(p, W) < Key(q, W);` | ✓ known |
| probe `assert p.deck == q.deck && p.half < q.half ==> Key(p, W) < Key(q, W);` | ✓ known |
| probe `assert Key(Spot(Lower, 1, W), W) < Key(Spot(Upper, 0, 0), W);` | ✗ unknown |

The last probe is false: a slot equal to `W` reaches the next deck's first spot. In the exercise
the first level is the dimension (every Y channel above every X channel), the second the lane,
the third the coordinate along the channel's dimension, with `k` for `W`.

## Part 2 · `DepRank`

Statement: if some route has channel b right after channel a, then `Rank(a, k) < Rank(b, k)`.
`Dep` is an `exists` over the route's four ends; `Follows` inside it is an `exists` over an index.
A route is `XHops(…) + YHops(…)`, and each part is built one hop at a time from the front, so the
proof is an induction on the hop count for each part (milestones XSegment and YSegment), then the
concatenation (milestone RouteRises).

### Induction on the hop count

**R2 · `{:induction false}` plus a recursive lemma call** changes the **context**. With the
attribute Dafny does not induct by itself: the lemma's own ensures at `n - 1` is known only after
the recursive call. Call it at the arguments of the function's own recursive call, so the
hypothesis is about exactly the tail the sequence is built from. State the ensures for every index
`j` at once, and state the length too (indexing needs it). Placeholders:
`Ramp(x, n) = [x, x + 1, ..., x + n - 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert n > 0 ==> Ramp(x, n)[0] == x;` | ✓ known |
| off R2 `R2_ramp(x + 1, n - 1);` | ✗ postcondition `ensures \|Ramp(x, n)\| == n` · ✗ postcondition `ensures forall j :: 0 <= j < n ==> Ramp(x, n)[j] == x + j` |

The probe: one level of the function unfolds by itself. Everything deeper needs the call.

### The statement the induction needs

**R3 · a `requires` that rules out the reset** changes the **context**. A dial that counts
`x, x + 1, ...` and goes back to 0 after `top` has the closed form `x + j` only on a run that never
passes `top`. The `requires` says so, and it holds again at the recursive call (`x + 1`, `n - 1`),
so the induction goes through. Without it the closed form is false: `Dial(top, 2, top)` is
`[top, 0]`. Placeholders: `Dial(x, n, top)`, with `0 <= x`.

| Experiment | Verifier |
|---|---|
| off R3 `requires x + n <= top + 1` | ✗ postcondition `ensures forall j :: 0 <= j < n ==> Dial(x, n, top)[j] == x + j` |

In the exercise each segment lemma is about the hops from any start coordinate and any start
lane: one hop after the dateline the rest is on VL1, so a statement about VL0 only would not be
inductive. On VL0 the hops may cross the dateline (once). On VL1 they must not cross it again:
that is the R3-style `requires`, written as an implication from `vl == 1`.

### Two segments and the turn

**R4 · a closed form for each part of `s + t`** changes the **context**. An index `j` into
`s + t` lands in `s`, in `t`, or at the seam (`j = |s| - 1`, `j + 1 = |s|`). The verifier splits
these cases by itself; what it lacks is a closed form, and even the length, of each part. One
lemma call per part gives both, and the seam then follows from the `requires` (the first ramp
ends below where the second starts). Placeholders: `Two(x, m, z, n) = Ramp(x, m) + Ramp(z, n)`,
with `x + m <= z`.

| Experiment | Verifier |
|---|---|
| probe `assert m > 0 && n > 0 ==> Two(x, m, z, n)[m - 1] < Two(x, m, z, n)[m];` | ✗ unknown |
| off R4 `R2_ramp(x, m);` | ✗ postcondition `ensures forall j :: 0 <= j < \|Two(x, m, z, n)\| - 1 ==> Two(x, m, z, n)[j] < Two(x, m, z, n)[j + 1]` |
| off R4 `R2_ramp(z, n);` | ✗ postcondition `ensures forall j :: 0 <= j < \|Two(x, m, z, n)\| - 1 ==> Two(x, m, z, n)[j] < Two(x, m, z, n)[j + 1]` |

The probe sits before the calls: it fails with "index out of range" as well, since the parts'
lengths are not known yet. In the exercise the seam is the turn from X to Y: the last X channel
has a rank below `2k` and the first Y channel a rank of at least `2k`, which is what Rank's
dimension level is for.

### Naming the witnesses of an `exists`

**R5 · `x, m, z, n :| P(x, m, z, n);`** changes the **context**. From a known `exists` over four
variables it picks one tuple and names it; afterwards `P` is known at those names and nothing else
about them. Then lemmas can be called at them. Usually you write
`var x: int, m: nat, z: int, n: nat :| P(x, m, z, n);`; untyped variables (`var a, b, c, d :| …`)
get their types from `P`. In the guide the variables are declared first only so the file still
resolves with the step commented out. Placeholders: `InTwo(v, top)`, "v is on two ramps that end by
`top`".

| Experiment | Verifier |
|---|---|
| off R5 `x, m, z, n :\| x + m <= z && z + n <= top + 1 && v in Two(x, m, z, n);` | ✗ postcondition `ensures v <= top` |
| probe `assert v in Two(x, m, z, n);` | ✓ known |

### Worked combination

**W1 · R5 + R4:** a value right before another on two ramps (the first ending below the second)
is smaller. Name the four numbers with `:|`, call R4's lemma on them. It covers every index, so
the index inside `Then` needs no name: the verifier finds it by itself.

| Experiment | Verifier |
|---|---|
| probe `assert a < b;` | ✗ unknown |
| off W1 `R4_concat(x, m, z, n);` | ✗ postcondition `ensures a < b` |

DepRank is W1 with routes for the two ramps, `Rank` for the values, and RouteRises for R4's lemma.

## Part 3 · `NoClosedWalk`

Statement: a walk `w` of at least 2 channels in which every channel depends (`Dep`) on the one
before it never ends at its first channel. That is "the dependency graph has no cycle", with the
cycle written as a sequence. The rank turns it into a chain of `<`.

**R6 · induction on a sequence by its tail** changes the **context**. A recursive call on `s[1..]`
adds the lemma's ensures for `s[1..]`, whose first element is `s[1]` and whose last is `s`'s last:
the verifier sees both by itself. The `requires` (length, every adjacent pair) also hold for
`s[1..]` with no step. With the first pair, that closes the chain. Placeholders: `s: seq<int>`
with every adjacent pair increasing.

| Experiment | Verifier |
|---|---|
| probe `assert \|s\| > 2 ==> s[1..][0] == s[1] && s[1..][\|s\| - 2] == s[\|s\| - 1];` | ✓ known |
| off R6 `R6_chain(s[1..]);` | ✗ postcondition `ensures s[0] < s[\|s\| - 1]` |

### Worked combination

**W2 · R6 + W1:** a chain whose every adjacent pair `Rises` (W1's predicate) goes up from its first
value to its last. W1's lemma on the first pair, then the induction on the tail.

| Experiment | Verifier |
|---|---|
| off W2 `W1_rises(s[0], s[1]);` | ✗ postcondition `ensures s[0] < s[\|s\| - 1]` |
| off W2 `W2_chain(s[1..]);` | ✗ postcondition `ensures s[0] < s[\|s\| - 1]` |

The milestone WalkRank is W2 with `Dep` for `Rises` and DepRank for W1's lemma. NoClosedWalk then
follows in one call: equal channels have equal ranks.

## Part 4 · `OneVLCycle`

Statement: with one lane and k = 3 a closed walk exists: `exists w :: ClosedWalkOneVL(w, 3)`.
That is an `exists` over a sequence; inside it, a `forall` over the walk's edges; inside that, each
edge is a `DepOneVL` fact, an `exists` over a route's four ends with `Follows`, an `exists` over an
index, inside.

**R7 · `assert P(s);` before an `exists s :: P(s)` goal** changes the **context**. The verifier
never invents a sequence: it tries only terms already in the proof, and `var s := …;` does not
mention `P(s)`. The assert proves `P` at your `s` and puts the term in. A `forall` inside `P` over
the indexes of a literal of known length needs no step: the verifier splits the indexes by itself.
Placeholders: `Up3(s)`, "s has 3 elements, each above the one before".

| Experiment | Verifier |
|---|---|
| probe `assert s[0] < s[1] && s[1] < s[2];` | ✓ known |
| off R7 `assert Up3(s);` | ✗ postcondition `ensures exists s :: Up3(s)` |

The probe passes and does not help: the term `Up3(s)` is still missing.

**R8 · `assert s[i] == a && s[i + 1] == b;` before a nested `exists` goal** changes the
**context**. Indexed terms of one concrete sequence give both witnesses at once: the sequence (so
the outer variables) and the index. Knowing the whole sequence is not enough, and neither is
asserting the inner predicate alone. Placeholders: `Then(s, a, b)`, "b comes right after a in s",
and `DialStep(a, b, top)`, "some dial run has b right after a".

| Experiment | Verifier |
|---|---|
| probe `assert Dial(top, 2, top) == [top, 0];` | ✓ known |
| probe `assert Then(Dial(top, 2, top), top, 0);` | ✗ unknown |
| off R8 `assert Dial(top, 2, top)[0] == top && Dial(top, 2, top)[1] == 0;` | ✗ postcondition `ensures DialStep(top, 0, top)` · ✗ postcondition `exists x: int, n: nat :: 0 <= x <= top && Then(Dial(x, n, top), a, b)` |

### Worked combination

**W3 · R8 + R7:** a dial with `top = 2` has a closed loop of `DialStep` facts, 0 -> 1 -> 2 -> 0.
One R8 assert per step, each naming a two-reading run that is exactly that step (the last one
wraps), then the R7 assert on the whole loop.

| Experiment | Verifier |
|---|---|
| off W3 `assert Dial(0, 2, 2)[0] == s[0] && Dial(0, 2, 2)[1] == s[1];` | ✗ assertion `assert Loop(s, 2);` · ✗ assertion `forall i :: 0 <= i < \|s\| - 1 ==> DialStep(s[i], s[i + 1], top)` |
| off W3 `assert Dial(1, 2, 2)[0] == s[1] && Dial(1, 2, 2)[1] == s[2];` | ✗ assertion `assert Loop(s, 2);` · ✗ assertion `forall i :: 0 <= i < \|s\| - 1 ==> DialStep(s[i], s[i + 1], top)` |
| off W3 `assert Dial(2, 2, 2)[0] == s[2] && Dial(2, 2, 2)[1] == s[3];` | ✗ assertion `assert Loop(s, 2);` · ✗ assertion `forall i :: 0 <= i < \|s\| - 1 ==> DialStep(s[i], s[i + 1], top)` |
| probe `assert exists t :: Loop(t, 2);` | ✗ unknown |
| off W3 `assert Loop(s, 2);` | ✗ postcondition `ensures exists s :: Loop(s, 2)` |

Without one of the three step asserts, the error lands on the R7 assert, pointing at the `forall`
inside `Loop`: one edge is missing. The probe sits before the R7 assert: the `exists` is not
known until the term `Loop(s, 2)` is. OneVLCycle is W3 with routes for dial runs: for each edge
of one row's (or one column's) ring on VL0, a two-hop `RouteOneVL` that is exactly that edge.

## Traps

- **A segment lemma about a route's start alone is not inductive.** One hop after the dateline the
  rest of the hops is on VL1, and the closed form must hold there too. State the lemma for any
  start lane (R3's lesson).
- **On VL1 the rank drops at the dateline.** A VL1 hop out of coordinate `k - 1` followed by a VL1
  hop out of 0 would go from rank `2k - 1` down to `k` (inside X). The segment lemma's `requires`
  must forbid it, and routes satisfy it because each part is shorter than the ring (`n <= k`).
- **Your segment lemmas verify with an empty body without `{:induction false}`.** Dafny inducts on
  a lemma's parameters by itself unless the lemma says `{:induction false}`. The milestones carry
  the attribute so that the induction call is yours. (The spec lemmas DepRank, NoClosedWalk and
  OneVLCycle fail with an empty body, so they need no attribute.)
- **Lane and coordinate are not enough.** A rank that leaves out the dimension proves both segment
  lemmas and fails RouteRises: at the turn the lane goes back to VL0 and the coordinate changes
  axis, so the rank can drop. Put every Y channel above every X channel.
- **Write each level of the key as an `if`.** `c.vl * k` multiplies two variables (nonlinear
  arithmetic). It verifies here only while the segment lemmas require `vl <= 1`: without that
  requires both XSegment and YSegment fail (their rank ensures), since a run that starts on lane 2
  drops to lane 1 at the dateline. `if c.vl == 1 then k else 0` is linear, and the solution's
  segment lemmas verify with or without `vl <= 1`.
- **Asserting a whole route does not give the witness.** `assert RouteOneVL(1, 0, 0, 0, 3) ==
  [w[1], w[2]];` verifies and leaves that edge unproved. Name the route at indexes 0 and 1 (R8).
- **The walk itself is a witness too.** After the three edge asserts the ensures still fails until
  you assert `ClosedWalkOneVL(w, 3)` for your `w` (R7).
- **`Fwd`/`Back` use one `if`, never `% k`.** The verifier proves the ring facts the segment lemmas
  need (`Fwd(k - 1, 1, k) == 0`) by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| order triples (level 1, level 2 in {0, 1}, level 3 in `0 .. W - 1`) as one int | `(if top-level then 2 * W else 0) + (if mid == 1 then W else 0) + low` | R1 |
| induction on a count, written out | `lemma {:induction false} L(…, n: nat) decreases n { if n > 0 { L(…, n - 1); } }` | R2 |
| a fact about every element of a recursively built sequence | `ensures \|F(…, n)\| == n` and `ensures forall j :: 0 <= j < n ==> F(…, n)[j] == …` | R2 |
| an induction whose statement changes after a switch | generalize the fixed argument to a parameter, plus `requires mode == 1 ==> (no second switch)` | R3 |
| facts about every index of `s + t` | one closed-form lemma call per part; the cases (in `s`, seam, in `t`) split by themselves | R4 |
| use an `exists` over four variables from a `requires` | `var a, b, c, d :\| <the predicate's body>;` then a lemma call at them | R5, W1 |
| a fact from the first to the last element of a chain | induction on the tail: the pair lemma on `s[0], s[1]`, then `L(s[1..])` when `\|s\| > 2` | R6, W2 |
| prove `exists s :: P(s)` | `var s := [ … ];` then `assert P(s);` | R7, W3 |
| prove a nested `exists` on concrete values | `assert r[i] == a && r[i + 1] == b;` for one concrete `r` | R8, W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
