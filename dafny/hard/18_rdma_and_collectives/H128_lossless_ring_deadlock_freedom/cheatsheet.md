# H128 · Lossless dateline ring never gets stuck: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma (or predicate) **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** a protocol as a ghost state machine (`Init`, a `Step` datatype of labels,
`NextStep`, `Next` as an `exists` over labels, `IsTrace`) and the three obligations of an
inductive invariant, as in M211; M221's dateline rule and its rank `vl * N + link`; the linear
ring helper `Fwd` instead of `%`. **New here:** a safety property that says "some step is
enabled" (not stuck) instead of "nothing bad holds"; an invariant you design yourself whose
weaker versions are still inductive, so the gap shows up only where the invariant is used; a
lemma that *returns* the highest occupied slot, by recursion on a bound; naming a term so that a
`forall` fact fires at it; witnesses for an `exists` and for a negated `forall`; induction over
the index of a run; a concrete run that ends stuck.

**The domain in one paragraph.** InfiniBand links are lossless. A switch may send a packet over a
link only when the buffer at the other end has room (credit-based flow control), so a packet
that cannot move simply waits; nothing is ever dropped. On a ring, that can go wrong: if every
buffer is full and every packet waits for the buffer ahead of it, all of them wait forever (a
deadlock). The fix is the *dateline*: every link carries two virtual lanes (VLs), each with its
own buffer, packets start on VL0, and a packet that crosses the dateline link (here link
`N - 1`, into switch 0) continues on VL1. A packet on VL1 is ejected before it reaches the
dateline again, so the wait-for chains cannot close into a circle. M221 proved this as a static
fact about routes (the channel dependency graph has no cycle). This problem proves what it is for:
in every reachable state, either the network is empty or some packet can move. The argument is
M221's rank put to work: order the `2N` buffers VL0 links first, then VL1 links, and take the
full buffer of highest rank. Its packet's next buffer ranks higher still (on VL0 the link goes up
or the packet moves to VL1; on VL1 the link goes up, because the packet never crosses the
dateline again), so that buffer is free, or the packet is ejected right here. With one VL the
same ring deadlocks after four injections (`OneVLDeadlock`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H128` checks that. To try a
change to the exercise itself (the SKELETON's checkpoints), copy `problem.dfy` or your solution
and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call, witness or step that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** a predicate | Dafny unfolded the predicate (`Inv`, `CanMove`, `IsTrace`) and names the conjunct or disjunct that failed | for `InvStep`: that conjunct is broken by some step; for the `CanMove` assert: the next slot is not known to be free |
| assertion might not hold | the asserted fact is not known there | the step that would supply it: a conjunct of `Inv`, or a term that makes a `forall` fire (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`, or a conjunct inside it) | at the call the arguments are not known to meet the callee's `requires` | a fact the caller is missing (here usually `Inv`: call `InvAt` first) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary value | the per-value step in the body (R5) |
| out-parameter 'i', which is subject to definite-assignment rules, might be uninitialized at this return point | some path of a lemma with `returns (i: int)` never assigns `i` | assign `i` on every path (start with a default, as R2 does) |
| Warning: Could not find a trigger for this quantifier | a `forall`/`exists` you wrote has no function or index term to trigger on (an `exists` over `N + l`, say); warnings fail the check | name the body as a predicate and quantify over that, or quantify over the index itself |

---

## Part 1 · `NeverStuck` and its milestones

Statement: with the dateline rule, the last state of every run is not `Stuck`: either every slot
is free, or some `Move(l, v)` is enabled (`CanMove`). An `Inject` does not count. `NeverStuck` is
the frozen hole. `Inv` and the milestones below it are yours to keep, change or delete. The path
the SKELETON follows: design `Inv` (R1) so that `InvInit` and `InvStep` verify *and* the
highest-rank argument goes through; find the highest full slot (R2); show it can move, naming the
next slot so `Highest`'s `forall` fires (R4), with a `forall` statement for the empty case (R5)
and a witness for `CanMove` (R3, W1); carry `Inv` along the run (R6, W2).

### The invariant

**R1 · a conjunct about every occupied slot** changes the **goal list**. Each conjunct of an
invariant is assumed before a step and must be proved after it. `GSafe` alone (the last slot of
the belt is free) is not kept: `GAdvance` may move a box from the second-to-last slot onto the
last one, and `GSafe` says nothing about where boxes are headed. The second conjunct says it for
every box: `forall i :: 0 <= i < |b| && b[i].Box? ==> i <= b[i].exit < |b| - 1`. A box on the
second-to-last slot is then at its exit and can only leave. In the exercise, a slot is
`Some(d)` instead of `Box(exit)`, and the conjunct that matters is about where a VL1 packet is
headed compared with its link. Placeholders: `Slot = Free | Box(exit)`, `GLoad`, `GAdvance`,
`GUnload`, `GSafe`.

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall i :: 0 <= i < \|b\| && b[i].Box? ==> i <= b[i].exit < \|b\| - 1)` | ✗ postcondition `ensures GInv(b')` · ✗ postcondition `ensures GInv(t[k])` |

The first error sits at `R1_step`'s opening brace, with related location the `GSafe` line: the
conjunct a step broke. The second is R6's lemma, which relies on `R1_step`'s result. In the
exercise there is a twist: dropping the VL1 conjunct leaves `InvStep` **verifying** (a weaker
invariant can be inductive), and the error appears in `InvNotStuck` instead, at the `CanMove`
assert. An inductive `Inv` is not enough; it must be strong enough for the lemma that uses it.

### The highest full slot

**R2 · a lemma that returns a value, by recursion on a bound** changes the **context** at the
call: `var i := L(…);` gives a value `i` and every `ensures` about it. `R2_last(a, r)` returns
the last index below `r` where `a` is negative, or `-1`. It starts from `i := r - 1` (right
when `r == 0`, or when `a[r - 1]` is negative) and otherwise recurses one below `r`: the
recursive call gives the `ensures` for `r - 1`, and `a[r - 1] >= 0` extends the third one to
`r`. Every path assigns `i`. Placeholders: `a: seq<int>`, the bound `r`.

| Experiment | Verifier |
|---|---|
| off R2 `i := R2_last(a, r - 1);` | ✗ postcondition `ensures i >= 0 ==> a[i] < 0` |

Without the call `i` stays at `r - 1`, and `a[r - 1]` is not negative on that path.

### Witnesses

**R3 · `assert P(w);` before an `exists j :: P(j)` goal** changes the **context**: the verifier
never invents a witness; it tries only terms already in the proof. The probe shows that every
fact `GCan(b, i)` needs is known, yet the `exists` fails without the term `GCan(b, i)`. The same
holds for a goal that *negates* a `forall`: `!Stuck` (some `CanMove` holds) and `!Empty` (some
slot is full) are `exists` goals in disguise. Placeholders: `GCan(b, i)`: the box on slot `i` can
move.

| Experiment | Verifier |
|---|---|
| probe `assert b[i].Box? && b[i + 1] == Free;` | ✓ known |
| off R3 `assert GCan(b, i);` | ✗ postcondition `ensures exists j :: GCan(b, j)` |

### Two names for one slot

**R4 · naming the term a `forall` fact is about** changes the **context**. A known
`forall j :: … ==> Flat(g, j) == 0` is used only at the `j` for which a term `Flat(g, j)` appears
in the proof. The goal mentions `g.bot[x]`, never `Flat(g, |g.top| + x)`, so the verifier never
tries that `j`. The assert writes the term and says it is `g.bot[x]`; then the `forall` fires. The
probe shows that mentioning the term is all it takes. In the exercise `Buf(N, s, i)` and
`Get(N, s, l, v)` are the two names, and `Highest`'s "free above `i`" is about `Buf`.
Placeholders: `Two(top, bot)`, `Flat(g, j)`: index `j < |top|` is `top[j]`, index `|top| + x` is
`bot[x]`.

| Experiment | Verifier |
|---|---|
| probe `assert Flat(g, \|g.top\| + x) == 0;` | ✓ known |
| off R4 `assert Flat(g, \|g.top\| + x) == g.bot[x];` | ✗ postcondition `ensures g.bot[x] == 0` |

**R5 · `forall x | R(x) ensures Q(x) { … }`** (a `forall` statement) changes the **context**: the
body proves `Q(x)` for an arbitrary `x` with `R(x)`, and afterwards `forall x :: R(x) ==> Q(x)` is
known. The body is where per-`x` steps go: here R4's step, once for each row.

| Experiment | Verifier |
|---|---|
| off R5 `assert Flat(g, x) == g.top[x] && Flat(g, \|g.top\| + x) == g.bot[x];` | ✗ forall postcondition `forall x \| 0 <= x < \|g.top\| ensures g.top[x] == 0 && g.bot[x] == 0 {` |

The verifier reports two errors on that line, one per half of the `ensures`.

**W1 · R2 + R1 + R3:** on a belt where `GInv` holds, every slot is free or some box can move.
`W1_top` is R2 on slots: the highest occupied slot below `r`. If `i >= 0`, the box there either
is at its exit, or `GInv` says its exit is further on, so slot `i + 1` exists, and it is free
because `i` is the highest occupied slot. `assert GCan(b, i);` (R3) gives the witness. With no box
(`i == -1`), the third `ensures` of `W1_top` is `GEmpty(b)` directly; in the exercise the two
names of R4 make that case a `forall` statement (R5).

| Experiment | Verifier |
|---|---|
| off W1 `i := W1_top(b, r - 1);` | ✗ postcondition `ensures i >= 0 ==> b[i].Box?` |
| off W1 `assert GCan(b, i);` | ✗ postcondition `ensures GEmpty(b) \|\| GMoves(b)` |

In the exercise the same steps work on `2N` slots in rank order, plus one R4 step for the next
slot: its rank is higher than `i` only because of `Inv`'s VL1 conjunct.

### From the invariant to the last state of a run

**R6 · induction on the index of a run** changes the **context**. The recursive call at `k - 1`
gives `GInv(t[k - 1])`, and `GTrace` gives `GNext(t[k - 1], t[k])` (the probe). From those two,
the verifier proves `GInv(t[k])` by itself, as `R1_step`'s empty body shows; no `R1_step` call is
needed. At `k == 0`, `GInit` gives `GInv` directly. The guide lemma carries `{:induction false}`
so the step is needed; the exercise's `InvAt` needs the call without it too. Placeholders:
`t: seq<seq<Slot>>`, `GTrace`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_at(t, k - 1);` | ✗ postcondition `\|b\| >= 1 && b[\|b\| - 1] == Free` · ✗ postcondition `i <= b[i].exit < \|b\| - 1` |
| probe `assert GNext(t[k - 1], t[k]);` | ✓ known |

The verifier reports three errors at `if k > 0 {`: two with related location the `GSafe` line
(one per half of its `&&`) and one with related location the R1 conjunct. Together they name
the conjuncts of `GInv` that are no longer known.

**W2 · R6 + W1:** the last state of every run is empty or has a box that can move: R6 at index
`|t| - 1`, then W1. This is `NeverStuck`'s shape.

| Experiment | Verifier |
|---|---|
| off W2 `R6_at(t, \|t\| - 1);` | ✗ precondition `\|b\| >= 1 && b[\|b\| - 1] == Free` · ✗ precondition `i <= b[i].exit < \|b\| - 1` |
| off W2 `W1_moves(t[\|t\| - 1]);` | ✗ postcondition `ensures GEmpty(t[\|t\| - 1]) \|\| GMoves(t[\|t\| - 1])` |

The first row is three errors at the `W1_moves` call, as in R6: two for the halves of `GSafe`,
one for the R1 conjunct.

## Part 2 · `OneVLDeadlock`

Statement: without the dateline rule (`dateline == false`), on a ring of 4, some run ends `Stuck`.
Only VL0 is ever used, so four injections can fill every slot with packets that all wait for the
slot ahead. The trace is a list of concrete states; each step hides an `exists` in `Next`.

**R7 · a witness run: one assert of a step predicate per step** changes the **context**. `GTrace`
hides an `exists` inside `GNext` for every pair of neighbouring states, and the verifier does not
guess a step's arguments. Asserting the step predicate at its two states and its arguments gives
the witness. In the exercise the assert is `NextStep` with an `Inject` label and `false`. The end
state's "no `CanMove`" needs no step there (every slot is concrete), but its "not `Empty`" is a
negated `forall` and needs one full slot named (R3). Placeholders: the belt states `s0`, `s1`,
`s2`.

| Experiment | Verifier |
|---|---|
| off R7 `assert GLoad(s0, s1, 0, 1);` | ✗ postcondition `\|t\| >= 1 && GInit(t[0]) && forall k :: 0 <= k < \|t\| - 1 ==> GNext(t[k], t[k + 1])` |
| off R7 `assert GAdvance(s1, s2, 0);` | ✗ postcondition `\|t\| >= 1 && GInit(t[0]) && forall k :: 0 <= k < \|t\| - 1 ==> GNext(t[k], t[k + 1])` |

## Traps

- **A weaker `Inv` can still be inductive.** `Inv := WF`, or `Inv` without the VL1 conjunct, makes
  `InvInit` and `InvStep` verify. The failure appears only in `InvNotStuck`, as "assertion might
  not hold" on the `CanMove` assert, related location the `|| Get(…) == None` line of `CanMove`.
  The state that defeats the argument is unreachable but allowed by the weak `Inv`: a VL1 packet
  on link `N - 1` whose next slot (link 0, VL1) ranks *lower*. Strengthen `Inv` until every full
  slot's next slot ranks higher.
- **Without the VL0 conjunct the VL1 conjunct is not kept.** A packet crossing the dateline lands
  on VL1, and the VL1 conjunct needs its destination to be a switch: `InvStep` fails at its `{`,
  related location the VL1 conjunct.
- **`Buf` and `Get` are two names for one slot.** `Highest`'s `forall j :: i < j < r ==> Buf(N, s,
  j) == None` fires only at a term `Buf(N, s, j)`. `CanMove` speaks of `Get`. Write the bridge,
  `assert Get(N, s, n, w) == Buf(N, s, Rank(N, n, w));`, or the next slot is not known to be free
  (the same error as a weak `Inv`). The `i < 0` case needs the same bridge inside a `forall`
  statement, at `l` and at `N + l`.
- **`!Stuck` and `!Empty` need witnesses.** `!Stuck` is "some `(l, v)` with `CanMove`":
  `assert CanMove(N, s, l, v, true);`. `!Empty` is "some full slot": in `OneVLDeadlock`, assert
  one slot of the last state by its index.
- **Every path of `Highest` assigns `i`.** The stub's empty body gives "out-parameter 'i' … might
  be uninitialized". Start from a default such as `i := r - 1`, as R2 does.
- **Stuck ignores `Inject`.** A new packet can often be injected even in a deadlock, so "some step
  is enabled" would be trivially true in many stuck states. The spec asks for a `Move`.
- **`InvAt` needs no `InvStep` call.** With a good `Inv`, Dafny proves `Inv(t[k])` from
  `Inv(t[k - 1])` and the step by itself (as `InvStep`'s empty body shows). The recursive call
  cannot go: without it, 4 errors at `if k > 0 {`, one per half of `WF` and conjunct of `Inv`.
  `InvAt` needs no `{:induction false}`: Dafny's own induction does not prove it.
- **Index arithmetic stays linear.** `Fwd(l, 1, N)` is the next link, never `(l + 1) % N`, and
  `Rank` is an `if`, never `v * N + l` with a symbolic product.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Here the missing fact is usually a conjunct of
  `Inv`, a term that makes a `forall` fire, or a witness.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a conjunct for every occupied slot | `&& (forall l :: 0 <= l < N && s.b1[l].Some? ==> P(l, s.b1[l].value))` | R1 |
| find a missing conjunct | run the lemma that *uses* `Inv` (here `InvNotStuck`), not only `InvStep`: a weak `Inv` can be inductive | R1 |
| the highest index below `r` with a property | `lemma L(…, r) returns (i: int)`: `i := r - 1; if r > 0 && !P(r - 1) { i := L(…, r - 1); }` | R2 |
| prove `exists j :: P(j)`, `!Stuck`, `!Empty` | `assert P(w);` at a concrete witness `w` | R3 |
| use a `forall` fact at an index the goal does not mention | `assert Get(N, s, n, w) == Buf(N, s, Rank(N, n, w));` (write the term the fact is about) | R4 |
| a fact for every link at once | `forall l \| 0 <= l < N ensures Q(l) { assert …; }` | R5 |
| "empty, or something can move" | the highest full slot (R2), then its next slot is free (R4), then `assert CanMove(…);` (R3) | W1 |
| `Inv` at every index of a run | `if k > 0 { InvAt(N, t, k - 1); }` | R6 |
| the last state of every run | `InvAt(N, t, \|t\| - 1);` then the lemma about one state | W2 |
| a concrete run | `var s1 := s0.(b0 := s0.b0[0 := Some(2)]);` … and one `assert NextStep(…, label, false);` per step | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
