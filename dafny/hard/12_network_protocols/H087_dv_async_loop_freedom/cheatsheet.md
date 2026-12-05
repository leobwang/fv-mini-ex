# H087 · Asynchronous distance vector is loop-free (n routers): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma (or predicate) **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** a protocol as a ghost state machine (`Init`, one predicate per step, `Next`,
`Safety`, `IsTrace`) and the three obligations of an inductive invariant, as in the AS-path problem
of this topic; M145's argument for loop-freedom: a bound on `d` after any number of hops from every
start (induction on `k`, the recursive call one hop on), used one hop ahead where it turns strict,
in a `forall` statement with its own `ensures`. **New here:** designing the invariant yourself,
including a conjunct about every message in a set network that compares it with the *current*
state; a counting set as an induction measure (the walk loses one member of the set per hop); a
set built by recursion with one lemma for its members and its size; induction over the index of
a run.

**The domain in one paragraph.** In distance-vector routing (RIP, RFC 2453; Bellman-Ford run by
every router at once) each router `u` keeps a distance estimate `d[u]` to the destination and a
next hop `nh[u]`, the neighbour it forwards packets to. Routers *advertise* their distance. Real
RIP has two update rules (RFC 2453 §3.9.2): a router that hears a neighbour `v` offer `dv` switches
to `v` when the link cost plus `dv` beats what it has, and news from its *current* next hop is
always believed, even when it is worse. This model keeps only the first rule: a worse offer is no
step, so a distance never goes up. Here advertisements are messages in a set network: they can
arrive late, twice, out of order, or never, so a router may act on a distance its neighbour had
long ago. The exercise proves that in this model no forwarding loop forms anyway, and every router
with a route reaches the destination within `c.n - 1` hops. The reason: only improvements are
taken and link costs are fixed, so distances only go down; an old advertisement therefore never
*undersells* its sender, and along next hops `d` strictly falls. A falling walk never meets a
router twice, and only `c.n - 1` routers are not the destination. Real RIP's next-hop rule is what
lets a distance go up, and with it loops do form. A link that fails (its cost goes up) starts RIP's
count to infinity (M146). In a set network even fixed costs are enough: a router that believes a
stale, worse advertisement from its next hop can then switch to a neighbour whose route runs
through itself.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed for a probe that is code |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed or the `requires` a call does not
meet. Every row is a result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny
H087` checks that. To try a change to the exercise itself (the SKELETON's checkpoints), copy
`problem.dfy` or your solution and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call or step that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** a predicate | Dafny unfolded the predicate (`Inv`, `Safety`) and names the conjunct that failed | for `InvNext`: that conjunct is broken by some step; find the fact about the old state that rules the bad case out, and add it to `Inv` |
| a precondition for this call could not be proved (+ related location: the `requires`, or a conjunct inside it) | at the call the arguments are not known to meet the callee's `requires` | a fact the caller is missing (an induction hypothesis, a lemma about a set), or different arguments |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for arbitrary values of the bound variables | the lemma call in the body that gives it (R3) |
| value does not satisfy the subset constraints of 'nat' (at an argument) | the value passed for a `nat` parameter may be negative, such as `k - 1` where `k` may be 0 | pass it only where it is known to be at least 0 (a different branch, or a fact that rules out 0) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller in the default measure (the parameters in order) | `decreases` on what does shrink (the hops left, or the size of the set) |
| Warning: Could not find a trigger for this quantifier (on a set comprehension) | `set x: int \| 1 <= x < n` has only arithmetic in its body; warnings count as errors here | build the set by recursion (R5) |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `TraceSafe` and its milestones

Statement: every state of every run is safe. `TraceSafe` is the only frozen hole. `Inv` and the
five milestones below it are yours to keep, change or delete. The path the SKELETON follows: design
`Inv` (R1) until `InvInit` and `InvNext` verify; prove loop-freedom as in M145 (R2, R3); prove
delivery with the `Deliver` milestone and a counting set (R4, R5, W1); then carry `Inv` along a run
(R6) and finish with a `forall` statement (W2).

### The invariant

**R1 · a conjunct about every member of a set that only grows** changes the **goal list**. Each
conjunct of an invariant is assumed before a step and must be proved after it. `GSafe` alone (`best`
is at least `lo`) is not kept: `GTake` may read *any* note ever written, and `GSafe` says nothing
about notes. The second conjunct says what every note gives, compared with the *current* `lo`:
`forall x :: x in g.notes ==> x >= g.lo`. It is kept for two reasons. A new note is the current
`lo`. And `lo` only goes down, so an old note is still at least `lo`. With it, `GTake` keeps `GSafe`.
In the exercise, notes are advertisements in `net`, and `lo` is the sender's current distance.
Placeholders: `G(lo, best, notes)`, `GNote`, `GLower`, `GTake(x)`.

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall x :: x in g.notes ==> x >= g.lo)` | ✗ postcondition `g.best >= g.lo` |

The error sits at `R1_next`'s opening brace, and its related location is the conjunct a step broke
(here `GTake` broke `best >= lo`). That is how you read `InvNext`'s errors in the exercise. The
`Init ==> Inv` side needs nothing here: no notes exist at the start.

### No forwarding loop

**R2 · a recursive lemma call at the next point** changes the **context**. `R2_le(Drop(x), k - 1)`
makes the bound at the next value known: `Fall(Drop(x), k - 1) <= Drop(x)` (the induction
hypothesis, at a different first argument). With one unfolding, `Fall(x, k)` is that value, and
`Drop(x) <= x`. The claim holds from *every* start, so the hypothesis applies wherever the walk
goes. The lemma carries `{:induction false}` so the call is yours. Placeholders: `Drop(x)` (minus 2
when positive), `Fall(x, k)`.

| Experiment | Verifier |
|---|---|
| probe `assert Fall(x, k) == Fall(Drop(x), k - 1);` | ✓ known |
| off R2 `R2_le(Drop(x), k - 1);` | ✗ postcondition `ensures Fall(x, k) <= x` |

**R3 · `forall x, k | R(x, k) ensures Q(x, k) { L(…); }`** changes the **context**. The body
proves `Q` for arbitrary `x` and `k` with `R`, and afterwards `forall x, k :: R ==> Q` is known.
The body uses R2 one step ahead: `Fall(x, k) == Fall(Drop(x), k - 1) <= Drop(x) < x` when `x > 0`.
The bound turns strict, so the walk never comes back to `x`.

| Experiment | Verifier |
|---|---|
| off R3 `R2_le(Drop(x), k - 1);` | ✗ forall postcondition `ensures Fall(x, k) != x` |

### Delivery within `c.n - 1` hops

**R4 · a counting set as the measure** changes the **context**. `R4_count` claims the walk ends
within `k` steps, given a set `S` with at most `k` members that holds every point the walk can still
meet. The recursive call moves one step on and passes `S - {x}`. `x` was in `S` (the first
`requires` at `y = x`, which Dafny instantiates by itself here), so `|S - {x}| == |S| - 1`: one
member fewer, exactly as `k` goes down by one. Passing `S` itself fails, because `|S| <= k - 1` is
not known. Placeholders: `Up(x, k)` (count up while negative), `S: set<int>`.

| Experiment | Verifier |
|---|---|
| probe `R4_count(x + 1, k - 1, S);` | ✗ precondition `requires \|S\| <= k` |
| off R4 `R4_count(x + 1, k - 1, S - {x});` | ✗ postcondition `ensures Up(x, k) >= 0` |

**R5 · a set built by recursion, with one lemma for its facts** changes the **context**. Beyond one
unfolding, Dafny knows neither who is in `Neg(n) = {-1, …, -n}` nor how many. The lemma proves both
by induction. Its recursive call gives them for `Neg(n - 1)`. Then `-n` is a new member, not in
`Neg(n - 1)`, so the size goes up by exactly one (Dafny knows `|A + {x}| == |A| + 1` for `x !in A`).
The two facts must be proved together: the size step needs the membership fact. Placeholder:
`Neg(n)`.

| Experiment | Verifier |
|---|---|
| off R5 `R5_neg(n - 1);` | ✗ postcondition `ensures forall y: int :: y in Neg(n) <==> -n <= y < 0` · ✗ postcondition `ensures \|Neg(n)\| == n` |

**W1 · R5 + R4:** from any `x <= 0`, `Up(x, -x)` reaches 0. The counting set is `Neg(-x)`. R5 says it
holds every point `x .. -1` and has `-x` members, which are R4's two `requires`. Without the R5
call neither is known; the probe shows that the size is not.

| Experiment | Verifier |
|---|---|
| probe `assert \|Neg(-x)\| == -x;` | ✗ unknown |
| off W1 `R5_neg(-x);` | ✗ precondition `requires forall y: int :: x <= y < 0 ==> y in S` · ✗ precondition `requires \|S\| <= k` |

### From the invariant to every state of a run

**R6 · induction on a run index** changes the **context**. The recursive call at `k - 1` gives
`GInv(t[k - 1])`, and `GTrace` gives `GNext(t[k - 1], t[k])` (the probe). From those two, Dafny
proves `GInv(t[k])` by itself, as `R1_next`'s empty body shows. When a step needs a proof of its
own, call that lemma here, after the recursive call. At `k == 0`, `GInit` gives `GInv` directly.
Placeholders: `t: seq<G>`, `GTrace`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_at(t, k - 1);` | ✗ postcondition `g.best >= g.lo` · ✗ postcondition `x in g.notes ==> x >= g.lo` |
| probe `assert GNext(t[k - 1], t[k]);` | ✓ known |

**W2 · R6 + a `forall` statement:** every state of every run is `GSafe`. One `forall` statement over
the indices, with its own `ensures`. In its body, R6 at `k` (here `GInv` gives `GSafe` by itself; in
the exercise a second lemma call turns the invariant into `Safety`).

| Experiment | Verifier |
|---|---|
| off W2 `R6_at(t, k);` | ✗ forall postcondition `ensures GSafe(t[k])` |

## Traps

- **`Inv` := `Safety` fails, and not only at `InvNext`.** With the solution's other proofs kept,
  `InvInit` fails at Safety's delivery line (`Hop(c, s, 0, c.n - 1) == 0` takes an induction:
  `c.n` is unknown), and `InvNext` fails at both of Safety's quantified lines. `Safety` speaks of
  where packets go, not of why: `Inv` must carry the distances that make it true.
- **Stale advertisements are the domain lesson.** M145's invariant (router 0 fixed, a floor, one
  hop lowers `d`) without a message conjunct fails `InvNext` at its opening brace, with related
  locations router 0's distance conjunct, the floor and the next-hop conjunct. A `Receive` may adopt an offer `dv`,
  and nothing then says `dv` is at least the sender's distance now. The fact that rescues it,
  "distances only go down", is a fact about the run, and `Inv` must state its consequence for
  every message in `net`.
- **Router 0 runs the same rule.** There is no `u != 0` guard in `Receive`. What keeps router 0's
  distance at 0 and its next hop at itself is that no offer can beat 0: every cost is positive,
  and no advertised distance is negative. Without the floor conjunct, `InvNext` fails at router
  0's distance conjunct. Without router 0's distance conjunct, it fails at router 0's next-hop
  conjunct.
- **A set comprehension over plain ints is rejected.** `set x: int | 1 <= x < c.n` has no trigger:
  Dafny warns "Could not find a trigger for this quantifier", and warnings fail the check. Its size
  is not known either (`requires |S| <= k` still fails). Build the set by recursion and prove its
  members and size in one lemma (R5).
- **`Deliver`'s walk can sit at 0.** At `u == 0` there is no hop to take, and the set gives no
  measure. Calling `Deliver` again at `0` with `k - 1` and the same `S` gives 2 errors at the
  call: "a precondition for this call could not be proved" (related location `requires |S| <= k`),
  and "value does not satisfy the subset constraints of 'nat'" at `k - 1` (nothing says `k >= 1`
  when the walk is already at 0). That `Hop(c, s, 0, k) == 0` for every `k` is its own induction,
  because router 0 forwards to itself.
- **Give `Deliver` a measure.** Its recursive call starts at `nh[u]`, which need not be smaller than
  `u`, and `u` comes before `k` in the default measure: "cannot prove termination". `decreases k`
  works, and so does `decreases |S|`.
- **`TraceSafe` carries `{:induction false}`.** It is frozen that way so that Dafny tries no
  induction of its own on `t`: the induction over the run is yours, in `InvAt`. Your own helpers need
  no attribute. With an empty body and no `{:induction false}`, Dafny's automatic induction proves
  the "stays at 0" lemma, M145's bound and the set's facts lemma by itself, but not `Deliver`.
- **`InvAt` may not need `InvNext`.** With a good `Inv`, Dafny proves `Inv(t[k])` from
  `Inv(t[k - 1])` and the step by itself (as `InvNext`'s empty body shows), so the `InvNext` call in
  `InvAt` can be deleted. The recursive call cannot: without it, the `InvNext` call fails its
  `requires`, once per conjunct of `Inv` after `WF`.
- **`Hop` stays in range.** Its frozen `ensures Hop(c, s, u, k) < c.n` is what lets you write
  `s.d[Hop(c, s, u, k)]` in a helper's `ensures`.
- **A `forall` statement needs `ensures`.** Without it Dafny warns, and warnings fail the check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Here the missing fact is usually a conjunct of
  `Inv`, an induction hypothesis, or a fact about a set.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a conjunct for every message in a set network | `&& (forall x :: x in g.notes ==> x >= g.lo)`: what each one says about the *current* state | R1 |
| find a missing conjunct | run the step lemma with an empty body; the related location names the conjunct a step broke | R1 |
| a bound after `k` steps from every start | `R2_le(Drop(x), k - 1);` inside `if k > 0`, with `decreases k` | R2 |
| the bound one step ahead, for all values at once | `forall x: int, k: nat \| x > 0 && k >= 1 ensures Fall(x, k) != x { R2_le(Drop(x), k - 1); }` | R3 |
| a counting set as the measure | the recursive call passes `S - {x}` with `x in S` known: `R4_count(x + 1, k - 1, S - {x});` | R4 |
| a set of consecutive ints with a known size | recursion `Neg(n - 1) + {-n}`, and one lemma with both `ensures` (members, size) | R5 |
| use the set as the counting set | call its facts lemma first: `R5_neg(-x); R4_count(x, -x, Neg(-x));` | W1 |
| the invariant at every index of a run | `{:induction false}`, `decreases k`, `if k > 0 { R6_at(t, k - 1); }` | R6 |
| a fact at every index of a run | `forall k \| 0 <= k < \|t\| ensures GSafe(t[k]) { R6_at(t, k); }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
