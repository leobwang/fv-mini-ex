# H161 · Sweep-line broad phase over endpoint events is sound and complete: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R7 is `R7_deck` and `R7_walk`; W1 is the predicate `Fair` with `W1_turn`, `W1_play`
and `W1_score`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, sequences, sets,
`forall` statements, `if` in a lemma body; M286's sorted sweep over boxes helps, but is not needed.
**New here:** an invariant that you design yourself for the state of a fold (see Symbols); counts of
a multiset; turning the sorted order of a list into comparisons, with a tie rule that makes them
exact; equality of multisets of pairs; a concrete run as the witness of an `exists`.

**Symbols.** The **broad phase** of a collision engine finds the pairs of boxes that may touch. A
**sweep line** is a vertical line that moves from left to right and stops at each edge it meets. A
**fold** is a function that handles a list one element at a time and carries a state along: `Sweep`
is one, with the list `ev` and the state `St`. To **unfold** it is to replace a call by its
definition, here one step.

| Name | Meaning |
|---|---|
| `bs[i]` | box `i`, a closed rectangle `Box(minx, maxx, miny, maxy)`; `WF`: min <= max on both axes |
| `Overlap(a, b)`, `YOverlap(a, b)` | the boxes share a point (touching counts); the same for the y axis alone |
| `AllPairs(bs)` | the set of all `(i, j)` with `i < j` and `Overlap(bs[i], bs[j])` |
| `Ev(x, start, id)` | an **event**: at `x` the line meets the left (`start`) or the right (`!start`) edge of box `id` |
| `Before(e, f)` | `e` must come before `f`: smaller `x`, or equal `x` (a **tie**), `e` a start and `f` an end |
| `SortedEv(ev)` | no event of `ev` must come before an earlier one |
| `EventsOf(bs, ev, first, last)` | `ev` holds exactly the two events of every box; `first[i]` is the place in `ev` of box `i`'s start event, `last[i]` that of its end event |
| `St(active, out)` | the sweep's state: the set of active boxes, and the multiset of the reports so far |
| `Norm(a, b)` | the pair with the smaller index first |
| `Sweep(bs, ev, k)` | the state after the first `k` events, `ev[0], …, ev[k - 1]` |

A start event of box `id` reports `Norm(a, id)` for every active `a` with `YOverlap`, then makes `id`
active. An end event makes `id` inactive. For the boxes `Box(4, 7, 0, 2)`, `Box(0, 4, 1, 3)`,
`Box(2, 5, 5, 6)` (numbers 0, 1, 2) there is one sorted list of events. In it, `first` is
`[2, 0, 1]` and `last` is `[5, 3, 4]`:

| `k` | Event `ev[k - 1]` | `active` | `out` |
|---|---|---|---|
| 0 | (start) | `{}` | `{}` |
| 1 | x = 0, box 1 starts | `{1}` | `{}` |
| 2 | x = 2, box 2 starts, no y overlap with 1 | `{1, 2}` | `{}` |
| 3 | x = 4, box 0 starts, y overlap with 1 | `{0, 1, 2}` | `{(0, 1)}` |
| 4 | x = 4, box 1 ends (a tie: the start went first) | `{0, 2}` | `{(0, 1)}` |
| 5 | x = 5, box 2 ends | `{0}` | `{(0, 1)}` |
| 6 | x = 7, box 0 ends | `{}` | `{(0, 1)}` |

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A step can be a `requires` or one line of a predicate: commenting it out removes a fact from the
context. The clause in a row can be the line of a related location, such as the part of a predicate
that failed. Error kinds are the messages under *Reading the verifier output*. Every row is a result
the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H161` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a stronger line of `Inv` (R1, R2), or a lemma call (R5) |
| Related location: this proposition could not be proved | points into a predicate, at the line that does not hold after the event | that line **broke**; the missing fact may belong to the other line |
| a precondition for this call could not be proved (+ related locations) | a lemma is called where its `requires` is not known | the call that supplies it, placed before (R5) |
| possible violation of postcondition of forall statement | the body of `forall p … ensures Q(p) { … }` does not prove `Q(p)` | split the pair (R6), or an invariant that fixes the count (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it, or the fact is false: redo the run on paper (R7) |
| index out of range; function precondition could not be proved | `first[i]` or `bs[i]` where `i` is not known to be in range | the bounds of `i`, further left in the same line (R1) |
| Verification out of resource | the search was stopped at the limit; nothing was proved or refuted, so a correct proof can end here too | in `InvAt`: a missing step (R5), or an extra `assert` (W1). In `InvStep`: the same `Inv` in the shape of R1 and R2. Examples under *Traps* |

---

## Part 1 · `Inv`

Statement: `Inv(bs, first, last, k, s)` is not in the spec. You design it: it says what the state `s`
looks like after the first `k` events. The empty state must satisfy it for `k == 0`, every event must
keep it (`InvStep`), and for `k == |ev|` it must give the claim (`InvExact`). It has one line per
field of `St`.

The method: take a state from the table above, and say which boxes are in `active`, and which pairs in
`out`, in terms of `k` and the places only, without telling the story of the run.

### The two lines

**R1 · a line about a set, for every possible member** changes the **context** before a step and the
**goal list** after it. `forall i :: i in S <==> …` says who is in `S` and who is not. After the
step, both directions must hold for `k + 1`. The second one needs that nobody else came at `k`. In the
exercise, `EventsOf` says that: an event has one place. Guests only arrive, so one comparison is
enough here. In the exercise boxes also leave. Placeholders: `came[i]` is the minute in which guest
`i` arrives, `inside` the guests who came before minute `k`, `g` the guest who arrives at `k`.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall i :: i in inside <==> 0 <= i < \|came\| && came[i] < k` | ✗ postcondition `ensures forall i :: i in inside + {g} <==> 0 <= i < \|came\| && came[i] < k + 1` |
| off R1 `requires forall i :: 0 <= i < \|came\| && came[i] == k ==> i == g` | ✗ postcondition `ensures forall i :: i in inside + {g} <==> 0 <= i < \|came\| && came[i] < k + 1` |
| probe `assert g !in inside;` | ✓ known |

**R2 · `m[x]`, the count of `x` in a multiset** changes the **context**. `multiset(s)` of a set `s`
counts every member once, and `+` adds counts. So the new count is 1 only if the old count was 0, and
that has to be known. Membership `x in m` means only `m[x] > 0`: it is known here without the
`requires`, and does not exclude 2. That is why a line about reports should say the count of every
pair, `m[…] == if … then 1 else 0`. Its `else` part gives the 0 that the next report needs.
Placeholders: `m: multiset<int>`, `s: set<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `requires forall x :: x in s ==> m[x] == 0` | ✗ postcondition `ensures forall x :: x in s ==> (m + multiset(s))[x] == 1` |
| probe `assert forall x :: x in s ==> multiset(s)[x] == 1;` | ✓ known |
| probe `assert forall x :: x in s ==> x in m + multiset(s);` | ✓ known |
| probe `assert forall x :: x !in s ==> (m + multiset(s))[x] == m[x];` | ✓ known |

### Why one event keeps them

With the right `Inv`, `InvStep` verifies with an empty body. These two entries say why it is true.
Read them if you wonder where the x comparison went, or if `InvStep` fails.

**R3 · a sorted list, read backwards**, changes the **context** at two places. `InOrder` forbids a
pair in the wrong order. So if `q[a]` must lie before `q[b]`, then `a < b`: `b < a` would be a
forbidden pair, and `a == b` one single card. Placeholders: `q: seq<Card>`, `a` and `b` places in
`q`; `Lower(c, d)` says that `c` must lie before `d`.

| Experiment | Verifier |
|---|---|
| off R3 `requires InOrder(q)` | ✗ postcondition `ensures a < b` |
| off R3 `requires q[a].n < q[b].n` | ✗ postcondition `ensures a < b` |
| probe `assert Lower(q[a], q[b]);` | ✓ known |

**R4 · a tie rule** makes R3 an equivalence, again in the **context**. Between a red and a black card
one of the two must always lie first, also when the numbers are equal. So their places decide the
comparison of the numbers, in both directions. The rule "red first" decides that it is `<=`: with
`<` the statement is false, as the second probe shows. In the exercise the two colours are start and
end, and `<=` is what makes touching boxes overlap. Placeholders: as in R3, with `q[a]` red and
`q[b]` black.

| Experiment | Verifier |
|---|---|
| off R4 `requires q[a].red && !q[b].red` | ✗ postcondition `ensures a < b <==> q[a].n <= q[b].n` |
| probe `assert Lower(q[a], q[b]) \|\| Lower(q[b], q[a]);` | ✓ known |
| probe `assert a < b ==> q[a].n < q[b].n;` | ✗ unknown |

Two uses in `InvStep`, in words (which comparison of places says "active" is yours to find):

- When box `j` starts, an active box `i` has not ended, so its end event comes later in the list. R4
  at box `j`'s start and box `i`'s end turns that into `bs[j].minx <= bs[i].maxx`. Box `i` started
  earlier, so `bs[i].minx <= bs[j].minx`, and `WF` puts `bs[j].maxx` behind that. Those are the two
  x comparisons of `Overlap`. In the other direction, a box that started earlier and is not active
  has ended, so it lies strictly to the left.
- R4 at one box's own two events, with `WF`: its start comes before its end in the list, also when
  the box has width 0.

### Along the run

**R5 · a recursive lemma call at `k - 1`** changes the **context**: the `ensures` at `k - 1` becomes
known. The verifier unfolds one step of the fold by itself (the first probe), but it does not guess
that the claim held before the step (the second). `{:induction false}` turns off automatic induction,
which would make this call here. Placeholders: `moves: seq<int>`, `k: nat` with `k <= |moves|`;
`Walk(moves, k)` is the position `at` after `k` steps from 0, and the set `seen` of positions so far.

| Experiment | Verifier |
|---|---|
| probe `assert Walk(moves, k) == Go(Walk(moves, k - 1), moves[k - 1]);` | ✓ known |
| probe `assert 0 in Walk(moves, k - 1).seen;` | ✗ unknown |
| off R5 `R5_walk(moves, k - 1);` | ✗ postcondition `ensures 0 in Walk(moves, k).seen` |

### After the last event

**R6 · equality of multisets, count by count.** The `forall` statement changes the **goal** to one
arbitrary pair `p`. `var (x, y) := p;` changes the **context**: it names the two numbers. A member of
`set x, y | R(x, y) :: (x, y)` is a pair for which **some** `x` and `y` exist, and the verifier does
not try `p.0` and `p.1` for them by itself, even though it knows the count of `p` (the first probe).
Placeholders: `m: multiset<(int, int)>`, `n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert m[p] == if 0 <= p.0 < p.1 < n then 1 else 0;` | ✓ known |
| off R6 `var (x, y) := p;` | ✗ forall postcondition `forall p: (int, int) ensures m[p] == multiset(set x, y \| 0 <= x < y < n :: (x, y))[p] {` |
| probe `assert 0 <= x < y < n ==> m[p] == 1;` | ✓ known |

## Part 2 · `SweepExact`

Statement: on well-formed boxes and the sorted list of their events, the reports of the whole sweep
are the pairs of `AllPairs(bs)`, each once. The proof is two calls: `Inv` for the last state (R5),
then what `Inv` says there (R6). The guide's worked example has the same shape from start to end.

### Worked combination

**W1 · R1 to R6 on a card game:** red cards show the numbers `r`, black cards the numbers `b`. The
deck `q` is sorted, red before black on a tie; red card `i` lies at place `pr[i]`, black card `j` at
`pb[j]`. A red card that is turned over goes on the table. A black card `j` scores `(i, j)` for each
red `i` on the table. At the end the score is the multiset of all `(i, j)` with `r[i] <= b[j]`,
although the player never compares two numbers.

- **The invariant** `Fair`: one line about the table (R1), one about the count of every pair (R2).
- **One card** (`W1_turn`): nothing to write. The probe is what R3 and R4 contribute.
- **Any number of cards** (`W1_play`): induction (R5). The recursive call, then a name `t` for the
  table before the last card, then the lemma about one card. The name proves nothing new, so it has
  no `◀`. In the exercise it saves search: with `Sweep(bs, ev, k - 1)` written out in the call, the
  solution's `InvAt` still verifies, but takes about 9 of the 10 million resource units of the
  limit instead of 1.
- **The end** (`W1_score`): `Fair` after the last card, then the pairs one by one (R6).

| Experiment | Verifier |
|---|---|
| off W1 `&& (forall i :: i in t.reds <==> 0 <= i < \|r\| && pr[i] < k)` | ✗ postcondition `&& (forall i, j :: t.score[(i, j)] ==` |
| off W1 `requires InOrder(q)` | ✗ postcondition `&& (forall i, j :: t.score[(i, j)] ==` |
| probe `assert !q[k].red ==> forall i :: i in t.reds <==> 0 <= i < \|r\| && r[i] <= q[k].n;` | ✓ known |
| off W1 `W1_play(r, b, q, pr, pb, k - 1);` | ✗ precondition `W1_turn(r, b, q, pr, pb, k - 1, t);` |
| off W1 `W1_play(r, b, q, pr, pb, \|q\|);` | ✗ forall postcondition `ensures Play(q, \|q\|).score[p] ==` |
| off W1 `var (i, j) := p;` | ✗ forall postcondition `ensures Play(q, \|q\|).score[p] ==` |

The first row shows an error at the line that **broke**, not at the line that is missing: without a
line about the table, nothing is known about the pairs that a black card scores.

What the exercise adds to W1: boxes leave the active set, a pair joins two boxes of the same list, so
that either of them may start first, and `Overlap` has four comparisons instead of one.

## Part 3 · `TiesMatter`

Statement: there are boxes and a list of their events, sorted by `x` only, for which the sweep's
reports are wrong. The proof is one example and a few facts about it.

**R7 · witnesses for an `exists`** change the **context**. The verifier never invents a list. It tries
the terms that the proof mentions, so assert a predicate of the `exists` at the lists you mean. When
the goal speaks about the end of a run, write out that state: the verifier then unfolds the fold to
compare. Placeholders: a deck of a red and a black 5, at places 0 and 1; a walk that goes to 2 and back.

| Experiment | Verifier |
|---|---|
| off R7 `assert Deck([5], [5], [Card(5, true, 0), Card(5, false, 0)], [0], [1]);` | ✗ postcondition `ensures exists q: seq<Card>, pr: seq<int>, pb: seq<int> :: Deck([5], [5], q, pr, pb)` |
| off R7 `assert Walk(moves, 4) == Trip(0, {0, 1, 2});` | ✗ postcondition `ensures exists moves: seq<int> :: Walk(moves, \|moves\|).at == 0 && 2 in Walk(moves, \|moves\|).seen` |

## Traps

- **`InvStep` and `InvAt` verify in the stub.** With `Inv` still `true`, every lemma that ensures
  `Inv` does. They are not done until `Inv` is.
- **"In `out`" does not say how often.** With `(i, j) in s.out <==> …`, `InvStep` still verifies, and
  `InvExact` fails: nothing excludes a pair that was reported twice (R2).
- **`k` is a number of events, not an event.** After `k` events the last one handled is `ev[k - 1]`,
  and `ev[k]` is the next. If only `InvStep` fails, at the line about `active`, check whether you
  need `<` or `<=` at each end.
- **`i` ranges over all integers.** Put the bounds of `i` in front of `first[i]`, or the index is out
  of range. They are needed for the meaning too: `-1` is not active.
- **"Verification out of resource" is not a verdict on `Inv`.** Correct lines can be written in many
  ways, and some cost much more. Before you change what `Inv` says, change how it says it. `InvStep`
  for the solution's `Inv` takes about 2 of the 10 million resource units of the limit. Other ways
  to write the same content:

  | Correct `Inv`, written with | `InvStep` |
  |---|---|
  | line 2 over one pair: `forall p: (int, int) :: s.out[p] == if … p.0 … p.1 …` | verifies, about 4 million |
  | line 2 as `s.out == multiset(set i, j \| …)` | verifies, about 7 million |
  | bounded lines `forall i \| 0 <= i < \|bs\| ::` and `forall i, j \| 0 <= i < j < \|bs\| ::`, and what lies outside as `forall i :: i in s.active ==> 0 <= i < \|bs\|` and `forall p :: p in s.out ==> 0 <= p.0 < p.1 < \|bs\|` | out of resource |
  | the same, but the last line is `forall i, j :: (i, j) in s.out ==> 0 <= i < j < \|bs\|` | verifies, about 2 million |

  Two ints `i` and `j` are the cheap way to speak about a pair.
- **An `assert` is not always a help.** After the three lines of `InvAt`, the equation
  `assert Sweep(bs, ev, k) == Handle(bs, s, ev[k - 1]);` is true and known. With the solution's `Inv`
  it does no harm. With line 2 over `p`, as in the first row above, `InvAt` verifies without the
  assert and runs out of resource with it. The three lines of W1 (recursive call, name, lemma) are
  enough. The costs here were measured on the solution; the same conditions in another order can
  cost more or less.
- **`WF` is needed.** A box with `minx > maxx` ends before it starts. Its end event removes nothing,
  its start event then makes it active, and it stays active for the rest of the sweep.
- **The tie rule is part of `SortedEv`.** For two starts or two ends at the same `x` any order is
  fine. For a start and an end it is not, and that is what `TiesMatter` shows.
- **`{:induction false}`.** Without it Dafny tries an induction of its own in every lemma. Here that
  costs resources, and for some attempts it closes a gap by luck: `InvAt` then verifies without its
  recursive call. With the attribute an error means that a step is missing.
- **Nothing is claimed about the running time.** The sweep is part of the spec because a loop over all
  pairs would give the same reports.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| who is in a set after `k` steps | `forall i :: i in s.f <==> 0 <= i < n && …`, comparing places with `k` | R1 |
| each element at most once, and which | `forall i, j :: m[(i, j)] == if … then 1 else 0` | R2 |
| places from a comparison | the sorted order read backwards: `Lower(q[a], q[b])` gives `a < b` | R3 |
| a comparison from places | the same for two kinds that never tie: `a < b <==> q[a].n <= q[b].n` | R4 |
| a claim after `k` steps of a fold `F` | `if k > 0 { L(…, k - 1); var s := F(q, k - 1); OneStep(…, s); }` | R5, W1 |
| the verifier runs out of resource there | keep these three lines in this order, take extra asserts out; then rewrite the invariant as in R1 and R2, over `i, j` and not over `p` | W1 |
| two multisets of pairs are equal | `forall p: (int, int) ensures m[p] == n[p] { var (x, y) := p; }` | R6 |
| an `exists` over lists | assert its predicate at concrete lists, and the state after the last step written out | R7 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
