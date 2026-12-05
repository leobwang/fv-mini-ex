# M195 · Order throttle and kill switch: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, datatypes
and `match`, sequences and slices `s[..k]`, ghost functions. **New here:** an induction lemma on
a sequence's prefix under `{:induction false}`, a refinement invariant on two outputs that grow
together, a quantified `assert` that keeps every earlier prefix of a growing sequence, a flag kept
equal to an existential spec predicate (a latch), a counter tied to a spec count, and window
bounds on a nondecreasing stream with floor division.

**The gateway model** (the conventions of this topic). Time is a `nat` cycle counter that never
decreases along the input stream (`Mono(rs)`, a precondition). Every rulebook is cut down to a
named subset; here it is two pre-trade controls of an exchange gateway, for one trading firm:

- **Throttle** (a message-rate limit): at most `K = 4` accepted orders in each **fixed window** of
  `W = 100` cycles. Cycle `t` lies in window `t / W` (floor division: cycles 0..99 are window 0,
  100..199 window 1). Windows do not slide: 4 orders at cycle 99 and 4 more at cycle 100 are
  allowed.
- **Kill switch**: an operator latch. After a `Kill` every `NewOrder` is rejected until a `Reset`.
  `Killed(rs, i)` says the latch is set just before request `i`: some earlier request is a `Kill`
  and no `Reset` comes after it. A `Reset` with no `Kill` before it changes nothing.

`ok[i]` is the gateway's answer to request `i`, and `acc` lists the accepted orders' times in
arrival order, which must equal the ghost `Accepted(rs, ok)` (it peels off the last flag).
`CountWin(a, w)` counts the entries of `a` in window `w` (it peels off the last entry). The last
ensures fixes every answer: request `i` is accepted exactly when it is a `NewOrder`, the latch is
clear, and fewer than `K` orders were accepted in its window **before it**, counted on
`Accepted(rs, ok[..i])` (the answers to requests `0 .. i - 1`). So no window holds more than `K`,
and no order is turned away while its window still has room. `Gate` carries
`{:isolate_assertions}` (given in the spec): the verifier checks every invariant and `ensures` as
its own query. In one query this loop is too expensive, and whether it verifies then depends on
the solver's random seed.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M195` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, a lemma call or an `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant after one pass | a step in the body (the CountWinFresh call, W1; the prefix assert, R3), or a stronger invariant |
| a precondition for this call could not be proved | at the lemma call, the lemma's `requires` is not known | the invariant it comes from (R6) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | an `int` is passed where a `nat` is expected (`CountWin(acc, win)` with `var win := 0;`) | declare the type: `var win: nat := 0;` |
| missing case in match statement: Reset(_) | a `match` on a request has no case for that constructor | write all three cases |
| Warning: this branch is redundant | a misspelled constructor became a variable that matches everything; warnings fail the checker | fix the constructor name |
| Verification out of resource (Gate), Verification inconclusive (Gate), Verification of 'Gate' timed out after 30 seconds | the verifier gave up on one query, by resource budget, by its own heuristics or by the wall clock; the line it points to is the query. Not "false": a proof was not found in time | usually the same missing fact as the maintained error at that line (Traps): look at the invariant it names |

---

## Part 1 · `CountWinFresh`

Statement: if every entry of `a` lies in a window before `w`, then window `w` holds no entry of
`a`: `CountWin(a, w) == 0`. The lemma carries `{:induction false}`, so Dafny does not prove it by
automatic induction; you write the induction.

### Induction on the prefix

**R1 · a recursive call on the prefix, `R1_none(a[..|a| - 1], c);`, inside the lemma
`R1_none` itself, under `{:induction false}`** changes the **context**. Placeholders: `Tally(a, c)`
counts the entries of `a` equal to `c` and peels off the last entry; `R1_none(a, c)` says that if
every entry is below `c`, then `Tally(a, c) == 0`. After the call, the lemma's own `ensures` is
known for the prefix (the induction hypothesis), and `Tally(a, c)` unfolds to
`Tally(a[..|a| - 1], c)` plus the last entry's share. With `{:induction false}` Dafny never
assumes the hypothesis by itself, so the call is needed. Its `requires` holds with no step: every
entry of the prefix is an entry of `a`. The empty case needs nothing (`Tally` of `[]` is 0).

| Experiment | Verifier |
|---|---|
| probe `assert Tally(a[..\|a\| - 1], c) == 0;` | ✗ unknown |
| off R1 `R1_none(a[..\|a\| - 1], c);` | ✗ postcondition `ensures Tally(a, c) == 0` |

The probe sits before the call: the hypothesis for the prefix is exactly what the call adds. In
the exercise `CountWin` peels off the last entry the same way, and the premise is
`a[k] / W < w` instead of `a[k] < c`.

## Part 2 · `Gate`

Statement: one pass over `rs`. Keep the latch flag, the current window `win` and its counter
`cnt`, and append to `acc` and `ok` as you go. The ensures are `|ok| == |rs|`,
`acc == Accepted(rs, ok)`, and the rule for each answer (accepted exactly when a `NewOrder`, not
`Killed`, and fewer than `K` accepted before it in its window).

### The outputs

**R2 · a refinement invariant on two growing outputs, `p == Kept(xs, keep)`,** changes the **goal
list**: it holds at the start (`Kept` of no flags is `[]`), and appending one flag to `keep`, and
the entry to `p` when the flag is true, keeps it, because the verifier unfolds
`Kept(xs, keep + [b])` one flag by itself. The unfolding uses two facts about appending: the
longer flag list without its last flag is the old one, and the same for `p`. The verifier knows
both (the probes). Placeholders: `Kept(xs, keep)` lists the `xs[k]` with `keep[k]` true; the
method keeps the even entries.

| Experiment | Verifier |
|---|---|
| off R2 `invariant p == Kept(xs, keep)` | ✗ postcondition `ensures p == Kept(xs, keep)` |
| probe `assert (keep + [b])[..i] == keep;` | ✓ known |
| probe `assert (p + [xs[i]])[..\|p\|] == p;` | ✓ known |

In the exercise: `acc == Accepted(rs, ok)` with `|ok| == i`.

### Every earlier prefix stays the same

**R3 · a quantified assert over every prefix,
`assert forall k :: 0 <= k <= i ==> (keep + [b])[..k] == keep[..k];`,** changes the **context**.
An invariant about each earlier entry `k` that looks at the flags before `k` (`keep[..k]`) must
survive the append. That needs `keep[..k]` unchanged for every `k` at once. The verifier proves
one prefix when the goal names it (the probe), but it does not produce the fact for all `k` by
itself; the quantified assert puts it in the context for every `k`. Placeholders: `keep` marks the
first three even entries of `xs`: entry `k` is kept exactly when it is even and fewer than three
entries were kept before it, `|Kept(xs, keep[..k])| < 3`.

| Experiment | Verifier |
|---|---|
| probe `assert i > 0 ==> (keep + [b])[..i - 1] == keep[..i - 1];` | ✓ known |
| off R3 `assert forall k :: 0 <= k <= i ==> (keep + [b])[..k] == keep[..k];` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> keep[k] == (xs[k] % 2 == 0 && \|Kept(xs, keep[..k])\| < 3)` |

In the exercise the same line with `ok` and `accept`, right before `ok := ok + [accept];`. It is
the only step the last invariant needs. Asserting just the last instance,
`(ok + [accept])[..i] == ok`, leaves the same maintained error in the exercise.

### The latch

**R4 · a flag kept equal to an existential spec predicate, `open <==> OpenAt(ds, i)`,** changes
the **goal list**: each pass must show that the flag after entry `i` equals `OpenAt(ds, i + 1)`.
The verifier finds this with no step in every case: after an `Open` the witness is `j = i` itself;
after a `Shut` every earlier `Open` has a `Shut` after it; after a `Guest` the witnesses for `i`
and `i + 1` are the same. Placeholders: a shop door's log of `Open`, `Shut` and `Guest(name)`;
`OpenAt(ds, i)` says some earlier entry is an `Open` with no `Shut` after it.

| Experiment | Verifier |
|---|---|
| off R4 `invariant open <==> OpenAt(ds, i)` | ✗ postcondition `ensures open <==> OpenAt(ds, \|ds\|)` |
| probe `assert OpenAt(ds, i + 1);` | ✓ known |
| probe `assert !OpenAt(ds, i + 1);` | ✓ known |
| probe `assert OpenAt(ds, i + 1) == OpenAt(ds, i);` | ✓ known |

The three probes sit in the `Open`, `Shut` and `Guest` cases. In the exercise `Open` is `Kill`,
`Shut` is `Reset`, `Guest` is `NewOrder`, and the flag is `latched`.

### The counter

**R5 · a counter tied to a spec count, `n == Tally(p, c)`,** changes the **goal list**. The code
can test only its own `n` (`Tally` is ghost). The invariant turns the test `n < 3` into
`Tally(p, c) < 3`, which is what the `ensures` speaks about. Appending one entry equal to `c` adds
one to its count (the probe). Placeholders: `p` collects at most three entries equal to `c`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant n == Tally(p, c)` | ✗ postcondition `ensures Tally(p, c) <= 3` |
| probe `assert Tally(p + [c], c) == Tally(p, c) + 1;` | ✓ known |

In the exercise the counter is `cnt == CountWin(acc, win)`, and the guide's `n < 3` becomes
`cnt < K`. At request `i`, `acc` is `Accepted(rs, ok[..i])` and `win` is `rs[i].t / W`, so the test
`cnt < K` is the count in the last ensures.

### Windows on a nondecreasing stream

**R6 · bucket bounds on a rising stream** change the **goal list**. Bucket `x / 10` holds the
numbers `10 * b .. 10 * b + 9`. Two invariants place the current bucket `cur`: every number seen so
far is in bucket `cur` or before, and the next number is in bucket `cur` or after. The second
needs `Rising`, and floor division by a constant keeps order with no step (`x <= y` gives
`x / 10 <= y / 10`, the first probe). It is what shows that a changed bucket is a later one
(the `assert` in the guide's body). Placeholders: `Rising(xs)`, a stream of numbers that never go
down, and buckets of ten.

| Experiment | Verifier |
|---|---|
| off R6 `invariant forall k :: 0 <= k < i ==> xs[k] / 10 <= cur` | ✗ postcondition `ensures forall k :: 0 <= k < \|xs\| ==> xs[k] / 10 <= cur` |
| off R6 `invariant i < \|xs\| ==> cur <= xs[i] / 10` | ✗ assertion `assert cur < xs[i] / 10;` |
| probe `assert i + 1 < \|xs\| ==> xs[i] / 10 <= xs[i + 1] / 10;` | ✓ known |
| probe `assert xs[i] / 10 <= cur;` | ✗ unknown |

The second probe fails: the next number may already be in a later bucket. In the exercise the
two invariants are `forall k :: 0 <= k < |acc| ==> acc[k] / W <= win` (over the accepted times, not
all times seen) and `i < |rs| ==> win <= rs[i].t / W`; together they are the `requires` of the
`CountWinFresh` call.

### Worked combination

**W1 · R1 + R5 + R6:** walk a rising stream of ticket numbers, writing each one's bucket into
`bs` and counting in `n` how many tickets the current bucket `cur` has. When the bucket changes,
the new bucket is still empty in `bs`: R1's lemma, called before `cur` moves; its `requires`
comes from the R6 bound on `bs` and the new bucket being above `cur`. Then `n` restarts at 0.

| Experiment | Verifier |
|---|---|
| probe `assert Tally(bs, xs[i] / 10) == 0;` | ✗ unknown |
| off W1 `R1_none(bs, xs[i] / 10);` | ✗ invariant maintained `invariant n == Tally(bs, cur)` |

The exercise is W1 with the latch (R4), the two outputs (R2) and the per-request rule (R3) added,
and its counter counts only the accepted orders.

## Traps

- **`{:induction false}` on `CountWinFresh`.** Without it Dafny would prove the lemma alone by
  automatic induction and the stub would already pass. With it, the recursive call is your job,
  and a call on `a[1..]` instead of `a[..|a| - 1]` leaves the same postcondition error: `CountWin`
  peels off the LAST entry.
- **Declare `win` as `nat`.** `var win := 0;` makes `win` an `int`, and the counter invariant
  fails with "value does not satisfy the subset constraints of 'nat'" at `CountWin(acc, win)`.
- **Call `CountWinFresh` before the window moves, on the new window.** Without the call the
  counter invariant is "not maintained": nothing says the new window starts empty.
- **The count is taken at arrival, not at the end.** The last ensures counts on
  `Accepted(rs, ok[..i])`, the orders accepted before request `i`. A gateway that rejects an order
  while its window still has room fails it, even if later orders fill the window. The plain
  gateway (accept exactly when the latch is clear and `cnt < K`) is the only one that meets it.
- **Assert every prefix, not just the last one.** `(ok + [accept])[..i] == ok` is known anyway;
  the last invariant needs `(ok + [accept])[..k] == ok[..k]` for every `k <= i` (R3).
- **`cnt <= K` lets a fifth order in.** Five `NewOrder(0)`: the fifth is accepted with four
  before it, and the last invariant is "not maintained". The test is `cnt < K`.
- **Forgetting `!latched`.** Kill(0), NewOrder(1) accepts the order, and the last invariant is
  "not maintained". tools/check-file reports this one as "timed out" at that invariant; other
  solver seeds give the maintained error or "out of resource" there.
- **"Timed out", "out of resource", "inconclusive".** With `{:isolate_assertions}` each one names
  one invariant or `ensures`: the verifier searched long and found no proof. On a wrong loop it
  is usually the same missing fact as a "not maintained" error there; on a correct loop it means
  the query is too big. Look at the invariant the line points to.
- **Write all three cases of the `match`, with no catch-all.** A missing case is "missing case in
  match statement". A misspelled constructor (`case Rest =>`) is a variable that matches
  everything: in the middle it gives "this branch is redundant" on the next case (a warning, which
  fails the checker) plus wrong latch behaviour; as the last case (`case NewOrdr =>`) it gives no
  warning at all.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a last-element recursive function | `if \|a\| > 0 { L(a[..\|a\| - 1], c); }` inside lemma `L` marked `{:induction false}` | R1 |
| outputs equal to a fold over the flags | `invariant \|keep\| == i` and `invariant p == F(xs, keep)` | R2 |
| an invariant about `keep[..k]` survives `keep := keep + [b]` | `assert forall k :: 0 <= k <= i ==> (keep + [b])[..k] == keep[..k];` right before the append | R3 |
| a flag equal to an existential predicate | `invariant flag <==> P(s, i)`; set or clear the flag in each `match` case | R4 |
| a counter for one value | `var n: nat := 0;` and `invariant n == Count(p, c)` | R5 |
| where the current bucket sits | `invariant forall k :: 0 <= k < \|seen\| ==> seen[k] / B <= cur` and `invariant i < \|xs\| ==> cur <= xs[i] / B` | R6 |
| a new bucket starts empty | the empty-bucket lemma on the old list and the new bucket, before `cur := …; n := 0;` | W1 |
| an ensures about every element, in the loop | the ensures with the length replaced by `i`: `forall k :: 0 <= k < i ==> …` | |
| a loop too expensive for one query | `method {:isolate_assertions} M(..)` (given here) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
