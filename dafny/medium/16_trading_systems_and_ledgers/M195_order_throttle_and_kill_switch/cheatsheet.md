# M195 · Order throttle and kill switch: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, datatypes
and `match`, sequences and slices `s[..k]`, ghost functions. **New here:** an induction lemma on
a sequence's prefix under `{:induction false}`, a refinement invariant on two outputs that grow
together, a flag kept equal to an existential spec predicate (a latch), a counter tied to a spec
count plus a cap that holds for every window, and window bounds on a nondecreasing stream with
floor division.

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
`CountWin(acc, w)` counts the entries of `acc` in window `w` (it peels off the last entry). The
ensures say: only `NewOrder`s are accepted, never while `Killed`, never more than `K` in a window,
and a `NewOrder` is rejected only for a reason (the latch, or its window ends up with `K` accepted
orders). The last clause rules out a gateway that rejects everything.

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
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant after one pass | a step in the body (the CountWinFresh call, W1), or a stronger invariant |
| a precondition for this call could not be proved | at the lemma call, the lemma's `requires` is not known | the invariant it comes from (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | an `int` is passed where a `nat` is expected (`CountWin(acc, win)` with `var win := 0;`) | declare the type: `var win: nat := 0;` |
| missing case in match statement: Reset(_) | a `match` on a request has no case for that constructor | write all three cases |
| Warning: this branch is redundant | a misspelled constructor became a variable that matches everything; warnings fail the checker | fix the constructor name |
| Verification of 'Gate' timed out | the verifier gave up, with no goal to point at | see Traps: a missing type or a lemma call in the wrong place |

---

## Part 1 · `CountWinFresh`

Statement: if every entry of `a` lies in a window before `w`, then window `w` holds no entry of
`a`: `CountWin(a, w) == 0`. The lemma carries `{:induction false}`, so Dafny does not prove it by
automatic induction; you write the induction.

### Induction on the prefix

**R1 · a recursive call on the prefix `L(a[..|a| - 1], c);` under `{:induction false}`** changes
the **context**: the lemma's own `ensures` becomes known for the prefix (the induction hypothesis),
and `Tally(a, c)` unfolds to `Tally(a[..|a| - 1], c)` plus the last entry's share. With
`{:induction false}` Dafny never assumes the hypothesis by itself, so the call is needed. Its
`requires` holds with no step: every entry of the prefix is an entry of `a`. The empty case needs
nothing (`Tally` of `[]` is 0). Placeholders: `Tally(a, c)` counts the entries equal to `c`; the
lemma's premise is that every entry is below `c`.

| Experiment | Verifier |
|---|---|
| probe `assert Tally(a[..\|a\| - 1], c) == 0;` | ✗ unknown |
| off R1 `R1_none(a[..\|a\| - 1], c);` | ✗ postcondition `ensures Tally(a, c) == 0` |

The probe sits before the call: the hypothesis for the prefix is exactly what the call adds. In
the exercise `CountWin` peels off the last entry the same way, and the premise is
`a[k] / W < w` instead of `a[k] < c`.

## Part 2 · `Gate`

Statement: one pass over `rs`. Keep the latch flag, the current window `win` and its counter
`cnt`, and append to `acc` and `ok` as you go. The ensures are the throttle cap, the latch, the
reason for each rejection, and `acc == Accepted(rs, ok)`.

### The outputs

**R2 · a refinement invariant on two growing outputs, `p == Kept(xs, keep)`,** changes the **goal
list**: it holds at the start (`Kept` of no flags is `[]`), and appending one flag to `keep`, and
the entry to `p` when the flag is true, keeps it, because the verifier unfolds
`Kept(xs, keep + [b])` one flag by itself. The unfolding uses two facts about appending: the
longer flag list without its last flag is the old one, and the same for `p`. The verifier knows
both (the probes). In the exercise, writing them as `assert`s right before each append keeps the
proof fast (see Traps). Placeholders: `Kept(xs, keep)` lists the `xs[k]` with `keep[k]` true;
the method keeps the even entries.

| Experiment | Verifier |
|---|---|
| off R2 `invariant p == Kept(xs, keep)` | ✗ postcondition `ensures p == Kept(xs, keep)` |
| probe `assert (keep + [b])[..i] == keep;` | ✓ known |
| probe `assert (p + [xs[i]])[..\|p\|] == p;` | ✓ known |

In the exercise: `acc == Accepted(rs, ok)` with `|ok| == i`, and the two asserts are
`(acc + [rs[i].t])[..|acc|] == acc` and `(ok + [accept])[..i] == ok`.

### The latch

**R3 · a flag kept equal to an existential spec predicate, `open <==> OpenAt(ds, i)`,** changes
the **goal list**: each pass must show that the flag after entry `i` equals `OpenAt(ds, i + 1)`.
The verifier finds this with no step in every case: after an `Open` the witness is `j = i` itself;
after a `Shut` every earlier `Open` has a `Shut` after it; after a `Guest` the witnesses for `i`
and `i + 1` are the same. Placeholders: a shop door's log of `Open`, `Shut` and `Guest(name)`;
`OpenAt(ds, i)` says some earlier entry is an `Open` with no `Shut` after it.

| Experiment | Verifier |
|---|---|
| off R3 `invariant open <==> OpenAt(ds, i)` | ✗ postcondition `ensures open <==> OpenAt(ds, \|ds\|)` |
| probe `assert OpenAt(ds, i + 1);` | ✓ known |
| probe `assert !OpenAt(ds, i + 1);` | ✓ known |
| probe `assert OpenAt(ds, i + 1) == OpenAt(ds, i);` | ✓ known |

The three probes sit in the `Open`, `Shut` and `Guest` cases. In the exercise `Open` is `Kill`,
`Shut` is `Reset`, `Guest` is `NewOrder`, and the flag is `latched`.

### The counter and the cap

**R4 · a counter tied to a spec count, `n == Tally(p, c)`, with a cap for every value,
`forall d :: Tally(p, d) <= 3`,** changes the **goal list**. The code can test only its own `n`
(`Tally` is ghost). The first invariant turns the test `n < 3` into `Tally(p, c) < 3`; the second
keeps the cap for all values at once, so the `ensures` needs no step. Appending one entry changes
only its own count (the probe). Placeholders: `p` collects at most three entries equal to `c`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant n == Tally(p, c)` | ✗ invariant maintained `invariant forall d :: Tally(p, d) <= 3` |
| off R4 `invariant forall d :: Tally(p, d) <= 3` | ✗ postcondition `ensures forall d :: Tally(p, d) <= 3` |
| probe `assert Tally(p + [c], c) == Tally(p, c) + 1;` | ✓ known |

In the exercise the counter is `cnt == CountWin(acc, win)` and the cap is the third ensures,
unchanged: `forall w :: CountWin(acc, w) <= K`. The guide's `n < 3` becomes `cnt < K`.

### Windows on a nondecreasing stream

**R5 · bucket bounds on a rising stream** change the **goal list**. Bucket `x / 10` holds the
numbers `10 * b .. 10 * b + 9`. Two invariants place the current bucket `cur`: every number seen so
far is in bucket `cur` or before, and the next number is in bucket `cur` or after. The second
needs `Rising`, and floor division by a constant keeps order with no step (`x <= y` gives
`x / 10 <= y / 10`, the first probe). It is what shows that a changed bucket is a later one
(the `assert` in the guide's body). Placeholders: `Rising(xs)`, a stream of numbers that never go
down, and buckets of ten.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall k :: 0 <= k < i ==> xs[k] / 10 <= cur` | ✗ postcondition `ensures forall k :: 0 <= k < \|xs\| ==> xs[k] / 10 <= cur` |
| off R5 `invariant i < \|xs\| ==> cur <= xs[i] / 10` | ✗ assertion `assert cur < xs[i] / 10;` |
| probe `assert i + 1 < \|xs\| ==> xs[i] / 10 <= xs[i + 1] / 10;` | ✓ known |
| probe `assert xs[i] / 10 <= cur;` | ✗ unknown |

The second probe fails: the next number may already be in a later bucket. In the exercise the
two invariants are `forall k :: 0 <= k < |acc| ==> acc[k] / W <= win` (over the accepted times, not
all times seen) and `i < |rs| ==> win <= rs[i].t / W`; together they are the `requires` of the
`CountWinFresh` call.

### Worked combination

**W1 · R1 + R4 + R5:** walk a rising stream of ticket numbers, writing each one's bucket into
`bs` and counting in `n` how many tickets the current bucket `cur` has. When the bucket changes,
the new bucket is still empty in `bs`: R1's lemma, called before `cur` moves; its `requires`
comes from the R5 bound on `bs` and the new bucket being above `cur`. Then `n` restarts at 0.

| Experiment | Verifier |
|---|---|
| probe `assert Tally(bs, xs[i] / 10) == 0;` | ✗ unknown |
| off W1 `R1_none(bs, xs[i] / 10);` | ✗ invariant maintained `invariant n == Tally(bs, cur)` |

The exercise is W1 with the cap (R4), the latch (R3) and the two outputs (R2) added, and its
counter counts only the accepted orders.

## Traps

- **`{:induction false}` on `CountWinFresh`.** Without it Dafny would prove the lemma alone by
  automatic induction and the stub would already pass. With it, the recursive call is your job,
  and a call on `a[1..]` instead of `a[..|a| - 1]` leaves the same postcondition error: `CountWin`
  peels off the LAST entry.
- **Declare `win` and `cnt` as `nat`.** `var win := 0;` makes `win` an `int`, and the counter
  invariant fails with "value does not satisfy the subset constraints of 'nat'" at
  `CountWin(acc, win)`. `var cnt := 0;` is worse: no error to read, the verifier gives up on Gate
  ("timed out").
- **Call `CountWinFresh` before moving the window.** Call it on `acc` and `rs[i].t / W`, then set
  `win` and `cnt`. The same call made after the assignments, as `CountWinFresh(acc, win)`, is
  correct but makes the verifier give up on Gate ("timed out").
- **The two append asserts are for speed, not for truth.** The verifier knows
  `(acc + [rs[i].t])[..|acc|] == acc` and `(ok + [accept])[..i] == ok` by itself (R2's probes), and
  the solution verifies without them, with 1.7 times the work; but on 2 of 16 solver seeds it then
  times out, and a small rewording of your loop acts like a new seed. Write them.
- **`cnt <= K` lets a fifth order in.** The cap invariant is then "not maintained"; the test is
  `cnt < K`.
- **Forgetting `!latched`.** Kill(0), NewOrder(1) accepts the order, and the first per-request
  invariant is "not maintained".
- **Write all three cases of the `match`, with no catch-all.** A missing case is "missing case in
  match statement". A misspelled constructor (`case Rest =>`) is a variable that matches
  everything: in the middle it gives "this branch is redundant" on the next case (a warning, which
  fails the checker) plus wrong latch behaviour; as the last case (`case NewOrdr =>`) it gives no
  warning at all.
- **The reason clause looks at the final `acc`.** The last ensures accepts a rejection when the
  latch is set or the order's window ends up with `K` accepted orders. The plain gateway (accept
  exactly when the latch is clear and `cnt < K`) meets it; nothing cleverer is needed. A gateway
  that rejects everything fails it at the first `NewOrder`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a last-element recursive function | `if \|a\| > 0 { L(a[..\|a\| - 1], c); }` in a `{:induction false}` lemma | R1 |
| outputs equal to a fold over the flags | `invariant \|keep\| == i` and `invariant p == F(xs, keep)` | R2 |
| keep a snoc unfolding fast | `assert (s + [x])[..\|s\|] == s;` right before `s := s + [x];` | R2 |
| a flag equal to an existential predicate | `invariant flag <==> P(s, i)`; set or clear the flag in each `match` case | R3 |
| a counter for one value | `var n: nat := 0;` and `invariant n == Count(p, c)` | R4 |
| a cap over every value | `invariant forall d :: Count(p, d) <= CAP` | R4 |
| where the current bucket sits | `invariant forall k :: 0 <= k < \|seen\| ==> seen[k] / B <= cur` and `invariant i < \|xs\| ==> cur <= xs[i] / B` | R5 |
| a new bucket starts empty | the empty-bucket lemma on the old list and the new bucket, before `cur := …; n := 0;` | W1 |
| an ensures about every element, in the loop | the ensures with the length replaced by `i`: `forall k :: 0 <= k < i ==> …` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
