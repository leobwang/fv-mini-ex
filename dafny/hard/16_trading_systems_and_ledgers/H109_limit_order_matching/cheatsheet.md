# H109 · Limit order matching: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` loops with
invariants, datatypes and field access `o.px`, sequences and slices `s[..k]`; and M184 (a scan
loop that stops at the first failing element, all-pairs sortedness, inserting into a sorted side).
**New here:** unfolding a last-element sum on a slice, an induction lemma about a sum, a `return`
inside a loop, what a caller learns from a method call, and splitting a sum or a multiset along
slices.

**The book model** (the conventions of this topic). Prices are integer ticks (`int`), quantities
integer lots (`nat`); there are no floats. A limit order book holds **resting** (passive) orders
on two sides, each a `seq<Order>` kept in **price-time priority**: the best price first, and at
equal price the order that arrived first (smaller timestamp `ts`). On the bid (buy) side a higher
price is better (`Before`, `BidSorted`); on the ask (sell) side a lower price is better
(`AskBefore`, `AskSorted`). An incoming order is the **aggressor**. A buy with limit price `o.px`
trades with every ask priced at or below `o.px`, best first, until its lots run out. Each trade is
a **fill**, and it executes at the **resting** order's price (the maker's price): a buyer willing
to pay 105 who meets an ask at 100 pays 100. What is left of the buy rests on the bid side. The
book is **uncrossed** when the best bid is priced below the best ask: otherwise those two would
trade. The guide works on cups filled from a jug (`Cup`, `Vol`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H109` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or at the end of the method: that error is reported at the method's opening `{`, not its last line; in `SumQAppend`, whose body is one `if`/`else`, at the brace that opens the failing branch) what the verifier knows does not imply that `ensures`. A `return` inside the loop is its own return path | an invariant, `assert` or lemma call before that return |
| Related location: this proposition could not be proved (inside `PriorityFills` or `Remaining`) | the failing `ensures` is a frozen predicate; the location is the conjunct, or the `then`/`else` branch of `Remaining`, that does not hold | read which branch applies: a partial last fill takes the `then` branch |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a step in the body (R1), or a stronger invariant |
| index out of range | `s[k]` with `k` not known to be in range, often inside an invariant | the bound invariant `i <= \|asks\|`, written first |
| upper bound below lower bound or above length of sequence | a slice `s[..i]` with `i` not known to satisfy `0 <= i <= \|s\|` | the same bound invariant |
| value does not satisfy the subset constraints of 'nat' | an `int` result (such as `a - b` on two `nat`s) is stored where a `nat` is expected, and it is not known to be `>= 0` | compute it only in the branch where `b <= a` is known |
| Verification of 'ProcessBuy' timed out after 30 seconds (`0 errors, 1 time out`), or Verification out of resource (ProcessBuy) (`0 errors, 1 out of resource`) | the verifier gave up: the method is **not proved**, exactly as with an error, but no `ensures` is named. Which of the two you get depends on how fast the machine is. A wrong body can end this way: with no trade at all, then `o` rested with `InsertBid` (`fills, rem, asks' := [], o.qty, asks;` before the `if`), `ProcessBuy` timed out here | on a copy, comment out `ensures` one at a time (or `assert` each before the end) to find the one that fails |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ProcessBuy`

Statement: `o` is a limit buy, newer than every resting bid (`bids[k].ts < o.ts`), with `o.qty > 0`. The book is sorted,
live (every resting order has `qty > 0`) and uncrossed. Return the fills, `rem` (the lots of `o`
left over), and the new sides `bids'` and `asks'`. The fills are a prefix of the asks in priority
order, each at its ask's price, which is at most `o.px`; all but the last take the whole ask
(`PriorityFills`). `asks'` is the asks without that prefix, except that after a partial last fill
that ask stays at the front with its `qty` reduced (`Remaining`). No lot is lost:
`o.qty == SumF(fills) + rem` and `SumQ(asks) == SumQ(asks') + SumF(fills)`. If `rem > 0` the buy
crossed everything it could (no ask at or below `o.px` is left) and `o.(qty := rem)` (o with only
`qty` changed) rests on the bid side. The new book is sorted, live and uncrossed. `multiset(t)`
counts how often each value occurs in `t`, and `+` adds the counts.

The three milestones split the work: `SumQSplit` (the sum at any index), `Sweep` (the loop over
the asks), `InsertBid` (M184's insert). `ProcessBuy` itself only calls them.

### Unfolding a last-element sum

**R1 · `assert s[..i + 1][..i] == s[..i];`** changes the **context**. `SumQ`, `SumF` and the
guide's `Vol` peel off the LAST element, so `Vol(s[..i + 1])` unfolds only when the verifier knows
that `s[..i + 1]` without its last element is `s[..i]`. The assert makes it compare the two
sequences element by element (extensionality). A *written* append needs no step: `Vol(t + [c])`
unfolds by itself, which is why `SumF(fills + [f])` in the exercise needs nothing. Placeholders:
`s: seq<Cup>`, `i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Vol(s[..i] + [s[i]]) == Vol(s[..i]) + s[i].cap;` | ✓ known |
| off R1 `assert s[..i + 1][..i] == s[..i];` | ✗ postcondition `ensures Vol(s[..i + 1]) == Vol(s[..i]) + s[i].cap` |

### A sum lemma by induction

**R2 · an induction lemma** changes the **context** at its recursive call: the call adds the
lemma's `ensures` at the smaller argument (the induction hypothesis). The guide lemma carries
`{:induction false}`, which turns off Dafny's automatic induction, so its call is needed. Without
the attribute (as in your own `SumQAppend`) Dafny supplies the call by itself, and writing it does
no harm. Each case also needs the sum to unfold: in the base case `s + t` is `s`, and in the step
`(s + t)` without its last element is `s + t[..|t| - 1]`. Both are extensionality steps, as in R1,
and Dafny does not find them by itself here. Placeholders: `s t: seq<Cup>`, induction on `t`.

| Experiment | Verifier |
|---|---|
| off R2 `assert s + t == s;` | ✗ postcondition `ensures Vol(s + t) == Vol(s) + Vol(t)` |
| off R2 `R2_append(s, t[..\|t\| - 1]);` | ✗ postcondition `ensures Vol(s + t) == Vol(s) + Vol(t)` |
| off R2 `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | ✗ postcondition `ensures Vol(s + t) == Vol(s) + Vol(t)` |

### Leaving the loop early

**R3 · `return` inside a loop body** changes the **goal list**: at that `return` every `ensures` is
a goal, proved from what is known there (the invariants, the guard, the branch taken). The
invariant is *not* checked at that return, so nothing has to be re-established for a pass that
never finishes. After the loop there is a second set of goals: the `ensures` at the end (an error
there is reported at the method's opening `{`). In the
exercise the partial fill is such a return: it is the last fill, so `Sweep` stops right there.
Placeholders: `s: seq<Cup>`, a volume `v`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall j :: 0 <= j < i ==> s[j].cap <= v` | ✗ postcondition `ensures found ==> k < \|s\| && s[k].cap > v && forall j :: 0 <= j < k ==> s[j].cap <= v` · ✗ postcondition `ensures !found ==> forall j :: 0 <= j < \|s\| ==> s[j].cap <= v` |
| probe `assert forall j :: 0 <= j <= i ==> s[j].cap <= v;` | ✗ unknown |

The step's failure is reported twice, once at each return path. The probe shows that at the early
return the invariant is not extended to `i` (it is false there), and the proof does not need it.

### Calling the milestones

**R4 · a method call** `d := M(c);` changes the **context** by `M`'s `ensures` only: the caller
never sees `M`'s body. So a helper's contract must say everything its callers need. Dropping an
`ensures` leaves the helper verified and breaks the caller. In the exercise `ProcessBuy` knows
about the fills and the asks only what `Sweep`'s `ensures` say, and about `bids'` only what
`InsertBid`'s say. If you change a milestone, keep what `ProcessBuy` needs. Placeholders:
`c: Cup`.

| Experiment | Verifier |
|---|---|
| off R4 `ensures d.cap <= c.cap` | ✗ postcondition `ensures room <= c.cap` |
| probe `assert d.cap == c.cap / 2;` | ✗ unknown |

### Accounting for every order

**R5 · `assert s == s[..i] + s[i..];`** changes the **context**. The verifier knows
`multiset(u + v) == multiset(u) + multiset(v)` only on a *written* `u + v`. The assert makes it
compare `s` with its two slices element by element; afterwards `multiset(s)` splits along them.
Placeholders: `s: seq<Cup>`, `i <= |s|`, a cup `c`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s) == multiset(s[..i]) + multiset(s[i..]);` | ✗ unknown |
| off R5 `assert s == s[..i] + s[i..];` | ✗ postcondition `ensures multiset(s[..i] + [c] + s[i..]) == multiset(s) + multiset{c}` |

### Worked combinations

**W1 · R1 + R3:** pour `v` ml from a jug into a row of cups, front to back. Each cup the jug can
fill whole is filled; at the first one it cannot, the rest goes into that cup and the method
returns early. The invariant keeps the water accounted for; the body unfolds `Vol` one cup (R1).

| Experiment | Verifier |
|---|---|
| off W1 `invariant Vol(s[..n]) + part == v` | ✗ postcondition `ensures Vol(s[..n]) + part == v` |
| off W1 `assert s[..n + 1][..n] == s[..n];` | ✗ invariant maintained `invariant Vol(s[..n]) + part == v` |

`Sweep` is W1 with three changes: the guard also stops at the first ask priced above the limit
and when nothing is left; every cup filled becomes a `Fill` appended to `fills`; and the partial
cup is a partial fill that must also leave the rest of that ask in `rest`. W1's
`part < s[n].cap` becomes the exercise's `asks[i].qty > left`, strict: an ask of exactly `left`
lots is a full fill.

**W2 · R2 + R5:** `Vol` splits at any index `k`. R2's append lemma at the two slices, then `s`
written as those slices so that `Vol(s)` is `Vol` of the written append. This is milestone 1,
`SumQSplit`, once you have proved your own `SumQAppend` as R2.

| Experiment | Verifier |
|---|---|
| off W2 `R2_append(s[..k], s[k..]);` | ✗ postcondition `ensures Vol(s) == Vol(s[..k]) + Vol(s[k..])` |
| off W2 `assert s == s[..k] + s[k..];` | ✗ postcondition `ensures Vol(s) == Vol(s[..k]) + Vol(s[k..])` |

**W3 · W2 twice:** take `v` out of the first cup's capacity with a datatype update of the head,
`c.(cap := c.cap - v)` (only `cap` changes). `Vol` drops by exactly `v`: W2 at 1 splits both rows
into their head and the common tail `s[1..]`.

| Experiment | Verifier |
|---|---|
| off W3 `W2_split(s, 1);` | ✗ postcondition `ensures Vol([s[0].(cap := s[0].cap - v)] + s[1..]) + v == Vol(s)` |
| off W3 `W2_split([s[0].(cap := s[0].cap - v)] + s[1..], 1);` | ✗ postcondition `ensures Vol([s[0].(cap := s[0].cap - v)] + s[1..]) + v == Vol(s)` |

In the exercise the partial fill reduces `asks[i]`, which is not the head of `asks` but the head
of `asks[i..]`. So the conservation `ensures` at that return needs one more split: `SumQSplit`
at `i` (the filled prefix against the rest), then W3's two splits on `asks[i..]` and `rest`.
The three calls are enough: the slices `asks[i..][..1]`, `asks[i..][1..]` and `rest[..1]` need no
extensionality step.

## Traps

- **Fills execute at the resting price.** `Fill(asks[i].id, limit, …)` (the buyer's limit
  instead of the ask's price) in the partial branch fails `PriorityFills` at its first `forall`,
  at the early return: a buy at 105 that meets an ask at 100 trades at 100. Write it in both
  `Fill`s, with H3's invariants in place, and the first error is "this invariant could not be
  proved to be maintained by the loop" on the full-fill invariant, then the `PriorityFills` one.
- **Stop when the buy is used up.** Without `left > 0` in the guard, a later pass meets an ask
  with more lots than the `0` left and appends a fill of 0 lots: `PriorityFills` fails at the
  early return (qty = 3 against asks of 3 and 2 lots, both crossing).
- **An exact fill is a full fill.** Taking the partial branch on `asks[i].qty >= left` leaves an
  order with 0 lots at the front (qty = 5 against one ask of 5): `Remaining` fails at its `else`
  branch.
- **An ask priced exactly at the limit crosses.** A guard `asks[i].px < limit` leaves it
  unfilled, and the `left > 0` ensures fails (reported at `Sweep`'s opening `{`).
- **`nat` subtraction belongs in its branch.** `asks[i].(qty := asks[i].qty - left)` before the
  test `asks[i].qty > left` gives "value does not satisfy the subset constraints of 'nat'": the
  difference is an `int`, and `qty` is a `nat`.
- **The bid side is "higher is better"; the ask side is "lower is better".** `InsertBid` steps past
  orders priced *at or above* `o.px` (equal prices are older, so they stay ahead). A strict guard
  `s[i].px > o.px` breaks time priority and `BidSorted(r)` fails.
- **`ProcessBuy` sees only the milestones' contracts** (R4). `InsertBid` returns the slot `i` and
  says `r == s[..i] + [o] + s[i..]`. With only M184's multiset contract instead, `ProcessBuy`
  cannot tell which order is the new best bid, and `Uncrossed(bids', asks')` fails.
- **Say `Live(r)` in `InsertBid`.** Without it, proving `Live(bids')` through the slices costs
  `ProcessBuy` about twelve times the verifier's work: it passes your limit, but runs out of
  resources at half of it ("out of resource"), so it may fail after any small change.
- **The partial fill after the loop also works, instead of the early return.** Add
  `&& asks[i].qty <= left` to the guard, delete the partial branch from the loop body, and after
  the loop write `if i < |asks| && asks[i].px <= limit && left > 0 { … } else { rest := asks[i..]; }`
  with the same three `SumQSplit` calls in the `then` branch: it verifies. Keep the in-loop
  branch as well (now dead code) and `Sweep` gives "Verification out of resource (Sweep)". The
  early return keeps one guard and one exit per case.
- **`SumQ` and `SumF` are ghost.** Code cannot compute them; `left` is the running count, and the
  sums appear only in invariants and `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **Only the first failing piece is reported.** A failing `ensures` is assumed afterwards, so a
  second one that follows from it is not reported until the first is fixed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element sum on a slice | `assert s[..i + 1][..i] == s[..i];` | R1 |
| unfold it on a written append | nothing: `F(t + [x])` unfolds by itself | R1 |
| a sum of a concatenation | lemma by induction on `t`: `assert s + t == s;` / recursive call + `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | R2 |
| a sum split at `k` | the append lemma at `s[..k], s[k..]`, then `assert s == s[..k] + s[k..];` | W2 |
| the sum after reducing the head | the split at 1, on both sequences | W3 |
| stop a loop in the middle of a pass | `return;` inside the body: the `ensures` are goals there, the invariant is not | R3 |
| what a caller learns from `M(x)` | `M`'s `ensures`, nothing else | R4 |
| split `multiset(s)` along slices | `assert s == s[..i] + s[i..];` | R5 |
| first ask that does not cross | `while i < \|asks\| && asks[i].px <= limit && left > 0`, bound invariant first | W1, M184 R4 |
| insert into the bid side (`InsertBid`) | `while i < \|s\| && s[i].px >= o.px` with `invariant i <= \|s\|` then `invariant forall k :: 0 <= k < i ==> s[k].px >= o.px`; then `r := s[..i] + [o] + s[i..];`. No step: `BidSorted(r)` and `Live(r)` follow | M184 |
| change one field of an order | `asks[i].(qty := asks[i].qty - left)`, where `left < asks[i].qty` is known | W3 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
