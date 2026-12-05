# M190 · Order protection across three venues: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `if` statements, datatypes and field
access `s.dist`, sequences `s[i]`, `multiset{…}` and set literals `{…}`; the simultaneous
assignment (E014) and the three-compare sorting network (E079), recalled in R1 and R2. **New
here:** ranking *indices* instead of sorting values (W1: the compare-swaps move venue numbers, and
the values stay where they are), sequence update `t[i := x]`, and a greedy take with a `nat`
remainder.

**The routing model** (the conventions of this topic). A **tick** is the smallest price step and a
**lot** the trading unit: prices are integer ticks (`int`), quantities integer lots (`nat`); there
are no floats. One stock trades on several venues (exchanges). A venue's **book** is its list of
resting orders: **bids** (standing orders to buy) and **asks**, also called **offers** (standing
orders to sell). Each venue shows its best offer: the lowest price at which it sells, and how
many lots it sells there. **Reg NMS Rule 611** (the US order-protection rule) makes the venue
that executes an order avoid a **trade-through**: a fill at a price worse than a protected quote
shown at another venue. The protected quotes are each venue's best bid (highest) and best offer
(lowest), the top of its book; deeper levels are not protected. A router that sends its orders
to several venues at once, as **intermarket sweep orders**, takes on that duty itself: it must
take out every better protected offer in the same sweep. So here, buying at one venue is allowed only if every venue
showing a strictly lower offer is taken in full. The exercise freezes a subset of the setting:
each venue shows one offer and nothing behind it is modeled, and there are no rules for locked
markets (one venue's bid equals another venue's offer) or crossed markets (a bid above another
venue's offer; bids are not modeled here) and none of the rule's other exceptions. A router
that obeys it fills an order best price first. The guide's objects are shelves in a stockroom,
filled nearest first: `dist` plays the role of `px` and `space` the role of `size`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M190` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some order of the inputs, the code's result breaks that `ensures` | find the input order: a missing compare-swap (R2), a take written at the wrong index (R3), a missing subtraction (R4) |
| result of operation might violate subset type constraint for 'nat' | `rem - t` on a `nat` may go negative: `t` is not known to be at most `rem` | take the smaller of `rem` and the size (R4) |
| value does not satisfy the subset constraints of 'nat' | an `int` that may be negative is stored where a `nat` is expected (an argument, `left`, an element of `a`) | the same: every take at most what is left |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RouteBuy3`

Statement: `v` holds the three venues' offers, `Quote(px, size)`, in any price order. Route a buy
order for `qty` lots with limit price `limit`: `a[i]` lots at venue `i`, and `left` lots not
routed. The five `ensures`: every lot is routed or left; no venue gives more than its size; no
lots at a venue priced above `limit`; no trade-through (`a[j] > 0` and `v[i].px < v[j].px` force
`a[i] == v[i].size`); and `left > 0` only once every venue at or below `limit` is taken in full.
Together they fix the route up to how venues at the *same* price share lots. The proof needs no
step once the code is right; the work is the code. The guide's `s[q].dist < s[p].dist` becomes
`v[q].px < v[p].px` (the lower price first, as the nearer shelf first), and the guide's two-shelf
pour gains a third venue and the limit test.

### Ranking the venues

**R1 · the simultaneous assignment `x, y := y, x`** changes the **context**: both right-hand
sides are read before either variable changes, so it swaps the two values. The sequential
`x := y; y := x;` does not: both end up as the old `y`. Inside `if hi < lo { … }` the guard is
known, so after the swap `lo < hi`. After the `if`, only what holds on both paths is known.
Placeholders: `x y: int`, results `lo hi`.

| Experiment | Verifier |
|---|---|
| off R1 `lo, hi := hi, lo;` | ✗ postcondition `ensures lo <= hi` |
| probe `assert lo < hi;` | ✓ known |
| probe `assert lo == x;` | ✗ unknown |

**R2 · three compare-swaps (a sorting network)** change the **context** one pair at a time.
Compare `(a, b)`, then `(b, c)`: the largest value is now in `c`, but the two smaller ones may
still be out of order. One more compare of `(a, b)` orders them. Each `if` splits the paths, and
the verifier checks every order of the three inputs by itself: no step beyond the code, and the
`multiset` ensures (the three values are the inputs, rearranged) needs none either.
Placeholders: `x y z: int`, results `a b c`.

| Experiment | Verifier |
|---|---|
| probe `assert a <= c && b <= c;` | ✓ known |
| probe `assert a <= b;` | ✗ unknown |
| off R2 `if b < a { a, b := b, a; }` | ✗ postcondition `ensures a <= b <= c` |

The two probes sit between the second and the third compare: the maximum is in place, the
minimum is not yet.

### Writing each venue's lots

**R3 · the sequence update `t[i := x]`** changes the **context**: `t[i := x]` has `t`'s length,
`x` at index `i`, and every other element unchanged. After an update at `i` and then one at
`j`, `y` is at `j` always (the later update wins), and `x` is at `i` whenever `i != j`. If
`i == j`, `y` overwrites `x`, so `x` survives only when `x == y`; the verifier needs `i != j`
to know `t[i] == x`. The probe sits between the two updates, where `t[i] == x` is known with no
`requires`; `off R3` shows it is lost after the second update, while `ensures t[j] == y` still
verifies. Placeholders: `i j: nat` below 3, values `x y: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `requires i != j` | ✗ postcondition `ensures t[i] == x` |
| probe `assert t[i] == x;` | ✓ known |

### Filling best first

**R4 · a take and a remainder**, `t := if rest < cap then rest else cap;` then
`rest := rest - t;`, changes the **context**. `t` is the smaller of the two, so `rest - t` is
still a `nat`, and after the subtraction `rest` is what is still to place. A second take from
what is left is nonzero only if the first took its whole capacity: that is the shape of "no
trade-through". Without the subtraction the second take sees the full amount again.
Placeholders: `k: nat` boxes, capacities `cap1 cap2: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert t1 == cap1;` | ✗ unknown |
| off R4 `rest := rest - t1;` | ✗ postcondition `ensures t1 + t2 + rest == k` |
| probe `assert rest > 0 ==> t1 == cap1 && t2 == cap2;` | ✓ known |

`off R4` reports one error although `ensures t2 > 0 ==> t1 == cap1` is false too: a failed
`ensures` is assumed afterwards, and with the sum assumed the later clause follows. Fix the
first error first.

### Worked combinations

**W1 · R1 + R2 on index variables:** rank three shelves from nearest to farthest. `p, q, r` start
as `0, 1, 2`, and each compare-swap exchanges two of them, keyed by `s[_].dist`. A swap only
exchanges two names, so `p, q, r` stay `0, 1, 2` in some order: distinct, and valid indices.

| Experiment | Verifier |
|---|---|
| off W1 `if s[q].dist < s[p].dist { p, q := q, p; }` | ✗ postcondition `ensures s[p].dist <= s[q].dist <= s[r].dist` |
| probe `assert p != q && q != r && p != r;` | ✓ known |

**W2 · R3 + R4:** shelve `k` boxes on two shelves, shelf `i` first. Each shelf's boxes go at
that shelf's own index (R3), and the second take sees only what the first left (R4), so shelf
`j` gets boxes only once shelf `i` is full. The indices must differ, which ranked indices do
(W1). A `forall` over the two indices needs no step.

| Experiment | Verifier |
|---|---|
| off W2 `requires i != j` | ✗ postcondition `ensures b[i] + b[j] + rest == k` |
| probe `assert forall n :: 0 <= n < 2 ==> b[n] <= s[n].space;` | ✓ known |

The exercise combines them: W1 ranks the venues by `px`, W2's pour runs over three venues in rank
order, and each take is 0 at a venue priced above `limit`.

## Traps

- **Two compares do not sort three venues.** They put the highest price last and leave the two
  lower ones in either order (R2's probes). At `v = [Quote(30, 1), Quote(20, 1), Quote(10, 1)]`,
  `limit 30`, `qty 1`, the router then buys at 20 while 10 is shown: a postcondition error on the
  no-trade-through `ensures`.
- **Rank, then write by venue.** The takes are computed in rank order but belong at the venue's
  own index: one sequence update per venue, at `p`, `q` and `r` (R3). Writing `[tp, tq, tr]` puts
  the best venue's lots at venue 0, and three `ensures` fail (size, limit, no trade-through).
- **Swap with one assignment.** `p := q; q := p;` makes `p` and `q` the same venue, so one venue is
  never visited and another's lots are overwritten (R3): three `ensures` fail (sum, no
  trade-through, `left > 0`). Which input shows it depends on the compare: in the first,
  `v = [Quote(20, 1), Quote(10, 1), Quote(30, 1)]`, `limit 30`, `qty 2` routes 1 lot; in the
  third, `v = [Quote(20, 1), Quote(30, 1), Quote(10, 1)]` does (the first input never takes the
  third swap). The same mistake on `(q, r)` gives two: the venue never visited is
  then the highest-priced one, so the no-trade-through clause still holds.
- **Each take is at most what is left.** Taking a venue's whole size can make `rem` negative. With
  a helper function for the take you get "result of operation might violate subset type constraint for 'nat'"
  at each `rem := rem - …`; with the takes written inline, "value does not satisfy the subset
  constraints of 'nat'" at `left := rem`.
- **Test the limit at every venue.** Without it the first `ensures` with `limit` fails: at
  `v = [Quote(10, 1), Quote(20, 1), Quote(30, 1)]`, `limit 5`, `qty 1` the order buys at 10. Once
  the venues are ranked, a venue above the limit is followed only by venues above it, so no
  `break` is needed: each take is 0 there.
- **Equal prices are free.** The no-trade-through clause uses a strict `<`, so venues at one price
  may share the lots in any way. `<` and `<=` in the compare-swaps both verify.
- **Only the first failing `ensures` may be reported** when the later ones follow from it (off R4).
  Fix the first error, then look again.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| swap two variables | `x, y := y, x;` (never `x := y; y := x;`) | R1 |
| order two values | `if y < x { x, y := y, x; }` | R1 |
| sort three values | compare-swap `(a, b)`, `(b, c)`, then `(a, b)` again | R2 |
| rank three venues by price | `var p, q, r := 0, 1, 2;` then the three compare-swaps on indices, keyed by `v[_].px` | W1 |
| set one element of a sequence | `t[i := x]` (same length, the rest unchanged) | R3 |
| write lots at the venue's own index | one update `t[p := …]` per venue, at `p`, `q`, `r` (distinct), never by rank position | R3, W2 |
| take at most what is left | `t := if rem < cap then rem else cap; rem := rem - t;` | R4 |
| fill best first (no trade-through) | one take per venue in rank order, each from what the earlier ones left | R4, W2 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
