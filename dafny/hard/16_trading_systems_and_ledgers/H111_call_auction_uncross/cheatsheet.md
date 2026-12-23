# H111 · Call auction uncross: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas with `requires`/`ensures`, `for` and `while` loops
with invariants, datatypes and field access, sequences and slices `s[..k]`. M020's R3 (unfold a
function defined from the last element with `assert s[..k + 1][..k] == s[..k];`) and M184's
entries: the `Order` datatype, `Before`/`BidSorted` (the mirrored `AskBefore`/`AskSorted` of M187
for the asks), and the scan loop with its bound invariant first (R4). **New here:** a forall fact
that needs its instance named, the forall statement, induction by explicit recursive calls under
`{:induction false}`, slice equations between a prefix of a prefix and the goal's prefix, a
guarded invariant, and a pairs invariant for priority.

**The call auction.** Exchanges open (and on many venues close) with a call auction: for a few
minutes orders only collect, then the book is **uncrossed** in one step. Prices are counted in
**ticks** (the smallest price step the exchange allows) and quantities in **lots** (the unit of
quantity that trades); an order's limit price `px` is the worst price it accepts. Every trade
happens at the same clearing price p, chosen to trade the most. At p, every bid priced at least p is willing to
buy (that total is `Demand(bids, p)`) and every ask priced at most p is willing to sell
(`Supply(asks, p)`). The volume that can trade is the smaller of the two, `Exec(p)`, and
`Imb(p) = |Demand - Supply|` is the imbalance (in the code `Exec(bids, asks, p)` and
`Imb(bids, asks, p)`; the text drops the book arguments, as it does for `NoBetter(x, p)`), the lots left over on the heavier side. The rule
here is the core of the Nasdaq and Xetra opening auctions: maximum executable volume first, then
minimum imbalance, then (a frozen simplification of the reference-price rules) the lowest price.
The candidates are every integer tick in a band `[lo, hi]`, as with a price collar. Then the v
lots are allocated by price-time priority: on each side the orders willing at p form a prefix of
the sorted side, and they are filled front first, so only the last one that trades can be
partial. Nothing here is about profit; the spec is optimality, conservation (each side gets v
lots in all) and priority.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H111` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (an `if` branch of a lemma, the end of a method) the known facts do not give that `ensures` | the missing invariant, recursive call or slice equation |
| Related location: this proposition could not be proved | points into a predicate's body (`NoBetter`, the guide's `NoWorse`) at the disjunct that fails | the fact that decides it at that instance (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a step in the body (R2, the M020 slice step), or a stronger invariant (R5) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary `y` | name the instance the body needs (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it, or the assert is in the wrong place (after `p := x`) |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires` (DemandPrefix's bound or "everything from k on is below p") | the scan's invariants, the bound first; the scan guard with `>=` |
| index out of range | an index is not known to be in bounds, often inside an invariant | the bound invariant, written first |
| value does not satisfy the subset constraints of 'nat' | an `int` that may be negative is stored into a `nat` | declare the variable `nat` (`var rem: nat := v;`) |

---

## Part 1 · `ClearingPrice`

Statement (milestone): return a price p in `[lo, hi]` that no price in the band beats:
`NoBetter(bids, asks, x, p)` for every x there. `NoBetter(x, p)` is a lexicographic order: a
lower `Exec`, or the same `Exec` and a higher `Imb`, or both equal and `x >= p`. Demand, Supply,
Exec, Imb and NoBetter are ordinary functions, so the code may call them.

### A forall fact is used only where it is named

**R1 · mentioning a term (`assert NoWorse(y0, d);`)** changes the **context**. A forall fact (a
`requires`, an invariant) is instantiated only at terms already in the proof that match its
trigger, here `NoWorse(y, d)`. The goal `NoWorse(y0, e)` unfolds to facts about `Sun` and `Wind` at
`y0` and `e`, but never mentions `NoWorse(y0, d)`. So the first `requires` stays unused until the
assert names that instance; then "y0 is no better than d, and e beats d" gives "y0 is no better
than e" (the lexicographic order is transitive one instance at a time). Placeholders: the picnic
days `lo, d, e, y0: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Sun(e) >= Sun(d);` | ✓ known |
| off R1 `assert NoWorse(y0, d);` | ✗ postcondition `ensures NoWorse(y0, e)` |

The probe: `!NoWorse(e, d)` is a plain fact, unfolded by itself (e has at least d's sun). Only the
forall `requires` waits for its instance.

The error's related location is the body of `NoWorse`: the disjunct it could not decide.

### Proving a fact for every price passed

**R2 · `forall y | R(y) ensures Q(y) { … }` (a forall statement)** changes the **context**: it
proves `Q(y)` for an arbitrary `y` with `R(y)`, using its body, and afterwards
`forall y :: R(y) ==> Q(y)` is known. The body is where R1's assert goes; with an empty body the
statement itself fails. Placeholders: `lo, d, e: int`.

| Experiment | Verifier |
|---|---|
| probe `forall y \| lo <= y < e ensures NoWorse(y, e) { }` | ✗ forall postcondition `forall y \| lo <= y < e ensures NoWorse(y, e) { }` |
| off R2 `forall y \| lo <= y < e ensures NoWorse(y, e) { assert NoWorse(y, d); }` | ✗ postcondition `ensures forall y :: lo <= y < e ==> NoWorse(y, e)` |

### Worked combination

**W1 · R1 + R2:** the best picnic day in `[lo, hi]`. A for loop keeps the best day so far in `d`.
When `x` beats `d`, every day passed is no better than `x` either: prove that with R2 (R1's assert
in its body) **before** `d := x`. The two ensures are the invariants at `x = hi + 1`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall y :: lo <= y < x ==> NoWorse(y, d)` | ✗ postcondition `ensures forall y :: lo <= y <= hi ==> NoWorse(y, d)` · ✗ assertion `assert NoWorse(y, d);` |
| off W1 `forall y \| lo <= y < x ensures NoWorse(y, x) { assert NoWorse(y, d); }` | ✗ invariant maintained `invariant forall y :: lo <= y < x ==> NoWorse(y, d)` |

In the exercise, W1's `NoWorse(y, d)` becomes `NoBetter(bids, asks, y, p)`, and the update test is
`!NoBetter(bids, asks, x, p)`. Measured on ClearingPrice: without the forall statement, one error,
"this invariant could not be proved to be maintained by the loop" on the "no price passed beats
p" invariant; with an empty forall body, "possible violation of postcondition of forall statement"
with a related location in NoBetter's second line.

## Part 2 · `DemandPrefix` and `SupplyPrefix`

Statement (milestones): when the bids priced at least p are exactly the prefix `b[..k]` (every
`b[i]` with `i < k` has `px >= p`, every later one `px < p`), `Demand(b, p) == SumQ(b[..k])`, the
total qty of the prefix. `SupplyPrefix` mirrors every comparison: `px <= p` before `k`, `px > p`
from `k` on. `SumQ` is given outside the spec and, like `Demand`, is defined from the last element,
so the induction runs from the back. Both lemmas carry `{:induction false}`.

### The induction hypothesis is what you call

**R3 · a recursive call under `{:induction false}` (`R3_ih(s[..|s| - 1], r);`)** changes the
**context**: the lemma's own `ensures` at the smaller argument (`s` without its last element)
becomes known. That is the induction hypothesis. With `{:induction false}` Dafny adds no hypothesis
of its own, so you know exactly what you call. Placeholders: the ticket queue `s: seq<Ticket>`, a
row `r`.

| Experiment | Verifier |
|---|---|
| probe `assert Near(s[..\|s\| - 1], r) <= Fees(s[..\|s\| - 1]);` | ✗ unknown |
| off R3 `R3_ih(s[..\|s\| - 1], r);` | ✗ postcondition `ensures Near(s, r) <= Fees(s)` |

The probe asks for the hypothesis before the call. Under `{:induction false}` nothing supplies it,
so it is unknown; the call is the only source.

### Moving the hypothesis' slice to the goal's

**R4 · a slice equation (`assert s[..|s| - 1][..k] == s[..k];`, `assert s[..k] == s;`)** changes the
**context**. The verifier compares the two sequences element by element (extensionality), and
afterwards a function of one is a function of the other. A hypothesis about a prefix of
`s[..|s| - 1]` then speaks about the goal's `s[..k]`. When `k == |s|`, `s[..k]` is `s`, but it is
different text to the verifier: say so too. Placeholders: `s: seq<Ticket>`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s[..\|s\| - 1][..k]\| == \|s[..k]\|;` | ✓ known |
| probe `assert Fees(s[..\|s\| - 1][..k]) == Fees(s[..k]);` | ✗ unknown |
| off R4 `assert s[..\|s\| - 1][..k] == s[..k];` | ✗ postcondition `ensures Fees(s[..\|s\| - 1][..k]) == Fees(s[..k])` |
| off R4 `assert s[..k] == s;` | ✗ postcondition `ensures Fees(s[..k]) == Fees(s)` |

The probes: before the equation the verifier knows the two slices have the same length, but not
that `Fees` agrees on them. Equal length is not equality; extensionality needs the assert.

### Worked combination

**W2 · R3 + R4:** the tickets after position `k` do not count when they all sit in rows above `r`:
`Near(s, r) == Near(s[..k], r)`. If the last ticket is after `k` it adds nothing: call the lemma on
`s` without it, same `k` (R3), and move its slice to the goal's (R4). If `k == |s|`, no call:
`s[..k]` is `s` (R4).

| Experiment | Verifier |
|---|---|
| off W2 `W2_tail(s[..\|s\| - 1], r, k);` | ✗ postcondition `if k < \|s\| {` |
| off W2 `assert s[..\|s\| - 1][..k] == s[..k];` | ✗ postcondition `if k < \|s\| {` |
| off W2 `assert s[..k] == s;` | ✗ postcondition `} else {` |

The postcondition error points at the branch that lost its step. DemandPrefix has W2's two
branches (W2's `row > r` becomes `px < p`, and `Near(s[..k], r)` becomes `SumQ(b[..k])`), but the
case W2 closes without a call needs one here. When the last bid IS in the prefix (`k == |b|`),
`assert b[..k] == b;` alone leaves `Demand(b, p) == SumQ(b)`, two different recursive functions,
so call at `b[..|b| - 1]` with `k - 1`. That branch needs two slice equations:
`assert b[..|b| - 1][..k - 1] == b[..|b| - 1];` (the hypothesis' prefix is the whole shorter
sequence) and `assert b[..k] == b;`. W2 also has no empty case; here `|b| == 0` comes first. Write the three cases
in the order `if |b| == 0 { } else if k < |b| { … } else { … }`. Measured: without either
recursive call or any one of the three slice equations, DemandPrefix fails with the postcondition
error at the branch that lost it (`} else if k < |b| {` or `} else {`).

## Part 3 · `Allocate`

Statement (milestone): give `v` lots to `side[..k]`, front first, where
`v <= SumQ(side[..k])`. The result `f` has an entry per order, sums to `v` (`SumF`), keeps every
entry within its order's qty, is zero from `k` on, and keeps priority: an entry is positive only
if every entry before it is full.

### While something remains

**R5 · a guarded invariant (`invariant rem > 0 ==> forall t :: 0 <= t < i ==> f[t] == caps[t]`)**
changes the **goal list**: the fact after `==>` must hold only while `rem > 0`. A greedy loop pours
`min(rem, caps[i])` into bottle `i`; a bottle that gets less than its capacity empties `rem`, so
while water remains every bottle so far is full. After the loop the fact is known exactly when
`rem > 0` still holds. Placeholders: `caps: seq<nat>`, `v: nat`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant rem > 0 ==> forall t :: 0 <= t < i ==> f[t] == caps[t]` | ✗ postcondition `ensures rem > 0 ==> forall t :: 0 <= t < \|caps\| ==> f[t] == caps[t]` |

### Priority over pairs

**R6 · a pairs invariant (`invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == caps[t]`)**
changes the **goal list**: it is the priority rule "a bottle gets water only if every bottle
before it is full" over the part already poured. Keeping it needs R5's guarded invariant: bottle
`i` gets water only when `rem > 0`, and then every earlier bottle is full. Placeholders: as R5.

| Experiment | Verifier |
|---|---|
| off R6 `invariant rem > 0 ==> forall t :: 0 <= t < i ==> f[t] == caps[t]` | ✗ invariant maintained `invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == caps[t]` |
| off R6 `invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == caps[t]` | ✗ postcondition `ensures forall t, u :: 0 <= t < u < \|caps\| && f[u] > 0 ==> f[t] == caps[t]` |

### Worked combination

**W3 · R5 + R6 + M020's slice step:** pour `v` liters, at most the total capacity, front bottle
first, and prove all of it is poured. A second guarded invariant says that while water remains the
poured total is the capacity so far (`Total(caps[..i])`). At the end that leaves no room for
`rem > 0`, because `v <= Total(caps)`. The body unfolds `Total(caps[..i + 1])` with M020's step,
and after the loop `caps[..|caps|]` must be turned into `caps`. The probes show why only `Total`
needs the step: `Liters(f + [take])` drops its last element to `(f + [take])[..|f|]`, and the
verifier has a built-in rule that a slice cut exactly at the end of the left part of a `+` is that
left part, `f`. `Total(caps[..i + 1])` drops to `caps[..i + 1][..i]`, a prefix of a prefix, for
which there is no such rule. So in Allocate `SumF(f + [take])` needs no assert; only
`SumQ(side[..i + 1])` does.

| Experiment | Verifier |
|---|---|
| probe `assert Liters(f + [take]) == Liters(f) + take;` | ✓ known |
| probe `assert Total(caps[..i + 1]) == Total(caps[..i]) + caps[i];` | ✗ unknown |
| off W3 `invariant Liters(f) + rem == v` | ✗ postcondition `ensures \|f\| == \|caps\| && Liters(f) == v` |
| off W3 `invariant rem > 0 ==> Liters(f) == Total(caps[..i])` | ✗ postcondition `ensures \|f\| == \|caps\| && Liters(f) == v` |
| off W3 `assert caps[..i + 1][..i] == caps[..i];` | ✗ invariant maintained `invariant rem > 0 ==> Liters(f) == Total(caps[..i])` |
| off W3 `assert caps[..\|caps\|] == caps;` | ✗ postcondition `ensures \|f\| == \|caps\| && Liters(f) == v` |

In the exercise the pour is cut at `k`: entry `i` gets `min(rem, side[i].qty)` only if `i < k`,
else 0. So the first guarded invariant also says `i <= k`, the entries invariant says "zero from
`k` on", and `Total(caps[..i])` becomes `SumQ(side[..i])`. Allocate's `requires` is already about
`side[..k]`, so it needs no step after the loop: at `i == k` the guarded invariants give
`SumF(f) == SumQ(side[..k]) >= v`, so `rem` is 0. Do not copy W3's last assert: the mirror
`assert side[..|side|] == side;` is not needed (it verifies, so it is only clutter). Measured on
Allocate: without the slice step, the maintained-invariant error on the SumQ invariant; without
the pairs invariant, the postcondition error on the last ensures.

## Part 4 · `Uncross`

Statement: the spec. Uncross glues the milestones: `p := ClearingPrice(…)`, `v := Exec(…)`, a scan
for each side's prefix (M184's guide, R4, the bound invariant first), the prefix lemma on each side, then
`Allocate` on each side. No new entries: the scan guard is `bids[kb].px >= p` (asks:
`asks[ka].px <= p`), with equality kept, and "every order from the end of the scan on is not
willing at p" needs no step (BidSorted or AskSorted gives it one pair at a time). Allocate's
`requires v <= SumQ(…)` needs no step either: `Exec` is the smaller of `Demand` and `Supply`, and
the prefix lemma turns that into `SumQ`.

## Traps

- **The argmax invariant fails although it is true.** The invariant "no price passed beats p" is
  a forall fact; when `p` changes to `x`, its instance at each `y` is never named, so the verifier
  cannot chain "y is no better than p, p is beaten by x". Without the forall statement: "this
  invariant could not be proved to be maintained by the loop". Name the instance in the forall
  body (R1, R2).
- **Prove it before `p := x`.** After the assignment `p` is `x`, and the assert inside the forall
  statement asks for `NoBetter(y, x)` from nothing: "assertion might not hold".
- **All three keys count.** Updating on `Exec(x) > Exec(p)` alone keeps the first price of the
  highest volume. Bids at 10 (3 lots) and 9 (2 lots), one ask at 9 (3 lots), band `[9, 10]`: `Exec`
  is 3 at both prices, but `Imb` is 2 at 9 and 0 at 10, so p must be 10. That update keeps 9, and
  the invariant is not maintained.
- **`{:induction false}` on the prefix lemmas.** Every induction hypothesis is a call you write
  (R3). Without the attribute Dafny would supply the same-`k` hypothesis for the first branch by
  itself, but never the `k - 1` one, so the last branch fails either way without its call.
- **`s[..k]` with `k == |s|` is not `s` to the verifier** until you say `assert s[..k] == s;` (R4).
- **`var rem := v;` is an `int` here.** Dafny takes the type from every use of `rem`, not only from
  `v`. The loop then forgets `rem >= 0`: "value does not satisfy the subset constraints of 'nat'"
  where entry `i`'s share is computed, and the postcondition error on `SumF(f) == v`. Write
  `var rem: nat := v;`.
- **A strict scan guard leaves out the orders at exactly p.** With `bids[kb].px > p` the scan stops
  at a bid priced p, and DemandPrefix's `requires` "every bid from k on is below p" fails at the
  call ("a precondition for this call could not be proved"). One bid at 10, p = 10: Demand is its
  qty, the empty prefix's SumQ is 0.
- **Mirror every comparison on the ask side**: `AskSorted` puts the lowest price first, an ask is
  willing at p when `px <= p`, and SupplyPrefix's tail is `px > p`.
- **The bound invariant comes first.** Without `kb <= |bids|` the scan's other invariant reads
  `bids[t]` with `t` not known in range ("index out of range"), and DemandPrefix's `requires k <= |b|`
  fails at the call. The bound is never inferred from the guard.
- **`A ==> B && C` means `A ==> (B && C)`.** The guarded invariant
  `rem > 0 ==> i <= k && forall t :: …` guards both parts. Mixing `&&` and `||` without parentheses
  is a parse error.
- **A term written LATER can still trigger a forall fact.** The verifier sees a whole method or
  lemma at once, so the instance a later line names is available earlier too. In R1, an
  `assert NoWorse(y0, e);` placed above the step verifies; with the step commented out it fails.
  That is why the guide's R1 probe asks about `Sun`, not `NoWorse`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing instance, call or slice equation, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a forall fact at one point | `assert P(t);` naming the instance (its trigger term) | R1 |
| prove a fact for every element of a range | `forall y \| lo <= y < x ensures Q(y) { assert P(y); }` | R2 |
| keep "the best so far" in an argmax loop | `if !NoBetter(…, x, p) { forall y \| lo <= y < x ensures NoBetter(…, y, x) { assert NoBetter(…, y, p); } p := x; }` | W1 |
| an induction hypothesis under `{:induction false}` | `L(s[..\|s\| - 1], …);` with the arguments you need (`k` or `k - 1`) | R3 |
| a prefix of a prefix is the goal's prefix | `assert s[..\|s\| - 1][..k] == s[..k];` | R4 |
| a full-length prefix is the sequence | `assert s[..k] == s;` (when `k == \|s\|`) | R4 |
| the hypothesis' prefix is the whole shorter sequence | `assert s[..\|s\| - 1][..k - 1] == s[..\|s\| - 1];` (when `k == \|s\|`) | R4 |
| "while something remains, everything so far is full" | `invariant rem > 0 ==> forall t :: 0 <= t < i ==> f[t] == q[t]` | R5 |
| price-time priority over the part done | `invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == q[t]` | R6 |
| unfold a last-element sum on the next prefix | `assert s[..i + 1][..i] == s[..i];`, first in the loop body | W3 (M020 R3) |
| a running remainder that stays `>= 0` | `var rem: nat := v;` | W3 |
| the prefix of orders willing at p | `while kb < \|bids\| && bids[kb].px >= p invariant kb <= \|bids\| invariant forall t :: …` | M184's guide, R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
