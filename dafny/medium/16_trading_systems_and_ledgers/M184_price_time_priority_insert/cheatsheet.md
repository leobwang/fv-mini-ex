# M184 · Price-time priority insert: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants,
datatypes and field access `o.px`, sequences and slices `s[..k]`. **New here:** a two-key priority
order, an all-pairs sortedness predicate, sortedness of a concatenation, a scan loop that stops at
the first failing element, and splitting a multiset along slices.

**The book model** (the conventions of this topic). Prices are integer ticks (`int`), quantities
integer lots (`nat`); there are no floats. A side of the book is a `seq<Order>` kept in priority
order. On the bid (buy) side a higher price comes first; on the ask (sell) side a lower price
comes first; at equal price the order that arrived first (smaller timestamp `ts`) comes first.
That is **price-time priority**, the matching rule of most exchanges: the best price trades
first, and among equal prices the queue is first come, first served. Sortedness is the pairwise
predicate `forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])`. The guide works on the ask
side (`Offer`, `Better`, `AskSorted`); the exercise is the bid side.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M184` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| Related location: this proposition could not be proved (inside `BidSorted`/`AskSorted`) | the failing `ensures` is a sortedness goal; the related location is the pairwise `forall` in the predicate's body: some pair is not known to be in order | find which pairs are missing: inside a slice, or across the join (R3) |
| index out of range | `s[k]` with `k` not known to be in `0 .. \|s\| - 1`, often inside an invariant | a bound invariant `i <= \|s\|` (R4) |
| upper bound below lower bound or above length of sequence | a slice `s[..i]` or `s[i..]` with `i` not known to satisfy `0 <= i <= \|s\|` | the same bound invariant |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `InsertBid`

Statement: `s` is a bid side in priority order (`BidSorted(s)`), and the new order `o` has a
larger timestamp than every order in `s` (it arrived last). Return `r`: sorted, and holding
exactly the orders of `s` plus `o` (`multiset(r) == multiset(s) + multiset{o}`, where
`multiset(t)` counts how often each value occurs in `t`, and `+` adds the counts). Because
`Before` is a strict order, these two facts pin `r` down: `o` sits behind every order priced at or
above `o.px` (those are better, or equal and older) and ahead of every order priced below.

### The priority order

**R1 · the second key (time priority)** changes the **context** a goal `Better(a, b)` needs. At
equal price only the timestamps can order `a` and `b`, so a fact `a.ts < b.ts` is what proves it.
In the exercise that fact is the precondition "every resting order is older than `o`": it is the
reason `o` must go *behind* the orders at its own price. The order is strict: `Better(b, a)` is then
false, and nothing is `Better` than itself. Placeholders: `a b: Offer` with `a.px == b.px`.

| Experiment | Verifier |
|---|---|
| off R1 `requires a.ts < b.ts` | ✗ postcondition `ensures Better(a, b)` |
| probe `assert !Better(b, a);` | ✓ known |

**R2 · all-pairs sortedness** changes the **context**: `AskSorted(s)` gives `Better(s[i], s[j])`
for any `i < j` directly, once both terms `s[i]` and `s[j]` appear in the proof (the
verifier's trigger for the `forall` is the pair `{s[i], s[j]}`). No chain of neighbours is needed (an
adjacent-pairs predicate would need one). Placeholders: `s: seq<Offer>` with `|s| >= 3`.

| Experiment | Verifier |
|---|---|
| off R2 `requires AskSorted(s)` | ✗ postcondition `ensures s[0].px <= s[2].px` |
| probe `assert Better(s[0], s[2]);` | ✓ known |

**R3 · sortedness of a concatenation** is a **goal** over every pair of `a + b`. Pairs inside `a`
come from `AskSorted(a)`, pairs inside `b` from `AskSorted(b)`, and the pairs *across* the join need
their own fact, "every element of `a` is `Better` than every element of `b`". With all three the
verifier proves `AskSorted(a + b)` with no step. For `s[..i] + [o] + s[i..]` that means three
facts: the orders before `i` are ahead of `o`, `o` is ahead of the orders from `i` on, and (from
`BidSorted(s)`) the orders before `i` are ahead of the orders from `i` on. Placeholders:
`a b: seq<Offer>`.

| Experiment | Verifier |
|---|---|
| off R3 `requires forall i, j :: 0 <= i < \|a\| && 0 <= j < \|b\| ==> Better(a[i], b[j])` | ✗ postcondition `ensures AskSorted(a + b)` |

### Finding the insertion point

**R4 · a scan loop** `while i < |s| && C(s[i])` changes the **goal list**: the invariants replace
the loop. `&&` short-circuits, so the guard reads `s[i]` only when `i < |s|`, and the loop stops at
the first element that fails `C`, or at the end. Two invariants carry what the loop learned: the
bound `i <= |s|` (without it, `s[k]` for `k < i` is not known to be in range), and "every element
passed satisfies `C`". Write the bound first: Dafny checks that each invariant is well formed
using only the invariants above it. After the loop the negated guard adds: `i == |s|`, or `s[i]` fails `C`.
Placeholders: `s: seq<Offer>`, a limit price `lim`, `C(x)` = `x.px <= lim`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant i <= \|s\|` | ✗ postcondition `ensures i <= \|s\|` · ✗ index `invariant forall k :: 0 <= k < i ==> s[k].px <= lim` |
| off R4 `invariant forall k :: 0 <= k < i ==> s[k].px <= lim` | ✗ postcondition `ensures forall k :: 0 <= k < i ==> s[k].px <= lim` |
| probe `assert i == \|s\| \|\| s[i].px > lim;` | ✓ known |

### Accounting for every order

**R5 · `assert s == s[..i] + s[i..];`** changes the **context**. The verifier knows
`multiset(u + v) == multiset(u) + multiset(v)` only on a *written* `u + v`. The assert makes it
compare `s` with its two slices element by element (extensionality); afterwards `multiset(s)`
splits along them. Placeholders: `s: seq<int>`, `i <= |s|`, a value `x`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s) == multiset(s[..i]) + multiset(s[i..]);` | ✗ unknown |
| probe `assert multiset(s[..i] + s[i..]) == multiset(s[..i]) + multiset(s[i..]);` | ✓ known |
| off R5 `assert s == s[..i] + s[i..];` | ✗ postcondition `ensures multiset(s[..i] + [x] + s[i..]) == multiset(s) + multiset{x}` |

The two probes are the point of R5: the same sum is known on the written concatenation and
unknown on `s`, until the step says they are the same sequence.

### Worked combinations

**W1 · R2 + R4:** a buy limit order at price `lim` crosses the asks priced at or below `lim`; on a
sorted ask side those form a prefix `s[..n]`. The scan finds `n`. The negated guard says only that
`s[n]` is above `lim`; `AskSorted` extends that to every later offer, one pair `(s[n], s[k])` at a
time.

| Experiment | Verifier |
|---|---|
| off W1 `requires AskSorted(s)` | ✗ postcondition `ensures forall k :: n <= k < \|s\| ==> s[k].px > lim` |
| off W1 `invariant forall k :: 0 <= k < n ==> s[k].px <= lim` | ✗ postcondition `ensures forall k :: 0 <= k < n ==> s[k].px <= lim` |
| probe `assert n < \|s\| ==> s[n].px > lim;` | ✓ known |

**W2 · R3 + R5:** cancel the offer at index `i`. What is left stays sorted with no step: every pair
of `s[..i] + s[i + 1..]` is a pair of `s`. The multiset loses exactly `s[i]` once `s` is written as
the three pieces around `i`.

| Experiment | Verifier |
|---|---|
| off W2 `assert s == s[..i] + [s[i]] + s[i + 1..];` | ✗ postcondition `ensures multiset(r) == multiset(s) - multiset{s[i]}` |

The exercise combines them: W1's scan, mirrored to the bid side, finds where `o` goes, R3 makes
the concatenation sorted, and R5 accounts for every order.

## Traps

- **Equal prices stay ahead.** The new order is the newest, so at its own price it joins the back
  of the queue. A scan that stops at the first order priced *at or below* `o.px` (guard
  `s[i].px > o.px`) puts `o` ahead of older orders at its price, and `BidSorted(r)` fails.
- **The bid side is "higher is better".** The guide's ask side runs the other way (`Better` has
  `a.px < b.px`). Mirror every comparison when you carry W1 over.
- **The bound invariant is not optional.** Without `i <= |s|` the verifier cannot even read the
  second invariant (`index out of range`) or take the slices of `r`.
- **Write the bound invariant first.** With `invariant forall k :: 0 <= k < i ==> …` above
  `invariant i <= |s|`, the verifier still reports `index out of range` in the `forall`
  invariant, although the bound is there: each invariant's well-formedness is checked using only
  the invariants written above it.
- **`multiset(s)` does not split by itself** (R5). The sortedness ensures can verify while the
  multiset one still fails: they are separate goals.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| price-time priority, bid side | `a.px > b.px \|\| (a.px == b.px && a.ts < b.ts)` | R1 |
| order two entries at equal price | a fact `a.ts < b.ts` (here: the new order is the newest) | R1 |
| any pair of a sorted side | `Before(s[i], s[j])` for `i < j`, from the pairwise predicate | R2 |
| sortedness of `a + b` | sorted pieces, plus every element of `a` before every element of `b` | R3 |
| first position failing a test | `while i < \|s\| && C(s[i]) invariant i <= \|s\| invariant forall k :: 0 <= k < i ==> C(s[k])` | R4 |
| after the scan | `i == \|s\| \|\| !C(s[i])`; sortedness extends it to every `k >= i` | R4, W1 |
| insert `x` at position `i` | `s[..i] + [x] + s[i..]` | R3 |
| remove the entry at `i` | `s[..i] + s[i + 1..]` | W2 |
| split `multiset(s)` along slices | `assert s == s[..i] + s[i..];` | R5 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
