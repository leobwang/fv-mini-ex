# M188 · Self-trade prevention modes: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants,
datatypes and field access `o.px`, sequences and slices `s[..k]`; M184's scan loop and all-pairs
sortedness. **New here:** `break`, splitting a sequence into two with a multiset invariant, a
lengths invariant, a running sum over a last-element recursive function, a sum-append lemma by
induction, and an invariant guarded by a parameter.

**The book model** (the conventions of this topic). Prices are integer ticks (`int`), quantities
integer lots (`nat`); there are no floats. A side of the book is a `seq<Order>` kept in priority
order. On the ask (sell) side a lower price comes first, and at equal price the earlier timestamp
`ts` (`AskBefore`, `AskSorted`: the mirror of M184's bid side). A **buy at limit `L`** trades
with (**fills**) the resting asks priced at or below `L`, from the front; on a sorted ask side
those are a prefix, the **crossing prefix**. A fill executes at the resting order's price. Each
order has an `owner` (an account index). A **self-trade** is a fill between two orders of the
same owner. Exchanges forbid it, and **self-trade prevention (STP)** says which order loses when
an incoming order would trade with its owner's own resting order. This problem freezes two STP
modes (the named subset of the topic): **cancel resting** (the resting order is cancelled, the
incoming order goes on) and **cancel aggressor** (the incoming order, the *aggressor*, is
cancelled at that point; everything it already traded stays traded).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M188` checks that. The rows are the
guide's; where the exercise gives a different count of errors, the entry says so.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end (after the loop, or at the `break`) does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| Related location: this proposition could not be proved (inside `CrossEnd`) | the failing `ensures` is a `CrossEnd` goal; the location is the conjunct that is not known: the bound, the `forall`, or the last clause | the lengths invariant (R3) for the bound; the scan invariant for the `forall`; the guard `<= L` for the last clause |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the R2 step at the top of the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range / upper bound below lower bound or above length of sequence / lower bound out of range | `s[k]`, `s[..i]` or `s[i..]` with the index not known to be in range | the bound invariant `i <= \|s\|`, written first |

---

## Part 1 · `Sweep`

Statement: `asks` is an ask side in priority order (`AskSorted`). Trader `T` sends a buy at limit
`L` with no size cap, so it would take the whole crossing prefix `asks[..k]`, where
`CrossEnd(asks, L, k)`: every ask before `k` is priced `<= L`, and `asks[k]`, if there is one, is
priced `> L`. In both modes: no fill is with `T` and every fill is priced `<= L`, and the
quantity balances, `SumQ(asks) == SumQ(fills) + SumQ(cancelled) + SumQ(rest)`.
**CancelResting:** every crossing ask is filled (not `T`'s) or cancelled (`T`'s), as multisets
(`multiset(t)` counts how often each order occurs in `t`, and `+` adds the counts), so
`k == |fills| + |cancelled|`; `rest == asks[k..]`, and nothing left crosses `L`.
**CancelAggressor:** at `T`'s first own order `j` in the crossing prefix the buy is cancelled:
`fills == asks[..j]`, nothing is cancelled, `rest == asks[j..]` and `aggrCancelled` is set; with
no own order, `j == k` and `aggrCancelled` is false. Here `j == |fills|`.

### Leaving the loop early

**R1 · `break`** changes the **context** after the loop. The loop gets a second exit: after it,
either the invariants and the negated guard hold (the normal exit), or the state at the `break`.
The invariants are not checked at a `break`, and the rest of the body does not run on that
pass. A variable written only on the path to the `break` is not a loop variable: at the loop
head it keeps its value from before the loop with no invariant. Placeholders: `s: seq<Parcel>`, a
depot `d`, the flag `found`.

| Experiment | Verifier |
|---|---|
| probe `assert !found;` | ✓ known |
| off R1 `break;` | ✗ postcondition `ensures found ==> i < \|s\| && s[i].dest == d` |

In the exercise, `aggrCancelled` is the guide's `found`: set only just before the `break`, so the
CancelResting ensures `!aggrCancelled` needs no invariant. The `break` must come before `fills`,
`cancelled` or `i` changes, so that the state at the `break` is the one the CancelAggressor
ensures describe: `fills == asks[..i]` and `asks[i]` is `T`'s own crossing order.

### Splitting the prefix

**R2 · a multiset invariant for a split** changes the **goal list**. A loop that sends each
element to one of two outputs keeps "the outputs hold exactly the elements scanned so far",
`multiset(a) + multiset(b) == multiset(s[..i])`. Appending `s[i]` adds it on the left. The right
side grows from `s[..i]` to `s[..i + 1]`, and the verifier splits that multiset only after the
step `assert s[..i + 1] == s[..i] + [s[i]];` writes it as a concatenation (extensionality, as in
M184's R5). Put the step first in the body, before `i` changes. After the loop, one more step says
`s[..i]` (with `i == |s|`) *is* `s`. Placeholders: `s: seq<Parcel>`, outputs `here`/`away`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant multiset(here) + multiset(away) == multiset(s[..i])` | ✗ postcondition `ensures multiset(here) + multiset(away) == multiset(s)` |
| off R2 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant multiset(here) + multiset(away) == multiset(s[..i])` |
| off R2 `assert s[..i] == s;` | ✗ postcondition `ensures multiset(here) + multiset(away) == multiset(s)` |
| probe `assert \|here\| + \|away\| == \|s\|;` | ✗ unknown |

In the exercise the body step is `assert asks[..i + 1] == asks[..i] + [asks[i]];`. Without it
you see two errors, not one: the invariant-maintained error on the multiset invariant and on the
SumQ invariant (R4). The exercise needs no "`s[..i]` is `s`" step: its ensures speak of
`asks[..|fills| + |cancelled|]`, which is `asks[..i]` by R3.

**R3 · a lengths invariant** changes the **goal list**. A multiset equation does not hand back the
lengths of the sequences: after R2's loop, `|here| + |away| == |s|` is unknown (R2's probe). If
a goal uses the count, the loop needs `invariant |a| + |b| == i`; every pass keeps it with no
step. Placeholders: as R2.

| Experiment | Verifier |
|---|---|
| off R3 `invariant \|here\| + \|away\| == i` | ✗ postcondition `ensures \|here\| + \|away\| == \|s\|` |

In the exercise the count is the index in `CrossEnd(asks, L, |fills| + |cancelled|)`, so without
the lengths invariant you see three postcondition errors on that ensures, one per conjunct of
`CrossEnd`'s body.

### Balancing the quantities

**R4 · a running sum over a last-element recursive function** changes the **goal list**: the loop
keeps `Weight(a) + Weight(b) == Weight(s[..i])`. On the left, `Weight(a + [x])` unfolds to
`Weight(a) + x.kg` by itself (the last element of `a + [x]` is `x`). On the right,
`Weight(s[..i + 1])` unfolds only after R2's step, so one assert serves both invariants.
Placeholders: `Weight(s)`, the total `kg` of `s`, defined like the exercise's `SumQ`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant Weight(here) + Weight(away) == Weight(s[..i])` | ✗ postcondition `ensures Weight(here) + Weight(away) == Weight(s)` |
| off R4 `assert s[..i + 1] == s[..i] + [s[i]];` | ✗ invariant maintained `invariant Weight(here) + Weight(away) == Weight(s[..i])` |
| probe `assert Weight(here + [s[i]]) == Weight(here) + s[i].kg;` | ✓ known |
| off R4 `assert s[..i] == s;` | ✗ postcondition `ensures Weight(here) + Weight(away) == Weight(s)` |

**R5 · a sum-append lemma by induction** changes the **context** of its callers: after
`R5_append(a, b)`, `Weight(a + b) == Weight(a) + Weight(b)` is known for those `a` and `b`.
`Weight` peels off the last element, so the induction is on `b` (`decreases |b|`): `a + b` without
its last element is `a + b[..|b| - 1]`, which the verifier sees only through an extensionality
step, and the base case needs `a + [] == a`. `{:induction false}` turns off Dafny's automatic
induction, so the recursive call is a step. Without the attribute (your helper in the exercise
does not need it) Dafny supplies the induction hypothesis itself, and the two asserts are all the
body needs; keeping the call is harmless. Placeholders: `a b: seq<Parcel>`.

| Experiment | Verifier |
|---|---|
| off R5 `assert a + b == a;` | ✗ postcondition `ensures Weight(a + b) == Weight(a) + Weight(b)` |
| off R5 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Weight(a + b) == Weight(a) + Weight(b)` |
| off R5 `R5_append(a, b[..\|b\| - 1]);` | ✗ postcondition `ensures Weight(a + b) == Weight(a) + Weight(b)` |

### One loop for two modes

**R6 · an invariant guarded by a parameter**, `invariant m ==> P`, changes the **goal list**: `P`
must hold at every loop head only in the runs where `m` is true. Here, with `all` set, every
parcel is kept, so `out` is exactly the scanned prefix. Unguarded, `P` is false in the other runs
(a skipped parcel breaks it), and the probe shows it is not known. Placeholders: a flag
`all: bool`, the output `out`.

| Experiment | Verifier |
|---|---|
| off R6 `invariant all ==> out == s[..i]` | ✗ postcondition `ensures all ==> out == s` |
| probe `assert out == s[..i];` | ✗ unknown |

In the exercise the guard is `mode == CancelAggressor`, and `P` is "nothing is cancelled and
`fills == asks[..i]`". Without it you see two postcondition errors, on the CancelAggressor
ensures `cancelled == [] && …` and `fills == asks[..|fills|] && …`.

### Worked combinations

**W1 · R5 at a split point:** a belt cut at `i` weighs the part before `i` plus the part from `i`
on. Call the lemma on the two slices, then say that `s` *is* their concatenation; only both
together give the equation about `s` itself.

| Experiment | Verifier |
|---|---|
| off W1 `R5_append(s[..i], s[i..]);` | ✗ postcondition `ensures Weight(s) == Weight(s[..i]) + Weight(s[i..])` |
| off W1 `assert s == s[..i] + s[i..];` | ✗ postcondition `ensures Weight(s) == Weight(s[..i]) + Weight(s[i..])` |

**W2 · R1 + R6:** load parcels from the front of the belt. In careful mode the loader stops at the
first parcel heavier than `cap`; otherwise it passes heavy parcels by. In careful mode the load is
the exact prefix before `i` (R6), and the `break` comes before the load or `i` changes (R1).

| Experiment | Verifier |
|---|---|
| off W2 `invariant careful ==> load == s[..i]` | ✗ postcondition `ensures careful ==> \|load\| <= \|s\| && load == s[..\|load\|]` · ✗ postcondition `ensures careful && stopped ==> \|load\| < \|s\| && s[\|load\|].kg > cap` |
| off W2 `break;` | ✗ postcondition `ensures careful && stopped ==> \|load\| < \|s\| && s[\|load\|].kg > cap` · ✗ postcondition `ensures !careful ==> !stopped` · ✗ invariant maintained `invariant careful ==> load == s[..i]` |

The exercise's CancelAggressor branch is W2 inside the crossing scan: the guide's stop test
`s[i].kg > cap` becomes `asks[i].owner == T`, `careful` becomes `mode == CancelAggressor`, and
the loop guard is `i < |asks| && asks[i].px <= L` (M184's scan with `<=`, equality kept). In
CancelResting mode the same branch appends to `cancelled` instead (R2). After the loop, W1 with
`SumQ` for `Weight` splits `SumQ(asks)` at `i`.

## Traps

- **Break before anything changes.** Each change before the `break` is a postcondition error:
  appending `T`'s order to `cancelled` fails `cancelled == [] && …` and the SumQ ensures (with
  `asks = [one order of T's at px <= L]` the order is in `cancelled` and in `rest` at once);
  appending it to `fills` fails the no-self-trade ensures; `i := i + 1` fails the SumQ ensures
  (`T`'s order is in neither output). Only that one error shows: `rest == asks[|fills|..]` is
  false too, but the verifier assumes a failed postcondition for the ones after it.
- **`<= L`, not `< L`.** A buy at limit `L` takes an ask priced exactly `L`. The guard
  `asks[i].px < L` stops at it, and both `CrossEnd` ensures fail at `CrossEnd`'s last clause.
- **Lengths do not come back from multisets** (R3). The multiset invariant can verify while
  `|fills| + |cancelled| == i` is unknown; without the lengths invariant, `CrossEnd` fails three
  times.
- **The bound invariant is not optional, and goes first.** Without `i <= |asks|` the verifier
  cannot read the scan invariant (`index out of range`) or take `asks[..i]` and `asks[i..]`
  (five errors in the exercise).
- **A variable set only before `break` needs no invariant** (R1's probe), but a variable assigned
  on a path that loops back does: `cancelled` and `fills` need theirs.
- **`SumQ` peels off the last element.** `SumQ(fills + [x])` unfolds by itself; `SumQ(asks[..i + 1])`
  needs the R2 step; `SumQ(asks)` against its two slices needs a lemma (R5) and the W1 step.
- **`{:induction false}` is the guide's.** Your helper lemma may omit it: Dafny's automatic
  induction then supplies the recursive call, but the base-case and extensionality asserts are
  still needed.
- **The fills may come out in any order in CancelResting mode** (the spec pins `fills` and
  `cancelled` there as multisets only, on purpose: pinning the order would cost more invariants),
  but must be exactly `asks[..|fills|]` in CancelAggressor mode. One loop that appends in scan
  order meets both, and gives the report a real exchange sends: fills in price-time priority.
- **Mirror every comparison from M184.** The ask side is "lower is better" (`AskBefore` has
  `a.px < b.px`), the opposite of `Before` on the bid side.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| leave a loop at the current element | `if C { flag := true; break; }` before anything else changes | R1 |
| after the loop | the invariants and the negated guard, or the state at the `break` | R1 |
| split a prefix into two outputs | `invariant multiset(a) + multiset(b) == multiset(s[..i])` | R2 |
| unfold `s[..i + 1]` for multisets and sums | `assert s[..i + 1] == s[..i] + [s[i]];`, first in the body | R2, R4 |
| the outputs' lengths | `invariant \|a\| + \|b\| == i` | R3 |
| a running sum of two outputs | `invariant F(a) + F(b) == F(s[..i])` | R4 |
| sum of a concatenation | `lemma L(a, b) ensures F(a + b) == F(a) + F(b) decreases \|b\|`: base `assert a + b == a;`, step `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | R5 |
| sum split at `i` | `L(s[..i], s[i..]); assert s == s[..i] + s[i..];` | W1 |
| a fact for one mode only | `invariant mode == M ==> P` | R6 |
| first position past the limit | `while i < \|s\| && s[i].px <= L invariant i <= \|s\| invariant forall k :: 0 <= k < i ==> s[k].px <= L` | M184 R4 |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
