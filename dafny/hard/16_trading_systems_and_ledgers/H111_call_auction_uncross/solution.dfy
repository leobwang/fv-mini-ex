// H111 | Call auction uncross | 45-90 min | datatypes, recursive spec functions, lexicographic argmax, forall statement, triggers, induction with {:induction false}, slices, extensionality, greedy allocation, guarded invariant, call auction, milestones, trading systems
// GOAL
//   An opening (call) auction collects orders without trading, then UNCROSSES the book: all trades
//   happen at once, at one clearing price. An Order has an id and an owner (account index), both
//   unused here (they come from the topic's shared Order type), a limit price px (the worst price
//   it accepts) in integer ticks (a tick is the smallest price step the exchange allows), a
//   quantity qty in integer lots (a lot is the unit of quantity that trades) and a priority
//   timestamp ts (the exchange's arrival sequence number). bids are the buy orders, kept
//   BidSorted: a higher price first, at equal price the earlier ts first (Before). asks are
//   the sell orders, kept AskSorted: a LOWER price first, at equal price the earlier ts first
//   (AskBefore). At a price p, Demand(bids, p) is the total qty of the bids willing to buy at p
//   (px >= p) and Supply(asks, p) the total qty of the asks willing to sell at p (px <= p); both
//   are defined from the LAST element. Exec(p) = min(Demand, Supply) is the volume that can trade
//   at p, and Imb(p) = |Demand - Supply| is the imbalance (the lots left unmatched). Write
//   Uncross: pick the clearing price p in the band [lo, hi] (every integer tick in it is a
//   candidate) with the largest Exec, then the smallest Imb, then the lowest price; NoBetter(x, p)
//   says x does not beat p in that order. (This text leaves out the book arguments: Exec(p) is
//   Exec(bids, asks, p), Imb(p) is Imb(bids, asks, p), NoBetter(x, p) is
//   NoBetter(bids, asks, x, p).) Trade v = Exec(p) lots and allocate them: bf[i] lots go to
//   bids[i] and af[i] to asks[i], and SumF adds such a list of fills (from the last element).
//   Each side gets v lots in all, only orders willing at p trade, no order gets more than its
//   qty, and price-time priority holds: an order gets lots only if every order ahead of it on its
//   side is filled completely.
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used, milestones
//   included.

/* SKELETON · Uncross
  1. ClearingPrice (milestone): a for loop over every x in [lo, hi] that keeps the best price
     so far in p (start p := lo).                                                           W1
     Two invariants: p stays in the band (lo <= p <= hi), and no price passed beats p:
       forall y :: lo <= y < x ==> …
     In the body: when x beats p (!NoBetter(x, p)), every price passed is no better than x
     either, but the verifier does not see that: the invariant is a forall fact, and nothing
     mentions its instance at y. Prove "every y passed is NoBetter than x" with a forall
     statement whose body names that instance, and only THEN set p := x.                R1, R2
     The two ensures need no step: they are the invariants at x = hi + 1.
  2. v := Exec(bids, asks, p). Demand, Supply, Exec and NoBetter are ordinary functions, so
     code may call them.
  3. The bids that trade at p are a prefix bids[..kb]: a scan from the front while bids[kb] is
     priced at least p; a second scan gives ka for the asks (asks[..ka], priced at most p).
     Invariants, the bound FIRST: kb <= |bids|, and
     every bid passed is priced at least p (forall t :: 0 <= t < kb ==> …). No step for "every
     bid from kb on is priced below p": BidSorted gives it one pair at a time.   M184's guide, R4
  4. DemandPrefix(bids, p, kb) (milestone): Demand(bids, p) is SumQ(bids[..kb]), the total qty
     of the prefix (SumQ is defined from the last element, like Demand). It carries
     {:induction false}: the induction hypothesis is exactly your recursive calls. Induction on
     b from the back, three cases, written in this order (the checkpoints name the branches):
     `if |b| == 0 {` b empty (no step); `} else if k < |b| {` the last bid is not in the
     prefix: call at b[..|b| - 1] with the same k; `} else {` the prefix is all of b
     (k == |b|): call at b[..|b| - 1] with k - 1. The last two cases each need the slice
     equations that turn the hypothesis' slices into the goal's (R4: one in the first, two in
     the second).                                                                  R3, R4, W2
     SupplyPrefix is the same with <= p.
  5. Allocate(side, k, v) (milestone): one for loop over the side, with rem: nat, the lots still
     to give (start v). Entry i gets min(rem, side[i].qty) if i < k, else 0 (Dafny has no
     built-in min: write it as an if-then-else); append it to f.
     Invariants: f has one entry per order visited; the lots given so far plus rem make v;
     every entry visited is within its qty and zero from k on; two guarded ones (R5), "while
     rem > 0: i is at most k and every entry visited is full" and "while rem > 0: the lots
     given so far are the total qty of side[..i]"; and the priority pairs (R6):
       forall t, u :: 0 <= t < u < i && f[u] > 0 ==> …
     In the body, unfold SumQ(side[..i + 1]) one element with the slice step of M020 R3;
     SumF(f + [take]) unfolds with no step (W3's probes show why).
     No step after the loop (W3's last assert has no counterpart here: Allocate's requires
     already speaks of side[..k]). No step for "rem == 0 at the end": at i == k the guarded
     invariants and v <= SumQ(side[..k]) leave no room for rem > 0.                R5, R6, W3
  6. bf := Allocate(bids, kb, v) after the DemandPrefix call, af := Allocate(asks, ka, v)
     after the SupplyPrefix call. No step for Allocate's requires: Exec is the smaller of
     Demand and Supply. No step for the ensures: Allocate's ensures and step 3's invariants
     give them.
  Checkpoints (try each on a copy with tools/check-file <copy>). In ClearingPrice without the
  forall statement: "this invariant could not be proved to be maintained by the loop" on the
  "no price passed beats p" invariant. The forall statement with an empty body: "possible
  violation of postcondition of forall statement", related location the second line of
  NoBetter's body. p := x BEFORE the forall statement: "assertion might not hold" on the
  assert inside it (p is x by then). Updating on Exec alone (if Exec(x) > Exec(p)): the
  invariant error again; bids at 10 (3 lots) and 9 (2 lots), one ask at 9 (3 lots), band
  [9, 10]: Exec is 3 at both prices but Imb is 2 at 9 and 0 at 10, so p must be 10 and that
  update keeps 9. In DemandPrefix without a recursive call or a slice equation: "a
  postcondition could not be proved on this return path" at the branch that lost it
  (`} else if k < |b| {` or `} else {`). In Allocate without the slice step: the
  maintained-invariant error on the SumQ invariant. With var rem := v (no type): "value does
  not satisfy the subset constraints of 'nat'" where entry i's share is computed, plus the
  postcondition error on SumF(f) == v (rem is an int, and the loop forgets that it is >= 0).
  Without the priority pairs invariant: the postcondition error on Allocate's last ensures. In
  Uncross without the bound invariant of the bid scan: "index out of range" in the other
  invariant and "a precondition for this call could not be proved" at DemandPrefix (related
  location `requires k <= |b|`). Scanning while bids[kb].px > p (strict): the precondition
  error at DemandPrefix, related location `requires forall i :: k <= i < |b| ==> b[i].px < p`
  (a bid priced exactly p is left out of the prefix).
*/

// BEGIN SPEC
datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)

predicate Before(a: Order, b: Order) {
  a.px > b.px || (a.px == b.px && a.ts < b.ts)
}

predicate BidSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])
}

predicate AskBefore(a: Order, b: Order) {
  a.px < b.px || (a.px == b.px && a.ts < b.ts)
}

predicate AskSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> AskBefore(s[i], s[j])
}

function Demand(b: seq<Order>, p: int): nat {
  if |b| == 0 then 0
  else Demand(b[..|b| - 1], p) + (if b[|b| - 1].px >= p then b[|b| - 1].qty else 0)
}

function Supply(a: seq<Order>, p: int): nat {
  if |a| == 0 then 0
  else Supply(a[..|a| - 1], p) + (if a[|a| - 1].px <= p then a[|a| - 1].qty else 0)
}

function Exec(b: seq<Order>, a: seq<Order>, p: int): nat {
  if Demand(b, p) <= Supply(a, p) then Demand(b, p) else Supply(a, p)
}

function Imb(b: seq<Order>, a: seq<Order>, p: int): nat {
  if Demand(b, p) >= Supply(a, p) then Demand(b, p) - Supply(a, p) else Supply(a, p) - Demand(b, p)
}

predicate NoBetter(b: seq<Order>, a: seq<Order>, x: int, p: int) {
  Exec(b, a, x) < Exec(b, a, p)
  || (Exec(b, a, x) == Exec(b, a, p)
      && (Imb(b, a, x) > Imb(b, a, p) || (Imb(b, a, x) == Imb(b, a, p) && x >= p)))
}

function SumF(f: seq<nat>): nat {
  if |f| == 0 then 0 else SumF(f[..|f| - 1]) + f[|f| - 1]
}

method Uncross(bids: seq<Order>, asks: seq<Order>, lo: int, hi: int)
  returns (p: int, v: nat, bf: seq<nat>, af: seq<nat>)
  requires BidSorted(bids) && AskSorted(asks)
  requires lo <= hi
  ensures lo <= p <= hi
  ensures forall x :: lo <= x <= hi ==> NoBetter(bids, asks, x, p)
  ensures v == Exec(bids, asks, p)
  ensures |bf| == |bids| && |af| == |asks|
  ensures SumF(bf) == v && SumF(af) == v
  ensures forall i :: 0 <= i < |bids| ==> bf[i] <= bids[i].qty && (bf[i] > 0 ==> bids[i].px >= p)
  ensures forall i :: 0 <= i < |asks| ==> af[i] <= asks[i].qty && (af[i] > 0 ==> asks[i].px <= p)
  ensures forall i, j :: 0 <= i < j < |bids| && bf[j] > 0 ==> bf[i] == bids[i].qty
  ensures forall i, j :: 0 <= i < j < |asks| && af[j] > 0 ==> af[i] == asks[i].qty
// END SPEC
{
  p := ClearingPrice(bids, asks, lo, hi);
  v := Exec(bids, asks, p);
  var kb := 0;
  while kb < |bids| && bids[kb].px >= p
    invariant kb <= |bids|
    invariant forall t :: 0 <= t < kb ==> bids[t].px >= p
  {
    kb := kb + 1;
  }
  var ka := 0;
  while ka < |asks| && asks[ka].px <= p
    invariant ka <= |asks|
    invariant forall t :: 0 <= t < ka ==> asks[t].px <= p
  {
    ka := ka + 1;
  }
  DemandPrefix(bids, p, kb);
  SupplyPrefix(asks, p, ka);
  bf := Allocate(bids, kb, v);
  af := Allocate(asks, ka, v);
}

// MILESTONE (optional: change or delete)
// The best price in the band: no price in [lo, hi] beats it.
method ClearingPrice(bids: seq<Order>, asks: seq<Order>, lo: int, hi: int) returns (p: int)
  requires lo <= hi
  ensures lo <= p <= hi
  ensures forall x :: lo <= x <= hi ==> NoBetter(bids, asks, x, p)
{
  p := lo;
  for x := lo to hi + 1
    invariant lo <= p <= hi
    invariant forall y :: lo <= y < x ==> NoBetter(bids, asks, y, p)
  {
    if !NoBetter(bids, asks, x, p) {
      // WHY: the invariant is a forall fact; only the assert puts its instance at y into the proof.
      forall y | lo <= y < x ensures NoBetter(bids, asks, y, x) {
        assert NoBetter(bids, asks, y, p);
      }
      p := x;
    }
  }
}

// The total qty of a sequence of orders, from the last element. The milestones below use it;
// change it if your design differs.
function SumQ(s: seq<Order>): nat {
  if |s| == 0 then 0 else SumQ(s[..|s| - 1]) + s[|s| - 1].qty
}

// MILESTONE (optional: change or delete)
// When the bids priced at least p are exactly the prefix b[..k], Demand at p is its total.
lemma {:induction false} DemandPrefix(b: seq<Order>, p: int, k: nat)
  requires k <= |b|
  requires forall i :: 0 <= i < k ==> b[i].px >= p
  requires forall i :: k <= i < |b| ==> b[i].px < p
  ensures Demand(b, p) == SumQ(b[..k])
{
  if |b| == 0 {
  } else if k < |b| {
    DemandPrefix(b[..|b| - 1], p, k);
    assert b[..|b| - 1][..k] == b[..k];
  } else {
    DemandPrefix(b[..|b| - 1], p, k - 1);
    assert b[..|b| - 1][..k - 1] == b[..|b| - 1];
    assert b[..k] == b;
  }
}

// The same for the asks priced at most p.
lemma {:induction false} SupplyPrefix(a: seq<Order>, p: int, k: nat)
  requires k <= |a|
  requires forall i :: 0 <= i < k ==> a[i].px <= p
  requires forall i :: k <= i < |a| ==> a[i].px > p
  ensures Supply(a, p) == SumQ(a[..k])
{
  if |a| == 0 {
  } else if k < |a| {
    SupplyPrefix(a[..|a| - 1], p, k);
    assert a[..|a| - 1][..k] == a[..k];
  } else {
    SupplyPrefix(a[..|a| - 1], p, k - 1);
    assert a[..|a| - 1][..k - 1] == a[..|a| - 1];
    assert a[..k] == a;
  }
}

// MILESTONE (optional: change or delete)
// Give v lots to side[..k], front first: price-time priority, nothing from k on.
method Allocate(side: seq<Order>, k: nat, v: nat) returns (f: seq<nat>)
  requires k <= |side| && v <= SumQ(side[..k])
  ensures |f| == |side| && SumF(f) == v
  ensures forall i :: 0 <= i < |side| ==> f[i] <= side[i].qty && (i >= k ==> f[i] == 0)
  ensures forall i, j :: 0 <= i < j < |side| && f[j] > 0 ==> f[i] == side[i].qty
{
  f := [];
  var rem: nat := v;  // WHY: `var rem := v;` is an int, and the loop would forget rem >= 0
  for i := 0 to |side|
    invariant |f| == i
    invariant SumF(f) + rem == v
    invariant forall t :: 0 <= t < i ==> f[t] <= side[t].qty && (t >= k ==> f[t] == 0)
    invariant rem > 0 ==> i <= k && forall t :: 0 <= t < i ==> f[t] == side[t].qty
    invariant rem > 0 ==> SumF(f) == SumQ(side[..i])
    invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == side[t].qty
  {
    var take: nat := 0;
    if i < k {
      take := if rem <= side[i].qty then rem else side[i].qty;
    }
    assert side[..i + 1][..i] == side[..i];
    f := f + [take];
    rem := rem - take;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three milestones, then glue. ClearingPrice is W1 on the exercise's NoBetter (R1, R2: the
    invariant needs help exactly when p changes). DemandPrefix and SupplyPrefix are W2, except
    that the case W2 closes without a call (the last order IN the prefix, k == |b|) needs a
    call at k - 1 here, and |b| == 0 is a case of its own (R3, R4). Allocate is W3 with a cut at k
    (R5, R6). Uncross: two scans for kb and ka (M184's guide, R4), the two prefix lemmas,
    two Allocate calls.
H2. ClearingPrice's update branch:
      if !NoBetter(bids, asks, x, p) { forall y | lo <= y < x ensures NoBetter(bids, asks, y, x)
        { assert NoBetter(bids, asks, y, p); }  p := x; }
    DemandPrefix: if |b| == 0 { } else if k < |b| { call at (b[..|b| - 1], p, k) and
    assert b[..|b| - 1][..k] == b[..k]; } else { call at (b[..|b| - 1], p, k - 1), then
    assert b[..|b| - 1][..k - 1] == b[..|b| - 1]; and assert b[..k] == b; }
H3. Allocate's invariants, in this order:
      invariant |f| == i
      invariant SumF(f) + rem == v
      invariant forall t :: 0 <= t < i ==> f[t] <= side[t].qty && (t >= k ==> f[t] == 0)
      invariant rem > 0 ==> i <= k && forall t :: 0 <= t < i ==> f[t] == side[t].qty
      invariant rem > 0 ==> SumF(f) == SumQ(side[..i])
      invariant forall t, u :: 0 <= t < u < i && f[u] > 0 ==> f[t] == side[t].qty
    Body: var take: nat := 0; if i < k { take := min(rem, side[i].qty) as an if-then-else; }
    assert side[..i + 1][..i] == side[..i]; f := f + [take]; rem := rem - take;
*/
