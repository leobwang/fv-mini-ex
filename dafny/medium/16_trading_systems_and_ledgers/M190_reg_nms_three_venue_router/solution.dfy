// M190 | Order protection across three venues | 10-15 min | datatypes, simultaneous assignment, compare-swap network, sequence update, greedy allocation, nat subtraction, Reg NMS, trading systems
// GOAL
//   A router splits a buy order for one stock across 3 venues (exchanges). A tick is the
//   smallest price step and a lot the trading unit: prices are int ticks, sizes nat lots. A
//   venue's book is its list of resting orders: bids (to buy) and asks, also called offers (to
//   sell). A venue's protected quotes are its best bid (highest) and best ask (lowest), the top
//   of its book; deeper levels are not protected. Here each venue i shows only its protected
//   offer v[i] = Quote(px, size): it sells up to size lots at px. Nothing behind it is modeled,
//   and no bids. The venues come in any price order. The order wants qty lots and pays at most
//   limit per lot. Write RouteBuy3(v, limit, qty): a[i] lots bought at venue i (at v[i].px),
//   left lots unrouted. Reg NMS Rule 611 (the US order-protection rule) forbids a trade-through:
//   a fill at a worse price than another venue's protected quote. A router may mark its orders
//   intermarket sweep orders (ISOs): the receiving venue then fills them without checking other
//   venues, and the router must itself send, in the same sweep, ISOs that take out every
//   better-priced protected offer. Our router sends ISOs, so the duty is its own. Not modeled:
//   locked markets (a bid equal to another venue's offer), crossed markets (a bid above it) and
//   the rule's other exceptions. The ensures say:
//     every lot is routed or left          a[0] + a[1] + a[2] + left == qty
//     no venue gives more than it shows    a[i] <= v[i].size
//     never pay above the limit            a[i] > 0 only at a venue with px <= limit
//     no trade-through                     if venue j trades and venue i shows a strictly
//                                          lower price, venue i is taken in full
//     leave lots only when you must        left > 0 only once every venue with px <= limit
//                                          is taken in full
//   Venues at equal prices may share the lots in any way. Once the code is right the proof
//   needs no step: the work is designing the route.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · RouteBuy3
  1. Rank the venues by price: three index variables p, q, r, starting as 0, 1, 2, then three
     compare-swaps on them keyed by v[_].px, as in W1 (px for dist). Afterwards v[p] has
     the lowest price and v[r] the highest, and p, q, r are still 0, 1, 2 in some order.  R1, R2, W1
  2. Sweep the venues best first, p, then q, then r, with rem, the lots still to buy
     (start qty). At each venue take 0 if its price is above limit, else the smaller of rem
     and its size; then subtract the take from rem before the next venue. A small helper
     function of the quote, limit and rem saves writing the take three times.                 R4, W2
  3. Write each venue's take at that venue's own index, not at its rank position: one
     sequence update per venue (they are distinct, step 1), on a sequence of three zeros.     R3, W2
  4. left is the final rem. No ensures needs a step: each if of step 1 splits the paths,
     and the verifier checks every price order of the three venues by itself.
  Checkpoints (try each on a copy with tools/check-file <copy>). Each wrong variant except
  the whole-size one below gives "a postcondition could not be proved on this return path";
  the related location is the ensures listed. Without the third compare of step 1: one
  error, on the no-trade-through ensures (forall i, j :: …). At v = [Quote(30, 1),
  Quote(20, 1), Quote(10, 1)], limit 30, qty 1 it buys at 20 while 10 is shown. Skipping
  step 1 (sweeping in index order 0, 1, 2): the same one error (v = [Quote(20, 1),
  Quote(10, 1), Quote(30, 1)], limit 30, qty 1 buys at 20). Without the limit test of step
  2: one error, on the ensures with v[i].px <= limit after a[i] > 0 (v = [Quote(10, 1),
  Quote(20, 1), Quote(30, 1)], limit 5, qty 1 buys at 10). Without one subtraction from rem:
  one error, on the sum ensures (without the first one, the same v with limit 30, qty 1 buys
  1 lot at 10 and 1 more at 20). Taking a venue's whole size without the smaller of rem and
  size (qty 1 at a venue showing 5): rem can go negative. With a helper function, three errors
  "result of operation might violate subset type constraint for 'nat'", one at each
  rem := rem - …; with the takes written inline, one error "value does not satisfy the
  subset constraints of 'nat'" at left := rem. Writing a := [tp, tq, tr] (the takes by rank,
  not by venue): three errors, on the size, limit and no-trade-through ensures
  (v = [Quote(20, 1), Quote(10, 5), Quote(30, 1)], limit 30, qty 5 puts 5 lots at venue 0,
  which shows 1). A sequential swap makes two of p, q, r the same venue, so one venue is
  never visited. p := q; q := p; in the first or third compare: three errors, on the sum,
  no-trade-through and left > 0 ensures. In the first compare, v = [Quote(20, 1),
  Quote(10, 1), Quote(30, 1)], limit 30, qty 2 routes only 1 lot; that input never takes the
  third swap, so for the third compare use v = [Quote(20, 1), Quote(30, 1), Quote(10, 1)],
  limit 30, qty 2: venue 0 is never visited and only 1 lot is routed. q := r; r := q; in the
  second compare: two errors, on the sum and left > 0 ensures; the venue never visited is
  the highest-priced one, so nothing trades through it (v = [Quote(10, 1), Quote(30, 1),
  Quote(20, 1)], limit 30, qty 3 routes only 2 lots).
*/

// BEGIN SPEC
datatype Quote = Quote(px: int, size: nat)

method RouteBuy3(v: seq<Quote>, limit: int, qty: nat) returns (a: seq<nat>, left: nat)
  requires |v| == 3
  ensures |a| == 3
  ensures a[0] + a[1] + a[2] + left == qty
  ensures forall i :: 0 <= i < 3 ==> a[i] <= v[i].size
  ensures forall i :: 0 <= i < 3 && a[i] > 0 ==> v[i].px <= limit
  ensures forall i, j :: 0 <= i < 3 && 0 <= j < 3 && a[j] > 0 && v[i].px < v[j].px ==> a[i] == v[i].size
  ensures left > 0 ==> forall i :: 0 <= i < 3 && v[i].px <= limit ==> a[i] == v[i].size
// END SPEC
{
  var p, q, r := 0, 1, 2;
  if v[q].px < v[p].px { p, q := q, p; }
  if v[r].px < v[q].px { q, r := r, q; }
  if v[q].px < v[p].px { p, q := q, p; }
  var rem := qty;
  var tp := Take(v[p], limit, rem);
  rem := rem - tp;
  var tq := Take(v[q], limit, rem);
  rem := rem - tq;
  var tr := Take(v[r], limit, rem);
  rem := rem - tr;
  a := [0, 0, 0][p := tp][q := tq][r := tr];
  left := rem;
}

// The lots one venue gives: none above the limit, else as many as it shows, at most rem.
// WHY: the smaller of rem and the size keeps rem - take a nat.
function Take(x: Quote, limit: int, rem: nat): nat {
  if x.px > limit then 0 else if rem < x.size then rem else x.size
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two jobs, in order: rank the three venues by price (W1), then fill the order best venue
    first (W2, with a third venue and the limit). Lots go to a venue only once every cheaper
    venue is full: that is the no-trade-through rule.
H2. Rank with three compare-swaps on index variables (R1, R2, W1). Then one take per venue in
    rank order: 0 above the limit, else the smaller of rem and the size, and subtract it from rem
    (R4). Build a from [0, 0, 0] with one update per venue index (R3).
H3. Rank: W1's three compare-swaps word for word, with v[_].px for s[_].dist.
    The take at a venue:  function Take(x: Quote, limit: int, rem: nat): nat {
                            if x.px > limit then 0 else if rem < x.size then rem else x.size }
    called as Take(v[p], limit, rem), then v[q], then v[r], each after the earlier subtraction.
    The result:  a := [0, 0, 0][p := tp][q := tq][r := tr];  left := rem;
*/
