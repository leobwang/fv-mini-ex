// E123 | Pre-trade risk check | 2-3 min | predicate, datatype, const, chained comparison, let expression, test lemma, pre-trade risk, trading systems
// GOAL
//   An exchange checks every incoming order before it may trade. Prices are int (price units on
//   an integer scale; no reals, and a price may be negative), sizes are nat lots, and a position
//   is an int number of lots: long if > 0, short if < 0. Order(side, px, qty) asks to Buy or Sell
//   qty lots at limit price px. Write Accept(o, ref, pos), where ref is the reference price (the
//   last trade) and pos the account's position now. It holds iff all four rules hold:
//     size    0 < qty <= MAXQTY        (an empty order, or a "fat finger" one, is rejected)
//     grid    px is a multiple of the tick size TICK
//     collar  px is at most COLLAR away from ref, either way, the bounds included
//     limit   the position after a FULL fill, pos + qty for Buy and pos - qty for Sell, lies
//             in -LIMIT .. LIMIT
//   One test lemma per rule, with cases at and just past each boundary, PartialFillSafe
//   (checking the full fill also covers every partial fill) and RejectedIff (any order is
//   rejected exactly when it breaks a rule) check your definition. Their bodies are empty and
//   frozen: nothing to write there.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate below has a SKELETON: the order in which those entries are used.

/* SKELETON · Accept
  1. The body is one boolean expression: the four rules, one per line, each line starting
     with && (as in E004).                                                                 R4
  2. size and collar are range rules: write each as ONE chained comparison lo <= x <= hi.
     The size range starts with 0 < (an empty order is rejected).                         R2
  3. grid is the remainder rule of E004: "TICK divides px".                           E004 R3
  4. limit: before the rules, name the position after a full fill with a let,
     var post := …; choosing pos + qty or pos - qty with an if-then-else on o.side. The
     rule is then a range on post.                                                     R1, R3
  5. Nothing to write in the lemmas. Each test lemma verifies exactly when its rule is
     right at and just past its boundaries; PartialFillSafe verifies by itself once the
     limit rule checks the full fill, and RejectedIff once all four rules are right.      R4, W1
  Checkpoints. The stub true: "a postcondition could not be proved on this return path" in
  SizeRule, GridRule, CollarRule and LimitRule (each at its first rejected case), twice
  in PartialFillSafe and once in RejectedIff, which fails for each wrong rule below too. Without
  the grid line: the same error in GridRule, at px 1003. pos + qty for both sides: in LimitRule, at
  the Sell that reduces a long position, and in PartialFillSafe. < MAXQTY for <= MAXQTY: in SizeRule
  and in LimitRule, at their accepted 100-lot orders. A range on pos instead of post: in LimitRule
  (a Buy of 51 at position 150) and twice in PartialFillSafe. The if-then-else written inside the
  chain without parentheses: rejected before verification, "the two branches of an if-then-else
  expression must have the same type (got int and bool)".
*/

// BEGIN SPEC
const TICK := 5
const MAXQTY := 100
const COLLAR := 50
const LIMIT := 200

datatype Side = Buy | Sell
datatype Order = Order(side: Side, px: int, qty: nat)

predicate Accept(o: Order, ref: int, pos: int)
// END SPEC
{
  var post := if o.side == Buy then pos + o.qty else pos - o.qty;
  && 0 < o.qty <= MAXQTY
  && o.px % TICK == 0
  && ref - COLLAR <= o.px <= ref + COLLAR
  && -LIMIT <= post <= LIMIT
}

// BEGIN SPEC
lemma SizeRule()
  ensures Accept(Order(Buy, 1000, 1), 1000, 0) && Accept(Order(Sell, 1000, 100), 1000, 0)
  ensures !Accept(Order(Buy, 1000, 0), 1000, 0)
  ensures !Accept(Order(Sell, 1000, 101), 1000, 0)
{}

lemma GridRule()
  ensures Accept(Order(Buy, 1005, 10), 1000, 0) && Accept(Order(Sell, -15, 10), -10, 0)
  ensures !Accept(Order(Buy, 1003, 10), 1000, 0)
  ensures !Accept(Order(Sell, -13, 10), -10, 0)
{}

lemma CollarRule()
  ensures Accept(Order(Buy, 1050, 10), 1000, 0) && Accept(Order(Sell, 950, 10), 1000, 0)
  ensures !Accept(Order(Buy, 1055, 10), 1000, 0)
  ensures !Accept(Order(Sell, 945, 10), 1000, 0)
{}

lemma LimitRule()
  ensures Accept(Order(Buy, 1000, 50), 1000, 150) && Accept(Order(Sell, 1000, 50), 1000, -150)
  ensures Accept(Order(Sell, 1000, 100), 1000, 180) && Accept(Order(Buy, 1000, 100), 1000, -180)
  ensures !Accept(Order(Buy, 1000, 51), 1000, 150)
  ensures !Accept(Order(Sell, 1000, 51), 1000, -150)
{}

lemma PartialFillSafe(o: Order, ref: int, pos: int, f: nat)
  requires -LIMIT <= pos <= LIMIT && Accept(o, ref, pos) && f <= o.qty
  ensures -LIMIT <= (if o.side == Buy then pos + f else pos - f) <= LIMIT
{}

lemma RejectedIff(o: Order, ref: int, pos: int)
  ensures !Accept(o, ref, pos) <==>
    || o.qty == 0 || o.qty > MAXQTY
    || o.px % TICK != 0
    || o.px - ref > COLLAR || ref - o.px > COLLAR
    || (o.side == Buy && (pos + o.qty > LIMIT || pos + o.qty < -LIMIT))
    || (o.side == Sell && (pos - o.qty > LIMIT || pos - o.qty < -LIMIT))
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Four rules, four lines joined by && (R4). Which two are ranges (R2), and which one needs to
    know the side of the order first (R1, R3)?
H2. Name the post-fill position before the rules: a let whose value is an if-then-else on
    o.side (R3). Then size, collar and limit are each one chained comparison (R2), and the grid
    is a remainder test.
H3. var post := if o.side == Buy then pos + o.qty else pos - o.qty;
    && 0 < o.qty <= MAXQTY  && o.px % TICK == 0  && …   (collar around ref, then post in range)
*/
