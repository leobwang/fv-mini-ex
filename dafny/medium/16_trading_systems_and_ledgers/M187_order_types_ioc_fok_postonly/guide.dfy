/* Guide for M187 (Market, IOC, FOK and post-only).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M187_order_types_ioc_fok_postonly/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M187` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a box-office queue, a till).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` and `while` loops with invariants,
datatypes and field access `t.seats`, sequences and slices `s[..k]`, lemmas and lemma calls).
*/
module M187Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A box-office queue: each Ticket request asks for `seats` seats in row `row` (smaller is
  // nearer the stage) and may be a `vip` request. Seats(s) is the total number of seats asked
  // for in s, and VipSeats(s) counts only the VIP requests (a FILTERED sum). Both peel off the
  // FIRST element (head-first): Seats(s) is s[0].seats + Seats(s[1..]). Both are ghost: specs,
  // invariants and asserts may use them, code may not. ByRow(s): the queue is ordered by row,
  // nearest first (the all-pairs form). SomeNear(s, r): some request is for row r or nearer.
  // Pay is how a customer pays at the till (W2).
  datatype Ticket = Ticket(row: int, seats: nat, vip: bool)

  ghost function Seats(s: seq<Ticket>): nat {
    if |s| == 0 then 0 else s[0].seats + Seats(s[1..])
  }

  ghost function VipSeats(s: seq<Ticket>): nat {
    if |s| == 0 then 0 else (if s[0].vip then s[0].seats else 0) + VipSeats(s[1..])
  }

  predicate ByRow(s: seq<Ticket>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i].row <= s[j].row
  }

  predicate SomeNear(s: seq<Ticket>, r: int) {
    exists k :: 0 <= k < |s| && s[k].row <= r
  }

  datatype Pay = Cash | Card | Voucher

  // ==== Part R ===============================================================================

  // R1 · a snoc lemma (snoc: add one element at the BACK, s + [x]) for a head-first function,
  // `Seats(s + [x]) == Seats(s) + x.seats`, is a
  // GOAL the verifier cannot reach by unfolding alone: Seats(s + [x]) unfolds at the FRONT,
  // into s[0].seats + Seats((s + [x])[1..]), and the new element x is at the BACK. Prove it by
  // induction on s. Two steps: `(s + [x])[1..]` is `s[1..] + [x]` (extensionality: the verifier
  // compares the two sequences element by element), and the recursive call gives the lemma for
  // the shorter s[1..] (the induction hypothesis). {:induction false} turns off Dafny's
  // automatic induction, so the second step is visible; without the attribute Dafny adds that
  // call by itself and only the first step is needed.
  lemma {:induction false} R1_snoc(s: seq<Ticket>, x: Ticket)
    ensures Seats(s + [x]) == Seats(s) + x.seats
  {
    if |s| > 0 {
      // ? assert Seats(s + [x]) == s[0].seats + Seats((s + [x])[1..]);
      // ? assert Seats(s + [x]) == s[0].seats + Seats(s[1..] + [x]);
      assert (s + [x])[1..] == s[1..] + [x];   // ◀ R1
      R1_snoc(s[1..], x);                       // ◀ R1
    }
  }

  // R2 · calling a lemma changes the CONTEXT: afterwards its ensures hold at the arguments you
  // gave. A loop over prefixes needs Seats(s[..i + 1]) from Seats(s[..i]); R1 at s[..i] and s[i]
  // gives Seats(s[..i] + [s[i]]), which is different text. The assert makes the two sequences
  // equal (extensionality), so the lemma's fact is about s[..i + 1].
  lemma R2_prefix(s: seq<Ticket>, i: nat)
    requires i < |s|
    ensures Seats(s[..i + 1]) == Seats(s[..i]) + s[i].seats
  {
    assert s[..i + 1] == s[..i] + [s[i]];      // ◀ R2
    R1_snoc(s[..i], s[i]);                      // ◀ R2
  }

  // R3 · `for i := 0 to |s|` with `invariant t == Seats(s[..i])` changes the GOAL LIST: the
  // invariant at i = 0 (Seats(s[..0]) is Seats([]) = 0), kept by one pass (here by R2), and,
  // after the loop, the invariant at i = |s|. That says t == Seats(s[..|s|]), and the verifier
  // does not see that s[..|s|] is s: one more extensionality assert.
  // The PREFIX shape grows s[..i] at the back, against the head-first recursion, hence R1 + R2.
  // The SUFFIX shape (R3_rest) says what is left: t + Seats(s[i..]) == Seats(s). Seats(s[i..])
  // unfolds at its front, s[i], exactly the element the body adds, so no lemma and no assert.
  method R3_total(s: seq<Ticket>) returns (t: nat)
    ensures t == Seats(s)
  {
    t := 0;
    for i := 0 to |s|
      invariant t == Seats(s[..i])              // ◀ R3
    {
      // ? assert Seats(s[..i + 1]) == Seats(s[..i]) + s[i].seats;
      R2_prefix(s, i);
      t := t + s[i].seats;
    }
    // ? assert t == Seats(s[..|s|]);
    // ? assert t == Seats(s);
    assert s[..|s|] == s;                       // ◀ R3
  }

  method R3_rest(s: seq<Ticket>) returns (t: nat)
    ensures t == Seats(s)
  {
    t := 0;
    for i := 0 to |s|
      invariant t + Seats(s[i..]) == Seats(s)   // ◀ R3
    {
      // ? assert Seats(s[i..]) == s[i].seats + Seats(s[i + 1..]);
      t := t + s[i].seats;
    }
  }

  // R4 · a `match p` statement changes the CONTEXT of each case: inside `case Card =>` the
  // verifier knows p == Card. An ensures `p == Card ==> (…)` is then proved from that case's
  // assignments, and in every other case it holds because its left side is false. A value set
  // BEFORE the match (here ok := true) is the default every case starts from; a case that
  // needs another value overrides it.
  method R4_fee(p: Pay, price: nat) returns (fee: nat, ok: bool)
    ensures p == Cash ==> (fee == 0 && ok)
    ensures p == Card ==> (fee == 1 && ok)
    ensures p == Voucher ==> (fee == 0 && ok == (price <= 20))
  {
    ok := true;
    match p
    case Cash => fee := 0;
    case Card =>
      // ? assert p == Card;
      fee := 1;
    case Voucher =>
      fee := 0;
      ok := price <= 20;                        // ◀ R4
  }

  // R5 · all-pairs order plus the front element changes the CONTEXT: with ByRow(s), a fact about
  // s[0] extends to every s[k], one pair (s[0], s[k]) at a time. So "the nearest request is past
  // row r" gives "no request is for row r or nearer", the negation of an `exists`, with no step:
  // the verifier names a witness k for the exists, and ByRow at the pair (0, k) refutes it.
  lemma R5_front(s: seq<Ticket>, r: int)
    requires ByRow(s)                           // ◀ R5
    requires |s| > 0 && s[0].row > r
    ensures !SomeNear(s, r)
  {
    // ? assert forall k :: 0 <= k < |s| ==> s[k].row >= s[0].row;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 with two running totals in one loop: every seat, and the VIP seats only.
  // One snoc lemma can carry both facts. Here it has no {:induction false}, so Dafny's
  // automatic induction supplies the recursive call and only the extensionality step is left.
  // In the loop body, the lemma call and the prefix assert work together, in either order.
  lemma W1_snoc(s: seq<Ticket>, x: Ticket)
    ensures Seats(s + [x]) == Seats(s) + x.seats
    ensures VipSeats(s + [x]) == VipSeats(s) + (if x.vip then x.seats else 0)
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];    // ◀ W1
    }
  }

  method W1_both(s: seq<Ticket>) returns (all: nat, vip: nat)
    ensures all == Seats(s) && vip == VipSeats(s)
  {
    all, vip := 0, 0;
    for i := 0 to |s|
      invariant all == Seats(s[..i])
      invariant vip == VipSeats(s[..i])         // ◀ W1
    {
      W1_snoc(s[..i], s[i]);                    // ◀ W1
      assert s[..i + 1] == s[..i] + [s[i]];     // ◀ W1
      all := all + s[i].seats;
      if s[i].vip { vip := vip + s[i].seats; }
    }
    assert s[..|s|] == s;
  }

  // W2 · R4 with nat outputs: a till. Cash pays what the wallet allows and owes the rest; Card
  // pays all; a Voucher is refused when the price is over the wallet, and then pays nothing.
  // refused is false by default (set before the match) and only the Voucher case changes it.
  // `price - paid` is a nat only because paid <= price is known; `price - wallet` is not.
  method W2_pay(p: Pay, price: nat, wallet: nat) returns (paid: nat, owed: nat, refused: bool)
    ensures p != Voucher ==> !refused
    ensures p == Cash ==> (paid == (if price <= wallet then price else wallet) && owed == price - paid)
    ensures p == Card ==> (paid == price && owed == 0)
    ensures p == Voucher ==> (refused <==> price > wallet)
    ensures p == Voucher ==> (paid == (if refused then 0 else price) && owed == 0)
  {
    refused := false;
    match p
    case Cash =>
      paid := if price <= wallet then price else wallet;
      // ? owed := price - wallet;
      owed := price - paid;
    case Card => paid, owed := price, 0;
    case Voucher =>
      refused := price > wallet;                // ◀ W2
      paid, owed := if refused then 0 else price, 0;
  }
}
