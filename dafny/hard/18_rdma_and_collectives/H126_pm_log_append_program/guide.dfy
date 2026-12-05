/* Guide for H126 (Crash-atomic log append over RDMA).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/18_rdma_and_collectives/H126_pm_log_append_program/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H126` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a tally counter and a row of
lockers, not a memory or a log).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, sequences and slices), a
recursive lemma call as an induction hypothesis with {:induction false} (M209), and M214's
front-recursive fold with a mask.
*/
module H126Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A tally counter. Tally(st, cs) adds the clicks cs to the start value st. It peels off the
  // LAST click: Tally(st, cs) is Tally(st, cs without its last click) + that click. Prog(n) is a
  // fixed click program: n clicks of 2, then one click of 5.
  function Tally(st: int, cs: seq<int>): int
  {
    if |cs| == 0 then st else Tally(st, cs[..|cs| - 1]) + cs[|cs| - 1]
  }

  function Prog(n: nat): seq<int> { seq(n, _ => 2) + [5] }

  // A row of lockers (the item in each). Order(slot, item) puts item into locker slot. Put(row,
  // o, keep) carries out o if keep (and the locker exists). PutAll(row, os, c) carries out the
  // orders os oldest first, order i only if c[i]; it peels off the FIRST order and passes the
  // new row on. AllYes(n) is n trues. Fill(lo, items) orders items[i] into locker lo + i.
  datatype Order = Order(slot: nat, item: int)

  function Put(row: seq<int>, o: Order, keep: bool): seq<int>
  {
    if keep && o.slot < |row| then row[o.slot := o.item] else row
  }

  function PutAll(row: seq<int>, os: seq<Order>, c: seq<bool>): seq<int>
    requires |c| == |os|
    ensures |PutAll(row, os, c)| == |row|
    decreases |os|
  {
    if |os| == 0 then row else PutAll(Put(row, os[0], c[0]), os[1..], c[1..])
  }

  function AllYes(n: nat): seq<bool> { seq(n, i => true) }

  function Fill(lo: nat, items: seq<int>): seq<Order>
  {
    seq(|items|, i requires 0 <= i < |items| => Order(lo + i, items[i]))
  }

  // A Shelf has its row and a queue of orders not yet carried out. Blackout(s, c): the lights
  // go out, and exactly the queued orders that c marks had been carried out.
  datatype Shelf = Shelf(row: seq<int>, queue: seq<Order>)

  function Blackout(s: Shelf, c: seq<bool>): seq<int>
    requires |c| == |s.queue|
  {
    PutAll(s.row, s.queue, c)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert cs[..k + 1][..k] == cs[..k];` changes the CONTEXT. Tally(st, cs[..k + 1])
  // unfolds to Tally(st, cs[..k + 1][..k]) + the last click, and the verifier does not see by
  // itself that cs[..k + 1] without its last element is cs[..k]. The assert makes it compare the
  // two element by element; afterwards the unfolded term is about cs[..k].
  lemma R1_unfold(st: int, cs: seq<int>, k: nat)
    requires k < |cs|
    ensures Tally(st, cs[..k + 1]) == Tally(st, cs[..k]) + cs[k]
  {
    // ? assert |cs[..k + 1]| == k + 1;
    assert cs[..k + 1][..k] == cs[..k];   // ◀ R1
  }

  // R2 · induction on a PREFIX LENGTH k changes the CONTEXT. A fact about every prefix
  // Prog(n)[..k] of a fixed program is proved for k from the fact for k - 1: the recursive call
  // at k - 1 (the hypothesis; {:induction false} means no other), plus R1's lemma at k - 1 to
  // unfold the prefix of length k one click. The click at k - 1 is an element of the
  // comprehension, known by itself (the probe).
  lemma {:induction false} R2_prefix(n: nat, k: nat)
    requires k <= n
    ensures Tally(0, Prog(n)[..k]) == 2 * k
  {
    if k > 0 {
      // ? assert Prog(n)[k - 1] == 2;
      R2_prefix(n, k - 1);                // ◀ R2
      R1_unfold(0, Prog(n), k - 1);       // ◀ R2
    }
  }

  // R3 · a frame lemma by induction on a first-element fold changes the CONTEXT. Orders at
  // lockers lo and above never change lockers below lo, carried out or not. One order: known by
  // itself (the probe). The whole list: the recursive call at the row the FIRST order leaves
  // (PutAll passes that row on), with the shorter lists.
  lemma {:induction false} R3_frame(row: seq<int>, os: seq<Order>, c: seq<bool>, lo: nat)
    requires |c| == |os| && lo <= |row|
    requires forall i :: 0 <= i < |os| ==> lo <= os[i].slot
    ensures PutAll(row, os, c)[..lo] == row[..lo]
    decreases |os|
  {
    if |os| > 0 {
      // ? assert Put(row, os[0], c[0])[..lo] == row[..lo];
      R3_frame(Put(row, os[0], c[0]), os[1..], c[1..], lo);   // ◀ R3
    }
  }

  // R4 · `assert Fill(lo, items)[1..] == Fill(lo + 1, items[1..]);` changes the CONTEXT. The
  // tail of a comprehension is not, to the verifier, the comprehension you would write for it,
  // so PutAll unfolded one level is about Fill(lo, items)[1..] and AllYes(|items|)[1..], not
  // about Fill(lo + 1, items[1..]) and AllYes(|items| - 1). One assert each (proved element by
  // element with no help) lets it rewrite them. The first element needs nothing (the probe).
  lemma R4_shift(row: seq<int>, lo: nat, items: seq<int>)
    requires |items| > 0
    ensures PutAll(row, Fill(lo, items), AllYes(|items|))
            == PutAll(Put(row, Order(lo, items[0]), true), Fill(lo + 1, items[1..]), AllYes(|items| - 1))
  {
    // ? assert Fill(lo, items)[0] == Order(lo, items[0]);
    assert Fill(lo, items)[1..] == Fill(lo + 1, items[1..]);   // ◀ R4
    assert AllYes(|items|)[1..] == AllYes(|items| - 1);        // ◀ R4
  }

  // R5 · `assert items[..m] == items;` with m == |items| changes the CONTEXT. A lemma that
  // speaks of Fill(lo, items[..m]) says nothing about Fill(lo, items) until the two arguments
  // are known equal. The equation itself is provable (the probe), but the verifier rewrites
  // inside Fill(..) only after you assert it.
  lemma R5_whole(row: seq<int>, lo: nat, items: seq<int>, m: nat)
    requires m == |items|
    ensures PutAll(row, Fill(lo, items[..m]), AllYes(m)) == PutAll(row, Fill(lo, items), AllYes(m))
  {
    // ? assert items[..m] == items;
    assert items[..m] == items;   // ◀ R5
  }

  // R6 · writing a one-element fold out on its literal list changes the CONTEXT. Here the fold
  // is reached through a record: Blackout(s, c) is PutAll(s.row, s.queue, c), and s.queue is
  // only known to equal [o]. The verifier does not evaluate the fold there, not even for one
  // order (the probes fail). The assert names PutAll(row, [o], c) and its one-level unfolding,
  // which ends at the empty lists; then both outcomes of c[0] are known.
  lemma R6_one(s: Shelf, row: seq<int>, o: Order, c: seq<bool>)
    requires s == Shelf(row, [o]) && |c| == 1 && o.slot < |row|
    ensures Blackout(s, c) == row || Blackout(s, c) == row[o.slot := o.item]
  {
    // ? assert Blackout(s, c) == Put(row, o, c[0]);
    // ? assert c == [true] || c == [false];
    assert PutAll(row, [o], c) == PutAll(Put(row, o, c[0]), [], []);   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R3's call shape: carrying out every order of Fill(lo, items) puts the items into
  //   lockers lo .. lo + |items| - 1 and leaves the rest alone. Induction on items: R4's two
  //   asserts for the tails, then the call at lo + 1 and items[1..], on the row with locker lo
  //   already filled (the row the first order leaves, as in R3).
  lemma {:induction false} W1_fill(row: seq<int>, lo: nat, items: seq<int>)
    requires lo + |items| <= |row|
    ensures PutAll(row, Fill(lo, items), AllYes(|items|)) == row[..lo] + items + row[lo + |items|..]
    decreases |items|
  {
    if |items| > 0 {
      assert Fill(lo, items)[1..] == Fill(lo + 1, items[1..]);   // ◀ W1
      assert AllYes(|items|)[1..] == AllYes(|items| - 1);        // ◀ W1
      // ? assert row[lo := items[0]][..lo] == row[..lo];
      W1_fill(row[lo := items[0]], lo + 1, items[1..]);          // ◀ W1
    }
  }

  // W2 · R1 + R2: the prefixes of Prog(n) in two phases, split on k. k <= n: R2's lemma at k.
  //   k == n + 1: R2's lemma at n for the first n clicks, then R1's lemma at n for the last one.
  //   Prog(n)[..n + 1] is the whole program, which the verifier knows (the probe).
  lemma W2_phases(n: nat, k: nat)
    requires k <= n + 1
    ensures Tally(0, Prog(n)[..k]) == (if k <= n then 2 * k else 2 * n + 5)
  {
    if k <= n {
      R2_prefix(n, k);                // ◀ W2
    } else {
      // ? assert Prog(n)[..k] == Prog(n);
      R2_prefix(n, n);                // ◀ W2
      R1_unfold(0, Prog(n), n);       // ◀ W2
    }
  }
}
