/* Guide for M047 (Grow-and-shrink vector: amortized copy cost).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M047_vector_amortized_resize/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M047` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no vector, no Push or Pop, no
doubling).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, arrays, sequences) and M044's dynamic-frames shape (a ghost footprint `Repr`, an
invariant that reads `this, Repr`, growing `Repr` by a fresh array, ghost updates).
*/
module M047Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // R1 and W1 use a BOX: one slot `cell` (an array of length 1), a ghost copy `Val` of what it
  // holds, and a ghost footprint Repr with an invariant Inv() that reads only `this, Repr`. A
  // ghost counter `cost` charges for moving the slot into a new array. R2 uses a plain box of
  // integer fields. Every entry has its own copy of its class, so its errors stay local.

  // ==== Part R ===============================================================================

  // R1 · an accounting ensures on the array's identity,
  //   `ensures cell != old(cell) ==> cost == old(cost) + 1` and
  //   `ensures cell == old(cell) ==> cost == old(cost)`,
  // changes the GOAL LIST: every path through the method gets the goal that matches it. A path
  // that points cell at a new array (from `new`, so different from every old one) must raise cost
  // by exactly the price; a path that keeps the array must leave cost alone. The ghost counter is
  // never updated for you, and it cannot be skipped: moving without paying fails the first
  // clause, paying without moving fails the second.
  class R1_Box {
    var cell: array<int>
    ghost var Val: int
    ghost var cost: nat
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && cell in Repr && cell.Length == 1 && Val == cell[0]
    }

    method Move(b: bool)
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val)
      ensures cell != old(cell) ==> cost == old(cost) + 1
      ensures cell == old(cell) ==> cost == old(cost)
    {
      if b {
        var v := cell[0];
        var c := new int[1](_ => v);
        // ? assert c != old(cell);
        cell := c;
        Repr := Repr + {c};
        cost := cost + 1;                  // ◀ R1
      }
      // ? cost := cost + 1;
    }
  }

  // R2 · strengthening an invariant with a potential changes the GOAL: the verifier checks a
  // method from ANY state that satisfies the invariant, reachable or not. A bound that is true in
  // every reachable state (here w <= n: work done is at most the number of calls) can still fail
  // that check, because some unreachable state (w == n with a flush due) breaks it. Adding a
  // potential p (work owed but not yet done) to the bound, w + p <= n, rules those states out and
  // makes the invariant inductive (kept by every call). The original bound follows from it.
  class R2_Box {
    var w: nat   // work done so far
    var n: nat   // calls so far
    var p: nat   // calls since the last flush; every third call flushes and costs 3

    ghost predicate Inv()
      reads this
    {
      w + p <= n &&                        // ◀ R2
      p < 3 && w <= n
    }

    method Tick()
      requires Inv()
      modifies this
      ensures Inv() && n == old(n) + 1
    {
      if p == 2 {
        // ? assert w + 3 <= n + 1;
        w := w + 3;
        p := 0;
      } else {
        p := p + 1;
      }
      n := n + 1;
    }
  }

  // R3 · `c / 2` (division by a literal) changes the CONTEXT: the verifier knows by itself that
  // 2 * (c / 2) <= c <= 2 * (c / 2) + 1 for c >= 0 (it rounds down), with no step. It does not
  // know c / 2 > 0 unless c >= 2: halving 1 gives 0.
  method R3_half(c: int) returns (h: int)
    requires c >= 2                        // ◀ R3
    ensures h > 0
  {
    h := c / 2;
    // ? assert 2 * h <= c <= 2 * h + 1;
    // ? assert 2 * h == c;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a batching box. Add() bumps the logical total Val by 1 but keeps the bump
  // pending (p); every third Add flushes: it writes the new total into a FRESH one-slot array,
  // which costs 3. Public bound: cost <= n (n counts the calls).
  //   the payment in the flush branch (R1);
  //   cost <= n alone is not kept by a flush, so Inv carries the potential p (R2).
  class W1_Box {
    var cell: array<int>
    var p: nat
    ghost var Val: int
    ghost var cost: nat
    ghost var n: nat
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && cell in Repr && cell.Length == 1 &&
      cost + p <= n &&                     // ◀ W1
      Val == cell[0] + p && p < 3
    }

    method Add()
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Val == old(Val) + 1 && n == old(n) + 1
      ensures cell != old(cell) ==> cost == old(cost) + 3
      ensures cell == old(cell) ==> cost == old(cost)
      ensures cost <= n
    {
      if p == 2 {
        var t := cell[0] + 3;
        var c := new int[1](_ => t);
        cell := c;
        Repr := Repr + {c};
        p := 0;
        cost := cost + 3;                  // ◀ W1
      } else {
        p := p + 1;
      }
      Val := Val + 1;
      n := n + 1;
    }
  }
}
