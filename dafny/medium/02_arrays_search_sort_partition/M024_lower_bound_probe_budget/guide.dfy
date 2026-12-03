/* Guide for M024 (Lower bound within a probe budget).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M024_lower_bound_probe_budget/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M024` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no array, no search, no Pow2).
Assumed: Dafny basics (methods, `requires`/`ensures`, loops with invariants, classes), modules
with export sets (E069) and binary search (M023).
*/
module M024Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Meter is a library module with a class Tally: a meter that answers yes/no questions and
  // counts them. The field `asked` is not exported, so other modules cannot read or reset it.
  // They see Count() (a ghost function: usable in specs and asserts only) and Ask() through
  // their contracts: Ask needs Valid() and adds 1 to Count(). Which answer Ask gives is hidden.
  module Meter {
    export provides Tally.Repr, Tally.Valid, Tally.Count, Tally.Ask
           reveals Tally

    class Tally {
      var asked: nat
      ghost const Repr: set<object>

      ghost predicate Valid()
        reads this, Repr
      { this in Repr }

      ghost function Count(): nat
        reads this
      { asked }

      constructor ()
        ensures Valid() && Count() == 0
      {
        asked, Repr := 0, {this};
      }

      method Ask() returns (yes: bool)
        requires Valid()
        modifies this
        ensures Valid() && Count() == old(Count()) + 1
      {
        asked := asked + 1;
        yes := asked % 3 == 0;
      }
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `export provides C.m reveals C` on a class changes the CONTEXT of every importing module:
  // it knows the class, its constructor, and each provided member's signature and contract; no
  // fields and no bodies. Ask's ensures is known after a call; the bodies of Valid and Count are
  // not, so the client cannot prove t.Valid() itself: it must get it from a contract, here its
  // own requires (or the constructor's ensures, for a fresh Tally).
  module R1_client {
    import opened Meter

    method R1_provides(t: Tally) returns (yes: bool)
      requires t.Valid()                                  // ◀ R1
      modifies t
      ensures t.Count() == old(t.Count()) + 1
    {
      // ? assert t in t.Repr;
      yes := t.Ask();
      // ? assert t.Valid() && t.Count() > old(t.Count());
    }
  }

  // R2 · a loop that calls a method with `modifies t` changes the GOAL LIST: the loop may change
  // t, so at the start of each pass the verifier knows about t only what the invariants say.
  // `invariant t.Valid()` is what lets every pass call t.Ask() (its requires), and what the
  // method's ensures gets back after the loop.
  module R2_client {
    import opened Meter

    method R2_loop(t: Tally, n: nat)
      requires t.Valid()
      modifies t
      ensures t.Valid()
    {
      for i := 0 to n
        invariant t.Valid()                               // ◀ R2
      {
        var yes := t.Ask();
      }
    }
  }

  // R3 · `old(e)` in a loop invariant changes the GOAL LIST: old(e) is e's value when the METHOD
  // started, in every pass. So `t.Count() == old(t.Count()) + i` ties the meter to the pass
  // number. An invariant that passes the difference to a function on nats (in W1: Pow3(k) = 3^k,
  // as Pow3(t.Count() - old(t.Count()))) needs it to be a nat: an invariant
  // `t.Count() >= old(t.Count())` must come BEFORE it.
  module R3_client {
    import opened Meter

    method R3_old(t: Tally, n: nat)
      requires t.Valid()
      modifies t
      ensures t.Count() == old(t.Count()) + n
    {
      for i := 0 to n
        invariant t.Valid()
        invariant t.Count() == old(t.Count()) + i         // ◀ R3
      {
        var yes := t.Ask();
        // ? assert t.Count() == old(t.Count()) + i + 1;
      }
    }
  }

  // R4 · a ghost snapshot `ghost var c := e;` changes the CONTEXT: c keeps e's value at THIS
  // point (old(e) always means the start of the method). It costs nothing at run time, and code
  // cannot read it. Use it to state "since the snapshot" facts, or to pass "before" values to a
  // lemma after the state has changed.
  module R4_client {
    import opened Meter

    method R4_snapshot(t: Tally)
      requires t.Valid()
      modifies t
    {
      var first := t.Ask();
      ghost var c := t.Count();
      var second := t.Ask();
      // ? assert t.Count() == c + 1;
      // ? assert c == old(t.Count()) + 1;
      // ? assert t.Count() == old(t.Count()) + 1;
    }
  }

  // R5 · a helper lemma for a nonlinear step changes the CONTEXT where it is called: its ensures
  // becomes known. Facts with products of unknowns (w * Pow3(s)) are hard for the verifier; in a
  // big method, among loop invariants and quantifiers, it can run out of resources on them. Inside
  // a lemma that states only the arithmetic, the same facts are proved alone, often with an empty
  // body. Lay the lemma out as "old values + the step's effect ==> new values". (Module Thirds
  // only lets W1 import the lemma.)
  module Thirds {
    // Pow3(k) = 3^k.
    function Pow3(k: nat): nat { if k == 0 then 1 else 3 * Pow3(k - 1) }

    lemma R5_third(w: int, w2: int, s: nat, n: int)
      requires 1 <= w && 0 <= w2 && 3 * w2 <= w && w * Pow3(s) <= n
      ensures w2 * Pow3(s + 1) <= n && Pow3(s + 1) <= 3 * n + 1
    {
      // ? assert Pow3(s + 1) == 3 * Pow3(s);
      // ? assert w2 * Pow3(s + 1) <= w * Pow3(s);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1–R5: narrow a window [lo, hi) of width n by thirds. Each pass asks the meter once and
  // keeps the lower or the upper third, so the meter is asked at most about log3(n) + 1 times:
  // Pow3(asks) <= 3n + 1. The invariant "width * Pow3(asks) <= n" says the window shrinks as fast
  // as the asks grow; the lemma call carries it, and the final bound, across one pass.
  module W1_client {
    import opened Meter
    import opened Thirds

    method W1_thirds(t: Tally, n: nat) returns (lo: int)
      requires t.Valid()
      modifies t
      ensures 0 <= lo <= n
      ensures t.Count() >= old(t.Count())
      ensures Pow3(t.Count() - old(t.Count())) <= 3 * n + 1
    {
      lo := 0;
      var hi := n;
      while lo < hi
        invariant t.Valid()
        invariant 0 <= lo <= hi <= n
        invariant t.Count() >= old(t.Count())
        invariant (hi - lo) * Pow3(t.Count() - old(t.Count())) <= n    // ◀ W1
        invariant Pow3(t.Count() - old(t.Count())) <= 3 * n + 1        // ◀ W1
      {
        ghost var w, s := hi - lo, t.Count() - old(t.Count());
        var lower := t.Ask();
        if lower { hi := lo + (hi - lo) / 3; } else { lo := hi - (hi - lo) / 3; }
        R5_third(w, hi - lo, s, n);                                    // ◀ W1
      }
    }
  }
}
