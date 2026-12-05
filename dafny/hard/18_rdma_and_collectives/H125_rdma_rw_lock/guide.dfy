/* Guide for H125 (Reader-writer lock from FETCH_ADD and CAS).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/18_rdma_and_collectives/H125_rdma_rw_lock/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H125` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a car park, not a lock word).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, `match`, datatype update
`d.(f := v)`, sequences and slices, `exists` and `forall`, `forall` statements).
*/
module H125Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(xs) adds up a sequence of naturals. Like the exercise's Count, it peels off the LAST
  // element.
  ghost function Total(xs: seq<nat>): nat
  {
    if |xs| == 0 then 0 else Total(xs[..|xs| - 1]) + xs[|xs| - 1]
  }

  // Tally(xs, p) counts the elements of xs for which p holds. p is a function-typed parameter:
  // any predicate on int, passed by name.
  ghost function Tally(xs: seq<int>, p: int -> bool): nat
  {
    if |xs| == 0 then 0 else Tally(xs[..|xs| - 1], p) + (if p(xs[|xs| - 1]) then 1 else 0)
  }

  ghost predicate IsEven(x: int) { x % 2 == 0 }

  // A car park. bays[i] is 0 (empty) or 1 (a car); board is the number shown at the gate.
  // A sweeper may start only when the board shows 0, and no car may arrive while it sweeps.
  datatype Park = Park(board: int, bays: seq<nat>, sweeping: bool)

  datatype Move = Arrive(i: nat) | Depart(i: nat) | Sweep | Done

  ghost predicate GInit(g: Park)
  {
    g.board == 0 && !g.sweeping && forall i :: 0 <= i < |g.bays| ==> g.bays[i] == 0
  }

  ghost predicate GNextStep(g: Park, g': Park, m: Move)
  {
    match m
    case Arrive(i) => i < |g.bays| && !g.sweeping && g.bays[i] == 0
                      && g' == g.(board := g.board + 1, bays := g.bays[i := 1])
    case Depart(i) => i < |g.bays| && g.bays[i] == 1
                      && g' == g.(board := g.board - 1, bays := g.bays[i := 0])
    case Sweep     => g.board == 0 && g' == g.(sweeping := true)
    case Done      => g.sweeping && g' == g.(sweeping := false)
  }

  ghost predicate GNext(g: Park, g': Park)
  {
    exists m :: GNextStep(g, g', m)
  }

  ghost predicate GIsTrace(t: seq<Park>)
  {
    0 < |t| && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // what the car park guarantees: the board is never negative, and the sweeper meets no car
  ghost predicate GSafe(g: Park)
  {
    g.board >= 0 && (g.sweeping ==> forall i :: 0 <= i < |g.bays| ==> g.bays[i] == 0)
  }

  // the inductive invariant of the car park (given here; in the exercise you write your own)
  ghost predicate GInv(g: Park)
  {
    && g.board == Total(g.bays)
    && (forall i :: 0 <= i < |g.bays| ==> g.bays[i] <= 1)
    && (g.sweeping ==> forall i :: 0 <= i < |g.bays| ==> g.bays[i] == 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus a recursive call on the prefix changes the CONTEXT. A lemma
  // about a last-element function proves the statement for xs from the statement for
  // xs[..|xs| - 1]: the recursive call is the induction hypothesis. With {:induction false}
  // Dafny assumes nothing for you, so the call is a real step. The call needs i < |xs| - 1
  // (the prefix must still contain index i): the case i == |xs| - 1 (the update hits the last
  // element) needs no call.
  lemma {:induction false} R1_TotalUpdate(xs: seq<nat>, i: int, v: nat)
    requires 0 <= i < |xs|
    ensures Total(xs[i := v]) == Total(xs) - xs[i] + v
  {
    if i < |xs| - 1 {
      // ? assert xs[i := v][..|xs| - 1] == xs[..|xs| - 1][i := v];
      R1_TotalUpdate(xs[..|xs| - 1], i, v);   // ◀ R1
    }
  }

  // R2 · an `<==>` with a `forall` on one side, by the same induction. The recursive call gives
  // the equivalence for the prefix; the last element finishes both directions. Afterwards a
  // caller can use it either way: "all zero" gives "Total is 0", and "Total is 0" gives "all
  // zero", each at any index.
  lemma {:induction false} R2_TotalZero(xs: seq<nat>)
    ensures Total(xs) == 0 <==> forall i :: 0 <= i < |xs| ==> xs[i] == 0
  {
    if |xs| > 0 {
      R2_TotalZero(xs[..|xs| - 1]);           // ◀ R2
    }
  }

  // R3 · a function-typed parameter. Tally(xs, IsEven) passes the predicate IsEven by name; inside
  // Tally, p(x) is IsEven(x), and the verifier unfolds IsEven's body there by itself. A different
  // predicate gives a different count of the same sequence.
  lemma R3_pass(x: int)
    requires x % 2 == 0
  {
    // ? assert Tally([x], IsEven) == 1;
    // ? assert Tally([x], IsEven) == Tally([x + 2], IsEven);
  }

  // R4 · multiplication by a literal is linear arithmetic, which the verifier decides by itself.
  // From 1000 * w + r < 1000 with w and r natural it knows w == 0 with no step (r is then
  // anything below 1000, so r == 0 is not known). From 1000 * w + r == 0 it knows both. (Keep the factor a literal or a const: a product of two variables is
  // nonlinear arithmetic, where the verifier is much less reliable.)
  lemma R4_literal(w: nat, r: nat)
    requires 1000 * w + r < 1000
  {
    // ? assert w == 0;
    // ? assert r == 0;
  }

  // R5 · `var m :| GNextStep(g, g', m);` changes the CONTEXT. GNext(g, g') only says SOME move
  // leads from g to g'. The such-that statement names one, and a `match m` then splits on it,
  // with each case's fields (here i) as names you can pass to a lemma; `case _ =>` covers every
  // constructor not listed. Without a name there is nothing to call the lemma at. (m is declared
  // first, as Sweep, only so the file still resolves with the step commented out; usually you
  // write `var m :| …;`.)
  lemma R5_name_move(g: Park, g': Park)
    requires g.board == Total(g.bays) && GNext(g, g')
    ensures g'.board == Total(g'.bays)
  {
    var m: Move := Sweep;
    m :| GNextStep(g, g', m);                 // ◀ R5
    match m {
      case Arrive(i) => R1_TotalUpdate(g.bays, i, 1);
      case Depart(i) => R1_TotalUpdate(g.bays, i, 0);
      case _ =>
        // ? assert g'.bays == g.bays;
    }
  }

  // R6 · induction over an index, by a recursive call at k - 1. To show a fact at every index
  // of a sequence whose neighbours are linked, prove it at k from the fact at k - 1 (the call)
  // and the link between k - 1 and k. {:induction false}: the call is a real step.
  lemma {:induction false} R6_index(t: seq<int>, k: int)
    requires 0 < |t| && t[0] >= 0
    requires forall j :: 0 <= j < |t| - 1 ==> t[j + 1] >= t[j]
    requires 0 <= k < |t|
    ensures t[k] >= 0
  {
    if k > 0 {
      R6_index(t, k - 1);                     // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + R1 + R2: one move keeps all of GInv. Name the move (R5). Only Arrive and Depart
  // change a bay: there, the update lemma at the actor's bay says how Total moves (R1). Sweep
  // starts only when the board is 0: the zero lemma turns that number into a fact about every
  // bay (R2), which the new sweeping clause needs.
  lemma W1_step(g: Park, g': Park)
    requires GInv(g) && GNext(g, g')
    ensures GInv(g')
  {
    var m :| GNextStep(g, g', m);
    match m {
      case Arrive(i) =>
        R1_TotalUpdate(g.bays, i, 1);         // ◀ W1
      case Depart(i) =>
        R1_TotalUpdate(g.bays, i, 0);         // ◀ W1
      case Sweep =>
        // ? assert forall i :: 0 <= i < |g.bays| ==> g.bays[i] == 0;
        R2_TotalZero(g.bays);                 // ◀ W1
      case Done =>
    }
  }

  // W2 · R6 + R2 + W1: GInv holds at every index of a trace. Index 0: the zero lemma in its other
  // direction (every bay empty, so Total is 0). Index k > 0: the call at k - 1, then W1 on the
  // pair (t[k - 1], t[k]).
  lemma {:induction false} W2_at(t: seq<Park>, k: int)
    requires GIsTrace(t) && 0 <= k < |t|
    ensures GInv(t[k])
  {
    if k == 0 {
      R2_TotalZero(t[0].bays);                // ◀ W2
    } else {
      W2_at(t, k - 1);                        // ◀ W2
      W1_step(t[k - 1], t[k]);                // ◀ W2
    }
  }

  // W3 · a forall statement over the trace: every state of a trace is safe. In the body, W2 at
  // k gives GInv(t[k]), and GSafe follows from it with no further step.
  lemma W3_trace_safe(t: seq<Park>)
    requires GIsTrace(t)
    ensures forall k :: 0 <= k < |t| ==> GSafe(t[k])
  {
    forall k | 0 <= k < |t|
      ensures GSafe(t[k])
    {
      W2_at(t, k);                            // ◀ W3
    }
  }
}
