/* Guide for H137 (Round-robin with time quanta: wait bound in ticks).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/20_processes_and_scheduling/H137_round_robin_quantum_wait_bound/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H137` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a gym's locker desk, not a
run queue).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, datatype update `d.(f := v)`,
sequences and slices, maps, sets, `exists` and `forall`, `if`).
*/
module H137Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A gym has three lockers, numbered 0, 1 and 2. A key list ks: seq<int> holds the numbers of
  // the lockers whose keys are out, oldest first. Lockers(ks): every entry is a locker number.
  // Distinct(ks): no locker appears twice.
  ghost predicate Lockers(ks: seq<int>) { forall i :: 0 <= i < |ks| ==> 0 <= ks[i] < 3 }
  ghost predicate Distinct(ks: seq<int>) { forall i, j :: 0 <= i < j < |ks| ==> ks[i] != ks[j] }

  // The desk as a state machine on ks: Lend(x) hands out the key of a free locker x, Back takes
  // the oldest key back. DeskRun(t) is a run: it starts with no key out and every two
  // neighbours are one DeskNext step apart. KInv is what the desk keeps.
  ghost predicate Lend(ks: seq<int>, ks': seq<int>, x: int) { 0 <= x < 3 && x !in ks && ks' == ks + [x] }
  ghost predicate Back(ks: seq<int>, ks': seq<int>) { |ks| > 0 && ks' == ks[1..] }
  ghost predicate DeskNext(ks: seq<int>, ks': seq<int>) { Back(ks, ks') || exists x :: Lend(ks, ks', x) }
  ghost predicate DeskRun(t: seq<seq<int>>)
  {
    |t| > 0 && t[0] == [] && forall j :: 0 <= j < |t| - 1 ==> DeskNext(t[j], t[j + 1])
  }
  ghost predicate KInv(ks: seq<int>) { Lockers(ks) && Distinct(ks) && |ks| <= 3 }

  // A deli counter. line holds the ticket numbers of the waiting customers, front first; served
  // counts the customers served so far; next is the number the dispenser prints next. Take: a
  // customer takes ticket next and joins the end. Serve: the front customer is served.
  datatype Deli = Deli(line: seq<int>, served: nat, next: int)
  ghost predicate Take(d: Deli, d': Deli) { d' == d.(line := d.line + [d.next], next := d.next + 1) }
  ghost predicate Serve(d: Deli, d': Deli) { |d.line| > 0 && d' == d.(line := d.line[1..], served := d.served + 1) }
  ghost predicate DNext(d: Deli, d': Deli) { Take(d, d') || Serve(d, d') }
  ghost predicate DRun(t: seq<Deli>)
  {
    |t| > 0 && t[0] == Deli([], 0, 0) && forall j :: 0 <= j < |t| - 1 ==> DNext(t[j], t[j + 1])
  }
  // the deli's invariant: the customer at place i holds ticket served + i, and next follows
  // the last ticket in the line
  ghost predicate DInv(d: Deli)
  {
    (forall i :: 0 <= i < |d.line| ==> d.line[i] == d.served + i) && d.next == d.served + |d.line|
  }

  // ==== Part R ===============================================================================

  // R1 · `assert ks[0] != ks[1] && …;` at concrete indices changes the CONTEXT. Lockers(ks) and
  // Distinct(ks) are foralls over indices, and the verifier instantiates a forall only at terms
  // it already has. The assert's job is to bring the terms ks[0], ks[1] and ks[2] into play: at
  // them, Lockers gives three values in 0 .. 2 and Distinct makes them pairwise different, and
  // the verifier then does the case analysis on 0 .. 2 by itself. What the assert says matters
  // little (two of the differences, or even `0 <= ks[0] + ks[1] + ks[2]`, work as well); what
  // matters is that it names all three entries. The probe names only ks[0] and ks[1]: it is
  // known, but in place of the step it leaves the ensures unproved.
  lemma R1_taken(ks: seq<int>, v: int)
    requires Lockers(ks) && Distinct(ks) && |ks| == 3 && 0 <= v < 3
    ensures v in ks
  {
    // ? assert ks[0] != ks[1];
    assert ks[0] != ks[1] && ks[0] != ks[2] && ks[1] != ks[2];   // ◀ R1
  }

  // R2 · dropping the head and appending, `b[1..] + [x]`, changes the CONTEXT: the verifier knows
  // by itself that the result has |b| entries, that entry i is b[i + 1] for i < |b| - 1, and
  // that the last entry is x. So a bound weighted by position, v + 2 * i <= 10 at place i,
  // survives the shift for everyone who moves up a place (each gains 2 of slack). The newcomer
  // at the tail has no old place: its bound at place |b| - 1 must come from somewhere else.
  lemma R2_shift(b: seq<int>, x: int)
    requires |b| > 0
    requires forall i :: 0 <= i < |b| ==> b[i] + 2 * i <= 10
    requires x + 2 * (|b| - 1) <= 10            // ◀ R2
    ensures forall i :: 0 <= i < |b| ==> (b[1..] + [x])[i] + 2 * i <= 10
  {
    // ? assert |b[1..] + [x]| == |b|;
    // ? assert (b[1..] + [x])[|b| - 1] == x;
  }

  // R3 · a map comprehension `map k | k in m :: e` and an update `m[k := v]` change the CONTEXT.
  // The comprehension has exactly m's keys and, at a key k, the value e; the update has m's keys
  // plus k, v at k, and m's value everywhere else. The verifier knows these facts key by key,
  // with no step. (A comprehension needs a range such as `k in m`: one with no range is
  // rejected as possibly infinite.)
  lemma R3_maps(pts: map<int, nat>, team: seq<int>, p: int)
    requires p in pts
  {
    var up := map k | k in pts :: if k in team then pts[k] + 1 else pts[k];
    // ? assert forall k :: k in up <==> k in pts;
    // ? assert p in team ==> up[p] == pts[p] + 1;
    // ? assert up[p] >= pts[p];
    var reset := up[p := 0];
    // ? assert forall k :: k in reset <==> k in pts;
    // ? assert forall k :: k in up && k != p ==> reset[k] == up[k];
  }

  // R4 · a binding guard `if x :| P(x) { … }` changes the CONTEXT. DeskNext only says that SOME
  // x was lent. The guard tests whether such an x exists and, inside, gives it a name with
  // Lend(ks, ks', x) known, so you can pass x to a lemma. In the else branch no such x exists,
  // so the other disjunct of DeskNext holds. Here the lemma is R1 at x: with three keys out,
  // locker x is taken, which Lend forbids, so a fourth key is never lent.
  lemma R4_step(ks: seq<int>, ks': seq<int>)
    requires KInv(ks) && DeskNext(ks, ks')
    ensures KInv(ks')
  {
    if x :| Lend(ks, ks', x) {
      // ? assert |ks| < 3;
      if |ks| == 3 { R1_taken(ks, x); }        // ◀ R4
    } else {
      // ? assert Back(ks, ks');
    }
  }

  // R5 · an extra conjunct changes the CONTEXT of every step. "Place i holds ticket served + i"
  // alone is not kept by Take: the new ticket is next, and nothing says next is the number that
  // belongs at the end of the line. Adding next == served + |line| rules that out. When the
  // conjunct is missing, the error points at the property the step BROKE (the ensures), not at
  // the fact that is missing: ask which step breaks it, from which state your assumptions still
  // allow.
  lemma R5_strengthen(d: Deli, d': Deli)
    requires forall i :: 0 <= i < |d.line| ==> d.line[i] == d.served + i
    requires d.next == d.served + |d.line|      // ◀ R5
    requires DNext(d, d')
    ensures forall i :: 0 <= i < |d'.line| ==> d'.line[i] == d'.served + i
  {
    // ? assert Take(d, d') ==> d'.line[|d.line|] == d.next;
  }

  // R6 · a recursive call at k - 1 changes the CONTEXT: it is the induction hypothesis, DInv at
  // t[k - 1]. DRun links t[k - 1] to t[k] by DNext, and here Dafny checks that one step keeps
  // DInv by itself, so the call is the only step. At k == 0 the start state gives DInv with no
  // step. Dafny does not do this induction on its own.
  lemma R6_trace(t: seq<Deli>, k: nat)
    requires DRun(t) && k < |t|
    ensures DInv(t[k])
  {
    if k > 0 {
      // ? assert DNext(t[k - 1], t[k]);
      R6_trace(t, k - 1);                       // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R6 + R4: KInv holds at every index of a desk run. Here one step does NOT keep KInv by
  // itself (R4 needed R1), so after the induction hypothesis comes a call to the step lemma on
  // the pair (t[k - 1], t[k]). At index 0 no key is out, and KInv holds with no step.
  lemma W1_at(t: seq<seq<int>>, k: nat)
    requires DeskRun(t) && k < |t|
    ensures KInv(t[k])
  {
    if k > 0 {
      W1_at(t, k - 1);                          // ◀ W1
      R4_step(t[k - 1], t[k]);                  // ◀ W1
    }
  }

  // W2 · a forall statement collects W1 over every index: at no point of a desk run are more
  // than three keys out. Its body is one lemma call, so it needs no `ensures`; KInv(t[k]) gives
  // the bound with no further step. With an empty body it concludes nothing, and Dafny warns
  // that it found no trigger (a warning, so the checker fails).
  lemma W2_all(t: seq<seq<int>>)
    requires DeskRun(t)
    ensures forall k :: 0 <= k < |t| ==> |t[k]| <= 3
  {
    forall k | 0 <= k < |t| {
      W1_at(t, k);                              // ◀ W2
    }
  }
}
