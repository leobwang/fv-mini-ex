/* Guide for M274 (ROS 2 KEEP_LAST(depth) subscription queue).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M274_ros2_keep_last_queue/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M274` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a ticket line whose numbers
count DOWN and where nobody is ever turned away, not a message queue with a depth).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, datatypes and `match`,
sequences, slices and `in`).
*/
module M274Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Desc(s): s is strictly DECREASING (every earlier element is larger than every later one).
  // A ticket line: Join hands the newcomer the ticket number low and lowers low by one (numbers
  // count down: 0, -1, -2, …); Serve moves the person at the front of wait to the end of served.
  // The line is unbounded: nobody is ever turned away. Line(wait, low, served) is the waiting
  // tickets (front first), the next ticket number, and the tickets served so far, in order.
  // Hist(evs) is the line after the events evs from an empty line. Like the exercise's fold, it
  // peels off the LAST event.
  ghost predicate Desc(s: seq<int>)
  {
    forall i, j :: 0 <= i < j < |s| ==> s[i] > s[j]
  }

  datatype Ev = Join | Serve

  datatype Line = Line(wait: seq<int>, low: int, served: seq<int>)

  function Act(l: Line, ev: Ev): Line
  {
    match ev
    case Join => Line(l.wait + [l.low], l.low - 1, l.served)
    case Serve => if |l.wait| == 0 then l else Line(l.wait[1..], l.low, l.served + [l.wait[0]])
  }

  function Hist(evs: seq<Ev>): Line
  {
    if |evs| == 0 then Line([], 0, []) else Act(Hist(evs[..|evs| - 1]), evs[|evs| - 1])
  }

  // Good(l): served then waiting is strictly decreasing, and every ticket in it is above low.
  ghost predicate Good(l: Line)
  {
    Desc(l.served + l.wait) && forall x :: x in l.served + l.wait ==> x > l.low
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (u + [w[0]]) + w[1..] == u + w;` changes the CONTEXT. Moving the front of w to
  // the end of u gives the same sequence, cut in a different place. The verifier does not see
  // that by itself (it knows the lengths agree: probe), so Desc of the new shape is unknown. The
  // assert makes it compare the two element by element (extensionality); afterwards they are the
  // same sequence, and Desc carries over.
  lemma R1_move(u: seq<int>, w: seq<int>)
    requires Desc(u + w) && |w| > 0
    ensures Desc((u + [w[0]]) + w[1..])
  {
    // ? assert |(u + [w[0]]) + w[1..]| == |u + w|;
    assert (u + [w[0]]) + w[1..] == u + w;   // ◀ R1
  }

  // R2 · `assert forall i :: 0 <= i < |s| ==> s[i] in s;` changes the CONTEXT. A bound written
  // with `in` (every x in s is above v) and an order written with indices (Desc) do not meet by
  // themselves: the first probe, the bound at every index, is unknown. Mentioning `s[i] in s`
  // for every index turns the `in` bound into the index bound, and appending v at the end then
  // keeps the order.
  lemma R2_append(s: seq<int>, v: int)
    requires Desc(s)
    requires forall x :: x in s ==> x > v
    ensures Desc(s + [v])
  {
    // ? assert forall i :: 0 <= i < |s| ==> s[i] > v;
    assert forall i :: 0 <= i < |s| ==> s[i] in s;   // ◀ R2
  }

  // R3 · an index-mapping assert changes the CONTEXT. Cutting the element c out of a + [c] + b
  // shifts every element of b one place left: position i of a + b is position i of
  // a + [c] + b when i < |a|, and position i + 1 when i >= |a|. The verifier knows the length
  // of a + b (probe) but not this map, so Desc of a + b is unknown. One `forall` assert states
  // the map; afterwards every pair of a + b is a pair of a + [c] + b.
  lemma R3_cut(a: seq<int>, c: int, b: seq<int>)
    requires Desc(a + [c] + b)
    ensures Desc(a + b)
  {
    // ? assert |a + b| == |a + [c] + b| - 1;
    assert forall i :: 0 <= i < |a| + |b| ==> (a + b)[i] == (a + [c] + b)[if i < |a| then i else i + 1];   // ◀ R3
  }

  // R4 · a membership-subset assert changes the CONTEXT: "everything in the smaller sequence is
  // in the bigger one". Then a bound on every element of the bigger sequence (written with `in`)
  // carries over to the smaller one. The verifier does not find the subset fact by itself.
  lemma R4_bound(a: seq<int>, c: int, b: seq<int>, lo: int)
    requires forall x :: x in a + [c] + b ==> x > lo
    ensures forall x :: x in a + b ==> x > lo
  {
    assert forall x :: x in a + b ==> x in a + [c] + b;   // ◀ R4
  }

  // R5 · a recursive call on the prefix, `R5_low(evs[..|evs| - 1]);`, changes the CONTEXT: the
  // lemma's own `ensures` for the events without the last one becomes known (the induction
  // hypothesis). Hist(evs) unfolds one event by itself, so the hypothesis about the line before
  // the last event gives the line after it. `{:induction false}` keeps Dafny from supplying the
  // hypothesis on its own, so the call is visibly the step. The probe is that hypothesis, before
  // the call: not yet known.
  lemma {:induction false} R5_low(evs: seq<Ev>)
    ensures Hist(evs).low <= 0
  {
    if |evs| > 0 {
      // ? assert Hist(evs[..|evs| - 1]).low <= 0;
      R5_low(evs[..|evs| - 1]);   // ◀ R5
    }
  }

  // R6 · `assert forall i :: 0 <= i < |u| ==> (u + w)[i] == u[i];` changes the CONTEXT. Desc(u + w)
  // talks about the elements of u + w; Desc(u) about the elements of u. The verifier links one
  // element of each only where a term (u + w)[i] appears (the probes: with that term written out
  // the order is known, written with u alone it is not). The assert links all of them at once.
  lemma R6_front(u: seq<int>, w: seq<int>)
    requires Desc(u + w)
    ensures Desc(u)
  {
    // ? assert |u| >= 2 ==> (u + w)[0] > (u + w)[1];
    // ? assert |u| >= 2 ==> u[0] > u[1];
    assert forall i :: 0 <= i < |u| ==> (u + w)[i] == u[i];   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: one event keeps Good (the line is unbounded, so nothing is ever cut out).
  //   Join: wait + [low] appended to served is (served + wait) + [low] (an R1-style assert), and
  //         R2 appends low, which is below every ticket in the line;
  //   Serve: moving the front of wait to served keeps the sequence (R1).
  lemma W1_step(l: Line, ev: Ev)
    requires Good(l)
    ensures Good(Act(l, ev))
  {
    match ev
    case Join =>
      assert l.served + (l.wait + [l.low]) == (l.served + l.wait) + [l.low];   // ◀ W1
      R2_append(l.served + l.wait, l.low);   // ◀ W1
    case Serve =>
      if |l.wait| > 0 {
        assert (l.served + [l.wait[0]]) + l.wait[1..] == l.served + l.wait;   // ◀ W1
      }
  }

  // W2 · R5 + W1 + R6: Good holds after any events, and the served tickets are in order.
  //   W2_good: R5's induction, plus a call of the one-step lemma W1_step on the line before the
  //   last event (Good is not kept by one event without W1's steps, so Dafny cannot do it
  //   alone);
  //   W2_served: call W2_good at evs, then R6 takes the front part of served + wait.
  lemma {:induction false} W2_good(evs: seq<Ev>)
    ensures Good(Hist(evs))
  {
    if |evs| > 0 {
      W2_good(evs[..|evs| - 1]);   // ◀ W2
      W1_step(Hist(evs[..|evs| - 1]), evs[|evs| - 1]);   // ◀ W2
    }
  }

  lemma W2_served(evs: seq<Ev>)
    ensures Desc(Hist(evs).served)
  {
    // ? assert Desc(Hist(evs).served);
    W2_good(evs);   // ◀ W2
    R6_front(Hist(evs).served, Hist(evs).wait);   // ◀ W2
  }
}
