/* Guide for H081 (Single-decree Paxos agreement).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H081_paxos_single_decree/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H081` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ballots, no votes, no
messages, no majorities).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sets, `exists`/`forall`, forall statements), the topic's mediums (state machines, Init/Next, the
three obligations), E108 (induction over a behavior), E110 and H073 (majorities meet, SafeAt).
*/
module H081Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T> is the guide's own option type: Nothing, or Just(get) holding a value.
  datatype Maybe<T> = Nothing | Just(get: T)

  // A parking garage. The gate prints ticket numbers in order: next is the number it prints next,
  // tickets every number printed, paid every number paid. Print prints next; Pay(t) pays a
  // printed ticket. The property we want: every paid ticket is below next.
  datatype Garage = Garage(next: nat, tickets: set<nat>, paid: set<nat>)

  ghost predicate Print(g: Garage, g': Garage)
  {
    g' == g.(tickets := g.tickets + {g.next}, next := g.next + 1)
  }

  ghost predicate Pay(g: Garage, g': Garage, t: nat)
  {
    t in g.tickets && g' == g.(paid := g.paid + {t})
  }

  ghost predicate GarageStep(g: Garage, g': Garage)
  {
    Print(g, g') || exists t: nat :: Pay(g, g', t)
  }

  // TopBelow(xs, bound, o): o is the largest member of xs below bound, and Nothing when no member
  // of xs is below bound. One conjunct per case of o; the Just case reads o.get only under o.Just?.
  ghost predicate TopBelow(xs: set<int>, bound: int, o: Maybe<int>)
  {
    && (o == Nothing ==> forall x :: x in xs ==> x >= bound)
    && (o.Just? ==> o.get < bound && o.get in xs && forall x :: x in xs && x < bound ==> x <= o.get)
  }

  // Race lanes: t[i] is lane i's record. Beaten(t, d): some lane's record is above d.
  // BeatenBelow(t, b): every d below b is Beaten. Grows(t, t'): no record went down.
  ghost predicate Beaten(t: seq<int>, d: int)
  {
    exists i :: 0 <= i < |t| && t[i] > d
  }

  ghost predicate BeatenBelow(t: seq<int>, b: int)
  {
    forall d :: d < b ==> Beaten(t, d)
  }

  ghost predicate Grows(t: seq<int>, t': seq<int>)
  {
    |t'| == |t| && forall i :: 0 <= i < |t| ==> t[i] <= t'[i]
  }

  // Pow2(k) = 2^k, and Pow2Mono: it grows with k. The verifier knows this only through the lemma.
  ghost function Pow2(k: nat): nat
  {
    if k == 0 then 1 else 2 * Pow2(k - 1)
  }

  lemma {:induction false} Pow2Mono(j: nat, k: nat)
    requires j <= k
    ensures Pow2(j) <= Pow2(k)
  {
    if j < k {
      Pow2Mono(j, k - 1);
    }
  }

  // A sequence p of numbers. Hit(p, y): y occurs in p. Clean(p, y): y does not occur in p.
  // ClearBelow(p, x): no number below x occurs in p.
  ghost predicate Hit(p: seq<int>, y: int)
  {
    exists i :: 0 <= i < |p| && p[i] == y
  }

  ghost predicate Clean(p: seq<int>, y: int)
  {
    forall i :: 0 <= i < |p| ==> p[i] != y
  }

  ghost predicate ClearBelow(p: seq<int>, x: int)
  {
    forall y :: y < x ==> Clean(p, y)
  }

  // ==== Part R ===============================================================================

  // R1 · a strengthening conjunct changes the CONTEXT and the GOAL of the step lemma: the lemma
  // may assume it of the old state (context), and must prove it again of the new one (goal).
  // "Every paid ticket is below next" alone holds on every run but is not inductive: from a state
  // with a printed ticket 5 and next = 0, which no run reaches, Pay pays ticket 5 (the first
  // probe; a counterexample to induction). The error's related location names the conjunct that
  // broke; the fix is a fact about the OLD state that rules the bad state out, here "every
  // printed ticket is below next" (the second probe: that state is no longer allowed).
  ghost predicate GarageInv(g: Garage)
  {
    && (forall t :: t in g.paid ==> t < g.next)      // what we want: every paid ticket is below next
    && (forall t :: t in g.tickets ==> t < g.next)   // ◀ R1
  }

  lemma R1_strengthen(g: Garage, g': Garage)
    requires GarageInv(g) && GarageStep(g, g')
    ensures GarageInv(g')
  {
    // ? assert Pay(Garage(0, {5}, {}), Garage(0, {5}, {5}), 5);
    // ? assert GarageInv(Garage(0, {5}, {}));
  }

  // R2 · a summary predicate at a bound, TopBelow(xs, bound, o), changes the GOAL when the bound
  // moves: o must again be the largest member below the NEW bound. Moving it up from top + 1 to
  // a bound above top is safe only when no member lies in between, so the lemma needs a second
  // fact, "nothing in xs is above top". Without it both conjuncts of TopBelow fail: a member
  // between top and bound would be below the new bound and larger than o. The Just case's own
  // bound moves up by itself (the first probe).
  lemma R2_raise(xs: set<int>, top: int, bound: int, o: Maybe<int>)
    requires TopBelow(xs, top + 1, o)
    requires forall x :: x in xs ==> x <= top   // ◀ R2
    requires bound > top
    ensures TopBelow(xs, bound, o)
  {
    // ? assert o.Just? ==> o.get < bound;
    // ? assert o == Nothing ==> xs == {};
  }

  // R3 · `assert Beaten(t, d);` inside a forall statement changes the CONTEXT. The fact
  // BeatenBelow(t, b) is a forall whose trigger is Beaten(t, d): it is used only at a term
  // Beaten(t, _) already in the proof. The goal Beaten(t', d) is about t', so nothing fires and
  // the verifier never learns which lane beats d (the probe). Mentioning Beaten(t, d) fires the
  // fact at d; that names a lane i, and Grows carries t[i] > d over to t'. The forall statement
  // proves the goal for an arbitrary d below b, so the whole BeatenBelow(t', b) follows.
  lemma R3_stays(t: seq<int>, t': seq<int>, b: int)
    requires Grows(t, t') && BeatenBelow(t, b)
    ensures BeatenBelow(t', b)
  {
    forall d | d < b
      ensures Beaten(t', d)
    {
      // ? assert Beaten(t', d);
      assert Beaten(t, d);   // ◀ R3
    }
  }

  // R4 · `if exists k: nat :: P(k) { var k: nat :| P(k); L(k); }` changes the CONTEXT. The branch
  // condition is a fact with no name for its witness; `:|` names one, with its type written
  // (several at once: `var i: int, j: nat :| …`), and the lemma call L(k) can then add a fact
  // about it. Here the goal's `exists` needs Pow2(n) <= Pow2(k), which only Pow2Mono gives (the
  // probe), and only at a k it is called on. The else branch knows the negation, `forall k ::
  // !P(k)`, with no step.
  lemma R4_split(A: set<nat>, n: nat)
    ensures (exists k: nat :: k in A && Pow2(n) <= Pow2(k)) || (forall k: nat :: k in A ==> k < n)
  {
    if exists k: nat :: k in A && n <= k {
      // ? assert exists k: nat :: k in A && Pow2(n) <= Pow2(k);
      var k: nat :| k in A && n <= k;
      Pow2Mono(n, k);   // ◀ R4
    }
  }

  // R5 · `assert Clean(p, x1);` changes the CONTEXT, and here it ends a case by contradiction.
  // Hit(p, x2) gives ClearBelow(p, x2), a forall with the trigger Clean(p, _). For x1 < x2 the
  // assert fires it at x1, so x1 occurs nowhere in p, while Hit(p, x1) says it occurs: the case is
  // impossible, and ensures x1 == x2 holds there. An `if` picks which of the two is the smaller,
  // so each case mentions the right instance.
  lemma R5_contra(p: seq<int>)
    requires forall x :: Hit(p, x) ==> ClearBelow(p, x)
    ensures forall x1, x2 :: Hit(p, x1) && Hit(p, x2) ==> x1 == x2
  {
    forall x1, x2 | Hit(p, x1) && Hit(p, x2)
      ensures x1 == x2
    {
      if x1 < x2 {
        assert Clean(p, x1);   // ◀ R5
      } else if x2 < x1 {
        assert Clean(p, x2);   // ◀ R5
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: a step lemma for a machine with two steps. Lanes holds the records t and a set
  // of marks, each mark m kept with BeatenBelow(t, m) (LaneInv). Bump raises one record; Mark adds
  // the mark Pow2(j) when some record is at least Pow2(k) with j <= k. First, every OLD mark stays
  // BeatenBelow whatever the step: a forall statement over the old marks calls R3_stays at each.
  // Then the NEW mark of a Mark step: branch on it, name the step's parameters with a typed :|,
  // and call the lemma that makes the new mark BeatenBelow (R4).
  datatype Lanes = Lanes(t: seq<int>, marks: set<int>)

  ghost predicate Bump(L: Lanes, L': Lanes, i: int, v: int)
  {
    0 <= i < |L.t| && v >= L.t[i] && L' == L.(t := L.t[i := v])
  }

  ghost predicate Mark(L: Lanes, L': Lanes, i: int, j: nat, k: nat)
  {
    0 <= i < |L.t| && j <= k && L.t[i] >= Pow2(k) && L' == L.(marks := L.marks + {Pow2(j)})
  }

  ghost predicate LaneStep(L: Lanes, L': Lanes)
  {
    || (exists i: int, v: int :: Bump(L, L', i, v))
    || (exists i: int, j: nat, k: nat :: Mark(L, L', i, j, k))
  }

  ghost predicate LaneInv(L: Lanes)
  {
    forall m :: m in L.marks ==> BeatenBelow(L.t, m)
  }

  lemma W1_step(L: Lanes, L': Lanes)
    requires LaneInv(L) && LaneStep(L, L')
    ensures LaneInv(L')
  {
    forall m | m in L.marks
      ensures BeatenBelow(L'.t, m)
    {
      R3_stays(L.t, L'.t, m);   // ◀ W1
    }
    if exists i: int, j: nat, k: nat :: Mark(L, L', i, j, k) {
      var i: int, j: nat, k: nat :| Mark(L, L', i, j, k);
      Pow2Mono(j, k);   // ◀ W1
    }
  }

  // W2 · R1 + R2: an invariant built on a summary predicate. A high jumper: bar is where the bar
  // is set, jumps every height cleared, last the latest one. Raise(h) sets the bar higher;
  // Clear(h) clears a height h at or above the bar, which also moves the bar to h. The summary
  // "last is the highest jump" is TopBelow at bound bar + 1. Raise moves that bound up, which
  // (R2) needs "no jump is above the bar": a strengthening conjunct (R1). Without it, the state
  // with bar 0, jumps {5} and last Nothing satisfies the summary, and Raise to 6 breaks it (the
  // probes). With it, the step lemma needs no body.
  datatype Jumper = Jumper(bar: int, jumps: set<int>, last: Maybe<int>)

  ghost predicate Raise(J: Jumper, J': Jumper, h: int)
  {
    h > J.bar && J' == J.(bar := h)
  }

  ghost predicate Clear(J: Jumper, J': Jumper, h: int)
  {
    h >= J.bar && J' == J.(bar := h, jumps := J.jumps + {h}, last := Just(h))
  }

  ghost predicate JumpStep(J: Jumper, J': Jumper)
  {
    || (exists h: int :: Raise(J, J', h))
    || (exists h: int :: Clear(J, J', h))
  }

  ghost predicate JumperInv(J: Jumper)
  {
    && (forall x :: x in J.jumps ==> x <= J.bar)   // ◀ W2
    && TopBelow(J.jumps, J.bar + 1, J.last)
  }

  lemma W2_step(J: Jumper, J': Jumper)
    requires JumperInv(J) && JumpStep(J, J')
    ensures JumperInv(J')
  {
    // ? assert Raise(Jumper(0, {5}, Nothing), Jumper(6, {5}, Nothing), 6);
    // ? assert JumperInv(Jumper(0, {5}, Nothing));
  }
}
