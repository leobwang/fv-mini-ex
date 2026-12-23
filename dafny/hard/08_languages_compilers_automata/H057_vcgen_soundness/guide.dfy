/* Guide for H057 (Verification-condition generator).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/08_languages_compilers_automata/H057_vcgen_soundness/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H057` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a two-slot machine with no
  loops and no fuel, and a repeated-subtraction loop whose obligations are written out by hand).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`), and the
  fuel-interpreter induction of M096 (`.value` of a sub-run, `decreases f, c`, split on the test).
*/
module H057Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A machine with two slots A and B. A point Pt holds their values; Peek(p, k) reads slot k and
  // Put(p, k, n) sets it to n.
  datatype Slot = A | B
  datatype Pt = Pt(a: int, b: int)

  function Peek(p: Pt, k: Slot): int { match k case A => p.a case B => p.b }

  function Put(p: Pt, k: Slot, n: int): Pt { match k case A => p.(a := n) case B => p.(b := n) }

  // Terms: literals, slot names and subtraction. Val(t, p) is the value of t at p.
  datatype T = Lit(k: int) | Name(s: Slot) | Sub(l: T, r: T)

  function Val(t: T, p: Pt): int {
    match t
    case Lit(k) => k
    case Name(s) => Peek(p, s)
    case Sub(l, r) => Val(l, p) - Val(r, p)
  }

  // Programs with no loops: Store(k, t) sets slot k to the value of t; Then(f, g) runs f, then g.
  // Do(o, p) is the point where o stops when started at p (no fuel: every program stops).
  datatype Op = Store(k: Slot, t: T) | Then(fst: Op, snd: Op)

  function Do(o: Op, p: Pt): Pt {
    match o
    case Store(k, t) => Put(p, k, Val(t, p))
    case Then(f, g) => Do(g, Do(f, p))
  }

  // A condition on points is a function Pt -> bool. Pre(o, Q) is the condition a start point
  // must meet so that Q holds where o stops: Store substitutes the new point into Q, Then works
  // backwards through its two parts.
  type Cond = Pt -> bool

  function Pre(o: Op, Q: Cond): Cond {
    match o
    case Store(k, t) => (p: Pt) => Q(Put(p, k, Val(t, p)))
    case Then(f, g) => Pre(f, Pre(g, Q))
  }

  // Diff(d) = "slot A minus slot B is d", a condition that remembers a number d.
  function Diff(d: int): Cond { (q: Pt) => q.a - q.b == d }

  // Holds(J, K) = "every point that meets J meets K": a ghost predicate, because it quantifies
  // over all points.
  ghost predicate Holds(J: Cond, K: Cond) { forall q: Pt :: J(q) ==> K(q) }

  // ==== Part R ===============================================================================

  // R1 · applying a function that returns a condition, `Pre(o, Q)(p)`, changes the GOAL: Pre
  // unfolds one level, and applying a lambda `(p: Pt) => body` to a point substitutes the point
  // into the body. Both happen by themselves, for an unknown Q too (the first two probes). What
  // does NOT happen by itself is computing the point a Store builds and reading the condition at
  // it: the third probe, about the concrete Diff, fails (R4 closes it).
  lemma R1_Unfold(o1: Op, o2: Op, Q: Cond, p: Pt, k: Slot, t: T)
  {
    // ? assert Pre(Store(k, t), Q)(p) == Q(Put(p, k, Val(t, p)));
    // ? assert Pre(Then(o1, o2), Q)(p) == Pre(o1, Pre(o2, Q))(p);
    // ? assert Pre(Store(A, Lit(0)), Diff(-p.b))(p);
  }

  // R2 · an induction whose calls take DIFFERENT conditions changes the CONTEXT. Pre(o, Q)(p) at
  // the start gives Q where o stops, for every Q: so the lemma's own Q is a parameter, and each
  // recursive call chooses it. In Then(f, g) the first part must establish Pre(g, Q) (what g
  // needs), so the call on f uses Pre(g, Q), and the call on g uses Q from the point f reaches.
  // {:induction false} makes both calls necessary.
  lemma {:induction false} R2_PreSound(o: Op, Q: Cond, p: Pt)
    requires Pre(o, Q)(p)
    ensures Q(Do(o, p))
  {
    match o
    case Store(_, _) =>
    case Then(f, g) =>
      // ? assert Pre(f, Pre(g, Q))(p);
      R2_PreSound(f, Pre(g, Q), p);           // ◀ R2
      R2_PreSound(g, Q, Do(f, p));            // ◀ R2
  }

  // R3 · a ghost predicate with a `forall` in a `requires` changes the CONTEXT: it unfolds to the
  // forall, which is used at the points already in the proof. J(p) is in the requires, so K(p)
  // follows with no step (first probe). At a point the proof never mentions, nothing is
  // instantiated, and a claim about every point is not known (second probe).
  lemma R3_Use(J: Cond, K: Cond, p: Pt)
    requires Holds(J, K) && J(p)
    ensures K(p)
  {
    // ? assert K(p);
    // ? assert forall q: Pt :: K(q);
  }

  // R4 · `assert Put(p, A, Val(Lit(0), p)) == p.(a := 0);` changes the CONTEXT: it names the
  // point the Store builds as a record update of p. The left side must be the term exactly as
  // Pre's lambda writes it (Put of p, the slot, and Val of the term at p); asserting a fact about
  // p.(a := 0) alone (the probe) is not enough. After it the condition is read at p.(a := 0),
  // whose fields the verifier knows.
  lemma R4_ZeroA(p: Pt)
    ensures Pre(Store(A, Lit(0)), Diff(-p.b))(p)
  {
    // ? assert Diff(-p.b)(p.(a := 0));
    assert Put(p, A, Val(Lit(0), p)) == p.(a := 0);   // ◀ R4
  }

  // R5 · a `forall` statement changes the CONTEXT: `forall q: Pt | J(q) ensures K(q) { L(q); }`
  // proves K for an arbitrary point q meeting J (here by a lemma call at q), and afterwards
  // `forall q :: J(q) ==> K(q)` is known. It is how a lemma proves a statement about every state,
  // such as a ghost predicate that quantifies over states. Without the call the statement's own
  // ensures fails.
  lemma R5_AllZeroA()
    ensures forall q: Pt :: Pre(Store(A, Lit(0)), Diff(-q.b))(q)
  {
    forall q: Pt
      ensures Pre(Store(A, Lit(0)), Diff(-q.b))(q)
    {
      R4_ZeroA(q);                            // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + choosing a loop invariant. The loop `while a >= b { a := a - b }`, started with
  // b == b0 > 0, stops with 0 <= a < b0: Rem(b0). Its body is Cut. Inv(b0) is the invariant, one
  // conjunct per line. The obligations are written out by hand: the body keeps Inv (CutKeeps)
  // and Inv with a false test gives Rem (Exit).
  //   q.a >= 0   is kept because a >= b before the subtraction; Exit needs it for 0 <= a;
  //   q.b == b0  remembers the start value: the loop never changes b, but Rem speaks of b0, and
  //              an invariant that does not say b == b0 lets b be anything at the exit.
  const Cut: Op := Store(A, Sub(Name(A), Name(B)))

  function Rem(b0: int): Cond { (q: Pt) => 0 <= q.a < b0 }

  function Inv(b0: int): Cond {
    (q: Pt) =>
      && q.a >= 0                             // ◀ W1
      && q.b == b0                            // ◀ W1
  }

  lemma W1_CutKeeps(b0: int, q: Pt)
    requires Inv(b0)(q) && q.a >= q.b
    ensures Pre(Cut, Inv(b0))(q)
  {
    assert Put(q, A, Val(Sub(Name(A), Name(B)), q)) == q.(a := q.a - q.b);   // ◀ W1
  }

  lemma W1_Exit(b0: int, q: Pt)
    requires Inv(b0)(q) && !(q.a >= q.b)
    ensures Rem(b0)(q)
  {
  }

  // W2 · R5 + W1: both obligations for EVERY point, as two `forall` facts. The first needs W1's
  // lemma at each point (R5); the second follows from the definitions with no step, like W1_Exit.
  lemma W2_AllPoints(b0: int)
    ensures forall q: Pt :: Inv(b0)(q) && q.a >= q.b ==> Pre(Cut, Inv(b0))(q)
    ensures forall q: Pt :: Inv(b0)(q) && !(q.a >= q.b) ==> Rem(b0)(q)
  {
    forall q: Pt | Inv(b0)(q) && q.a >= q.b
      ensures Pre(Cut, Inv(b0))(q)
    {
      W1_CutKeeps(b0, q);                     // ◀ W2
    }
  }

  // W3 · R1 + R4 twice: two Stores in a row. Each needs its own naming step, the second at the
  // point the first one built (p.(a := 0)), with the term exactly as Pre writes it there.
  lemma W3_ZeroBoth(p: Pt)
    ensures Pre(Then(Store(A, Lit(0)), Store(B, Lit(0))), Diff(0))(p)
  {
    assert Put(p, A, Val(Lit(0), p)) == p.(a := 0);                                 // ◀ W3
    assert Put(p.(a := 0), B, Val(Lit(0), p.(a := 0))) == p.(a := 0, b := 0);       // ◀ W3
  }
}
