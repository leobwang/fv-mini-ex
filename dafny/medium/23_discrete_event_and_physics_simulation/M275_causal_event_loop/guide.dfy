/* Guide for M275 (Causal handlers keep the simulation clock monotone).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M275_causal_event_loop/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M275` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (work lists of ints, no events).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, sequences and slices,
`forall` statements, multisets).
*/
module M275Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Grows(f): f never returns less than its argument. f is a parameter that is itself a function.
  ghost predicate Grows(f: int -> int) { forall x :: f(x) >= x }

  // A payer moves coins from its hand to a pile, one per turn. PayRun(p, fuel): after fuel turns.
  datatype Pay = Pay(hand: nat, pile: nat)

  function PayStep(p: Pay): Pay { if p.hand == 0 then p else Pay(p.hand - 1, p.pile + 1) }

  function PayRun(p: Pay, fuel: nat): Pay
    decreases fuel
  {
    if fuel == 0 then p else PayRun(PayStep(p), fuel - 1)
  }

  // Iter(f, x, n): f applied n times to x.
  function Iter(f: int -> int, x: int, n: nat): int
    decreases n
  {
    if n == 0 then x else Iter(f, f(x), n - 1)
  }

  // A work list: todo holds the numbers still to visit, done those visited, in order.
  datatype Work = Work(todo: seq<int>, done: seq<int>)

  ghost predicate NoDup(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j] }

  // Without(s, x): s with every x deleted. WithoutOK (proved here) says it as a multiset.
  function Without(s: seq<int>, x: int): seq<int>
  {
    if s == [] then [] else (if s[0] == x then [] else [s[0]]) + Without(s[1..], x)
  }

  lemma WithoutOK(s: seq<int>, x: int)
    ensures multiset(Without(s, x)) == multiset(s)[x := 0]
  {
    if s != [] { assert s == [s[0]] + s[1..]; }
  }

  // Visit the first number and delete its other copies from todo (W1).
  function Visit(w: Work): Work
  {
    if w.todo == [] then w
    else Work(Without(w.todo[1..], w.todo[0]), w.done + [w.todo[0]])
  }

  function VisitRun(w: Work, fuel: nat): Work
    decreases fuel
  {
    if fuel == 0 then w else VisitRun(Visit(w), fuel - 1)
  }

  // Push(s, xs): append the numbers xs to s one by one, skipping those already in s.
  function Push(s: seq<int>, xs: seq<int>): seq<int>
    decreases |xs|
  {
    if xs == [] then s else Push(if xs[0] in s then s else s + [xs[0]], xs[1..])
  }

  // Visit the first number and push its neighbours next(x) onto todo (W2). It checks todo, not
  // done.
  function Explore(w: Work, next: int -> seq<int>): Work
  {
    if w.todo == [] then w
    else Work(Push(w.todo[1..], next(w.todo[0])), w.done + [w.todo[0]])
  }

  function ExploreRun(w: Work, next: int -> seq<int>, fuel: nat): Work
    decreases fuel
  {
    if fuel == 0 then w else ExploreRun(Explore(w, next), next, fuel - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · a predicate on a function-typed parameter (`requires Grows(f)`) changes the CONTEXT.
  // `f: int -> int` says that f is a function from int to int; f(x) applies it. About an
  // arbitrary f the verifier knows nothing but "equal arguments, equal results". Grows(f) is a
  // forall over all arguments, and it is used at every application f(t) that occurs in the proof:
  // here at f(x) and at f(f(x)).
  lemma R1_twice(f: int -> int, x: int)
    requires Grows(f)                                  // ◀ R1
    ensures f(f(x)) >= x
  {
    // ? assert f(7) >= 7;
    // ? assert f(7) >= 8;
  }

  // R2 · `assert t[k] in multiset(t);` changes the CONTEXT. t has the same elements as u + v, in
  // some other order, so a fact about every element of u and of v holds for every element of t.
  // The verifier has no index of t[k] in u or v, and does not look for one: the assert puts
  // "t[k] is a member" into the proof, the multiset equation turns it into "a member of u or of
  // v", and the requires about that sequence's elements applies.
  lemma R2_transport(t: seq<int>, u: seq<int>, v: seq<int>, lo: int)
    requires multiset(t) == multiset(u) + multiset(v)
    requires forall k :: 0 <= k < |u| ==> lo <= u[k]
    requires forall k :: 0 <= k < |v| ==> lo <= v[k]
    ensures forall k :: 0 <= k < |t| ==> lo <= t[k]
  {
    // ? assert |t| > 0 ==> lo <= t[0];
    forall k | 0 <= k < |t| ensures lo <= t[k] {
      assert t[k] in multiset(t);                      // ◀ R2
    }
  }

  // R3 · induction on the number of steps. `decreases fuel` changes the GOAL LIST: the recursive
  // call must make the measure smaller. The default measure is the parameters in order, so p
  // comes first, and PayStep(p) is not a part of p: "cannot prove termination". With
  // `decreases fuel` only fuel - 1 < fuel is asked. The call itself changes the CONTEXT: the
  // lemma's ensures at (PayStep(p), fuel - 1), the induction hypothesis, becomes known.
  // ({:induction false} turns off Dafny's automatic induction, which would make the call for us.)
  lemma {:induction false} R3_total(p: Pay, fuel: nat)
    ensures PayRun(p, fuel).hand + PayRun(p, fuel).pile == p.hand + p.pile
    decreases fuel                                     // ◀ R3
  {
    if fuel > 0 { R3_total(PayStep(p), fuel - 1); }    // ◀ R3
  }

  // R4 · a general lemma, then a call of it, changes the CONTEXT. R4_pile speaks about runs that
  // start with an empty pile. After one step the pile is not empty (the first probe), so R4_pile
  // itself, used as an induction hypothesis, says nothing about the rest of the run. R3_total
  // speaks about every state, so it can follow the run; its call at the start state is the proof.
  lemma R4_pile(n: nat, fuel: nat)
    ensures PayRun(Pay(n, 0), fuel).pile <= n
  {
    // ? assert n > 0 && fuel > 0 ==> PayRun(Pay(n, 0), fuel) == PayRun(Pay(n - 1, 1), fuel - 1);
    // ? assert PayRun(Pay(n, 0), fuel).pile <= n;
    R3_total(Pay(n, 0), fuel);                         // ◀ R4
  }

  // R5 · a lambda as the witness of an `exists` changes the CONTEXT. A lambda is a function without
  // a name: `(y: int) => y - 1` maps y to y - 1. The verifier never invents a witness, least of
  // all a function. Name one (`var f := (y: int) => …`) and assert a fact that contains the body
  // of the exists at it: the term Iter(f, 0, 2) is then in the proof, and the exists follows.
  // Without a predicate like Grows, two rounds of f can end below the start.
  lemma R5_witness()
    ensures exists f: int -> int, x: int :: Iter(f, x, 2) < x
  {
    var f := (y: int) => y - 1;
    // ? assert f(0) == -1;
    assert Iter(f, 0, 2) == -2;                        // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: visiting a work list never visits a number twice. The statement is about a
  // run that starts with done == []; after one step done is not empty, so it is not inductive
  // (R4). The general statement needs a hypothesis on the state that every step keeps, an
  // invariant. NoDup(done) alone is not kept: the step appends todo[0], and nothing says it is
  // new. The missing conjunct links the two halves of the state: nothing in done is still in todo.
  ghost predicate Fresh(w: Work)
  {
    NoDup(w.done)
    && (forall i :: 0 <= i < |w.done| ==> w.done[i] !in w.todo)   // ◀ W1
  }

  // One step keeps the invariant. What is left of todo is a multiset fact (WithoutOK), so the
  // link moves to the new todo by membership (R2).
  lemma W1_step(w: Work)
    requires Fresh(w)
    ensures Fresh(Visit(w))
  {
    if w.todo != [] {
      var t := Visit(w).todo;
      WithoutOK(w.todo[1..], w.todo[0]);               // ◀ W1
      forall x | x in t ensures x != w.todo[0] && x in w.todo {
        assert x in multiset(t);                       // ◀ W1
      }
    }
  }

  // Induction on fuel (R3): the step lemma gives the requires of the recursive call.
  lemma {:induction false} W1_run(w: Work, fuel: nat)
    requires Fresh(w)
    ensures Fresh(VisitRun(w, fuel))
    decreases fuel
  {
    if fuel > 0 {
      W1_step(w);                                      // ◀ W1
      W1_run(Visit(w), fuel - 1);                      // ◀ W1
    }
  }

  // The start state satisfies the invariant (done is empty), so one call finishes (R4).
  lemma W1_visit_once(s: seq<int>, fuel: nat)
    ensures NoDup(VisitRun(Work(s, []), fuel).done)
  {
    // ? assert Fresh(Work(s, []));
    W1_run(Work(s, []), fuel);                         // ◀ W1
  }

  // W2 · R5 on a run: Explore checks todo for copies but not done, so it can visit a number twice.
  // The witness is a start list and a neighbour function (every number is its own neighbour). Two
  // things must be put into the proof. First the state after one step: the verifier does not
  // unfold two steps, each with a Push inside, by itself. Then the two equal entries of done: to
  // refute a forall over i, j it needs terms with those indexes (`assert !NoDup(d);` has none).
  lemma W2_repeat()
    ensures exists s: seq<int>, next: int -> seq<int> ::
      !NoDup(ExploreRun(Work(s, []), next, 2).done)
  {
    var s := [7];
    var next := (x: int) => [x, x + 1];
    assert Explore(Work(s, []), next) == Work([7, 8], [7]);   // ◀ W2
    var d := ExploreRun(Work(s, []), next, 2).done;
    // ? assert !NoDup(d);
    assert d[0] == d[1];                               // ◀ W2
  }
}
