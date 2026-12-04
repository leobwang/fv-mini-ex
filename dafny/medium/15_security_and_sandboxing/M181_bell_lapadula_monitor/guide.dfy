/* Guide for M181 (Bell-LaPadula reference monitor).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M181_bell_lapadula_monitor/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M181` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no levels, no accesses).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sets and
sequences, datatypes and `match`, ghost functions) and the done + remaining invariant of M172.
*/
module M181Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Spread(S): no two members of the int set S are neighbours (any two differ by at least 2).
  // Like the exercise's safety predicate, it is a property of PAIRS of members.
  ghost predicate Spread(S: set<int>) {
    forall x, y :: x in S && y in S && x < y ==> x + 2 <= y
  }

  // Near(S, x): the members of S at distance at most 1 from x, the only members that can form a
  // bad pair with x. A VIEW of S: the part of it that a check about x needs.
  ghost function Near(S: set<int>, x: int): set<int> {
    set y | y in S && x - 1 <= y <= x + 1
  }

  // A request to a set: Ins(x) asks to add x, Del(x) to remove it.
  datatype Req = Ins(x: int) | Del(x: int)

  // Edit(S, q): the request carried out with no check at all.
  ghost function Edit(S: set<int>, q: Req): set<int> {
    match q
    case Ins(x) => S + {x}
    case Del(x) => S - {x}
  }

  // Answer(S, q): what a guard must do with one request: add x exactly when the set stays
  // Spread, remove always. Answers(S, qs) serves qs from S, oldest first (a left fold, M172).
  ghost function Answer(S: set<int>, q: Req): set<int> {
    match q
    case Ins(x) => if Spread(S + {x}) then S + {x} else S
    case Del(x) => S - {x}
  }

  ghost function Answers(S: set<int>, qs: seq<Req>): set<int>
    decreases |qs|
  {
    if |qs| == 0 then S else Answers(Answer(S, qs[0]), qs[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a bounded quantifier in code, `ok := forall y | y in S :: P(y);`, changes the CONTEXT:
  // afterwards ok is known to equal the formula. It compiles because the range `y in S` is a
  // finite set the code can run through; P may use any compiled function (not a ghost one).
  // When ok is false, the verifier also knows a member that fails P exists, with no witness
  // from you.
  method R1_all_below(S: set<int>, x: int) returns (ok: bool)
    ensures ok <==> forall y :: y in S ==> y < x
  {
    ok := false;
    ok := forall y | y in S :: y < x;   // ◀ R1
    // ? assert !ok ==> exists y :: y in S && y >= x;
    // ? assert ok ==> x !in S;
  }

  // R2 · `requires Inv(S)` for a pairwise Inv changes the CONTEXT: every pair of members of S
  // is already fine, so Inv(S + {x}) can fail only at a pair that contains x. A check that
  // looks at x against each member decides Inv(S + {x}) exactly, in both directions. Without
  // the requires the same check proves nothing: a bad pair inside S would go unseen.
  method R2_local(S: set<int>, x: int) returns (ok: bool)
    requires Spread(S)   // ◀ R2
    ensures ok <==> Spread(S + {x})
  {
    ok := forall y | y in S :: y != x - 1 && y != x + 1;
    // ? assert !ok ==> !Spread(S + {x});
    // ? assert Spread(S - {x});
    // ? assert Spread(S + {x});
  }

  // R3 · a `ghost` parameter plus a compiled view, `ghost S` and `requires near == Near(S, x)`,
  // changes the CONTEXT: the code may read only near (S is ghost: code that reads it is
  // rejected before verification), while the specs still talk about S. The requires is all the
  // verifier knows about how near and S relate: with it, every member of S that matters to x is
  // in near, and R2's requires covers the rest of S.
  method R3_view(ghost S: set<int>, near: set<int>, x: int) returns (ok: bool)
    requires Spread(S)
    requires near == Near(S, x)   // ◀ R3
    ensures ok <==> Spread(S + {x})
  {
    ok := x - 1 !in near && x + 1 !in near;
    // ? assert x + 1 in S ==> x + 1 in near;
    // ? assert near == S;
  }

  // R4 · `match q { case Ins(x) => … case Del(x) => … }` (or an if/else) in a method changes the
  // GOAL LIST: each case is its own path, and every ensures is a goal at the end of each. A
  // wrong case is reported at the method's opening brace, with the ensures as related location,
  // and the message does not say which case. `assert <the ensures>;` at the end of a case makes
  // that case's failure an assertion error on that line (and, once failed, it is assumed, so
  // the postcondition error goes away).
  method R4_cases(S: set<int>, q: Req) returns (T: set<int>)
    ensures T == Edit(S, q)
  {
    match q
    case Ins(x) =>
      T := S + {x};
      // ? T := S;
      // ? T := S; assert T == S + {x};
    case Del(x) =>
      T := S - {x};
  }

  // R5 · a loop invariant that restates a callee's requires changes the GOAL LIST: the call
  // in the body needs its requires at the current state, and at the loop head the verifier
  // has forgotten what earlier passes did to x unless an invariant says it. The callee's
  // ensures need not repeat the requires: y == x + 2 gives it back for the next pass.
  method AddTwo(x: int) returns (y: int)
    requires x % 2 == 0
    ensures y == x + 2
  {
    y := x + 2;
  }

  method R5_carry(n: nat) returns (x: int)
  {
    x := 0;
    for i := 0 to n
      invariant x % 2 == 0   // ◀ R5
    {
      x := AddTwo(x);
    }
  }

  // R6 · a set comprehension in code, `near := set y | y in S && Q(y);`, changes the CONTEXT:
  // afterwards near is known to equal that set, so a callee whose requires says
  // `near == Near(S, x)` accepts it when Near's body is the same comprehension. It compiles for
  // the same reason as R1: the range `y in S` is a finite set. Any other set, even a superset,
  // fails that requires.
  method R6_build(S: set<int>, x: int) returns (ok: bool)
    requires Spread(S)
    ensures ok <==> Spread(S + {x})
  {
    var near: set<int> := {};
    near := set y | y in S && x - 1 <= y <= x + 1;   // ◀ R6
    // ? near := S;
    // ? near := set y | y in S && x <= y <= x + 1;
    ok := R3_view(S, near, x);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: a guard that decides one request from a view of a Spread set.
  //   one case per request (R4); a removal needs no check;
  //   an insertion: look up x's two neighbours in the view, exact because the requires already
  //   covers every other pair (R2) and the view holds every member that could pair with x (R3);
  //   decide exactly: refusing too much fails as surely as too little.
  method W1_guard(ghost S: set<int>, near: set<int>, q: Req) returns (ok: bool)
    requires Spread(S)                                         // ◀ W1
    requires near == Near(S, q.x)
    ensures ok <==> Spread(Edit(S, q))
  {
    match q
    case Ins(x) =>
      ok := x - 1 !in near && x + 1 !in near;
      // ? ok := x + 1 !in near;
      // ? ok := ok && x >= 0;
      // ? assert ok <==> Spread(Edit(S, q));
    case Del(x) =>
      ok := true;
  }

  // W2 · R5 + R4 + M172's done + remaining invariant: serve a whole log, deciding each
  // insertion with R2_local on the whole current set.
  //   one case per request (R4); an insertion asks R2_local, then adds x when it says yes;
  //   invariant: the current set is Spread, R2_local's requires (R5);
  //   invariant: finishing from here gives the answer (M172);
  //   after the loop the two invariants are the two ensures.
  method W2_serve(S: set<int>, qs: seq<Req>) returns (T: set<int>)
    requires Spread(S)
    ensures T == Answers(S, qs)
    ensures Spread(T)
  {
    T := S;
    for i := 0 to |qs|
      invariant Spread(T)                                  // ◀ W2
      invariant Answers(T, qs[i..]) == Answers(S, qs)      // ◀ W2
      // ? invariant T == Answers(S, qs[..i])
    {
      match qs[i]
      case Ins(x) =>
        var ok := R2_local(T, x);
        if ok { T := T + {x}; }
      case Del(x) =>
        T := T - {x};
    }
  }
}
