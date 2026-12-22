/* Guide for M265 (Manhattan heuristic is admissible on a 4-grid).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    lemma call shows a call whose requires do not hold, on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M265_manhattan_heuristic_admissible/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M265` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (routes on a number line, not
walks on a grid).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, sequences and slices `s[1..]`,
recursive functions, `forall` and `exists` in specs).
*/
module M265Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s) = the sum of the entries of s. It peels off the FIRST element: Total(s) is defined
  // from Total(s[1..]), so a proof by induction calls its lemma on s[1..].
  function Total(s: seq<nat>): nat
  {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  // A route on a number line: s: seq<int> lists the points it visits, in order. Down1(s): the
  // route has at least one point, and no move goes down by more than one unit (it may go up by
  // any amount).
  ghost predicate Down1(s: seq<int>)
  {
    |s| >= 1 && forall i :: 0 <= i < |s| - 1 ==> s[i] <= s[i + 1] + 1
  }

  // Fare(toll, s) = the tolls of the points the route enters, s[1], ..., s[|s| - 1]. The start
  // s[0] is free. toll is a function-typed parameter: any function from int to nat.
  function Fare(toll: int -> nat, s: seq<int>): nat
  {
    if |s| <= 1 then 0 else toll(s[1]) + Fare(toll, s[1..])
  }

  // Given, with its proof: one move a -> b that goes down by at most one unit, into a point that
  // costs at least k, lowers k * (a - g) by at most toll(b). Its body is the multiplication step
  // the verifier does not find by itself.
  lemma Drop(toll: int -> nat, k: nat, a: int, b: int, g: int)
    requires forall z :: toll(z) >= k
    requires a <= b + 1
    ensures k * (a - g) <= toll(b) + k * (b - g)
  {
    assert k * (a - g) <= k * (b - g + 1);
  }

  // Steep(s): s has two entries and the second is more than 3 above the first.
  predicate Steep(s: seq<int>)
  {
    |s| == 2 && s[1] - s[0] > 3
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` and a recursive call `L(s[1..]);` change the CONTEXT. The
  // attribute turns off Dafny's automatic induction, so the lemma knows nothing about shorter
  // sequences until you call it on one. The call (inside `if |s| > 0`, so s[1..] is shorter)
  // adds L's ensures at s[1..]: the induction hypothesis. Total(s) unfolds by itself to
  // s[0] + Total(s[1..]), which is why the call is on s[1..].
  lemma {:induction false} R1_atLeast(s: seq<nat>)
    requires forall i :: 0 <= i < |s| ==> s[i] >= 1
    ensures Total(s) >= |s|
  {
    if |s| > 0 {
      // ? assert Total(s[1..]) >= |s| - 1;
      R1_atLeast(s[1..]);   // ◀ R1
      // ? assert Total(s) == s[0] + Total(s[1..]);
    }
  }

  // R2 · a lemma call `L(e1, e2);` changes the CONTEXT: afterwards L's ensures hold at those
  // arguments. It also adds L's requires at those arguments to the GOAL LIST, at the call. One
  // call gives one instance, so two moves need two calls. Drop's fact is a multiplication
  // step: without the call, the verifier searches for it and gives up (out of resource).
  lemma R2_twoMoves(toll: int -> nat, k: nat, a: int, b: int, c: int, g: int)
    requires forall z :: toll(z) >= k
    requires a <= b + 1 && b <= c + 1
    ensures k * (a - g) <= toll(b) + toll(c) + k * (c - g)
  {
    // ? Drop(toll, k, b, a, g);
    Drop(toll, k, a, b, g);   // ◀ R2
    Drop(toll, k, b, c, g);   // ◀ R2
  }

  // R3 · an `exists` goal changes the GOAL: Dafny does not invent a witness for it. Assert the
  // predicate at a concrete value, `assert P(w);`, and the exists follows. The predicate is
  // named, so its call P(x) is the trigger: the assert gives the term P(w) that matches it.
  lemma R3_witness()
    ensures exists s :: Steep(s)
  {
    // ? assert exists s :: Steep(s);
    // ? assert Steep([0, 2]);
    assert Steep([0, 5]);   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a route that never drops more than one unit per move, through points that
  // each cost at least k, pays at least k for every unit it descends to g.
  //   induction on s[1..], as R1 (the route from s[1] on is a shorter Down1 route to g);
  //   one call of the one-move lemma at the first move (s[0], s[1]), as R2. Its requires
  //   s[0] <= s[1] + 1 is the forall of Down1(s) at i = 0.
  lemma {:induction false} W1_fare(toll: int -> nat, k: nat, s: seq<int>, g: int)
    requires forall z :: toll(z) >= k
    requires Down1(s) && s[|s| - 1] == g
    ensures k * (s[0] - g) <= Fare(toll, s)
  {
    if |s| > 1 {
      W1_fare(toll, k, s[1..], g);      // ◀ W1
      // ? assert k * (s[1] - g) <= Fare(toll, s[1..]);
      Drop(toll, k, s[0], s[1], g);     // ◀ W1
    }
  }
}
