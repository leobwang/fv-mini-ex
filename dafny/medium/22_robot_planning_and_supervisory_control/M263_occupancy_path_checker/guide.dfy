/* Guide for M263 (Occupancy-grid path checker).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole statement (an `if`) shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M263_occupancy_path_checker/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M263` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a height map and waypoints, not
an occupancy grid and cells).
Assumed: Dafny basics (methods, `requires`/`ensures`, datatypes, sequences, `for` loops with
invariants, `forall` in specs).
*/
module M263Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A height map h: array2<int> (h.Length0 by h.Length1 entries) and waypoints Pos(x, y).
  // Below(h, q, cap): q lies inside the map and its height is at most cap. It is a ghost
  // predicate that reads the array h, like the exercise's Free: specs, invariants and asserts may
  // use it, code may not, so the code below reads h itself.
  // Gentle(a, b): two heights differ by at most 1. It is an ordinary predicate, so code may call it.
  datatype Pos = Pos(x: int, y: int)

  ghost predicate Below(h: array2<int>, q: Pos, cap: int)
    reads h
  {
    0 <= q.x < h.Length0 && 0 <= q.y < h.Length1 && h[q.x, q.y] <= cap
  }

  predicate Gentle(a: int, b: int)
  {
    -1 <= b - a <= 1
  }

  // ==== Part R ===============================================================================

  // R1 · an index (`q[0]`, and `h[i, j]` on an array2) changes the GOAL LIST: each one adds the
  // goal that it is in range. `q[0]` needs 0 < |q|; `h[i, j]` needs two goals, index 0
  // (0 <= i < h.Length0) and index 1 (0 <= j < h.Length1). An early `if … { return …; }` in
  // front supplies them: after it, the negation of its condition is known. The two probes show
  // the array2 bounds unknown before the bounds test and known after it.
  method R1_guard(h: array2<int>, q: seq<Pos>, cap: int) returns (b: bool)
    ensures b <==> |q| >= 1 && Below(h, q[0], cap)
  {
    if |q| == 0 { return false; }   // ◀ R1
    var z := q[0];
    // ? assert 0 <= z.x < h.Length0;
    if !(0 <= z.x < h.Length0 && 0 <= z.y < h.Length1) { return false; }
    // ? assert 0 <= z.x < h.Length0 && 0 <= z.y < h.Length1;
    b := h[z.x, z.y] <= cap;
  }

  // R2 · `if c { return i; }` inside a loop changes the GOAL LIST: at that `return` every
  // postcondition is a goal right there, with k = i, and the invariant is not checked on that
  // pass. Code after it knows !c. So "k is the first bad position" is two facts: the invariant
  // "every element before i is good" (the prefix postcondition with k replaced by i) gives the
  // prefix, and the test that just failed gives "element i is bad". After the loop, i = |hs|.
  method R2_firstAbove(hs: seq<int>, cap: int) returns (k: nat)
    ensures k <= |hs|
    ensures forall j :: 0 <= j < k ==> hs[j] <= cap
    ensures k < |hs| ==> hs[k] > cap
  {
    for i := 0 to |hs|
      invariant forall j :: 0 <= j < i ==> hs[j] <= cap   // ◀ R2
    {
      // ? assert hs[i] <= cap;
      if hs[i] > cap { return i; }
      // ? assert forall j :: 0 <= j < i + 1 ==> hs[j] <= cap;
    }
    return |hs|;
  }

  // R3 · a pair invariant changes the GOAL LIST like R2's. A scan of consecutive pairs meets the
  // pair (i - 1, i) when it reaches i, so after the pass at i every pair inside hs[..i + 1] is
  // checked. The invariant is the pair postcondition with k replaced by i:
  // `forall j :: 0 <= j < i - 1 ==> Gentle(hs[j], hs[j + 1])`; the verifier matches the new pair
  // (i - 1, i) with the shape (j, j + 1) by itself. The guard `i > 0 &&` keeps hs[i - 1] in range
  // on the first pass (R1).
  method R3_firstSteep(hs: seq<int>) returns (k: nat)
    ensures k <= |hs|
    ensures forall j :: 0 <= j < k - 1 ==> Gentle(hs[j], hs[j + 1])
    ensures k < |hs| ==> 0 < k && !Gentle(hs[k - 1], hs[k])
  {
    for i := 0 to |hs|
      invariant forall j :: 0 <= j < i - 1 ==> Gentle(hs[j], hs[j + 1])   // ◀ R3
    {
      // ? if !Gentle(hs[i - 1], hs[i]) { return i; }
      if i > 0 && !Gentle(hs[i - 1], hs[i]) { return i; }
    }
    // ? assert forall j :: 0 <= j < |hs| - 1 ==> Gentle(hs[j], hs[j + 1]);
    return |hs|;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the first waypoint of a route that is off the map or higher than cap.
  //   invariant: every waypoint before i is Below (R2);
  //   in the body: return i if the waypoint is off the map, BEFORE reading h (R1);
  //   then return i if it is too high.
  method W1_firstHigh(h: array2<int>, q: seq<Pos>, cap: int) returns (k: nat)
    ensures k <= |q|
    ensures forall j :: 0 <= j < k ==> Below(h, q[j], cap)
    ensures k < |q| ==> !Below(h, q[k], cap)
  {
    for i := 0 to |q|
      invariant forall j :: 0 <= j < i ==> Below(h, q[j], cap)                 // ◀ W1
    {
      var z := q[i];
      if !(0 <= z.x < h.Length0 && 0 <= z.y < h.Length1) { return i; }
      if h[z.x, z.y] > cap {
        // ? assert !Below(h, z, cap);
        return i;
      }
    }
    return |q|;
  }
}
