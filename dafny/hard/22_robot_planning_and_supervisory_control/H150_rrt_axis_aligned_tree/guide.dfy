/* Guide for H150 (RRT whose every edge is collision-free).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/22_robot_planning_and_supervisory_control/H150_rrt_axis_aligned_tree/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H150` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (prices, time windows, a version
history and an admission queue, not points, boxes and trees).
Assumed: Dafny basics (methods, `requires`/`ensures`, datatypes, sequences and slices, `for` and
`while` loops with invariants, ghost functions), and M263's first-bad scan with `return i`.
*/
module H150Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Cheapest(ps): the least index of a smallest price in ps. A ghost function that peels off the
  // LAST element, like the exercise's Nearest: specs, invariants and asserts may use it, code may
  // not, so W1 computes it with a loop.
  ghost function Cheapest(ps: seq<int>): nat
    requires |ps| >= 1
    ensures Cheapest(ps) < |ps|
    decreases |ps|
  {
    if |ps| == 1 then 0
    else
      var j := Cheapest(ps[..|ps| - 1]);
      if ps[|ps| - 1] < ps[j] then |ps| - 1 else j
  }

  // A time window [lo, hi] of integer ticks. Clash(a, b): some tick lies in both windows. It is
  // ghost because it quantifies over all ticks, like the exercise's Hits. Overlap is its
  // compiled test, and OverlapIff (proved below, like the exercise's given lemma) says they agree.
  datatype Win = Win(lo: int, hi: int)

  predicate During(t: int, w: Win) { w.lo <= t <= w.hi }

  ghost predicate Clash(a: Win, b: Win) { exists t :: During(t, a) && During(t, b) }

  predicate Overlap(a: Win, b: Win)
  {
    (if a.lo < b.lo then b.lo else a.lo) <= (if a.hi < b.hi then a.hi else b.hi)
  }

  lemma OverlapIff(a: Win, b: Win)
    ensures Overlap(a, b) <==> Clash(a, b)
  {
    if Overlap(a, b) {
      var t := if a.lo < b.lo then b.lo else a.lo;
      assert During(t, a) && During(t, b);
    }
  }

  // A version history: version v > 0 was edited from the earlier version prev[v]; version 0 is
  // the first one. (Like a parent array.)
  ghost predicate History(prev: seq<nat>)
  {
    |prev| >= 1 && forall u :: 0 < u < |prev| ==> prev[u] < u
  }

  // EditOf(prev, u, w): version w exists and was edited from version u. A named predicate, like
  // the exercise's EdgeFree: a pair invariant over it is matched on the pair (line[i], line[i + 1]).
  ghost predicate EditOf(prev: seq<nat>, u: nat, w: nat) { w < |prev| && prev[w] == u }

  // An admission queue: a ghost step Admit (keep x only if it is positive), its compiled twin
  // AdmitM (a method whose ensures is the ghost step), and the ghost fold Fill over a sequence of
  // arrivals, peeling off the LAST one, like the exercise's ExtendT, Extend and Grow.
  ghost function Admit(q: seq<int>, x: int): seq<int> { if x > 0 then q + [x] else q }

  ghost function Fill(xs: seq<int>): seq<int>
    decreases |xs|
  {
    if |xs| == 0 then [] else Admit(Fill(xs[..|xs| - 1]), xs[|xs| - 1])
  }

  method AdmitM(q: seq<int>, x: int) returns (r: seq<int>)
    ensures r == Admit(q, x)
  {
    if x > 0 { r := q + [x]; } else { r := q; }
  }

  datatype Found = NotFound | FoundAt(pos: nat)

  // ==== Part R ===============================================================================

  // R1 · `assert s[..i + 1][..i] == s[..i];` changes the CONTEXT. To unfold Cheapest(ps[..i + 1])
  // one element, the verifier needs "ps[..i + 1] without its last element is ps[..i]". It does not
  // see that by itself: the assert makes it compare the two sequences element by element
  // (extensionality), and afterwards Cheapest(ps[..i + 1]) unfolds to Cheapest(ps[..i]) and ps[i].
  lemma R1_unfold(ps: seq<int>, i: nat)
    requires 1 <= i < |ps|
    ensures Cheapest(ps[..i + 1]) == (if ps[i] < ps[Cheapest(ps[..i])] then i else Cheapest(ps[..i]))
  {
    // ? assert ps[..i + 1][i] == ps[i];
    assert ps[..i + 1][..i] == ps[..i];   // ◀ R1
  }

  // R2 · `assert s[..|s|] == s;` changes the CONTEXT. A loop invariant about a prefix gives, after
  // the loop, a fact about Cheapest(ps[..|ps|]). The postcondition is about Cheapest(ps): another
  // term, until extensionality makes the verifier compare ps[..|ps|] with ps.
  lemma R2_whole(ps: seq<int>, j: nat)
    requires |ps| >= 1 && j == Cheapest(ps[..|ps|])
    ensures j == Cheapest(ps)
  {
    assert ps[..|ps|] == ps;   // ◀ R2
  }

  // R3 · a call to a given lemma `L(a, b);` changes the CONTEXT: its ensures at (a, b) becomes
  // known. Here OverlapIff turns the compiled test Overlap(a, b) into the ghost fact Clash(a, b)
  // and back. Without the call the verifier does not connect the two: the exists in Clash needs
  // a witness, and the lemma's proof supplies it once, for every caller.
  method R3_clash(a: Win, b: Win) returns (c: bool)
    ensures c <==> Clash(a, b)
  {
    // ? assert Overlap(a, b) ==> Clash(a, b);
    OverlapIff(a, b);   // ◀ R3
    c := Overlap(a, b);
  }

  // R4 · a local's type is INFERRED from all its uses, and that changes the CONTEXT. `var c := v;`
  // with v: nat makes c a nat, unless some use forces int: here `c < |prev|` compares c with an
  // int (|prev|), so Dafny infers c: int, and 0 <= c is no longer known inside the loop. Either
  // state 0 <= c as an invariant (the step) or declare `var c: nat := v;` (R4b). R4b also shows
  // what Dafny knows by itself about a nat counter it guessed as the loop's measure: it never
  // exceeds its value on entry, so c <= v < |prev| needs no invariant.
  method R4_hops(prev: seq<nat>, v: nat) returns (h: nat)
    requires History(prev) && v < |prev|
  {
    var c := v;
    h := 0;
    while c != 0
      invariant 0 <= c   // ◀ R4
      invariant c < |prev|
    {
      c := prev[c];
      h := h + 1;
    }
  }

  method R4b_hops(prev: seq<nat>, v: nat) returns (h: nat)
    requires History(prev) && v < |prev|
  {
    var c: nat := v;
    h := 0;
    while c != 0
    {
      // ? assert c <= v && c < |prev|;
      c := prev[c];
      h := h + 1;
    }
  }

  // R5 · `line := [x] + line;` (prepend) changes the CONTEXT: the new line has x at index 0 and the
  // old element i at index i + 1. A walk back along prev builds the line of versions from 0 to v
  // by prepending, so the pair invariant "each version in the line was edited from the one before
  // it" (the second ensures, as is) gains exactly one new pair (0, 1) per pass, and the verifier
  // shifts the old pairs by one index by itself. A second invariant says where the line starts
  // (at c) and ends (at v); after the loop c == 0.
  method R5_lineage(prev: seq<nat>, v: nat) returns (line: seq<nat>)
    requires History(prev) && v < |prev|
    ensures |line| >= 1 && line[0] == 0 && line[|line| - 1] == v
    ensures forall i :: 0 <= i < |line| - 1 ==> EditOf(prev, line[i], line[i + 1])
  {
    var c: nat := v;
    line := [v];
    while c != 0
      invariant |line| >= 1 && line[0] == c && line[|line| - 1] == v   // ◀ R5
      invariant forall i :: 0 <= i < |line| - 1 ==> EditOf(prev, line[i], line[i + 1])   // ◀ R5
    {
      line := [prev[c]] + line;
      // ? assert EditOf(prev, line[0], line[1]);
      c := prev[c];
    }
  }

  // R6 · `returns (m: int, ghost at: nat)` changes the GOAL: the ensures may now speak about at, a
  // second result that exists only for the verifier. Here at is the evidence that the lowest price
  // m really is one of the prices, and says which one. The body assigns at like any variable, next
  // to the compiled value it describes; the invariant ties the two together. Compiled code may not
  // read at, and it is erased. A caller takes both results: `var m, _ := R6_lowest(ps);`.
  method R6_lowest(ps: seq<int>) returns (m: int, ghost at: nat)
    requires |ps| >= 1
    ensures at < |ps| && m == ps[at]
    ensures forall i :: 0 <= i < |ps| ==> m <= ps[i]
  {
    m, at := ps[0], 0;
    for i := 1 to |ps|
      invariant at < |ps| && m == ps[at]   // ◀ R6
      invariant forall h :: 0 <= h < i ==> m <= ps[h]
    {
      if ps[i] < m {
        m := ps[i];
        at := i;   // ◀ R6
      }
    }
    // ? assert m in ps;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the compiled Cheapest, in one pass that keeps j, the best index so far.
  //   invariant: j is Cheapest of the part already scanned;
  //   in the body: unfold Cheapest one element (R1), then move j only on a STRICTLY smaller price
  //   (a tie keeps the earlier index, as Cheapest does);
  //   after the loop: turn ps[..|ps|] into ps (R2).
  method W1_cheapest(ps: seq<int>) returns (j: nat)
    requires |ps| >= 1
    ensures j == Cheapest(ps)
  {
    j := 0;
    for i := 1 to |ps|
      invariant j == Cheapest(ps[..i])   // ◀ W1
    {
      assert ps[..i + 1][..i] == ps[..i];   // ◀ W1
      if ps[i] < ps[j] { j := i; }
    }
    // ? assert j == Cheapest(ps[..|ps|]);
    // ? assert j == Cheapest(ps);
    assert ps[..|ps|] == ps;   // ◀ W1
  }

  // W2 · R3 + M263's first-bad scan: the first blackout window in bs that clashes with w.
  //   invariant: no window before i clashes (index form);
  //   in the body: the R3 call at bs[i], then return i if Overlap says they meet.
  method W2_firstClash(w: Win, bs: seq<Win>) returns (k: nat)
    ensures k <= |bs|
    ensures forall j :: 0 <= j < k ==> !Clash(w, bs[j])
    ensures k < |bs| ==> Clash(w, bs[k])
  {
    for i := 0 to |bs|
      invariant forall j :: 0 <= j < i ==> !Clash(w, bs[j])   // ◀ W2
    {
      OverlapIff(w, bs[i]);   // ◀ W2
      if Overlap(w, bs[i]) { return i; }
    }
    return |bs|;
  }

  // W3 · R1 + R2 with a ghost fold: feed the arrivals to the queue one at a time and stop at the
  // first admitted value above cap. NotFound must mean: no value of Fill(xs), the queue after ALL
  // arrivals, is above cap.
  //   invariants: q is the fold over the arrivals so far; no value in q is above cap;
  //   in the body: the R1 step for xs, the compiled step AdmitM, then test only the LAST value of
  //   the new queue (when x was refused, the queue did not change and its last value is an old
  //   one, already known to be fine);
  //   after the loop: the R2 step for xs.
  method W3_firstBig(xs: seq<int>, cap: int) returns (res: Found)
    ensures res.FoundAt? ==> res.pos < |xs| && xs[res.pos] > cap
    ensures res.NotFound? ==> forall k :: 0 <= k < |Fill(xs)| ==> Fill(xs)[k] <= cap
  {
    var q: seq<int> := [];
    for i := 0 to |xs|
      invariant q == Fill(xs[..i])   // ◀ W3
      invariant forall k :: 0 <= k < |q| ==> q[k] <= cap   // ◀ W3
    {
      assert xs[..i + 1][..i] == xs[..i];   // ◀ W3
      var q2 := AdmitM(q, xs[i]);
      if |q2| > 0 && q2[|q2| - 1] > cap { return FoundAt(i); }
      q := q2;
    }
    assert xs[..|xs|] == xs;   // ◀ W3
    return NotFound;
  }
}
