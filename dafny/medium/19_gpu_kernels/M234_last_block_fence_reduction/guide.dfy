/* Guide for M234 (Last-block-done reduction needs a threadfence).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M234_last_block_fence_reduction/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M234` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a boarding line and a seat board (no tickets, no blocks, no fence).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, recursive functions, sequences and slices,
`forall` in specs, calling a lemma).
*/
module M234Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Passengers 0 .. n - 1 board a bus. line lists them in boarding order, each one once
  // (NoRepeats). Spot(line, p) is where p stands in the line: a recursive search with no
  // ensures. Closer(line) is the last one on, who closes the door.
  // A seat board shows one number per passenger: the live number if the update reached the
  // board (heard[p]), else the number from yesterday (cached[p]). Shown is what the board shows,
  // and Points adds up a sequence from the front.
  predicate NoRepeats(line: seq<int>) {
    forall i, j :: 0 <= i < |line| && 0 <= j < |line| && i != j ==> line[i] != line[j]
  }

  function Spot(line: seq<int>, p: int): int
    requires p in line
  {
    if line[0] == p then 0 else 1 + Spot(line[1..], p)
  }

  function Closer(line: seq<int>): int
    requires |line| >= 1
  {
    line[|line| - 1]
  }

  function Points(a: seq<int>): int { if |a| == 0 then 0 else a[0] + Points(a[1..]) }

  function Shown(live: seq<int>, cached: seq<int>, heard: seq<bool>): seq<int>
    requires |live| == |cached| == |heard|
  {
    seq(|heard|, p requires 0 <= p < |heard| => if heard[p] then live[p] else cached[p])
  }

  // A board that missed one update and shows the wrong total, while the closer's own number
  // (the last passenger, n - 1) got through.
  ghost predicate WrongBoard(n: int, live: seq<int>, cached: seq<int>, heard: seq<bool>) {
    n >= 1 && |live| == n && |cached| == n && |heard| == n && heard[n - 1]
    && Points(Shown(live, cached, heard)) != Points(live)
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call `R1_spot(line[1..], p);` changes the CONTEXT: it is the induction
  // hypothesis, the lemma's own ensures on the shorter line. Spot has no ensures, so the
  // verifier knows its value only by unfolding the body (about two levels). For a line of any
  // length, "Spot(line, p) is an index of line, and line holds p there" is an induction on the
  // line: when line[0] != p, Spot(line, p) is 1 + Spot(line[1..], p), and the call gives the
  // fact for line[1..]. The lemma carries {:induction false} so that you can see the step:
  // without the attribute, Dafny does this induction by itself and an empty body verifies.
  lemma {:induction false} R1_spot(line: seq<int>, p: int)
    requires p in line
    ensures 0 <= Spot(line, p) < |line| && line[Spot(line, p)] == p
  {
    // ? assert Spot(line, p) >= 0;
    if line[0] != p {
      R1_spot(line[1..], p);                      // ◀ R1
    }
  }

  // R2 · a call `R1_spot(line, p);` changes the CONTEXT: R1's ensures at p become known, so
  // Spot(line, p) is an index holding p. With no repeats in the line, the closer stands at the
  // last index n - 1 and nowhere else: two indices holding the same passenger are equal
  // (NoRepeats at the pair of indices, no step), so both directions of the iff follow. n is the
  // line's length, passed as a separate parameter.
  lemma R2_closer(line: seq<int>, n: int, p: int)
    requires n >= 1 && |line| == n && NoRepeats(line) && p in line
    ensures Spot(line, p) == n - 1 <==> p == Closer(line)
  {
    // ? assert line[Spot(line, p)] == p;
    R1_spot(line, p);                             // ◀ R2
    // ? assert Spot(line, p) < n - 1 || p == Closer(line);
  }

  // R3 · `forall p | R(p) ensures Q(p) { L1(p); L2(p); }` changes the CONTEXT: afterwards
  // `forall p :: R(p) ==> Q(p)` is known. Its body proves Q for an arbitrary p, and it may hold
  // several lemma calls; write the `ensures`: with more than one statement and no `ensures`,
  // Dafny warns "the conclusion of the body of this forall statement will not be known outside
  // the forall statement" (warnings count as errors here), and it gives you nothing afterwards.
  // Here Q is "p boarded before the closer": it needs R1 at p inside the body (an index below
  // |line|), and R1 at the closer (the index |line| - 1), inside the body or before the forall.
  // R2's iff alone is not enough: it says whether p stands at |line| - 1, not that p stands
  // below it (the probe).
  lemma R3_before_closer(line: seq<int>)
    requires |line| >= 1 && NoRepeats(line)
    ensures forall p :: p in line && p != Closer(line) ==> Spot(line, p) < Spot(line, Closer(line))
  {
    // ? forall p | p in line && p != Closer(line) ensures Spot(line, p) < Spot(line, Closer(line)) { R2_closer(line, |line|, p); }
    forall p | p in line && p != Closer(line) ensures Spot(line, p) < Spot(line, Closer(line)) { R1_spot(line, p); R1_spot(line, Closer(line)); }   // ◀ R3
  }

  // R4 · `assert s == t;` on sequences changes the CONTEXT. The verifier knows Shown(...)[p] ==
  // live[p] at every p (the probe), but a function of a whole sequence, such as Points, is
  // rewritten only once the two sequences are known EQUAL. The assert makes it compare them
  // element by element (extensionality); afterwards Points(Shown(...)) is Points(live).
  lemma R4_board_live(live: seq<int>, cached: seq<int>, heard: seq<bool>)
    requires |live| == |cached| == |heard|
    requires forall p :: 0 <= p < |heard| ==> heard[p]
    ensures Points(Shown(live, cached, heard)) == Points(live)
  {
    // ? assert forall p :: 0 <= p < |live| ==> Shown(live, cached, heard)[p] == live[p];
    assert Shown(live, cached, heard) == live;    // ◀ R4
  }

  // R5 · `assert P(c1, c2, ...);` before an `exists x, y, ... :: P(x, y, ...)` goal (a witness)
  // changes the CONTEXT. The verifier never invents a witness: it tries only terms already in
  // the proof, and the term must be the predicate the exists is about, P applied to the chosen
  // values. On literals it evaluates P (lengths, indexing, Shown, Points) by itself. One
  // passenger cannot be a witness: the only number on the board is the closer's, which is live
  // (the probe). Any values that work will do; this witness uses three passengers, with the
  // middle one's update lost.
  lemma R5_wrong_board()
    ensures exists n, live, cached, heard :: WrongBoard(n, live, cached, heard)
  {
    // ? assert WrongBoard(1, [5], [0], [true]);
    assert WrongBoard(3, [3, 1, 4], [3, 9, 4], [true, false, true]);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: the closer's board is right. The board heard the closer and every passenger
  // who boarded before the closer. By R1 at p and at the closer (inside a forall statement, R3),
  // that is every passenger; then the board shows only live numbers, and one extensionality step
  // (R4) gives the total.
  lemma W1_closer_board(line: seq<int>, live: seq<int>, cached: seq<int>, heard: seq<bool>)
    requires |line| >= 1 && NoRepeats(line)
    requires |live| == |line| && |cached| == |line| && |heard| == |line|
    requires forall p :: 0 <= p < |line| ==> p in line
    requires forall p :: 0 <= p < |line| && (p == Closer(line) || Spot(line, p) < Spot(line, Closer(line))) ==> heard[p]
    ensures Points(Shown(live, cached, heard)) == Points(live)
  {
    forall p | 0 <= p < |line| ensures heard[p] { R1_spot(line, p); R1_spot(line, Closer(line)); }   // ◀ W1
    assert Shown(live, cached, heard) == live;    // ◀ W1
  }
}
