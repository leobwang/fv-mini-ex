/* Guide for H153 (Sensor timestamp pairing: valid, injective, maximal).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/22_robot_planning_and_supervisory_control/H153_timestamp_sync_maximal/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H153` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (odometer readings and a log of
waypoint ids, not timestamp streams and pairs).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` and `for` loops with
invariants, sequences, `forall` and `exists` in specs).
*/
module H153Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // NonDec(s): the readings s never go down, stated pair by pair (each reading is at least the one
  // before it). An odometer gives such readings. The verifier knows only the consecutive pairs
  // from it; a fact about two readings far apart needs R1.
  // Logged(s, v): the value v occurs somewhere in the log s. It is a ghost predicate whose body is
  // an `exists`, like the exercise's UsedA and UsedB.
  predicate NonDec(s: seq<int>)
  {
    forall k :: 0 <= k < |s| - 1 ==> s[k] <= s[k + 1]
  }

  ghost predicate Logged(s: seq<int>, v: int)
  {
    exists k :: 0 <= k < |s| && s[k] == v
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call changes the CONTEXT: the lemma's `ensures` at the smaller argument
  // becomes known (the induction hypothesis). NonDec speaks about neighbours only, so
  // "s[x] <= s[y] for x <= y" is an induction on the distance y - x: the call at (x, y - 1) gives
  // s[x] <= s[y - 1], and NonDec at k = y - 1 gives the last link. `decreases y - x` is the
  // measure the call lowers.
  lemma R1_chain(s: seq<int>, x: nat, y: nat)
    requires NonDec(s) && x <= y < |s|
    ensures s[x] <= s[y]
    decreases y - x
  {
    if x < y {
      // ? assert s[y - 1] <= s[y];
      // ? assert s[x] <= s[y - 1];
      R1_chain(s, x, y - 1);   // ◀ R1
    }
  }

  // R2 · `var k :| P(k);` changes the CONTEXT: a known `exists k :: P(k)` becomes a name k with
  // P(k) known. Then the goal `exists` for the longer log needs a witness term: asserting
  // (s + [w])[k] == s[k] puts the term (s + [w])[k] into the proof, and the verifier matches it.
  lemma R2_keep(s: seq<int>, w: int, v: int)
    requires Logged(s, v)
    ensures Logged(s + [w], v)
  {
    var k :| 0 <= k < |s| && s[k] == v;
    // ? assert Logged(s + [w], v);
    assert (s + [w])[k] == s[k];   // ◀ R2
  }

  // R3 · `forall v | R(v) { L(v); }` changes the CONTEXT: a lemma proved for one v becomes a fact
  // for every v with R(v), here "every logged value stays logged after an append".
  lemma R3_keepAll(s: seq<int>, w: int)
    ensures forall v :: Logged(s, v) ==> Logged(s + [w], v)
  {
    forall v | Logged(s, v) { R2_keep(s, w, v); }   // ◀ R3
  }

  // R4 · `assert P(t);` before an `exists` goal changes the CONTEXT: the verifier never invents a
  // witness, so the new last element needs its term (s + [w])[|s|] mentioned.
  lemma R4_newLast(s: seq<int>, w: int)
    ensures Logged(s + [w], w)
  {
    assert (s + [w])[|s|] == w;   // ◀ R4
  }

  // R5 · a bound invariant on what was appended changes the GOAL LIST. To keep "the indices in r
  // strictly increase" when i is appended, the verifier must know that every index already in r
  // is below i. Nothing else says so: the loop forgets everything it changed except its
  // invariants.
  method R5_evenIndices(s: seq<int>) returns (r: seq<nat>)
    ensures forall k :: 0 <= k < |r| ==> r[k] < |s| && s[r[k]] % 2 == 0
    ensures forall k :: 0 <= k < |r| - 1 ==> r[k] < r[k + 1]
  {
    r := [];
    for i := 0 to |s|
      invariant forall k :: 0 <= k < |r| ==> r[k] < i                         // ◀ R5
      invariant forall k :: 0 <= k < |r| ==> r[k] < |s| && s[r[k]] % 2 == 0
      invariant forall k :: 0 <= k < |r| - 1 ==> r[k] < r[k + 1]
    {
      if s[i] % 2 == 0 {
        r := r + [i];
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: a skip fact. p[i] is below q[j] and q never goes down, so p[i] equals no reading
  // of q from j on. A forall statement whose body is the R1 lemma at (j, y) gives every y at once.
  lemma W1_skip(p: seq<int>, q: seq<int>, i: nat, j: nat)
    requires NonDec(q) && i < |p| && j < |q| && p[i] < q[j]
    ensures forall y :: j <= y < |q| ==> p[i] != q[y]
  {
    forall y | j <= y < |q| { R1_chain(q, j, y); }   // ◀ W1
  }

  // W2 · two pointers: do two odometer logs share no reading? One pointer per log; when the
  // readings differ, the smaller one can equal nothing later in the other log (W1), so its pointer
  // moves on. The invariant covers every pair with at least one index already passed:
  //   x < i (p[x] is done) OR y < j (q[y] is done).
  // When the loop stops, one pointer is at the end of its log, so every pair is covered.
  method W2_disjoint(p: seq<int>, q: seq<int>) returns (r: bool)
    requires NonDec(p) && NonDec(q)
    ensures r <==> forall x, y :: 0 <= x < |p| && 0 <= y < |q| ==> p[x] != q[y]
  {
    var i, j := 0, 0;
    while i < |p| && j < |q|
      invariant forall x, y :: 0 <= x < |p| && 0 <= y < |q| && (x < i || y < j) ==> p[x] != q[y]   // ◀ W2
    {
      if p[i] == q[j] { return false; }
      if p[i] < q[j] {
        // ? assert forall y :: j <= y < |q| ==> p[i] != q[y];
        W1_skip(p, q, i, j);   // ◀ W2
        i := i + 1;
      } else {
        W1_skip(q, p, j, i);   // ◀ W2
        j := j + 1;
      }
    }
    return true;
  }
}
