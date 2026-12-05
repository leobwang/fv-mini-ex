/* Guide for M221 (Dateline virtual lanes break the ring cycle).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M221_ring_dateline_virtual_lanes/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M221` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no links, lanes or routes).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences, datatypes, recursion).
*/
module M221Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A theater seat: row, then column. Key(p, W) numbers the seats row by row, W seats per row.
  datatype Seat = Seat(row: nat, col: nat)

  function Key(p: Seat, W: int): int
  {
    p.row * W + p.col
  }

  // Climb(x, k) = [x, x + 1, ..., x + k - 1], built one element at a time from the front.
  function Climb(x: int, k: nat): seq<int>
    decreases k
  {
    if k == 0 then [] else [x] + Climb(x + 1, k - 1)
  }

  // Dial(x, k, top): k readings of a dial that counts up from x and goes back to 0 after top.
  function Dial(x: int, k: nat, top: int): seq<int>
    decreases k
  {
    if k == 0 then [] else [x] + Dial(if x == top then 0 else x + 1, k - 1, top)
  }

  // Then(s, a, b): somewhere in s, b comes right after a.
  ghost predicate Then(s: seq<int>, a: int, b: int)
  {
    exists j :: 0 <= j < |s| - 1 && s[j] == a && s[j + 1] == b
  }

  // ==== Part R ===============================================================================

  // R1 · a two-level key `row * W + col` changes the CONTEXT: with 0 <= col < W, a higher row
  // beats every column of a lower row, so seats are ordered row first, column second, as one int.
  // `row * W` multiplies two variables (nonlinear arithmetic). With the row known to be 0 or 1 the
  // verifier handles it; with a symbolic row it can run out of resources. The last probe: the order
  // fails once a column reaches W.
  method R1_key(W: int, p: Seat, q: Seat)
    requires 1 <= W && p.col < W && q.col < W
  {
    // ? assert Key(Seat(1, 0), W) > Key(Seat(0, W - 1), W);
    // ? assert p.row == 0 && q.row == 1 ==> Key(p, W) < Key(q, W);
    // ? assert p.row < q.row ==> Key(p, W) < Key(q, W);
    // ? assert Key(Seat(0, W), W) < Key(Seat(1, 0), W);
  }

  // R2 · `{:induction false}` plus a recursive lemma call changes the CONTEXT. Dafny would
  // otherwise induct by itself; with the attribute, the lemma's own ensures at k - 1 is known only
  // after the call. The call's arguments are those of Climb's own recursive call, so the
  // hypothesis speaks about exactly the tail Climb(x, k) is built from. The ensures speaks about
  // every index j at once, and about the length (an index needs it).
  lemma {:induction false} R2_climb(x: int, k: nat)
    ensures |Climb(x, k)| == k
    ensures forall j :: 0 <= j < k ==> Climb(x, k)[j] == x + j
    decreases k
  {
    // ? assert k > 0 ==> Climb(x, k)[0] == x;
    if k > 0 {
      R2_climb(x + 1, k - 1);   // ◀ R2
    }
  }

  // R3 · a `requires` that rules out the reset changes the CONTEXT. Dial(x, k, top) counts
  // x, x + 1, ... only while it does not pass top. The requires says the run never gets there, and
  // it holds again at the recursive call (x + 1 with k - 1), so the induction goes through. Without
  // it the closed form is false (Dial(top, 2, top) is [top, 0]).
  lemma {:induction false} R3_no_reset(x: int, k: nat, top: int)
    requires 0 <= x
    requires x + k <= top + 1   // ◀ R3
    ensures |Dial(x, k, top)| == k
    ensures forall j :: 0 <= j < k ==> Dial(x, k, top)[j] == x + j
    decreases k
  {
    if k > 0 {
      R3_no_reset(if x == top then 0 else x + 1, k - 1, top);
    }
  }

  // R4 · `x, k :| P(x, k);` changes the CONTEXT. From a known `exists x, k :: P(x, k)` it picks one
  // such pair and names it; afterwards P(x, k) is known and nothing else about x and k. A lemma
  // can then be called at x and k. Here x and k are declared first (as 0) only so that the file
  // still resolves with the step commented out; usually you write `var x: int, k: nat :| P(x, k);`.
  ghost predicate SomeRun(v: int, top: int)
  {
    exists x: int, k: nat :: 0 <= x && x + k <= top + 1 && v in Dial(x, k, top)
  }

  lemma R4_name(v: int, top: int)
    requires SomeRun(v, top)
    ensures v <= top
  {
    var x: int, k: nat := 0, 0;
    x, k :| 0 <= x && x + k <= top + 1 && v in Dial(x, k, top);   // ◀ R4
    // ? assert v in Dial(x, k, top);
    R3_no_reset(x, k, top);
  }

  // R5 · `assert s[i] == a && s[i + 1] == b;` before a nested exists goal changes the CONTEXT. The
  // verifier never invents a witness: it tries only terms already in the proof. Here the goal is
  // an exists over x with Then (an exists over an index) inside. The indexed terms Climb(4, 3)[1]
  // and Climb(4, 3)[2] give both: x = 4 and the index 1. Knowing the whole sequence is not enough.
  lemma R5_witness()
    ensures exists x :: 0 <= x < 10 && Then(Climb(x, 3), 5, 6)
  {
    // ? assert Climb(4, 3) == [4, 5, 6];
    // ? assert Then(Climb(4, 3), 5, 6);
    assert Climb(4, 3)[1] == 5 && Climb(4, 3)[2] == 6;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R3: one dial reading comes right before another, on some run that never resets.
  // Name the run with `:|`, then call R3's lemma on it: its closed form covers every index, so the
  // index inside Then needs no name.
  ghost predicate Before(a: int, b: int, top: int)
  {
    exists x: int, k: nat :: 0 <= x && x + k <= top + 1 && Then(Dial(x, k, top), a, b)
  }

  lemma W1_before(a: int, b: int, top: int)
    requires Before(a, b, top)
    ensures a < b
  {
    var x: int, k: nat :| 0 <= x && x + k <= top + 1 && Then(Dial(x, k, top), a, b);
    // ? assert a < b;
    R3_no_reset(x, k, top);   // ◀ W1
  }

  // W2 · R5 on the reset: without R3's requires, a run can go from top back to 0. The witness
  // is a run of two readings that is exactly that step.
  lemma W2_reset(top: int)
    requires 1 <= top
    ensures exists x: int, k: nat :: 0 <= x && Then(Dial(x, k, top), top, 0)
  {
    assert Dial(top, 2, top)[0] == top && Dial(top, 2, top)[1] == 0;   // ◀ W2
  }
}
