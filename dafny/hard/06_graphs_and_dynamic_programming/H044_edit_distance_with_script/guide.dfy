/* Guide for H044 (Edit distance with an optimal script).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H044_edit_distance_with_script/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H044` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no edit scripts, no edit
distance, no table of it).
Assumed: Dafny basics (methods, lemmas, `for` loops with invariants, sequences and slices,
`{:induction false}` with a recursive call), 2-D arrays and nested loops over a table (H042),
datatypes with `match`.
*/
module H044Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A robot on the number line runs a list of commands: Inc moves it from x to x + 1, Dec to
  // x - 1, Stay leaves it at x. Drives(cs, x, y): the commands cs, run in order, take it from x
  // to y. Like the exercise's Edits it is RELATIONAL (it says whether a run fits x and y, it
  // computes nothing) and it peels off the FIRST command. Moves(cs) counts the commands that move.
  // Gap(x, y) is the distance |y - x|.
  datatype Cmd = Inc | Dec | Stay

  ghost predicate Drives(cs: seq<Cmd>, x: int, y: int) {
    if |cs| == 0 then x == y
    else match cs[0]
      case Inc => Drives(cs[1..], x + 1, y)
      case Dec => Drives(cs[1..], x - 1, y)
      case Stay => Drives(cs[1..], x, y)
  }

  ghost function Moves(cs: seq<Cmd>): nat {
    if |cs| == 0 then 0 else (if cs[0].Stay? then 0 else 1) + Moves(cs[1..])
  }

  function Gap(x: int, y: int): nat { if x <= y then y - x else x - y }

  // Total(s): the sum of the entries of s, peeling off the FIRST entry.
  ghost function Total(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Total(s[1..]) }

  // Lcp(s, t): the length of the longest common prefix of s and t (how many leading entries agree).
  ghost function Lcp(s: seq<int>, t: seq<int>): nat {
    if |s| == 0 || |t| == 0 || s[0] != t[0] then 0 else 1 + Lcp(s[1..], t[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `match cs[0] { case … }` with one recursive lemma call per case changes the CONTEXT.
  // In each case the verifier knows which command comes first, so Drives(cs, x, y) and
  // Moves(cs) unfold to that command's line: in case Inc, Drives(cs[1..], x + 1, y) is known.
  // The lemma carries {:induction false}, so its own ensures at the shorter list is known only
  // after the call on cs[1..] (the induction hypothesis). Every case needs its own call, at the
  // arguments that case's line of Drives mentions.
  lemma {:induction false} R1_match(cs: seq<Cmd>, x: int, y: int)
    requires Drives(cs, x, y)
    ensures Moves(cs) >= Gap(x, y)
    decreases |cs|
  {
    if |cs| > 0 {
      match cs[0]
      case Inc =>
        // ? assert Drives(cs[1..], x + 1, y);
        // ? assert Moves(cs[1..]) >= Gap(x + 1, y);
        R1_match(cs[1..], x + 1, y);       // ◀ R1
      case Dec =>
        R1_match(cs[1..], x - 1, y);       // ◀ R1
      case Stay =>
        // ? assert Moves(cs) == Moves(cs[1..]);
        R1_match(cs[1..], x, y);           // ◀ R1
    }
  }

  // R2 · `for i := hi downto lo` with an invariant over the part already done, `i <= k <= |s|`,
  // changes the GOAL LIST. The loop runs i = hi - 1 down to lo, so the done part grows to the
  // LEFT: the invariant must hold at i = hi before the first pass (here the border entry |s|,
  // written before the loop), and one pass must extend it to i. A function that peels off the
  // FIRST entry unfolds on a suffix with no step: Total(s[i..]) is s[i] + Total(s[i + 1..]).
  method R2_downto(s: seq<int>) returns (c: array<int>)
    ensures c.Length == |s| + 1
    ensures forall k :: 0 <= k <= |s| ==> c[k] == Total(s[k..])
  {
    c := new int[|s| + 1];
    c[|s|] := 0;                                                         // ◀ R2
    for i := |s| downto 0
      invariant forall k :: i <= k <= |s| ==> c[k] == Total(s[k..])     // ◀ R2
    {
      // ? assert 0 <= i < |s|;
      // ? assert s[i..][1..] == s[i + 1..];
      // ? assert Total(s[i..]) == s[i] + Total(s[i + 1..]);
      c[i] := s[i] + c[i + 1];
    }
  }

  // R3 · nested downto loops over a table changes the CONTEXT. The inner loop writes M, so at its
  // head every cell is forgotten except what its own invariants say. The rows already done (below
  // row r) must be restated in the inner loop, for p > r; then a cell of row r + 1 can be read
  // while row r is computed, and the outer invariant comes back at the end of the pass.
  method R3_nested(M: array2<int>)
    modifies M
    ensures forall r, c :: 0 <= r < M.Length0 && 0 <= c < M.Length1 ==> M[r, c] == 10 * r + c
  {
    for r := M.Length0 downto 0
      invariant forall p, q :: r <= p < M.Length0 && 0 <= q < M.Length1 ==> M[p, q] == 10 * p + q
    {
      for c := M.Length1 downto 0
        invariant forall p, q :: r < p < M.Length0 && 0 <= q < M.Length1 ==> M[p, q] == 10 * p + q   // ◀ R3
        invariant forall q :: c <= q < M.Length1 ==> M[r, q] == 10 * r + q
      {
        // ? assert r + 1 < M.Length0 ==> M[r + 1, c] == 10 * (r + 1) + c;
        M[r, c] := 10 * r + c;
      }
    }
  }

  // R4 · `decreases e` on a recursive method changes the GOAL LIST: every recursive call must make
  // e smaller (and e stays >= 0). Without it Dafny compares the parameters in order, and a call
  // that increases r or c fails. Here either index moves toward its end, so the measure is the
  // sum of both distances to the end: each call lowers it by one.
  method R4_corner(r: nat, c: nat, R: nat, C: nat) returns (k: nat)
    requires r <= R && c <= C
    ensures k == (R - r) + (C - c)
    decreases (R - r) + (C - c)          // ◀ R4
  {
    if r < R {
      k := R4_corner(r + 1, c, R, C);
      k := k + 1;
    } else if c < C {
      k := R4_corner(r, c + 1, R, C);
      k := k + 1;
    } else {
      k := 0;
    }
  }

  // R5 · putting one element in front, `[x] + rest`, changes the CONTEXT: the verifier knows
  // ([x] + rest)[0] == x and ([x] + rest)[1..] == rest with no step, so a predicate or function
  // that peels off the first element unfolds on [x] + rest to x and rest. Here the lemma needs no
  // body at all.
  lemma R5_prepend(rest: seq<Cmd>, x: int, y: int)
    requires Drives(rest, x + 1, y)
    ensures Drives([Inc] + rest, x, y) && Moves([Inc] + rest) == 1 + Moves(rest)
  {
    // ? assert ([Inc] + rest)[1..] == rest;
  }

  // R6 · `forall v | R(v) ensures Q(v) { L(v); }` changes the CONTEXT: it proves Q(v) for an
  // arbitrary v with R(v), by the lemma call in its body, and afterwards
  // `forall v :: R(v) ==> Q(v)` is known. It turns a lemma about one value into a fact about all.
  lemma R6_all(x: int, y: int)
    ensures forall cs :: Drives(cs, x, y) ==> Moves(cs) >= Gap(x, y)
  {
    forall cs | Drives(cs, x, y) ensures Moves(cs) >= Gap(x, y) {
      R1_match(cs, x, y);                // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a table of Lcp over every pair of suffixes, M[r, c] == Lcp(s[r..], t[c..]),
  // filled from the far end. Row |s| and column |t| are the empty suffixes (Lcp 0, read no cell);
  // every other cell reads the cell below-right, which an earlier pass wrote.
  //   outer invariant: rows r .. |s| are done;
  //   inner invariants: rows below r again (R3), and row r from column c on.
  method W1_lcp_table(s: seq<int>, t: seq<int>) returns (M: array2<int>)
    ensures M.Length0 == |s| + 1 && M.Length1 == |t| + 1
    ensures forall r, c :: 0 <= r <= |s| && 0 <= c <= |t| ==> M[r, c] == Lcp(s[r..], t[c..])
  {
    M := new int[|s| + 1, |t| + 1];
    for r := |s| + 1 downto 0
      invariant forall p, q :: r <= p <= |s| && 0 <= q <= |t| ==> M[p, q] == Lcp(s[p..], t[q..])   // ◀ W1
    {
      for c := |t| + 1 downto 0
        invariant forall p, q :: r < p <= |s| && 0 <= q <= |t| ==> M[p, q] == Lcp(s[p..], t[q..])  // ◀ W1
        invariant forall q :: c <= q <= |t| ==> M[r, q] == Lcp(s[r..], t[q..])                     // ◀ W1
      {
        if r == |s| || c == |t| || s[r] != t[c] {
          M[r, c] := 0;
        } else {
          // ? assert Lcp(s[r..], t[c..]) == 1 + Lcp(s[r + 1..], t[c + 1..]);
          M[r, c] := 1 + M[r + 1, c + 1];
        }
      }
    }
  }

  // W2 · R4 + R5: a run from x to y with Gap(x, y) moves, built by recursion. Each call puts one
  // command in front of the run it gets back (R5); x moves either way, so neither x nor y goes
  // down, and the measure is the distance still to cover (R4).
  method W2_route(x: int, y: int) returns (cs: seq<Cmd>)
    ensures Drives(cs, x, y) && Moves(cs) == Gap(x, y)
    decreases Gap(x, y)                  // ◀ W2
  {
    if x < y {
      var rest := W2_route(x + 1, y);
      cs := [Inc] + rest;
    } else if x > y {
      var rest := W2_route(x - 1, y);
      cs := [Dec] + rest;
    } else {
      cs := [];
    }
  }

  // W3 · W2 + R6: a cheapest run and its number of moves d. The witness comes from W2; that no
  // run is cheaper comes from R6's forall statement, here through the lemma R6_all.
  method W3_plan(x: int, y: int) returns (d: nat, cs: seq<Cmd>)
    ensures Drives(cs, x, y) && Moves(cs) == d
    ensures forall cs' :: Drives(cs', x, y) ==> Moves(cs') >= d
  {
    cs := W2_route(x, y);
    d := Gap(x, y);
    R6_all(x, y);                        // ◀ W3
  }
}
