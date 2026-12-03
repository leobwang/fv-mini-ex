/* Guide for H011 (External merge sort over runs).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H011_external_merge_of_runs/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H011` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no runs read in order, no
  sorting, no merging, no multisets).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences, slices `s[i..j]`, `multiset(s)`), M028's Merge, and explicit triggers
`forall k {:trigger T} :: …` (E051, M010).
*/
module H011Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Glue(rows) = the rows of a seq<seq<int>> glued together LAST row first:
  // Glue([[1, 2], [3], [4, 5]]) == [4, 5, 3, 1, 2]. Like the exercise's Flatten it peels off the
  // FIRST row (rows[0], then Glue of rows[1..]), so the same proof steps work for both; only the
  // order of the pieces in the result is mirrored. It is ghost: code may not call it.
  ghost function Glue(rows: seq<seq<int>>): seq<int> {
    if |rows| == 0 then [] else Glue(rows[1..]) + rows[0]
  }

  // ==== Part R ===============================================================================

  // R1 · an induction lemma for a function that peels off the FIRST element, over an append
  // `xs + ys`, changes the CONTEXT of every caller. Glue(xs + ys) unfolds only after
  // `assert (xs + ys)[1..] == xs[1..] + ys;` (extensionality: then the rest after the first row is
  // a term the verifier recognises), and the recursive call on the shorter xs[1..] is the
  // induction hypothesis. `{:induction false}` turns off Dafny's own induction, so the call is a
  // step you can toggle. Case |xs| == 0 needs its own step: xs + ys is ys.
  lemma {:induction false} R1_GlueAppend(xs: seq<seq<int>>, ys: seq<seq<int>>)
    ensures Glue(xs + ys) == Glue(ys) + Glue(xs)
  {
    if |xs| == 0 {
      assert xs + ys == ys;                       // ◀ R1
    } else {
      // ? assert Glue(xs + ys) == Glue(xs[1..] + ys) + xs[0];
      assert (xs + ys)[1..] == xs[1..] + ys;      // ◀ R1
      R1_GlueAppend(xs[1..], ys);                 // ◀ R1
    }
  }

  // R2 · calling the append lemma before appending ONE row, `R1_GlueAppend(rows, [r]);`, changes
  // the CONTEXT: Glue(rows + [r]) == Glue([r]) + Glue(rows) becomes known. The new row sits at the
  // END of rows + [r], where Glue does not unfold by itself; the one-row literal Glue([r]) does
  // unfold, to r.
  lemma R2_snoc(rows: seq<seq<int>>, r: seq<int>)
    ensures Glue(rows + [r]) == r + Glue(rows)
  {
    // ? assert Glue([r]) == r;
    R1_GlueAppend(rows, [r]);                     // ◀ R2
  }

  // R3 · a cutting loop that runs while MORE than one piece's length remains changes the GOAL
  // LIST. With `while k < i` (i = how much of s is still uncut, from the right: more than k
  // elements remain), every pass may cut a full piece s[i - k..i], and after the loop
  // 0 <= i <= k: the short last piece, possibly empty, is handled after the loop. The invariant
  // "every row so far is full" gives both length ensures.
  method R3_cut(s: seq<int>, k: nat) returns (rows: seq<seq<int>>)
    requires k >= 1
    ensures forall j :: 0 <= j < |rows| ==> 1 <= |rows[j]| <= k
    ensures forall j :: 0 <= j < |rows| - 1 ==> |rows[j]| == k
  {
    rows := [];
    var i := |s|;
    while k < i
      invariant 0 <= i <= |s|
      invariant forall j :: 0 <= j < |rows| ==> |rows[j]| == k   // ◀ R3
    {
      rows := rows + [s[i - k..i]];
      i := i - k;
    }
    // ? assert 0 <= i <= k;
    if 0 < i { rows := rows + [s[..i]]; }
  }

  // R4 · a loop that steps by 2 (`i := i + 2` under `while i + 1 < |t|`) changes the GOAL LIST. To
  // count its output after the loop the verifier needs `i % 2 == 0` and `|u| == i / 2` as
  // invariants. Then after the loop i == |t| or i + 1 == |t| (one element left over when |t| is
  // odd), and the leftover handled after the loop makes |u| == (|t| + 1) / 2.
  method R4_pairs(t: seq<int>) returns (u: seq<int>)
    ensures |u| == (|t| + 1) / 2
  {
    u := [];
    var i := 0;
    while i + 1 < |t|
      invariant 0 <= i <= |t|
      invariant i % 2 == 0          // ◀ R4
      invariant |u| == i / 2        // ◀ R4
    {
      u := u + [t[i] + t[i + 1]];
      i := i + 2;
    }
    // ? assert i == |t| || i + 1 == |t|;
    if i < |t| { u := u + [t[i]]; }   // ◀ R4
  }

  // R5 · a prefix growing by TWO rows changes the CONTEXT in three steps: name rows[..i + 2] as
  // rows[..i] plus a two-row literal (extensionality), split it with the append lemma (R1), and
  // unfold the two-row literal. That last one needs a stepping stone: the verifier does not get
  // Glue([x, y]) == y + x by itself (the probe), but it does once `assert Glue([y]) == y;` has put
  // the term Glue([y]) into the proof.
  lemma R5_two(rows: seq<seq<int>>, i: nat)
    requires i + 2 <= |rows|
    ensures Glue(rows[..i + 2]) == rows[i + 1] + rows[i] + Glue(rows[..i])
  {
    assert rows[..i + 2] == rows[..i] + [rows[i], rows[i + 1]];   // ◀ R5
    R1_GlueAppend(rows[..i], [rows[i], rows[i + 1]]);              // ◀ R5
    // ? assert Glue([rows[i], rows[i + 1]]) == rows[i + 1] + rows[i];
    assert Glue([rows[i + 1]]) == rows[i + 1];                     // ◀ R5
  }

  // R6 · an outer loop that shrinks a sequence by calling a method, `while |cur| > 1 { cur :=
  // R4_pairs(cur); }`, changes the GOAL LIST. Termination needs no annotation: Dafny guesses the
  // measure |cur| - 1 from the guard, and the callee's ensures |u| == (|cur| + 1) / 2 is smaller
  // when |cur| > 1. Reading cur[0] after the loop needs `invariant |cur| >= 1`, and that needs a
  // separate case for an empty input.
  method R6_last(t: seq<int>) returns (x: int)
  {
    if |t| == 0 { return 0; }     // ◀ R6
    var cur := t;
    while |cur| > 1
      invariant |cur| >= 1        // ◀ R6
    {
      // ? assert (|cur| + 1) / 2 < |cur|;
      cur := R4_pairs(cur);
    }
    x := cur[0];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: cut s into rows of k from the RIGHT end (so the last row cut, the leftmost
  // piece, is the short one), with Glue(rows) == s.
  //   invariants: range (first: the second slices s[i..]), Glue(rows) == s[i..], rows full (R3);
  //   in the body, before appending: R2_snoc with the same row (R2);
  //   after the loop: the short piece s[..i], again with R2_snoc first.
  method W1_cut(s: seq<int>, k: nat) returns (rows: seq<seq<int>>)
    requires k >= 1
    ensures Glue(rows) == s
    ensures forall j :: 0 <= j < |rows| ==> 1 <= |rows[j]| <= k
    ensures forall j :: 0 <= j < |rows| - 1 ==> |rows[j]| == k
  {
    rows := [];
    var i := |s|;
    while k < i
      invariant 0 <= i <= |s|
      invariant Glue(rows) == s[i..]                              // ◀ W1
      invariant forall j :: 0 <= j < |rows| ==> |rows[j]| == k
    {
      R2_snoc(rows, s[i - k..i]);                                 // ◀ W1
      rows := rows + [s[i - k..i]];
      i := i - k;
    }
    if 0 < i {
      R2_snoc(rows, s[..i]);                                      // ◀ W1
      rows := rows + [s[..i]];
    }
  }

  // W2 · R2 + R4 + R5: pair up rows, gluing each pair into one row (rows[i + 1] + rows[i], so
  // that Glue is unchanged), and copy an odd last row. paired[k] is the pair rows[2k], rows[2k + 1]
  // glued; the trigger paired[k] keeps rows[2 * k] terms from instantiating it.
  //   invariants: range, i even, |paired| == i / 2 (R4), the pair ensures over |paired| (after
  //   the range and the count: it reads rows[2 * k + 1]), Glue(paired) == Glue(rows[..i]);
  //   in the body: the prefix grows by two rows (R5), paired by one (R2);
  //   after the loop: the odd row (one-row prefix step, two R2 calls), then rows[..i] is rows.
  method W2_pair_up(rows: seq<seq<int>>) returns (paired: seq<seq<int>>)
    ensures |paired| == (|rows| + 1) / 2
    ensures forall k {:trigger paired[k]} :: 0 <= k < |rows| / 2 ==> paired[k] == rows[2 * k + 1] + rows[2 * k]
    ensures |rows| % 2 == 1 ==> paired[|paired| - 1] == rows[|rows| - 1]
    ensures Glue(paired) == Glue(rows)
  {
    paired := [];
    var i := 0;
    while i + 1 < |rows|
      invariant 0 <= i <= |rows| && i % 2 == 0
      invariant |paired| == i / 2
      invariant forall k {:trigger paired[k]} :: 0 <= k < |paired| ==> paired[k] == rows[2 * k + 1] + rows[2 * k]   // ◀ W2
      invariant Glue(paired) == Glue(rows[..i])                   // ◀ W2
    {
      R5_two(rows, i);                                            // ◀ W2
      R2_snoc(paired, rows[i + 1] + rows[i]);                     // ◀ W2
      paired := paired + [rows[i + 1] + rows[i]];
      i := i + 2;
    }
    if i < |rows| {
      assert rows[..i + 1] == rows[..i] + [rows[i]];              // ◀ W2
      R2_snoc(rows[..i], rows[i]);                                // ◀ W2
      R2_snoc(paired, rows[i]);                                   // ◀ W2
      paired := paired + [rows[i]];
      i := i + 1;
    }
    assert rows[..i] == rows;                                     // ◀ W2
  }

  // W3 · R6 + W2: glue all the rows into one by pairing them up until one row is left.
  //   the empty case first (R6); invariants |cur| >= 1 (R6) and Glue(cur) == Glue(rows);
  //   after the loop Glue(cur) unfolds to cur[0] by itself.
  method W3_glue_all(rows: seq<seq<int>>) returns (whole: seq<int>)
    ensures whole == Glue(rows)
  {
    if |rows| == 0 { return []; }                                 // ◀ W3
    var cur := rows;
    while |cur| > 1
      invariant |cur| >= 1
      invariant Glue(cur) == Glue(rows)                           // ◀ W3
    {
      cur := W2_pair_up(cur);
    }
    // ? assert Glue(cur) == cur[0];
    whole := cur[0];
  }
}
