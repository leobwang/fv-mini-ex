/* Guide for M286 (Sweep-and-prune along x finds every overlapping pair).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M286_sorted_sweep_and_prune/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M286` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a table of numbers, no boxes).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences, sets, `forall`
statements).
*/
module M286Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Evens(s, k): the indexes x >= k with s[x] even, in order. It scans s from index k on.
  function Evens(s: seq<int>, k: nat): seq<int>
    decreases |s| - k
  {
    if k >= |s| then [] else (if s[k] % 2 == 0 then [k] else []) + Evens(s, k + 1)
  }

  ghost predicate Distinct(t: seq<int>) { forall k, l :: 0 <= k < l < |t| ==> t[k] != t[l] }

  // The numbers of s never go down.
  ghost predicate Ascending(s: seq<int>) { forall k, l :: 0 <= k < l < |s| ==> s[k] <= s[l] }

  // Upto(s, k, cap): scan s from index k on, stop at the first number above cap, and return the
  // indexes passed before that.
  function Upto(s: seq<int>, k: nat, cap: int): seq<int>
    decreases |s| - k
  {
    if k >= |s| || s[k] > cap then [] else [k] + Upto(s, k + 1, cap)
  }

  // The zeros of a table g (a list of rows, which may have different lengths), as pairs (row,
  // column). RowZeros scans row r from column c on; Zeros takes the rows from r on.
  function RowZeros(g: seq<seq<int>>, r: nat, c: nat): seq<(int, int)>
    requires r < |g|
    decreases |g[r]| - c
  {
    if c >= |g[r]| then [] else (if g[r][c] == 0 then [(r, c)] else []) + RowZeros(g, r, c + 1)
  }

  function Zeros(g: seq<seq<int>>, r: nat): seq<(int, int)>
    decreases |g| - r
  {
    if r >= |g| then [] else RowZeros(g, r, 0) + Zeros(g, r + 1)
  }

  ghost predicate Once(ps: seq<(int, int)>) { forall a, b :: 0 <= a < b < |ps| ==> ps[a] != ps[b] }

  // ==== Part R ===============================================================================

  // R1 · a lemma about a scan, at every start index. Evens calls itself at k + 1, so a lemma that
  // follows it must speak about every k: "the list from k on holds exactly the even places x >= k".
  // The recursive call changes the CONTEXT: the ensures at k + 1, the induction hypothesis,
  // becomes known. `decreases |s| - k` changes the GOAL LIST: the default measure is the parameters
  // in order, s then k, and k grows; |s| - k shrinks. ({:induction false} turns off Dafny's
  // automatic induction, which would make the call for us.)
  lemma {:induction false} R1_evens(s: seq<int>, k: nat)
    ensures forall x :: x in Evens(s, k) <==> k <= x < |s| && s[x] % 2 == 0
    decreases |s| - k                                  // ◀ R1
  {
    if k < |s| { R1_evens(s, k + 1); }                 // ◀ R1
  }

  // R2 · a general lemma, called at the start value, changes the CONTEXT. R2_all is about the scan
  // from 0. It cannot be its own induction hypothesis: the rest of the scan starts at 1. R1_evens
  // speaks about every start, so its call at 0 is the whole proof.
  lemma R2_all(s: seq<int>)
    ensures forall x :: x in Evens(s, 0) <==> 0 <= x < |s| && s[x] % 2 == 0
  {
    // ? assert forall x :: x in Evens(s, 0) ==> 0 <= x < |s|;
    R1_evens(s, 0);                                    // ◀ R2
  }

  // R3 · a second conclusion that needs the first. Distinct([k] + Evens(s, k + 1)) needs two
  // facts: the rest is Distinct (the induction hypothesis), and k is not in the rest. The second
  // is a membership fact, so a lemma that ensures only Distinct is not inductive. With R1's
  // conclusion as another ensures, the induction hypothesis says what is in the rest: only
  // indexes >= k + 1.
  lemma {:induction false} R3_distinct(s: seq<int>, k: nat)
    ensures forall x :: x in Evens(s, k) <==> k <= x < |s| && s[x] % 2 == 0   // ◀ R3
    ensures Distinct(Evens(s, k))
    decreases |s| - k
  {
    if k < |s| { R3_distinct(s, k + 1); }
  }

  // R4 · stopping early. Upto returns [] at the first number above cap, without looking further.
  // That it loses nothing is a fact about s: Ascending changes the CONTEXT, so every later number
  // is above cap too (first probe). Without it the ensures is false.
  lemma {:induction false} R4_stop(s: seq<int>, k: nat, cap: int)
    requires Ascending(s)                              // ◀ R4
    ensures forall x :: x in Upto(s, k, cap) <==> k <= x < |s| && s[x] <= cap
    decreases |s| - k
  {
    if k < |s| && s[k] > cap {
      // ? assert forall x :: k <= x < |s| ==> s[x] > cap;
    } else if k < |s| {
      R4_stop(s, k + 1, cap);
    }
  }

  // R5 · a comparison the scan never makes. Upto(s, k, cap) compares with cap only. Yet for every
  // place x it returns, s[m] <= t[x] holds too, if the scan starts after place m and t is nowhere
  // below s. Two links: s[m] <= s[x] (Ascending, with m < k <= x), then s[x] <= t[x]. The two
  // hypotheses change the CONTEXT: each supplies one link.
  lemma {:induction false} R5_untested(s: seq<int>, t: seq<int>, m: nat, k: nat, cap: int)
    requires Ascending(s) && m < |s| && |t| == |s|
    requires m < k                                     // ◀ R5
    requires forall x :: 0 <= x < |s| ==> s[x] <= t[x] // ◀ R5
    ensures forall x :: x in Upto(s, k, cap) <==> k <= x < |s| && s[x] <= cap && s[m] <= t[x]
    decreases |s| - k
  {
    if k < |s| && s[k] <= cap {
      // ? assert s[m] <= s[k];
      // ? assert s[m] <= t[k];
      R5_untested(s, t, m, k + 1, cap);
    }
  }

  // R6 · `var (x, y) := p;` changes the CONTEXT: it names the two components of the pair p, and
  // p == (x, y) is known. "p in set x, y | R(x, y) :: (x, y)" means: some x and y satisfy R, and
  // p == (x, y). The verifier does not invent those two witnesses, although it already knows R
  // for p.0 and p.1 (first probe). Once they have names, it tries them.
  lemma R6_pairs(ps: seq<(int, int)>, n: nat)
    requires forall x, y :: (x, y) in ps <==> 0 <= x < y < n
    ensures (set p | p in ps) == set x, y | 0 <= x < y < n :: (x, y)
  {
    forall p | p in ps ensures p in set x, y | 0 <= x < y < n :: (x, y) {
      // ? assert 0 <= p.0 < p.1 < n;
      // ? assert p == (p.0, p.1);
      var (x, y) := p;                                 // ◀ R6
      // ? assert 0 <= x < y < n;
    }
  }

  // R7 · a named witness for an `exists` changes the CONTEXT. The verifier never invents a list.
  // Name one and assert one conjunct of the exists' body at it: the terms s, x are then in the
  // proof, the verifier tries them, and evaluates the other conjuncts by itself.
  lemma R7_witness()
    ensures exists s: seq<int>, x: nat :: x < |s| && s[x] == 7 && x !in Evens(s, 0)
  {
    var s := [4, 7];
    assert 1 !in Evens(s, 0);                          // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R6 on two nested recursions: Zeros lists every zero of a table once.
  // Three lemmas: one row from any column on, the rows from any row on, and the statement itself.
  // One row (R1, R3): the pairs have first component r and a column >= c.
  lemma {:induction false} W1_row(g: seq<seq<int>>, r: nat, c: nat)
    requires r < |g|
    ensures forall x, y :: (x, y) in RowZeros(g, r, c) <==> x == r && c <= y < |g[r]| && g[r][y] == 0   // ◀ W1
    ensures Once(RowZeros(g, r, c))
    decreases |g[r]| - c
  {
    if c < |g[r]| { W1_row(g, r, c + 1); }
  }

  // The rows from r on. The row lemma describes the front of the list, the induction hypothesis
  // the rest. No pair is in both: x == r in the front, x >= r + 1 in the rest.
  lemma {:induction false} W1_rows(g: seq<seq<int>>, r: nat)
    ensures forall x, y :: (x, y) in Zeros(g, r) <==> r <= x < |g| && 0 <= y < |g[x]| && g[x][y] == 0
    ensures Once(Zeros(g, r))
    decreases |g| - r
  {
    if r < |g| {
      W1_row(g, r, 0);                                 // ◀ W1
      W1_rows(g, r + 1);                               // ◀ W1
    }
  }

  // The statement: call the general lemma at row 0 (R2), then split the pairs (R6).
  lemma W1_zeros(g: seq<seq<int>>)
    ensures (set p | p in Zeros(g, 0)) == set x, y | 0 <= x < |g| && 0 <= y < |g[x]| && g[x][y] == 0 :: (x, y)
    ensures Once(Zeros(g, 0))
  {
    W1_rows(g, 0);                                     // ◀ W1
    forall p | p in Zeros(g, 0)
      ensures p in set x, y | 0 <= x < |g| && 0 <= y < |g[x]| && g[x][y] == 0 :: (x, y)
    {
      var (x, y) := p;                                 // ◀ W1
    }
  }
}
