/* Guide for E080 (Index of the minimum of a suffix).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E080_min_index_of_suffix/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E080` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (sequences, no
arrays, no minimum). Part W is left out: the exercise itself is the combination of R2 and R3.
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and bounded `forall` quantifiers).
*/
module E080Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Even(x): x is even. The entries scan a SUFFIX s[lo..] of a sequence, from a given index lo.
  predicate Even(x: int) { x % 2 == 0 }

  // ==== Part R ===============================================================================

  // R1 · `for j := lo + 1 to n` (a scan that starts at a parameter) changes the GOAL LIST. Before
  // the loop the verifier must know lo + 1 <= n ("lower bound must not exceed upper bound"
  // otherwise; here `requires lo < |s|` gives it). In the body it knows lo + 1 <= j < n by itself.
  // The invariant is proved at the first j, j = lo + 1, so element lo is handled BEFORE the loop
  // (c := 1); after the loop it holds at j = n.
  method R1_suffix(s: seq<int>, lo: nat) returns (c: nat)
    requires lo < |s|
    ensures c == |s| - lo
  {
    c := 1;
    for j := lo + 1 to |s|
      invariant c == j - lo       // ◀ R1
    {
      // ? assert lo + 1 <= j < |s|;
      // ? assert c == j;
      c := c + 1;
    }
  }

  // R2 · an index variable p (a position, not a value) needs a RANGE invariant: it changes the
  // CONTEXT of every pass. A loop forgets what it changes, so without `lo <= p < j` the verifier
  // knows nothing about p inside the loop: every s[p] is "index out of range", invariants
  // included, and the ensures on p's range fails. Put the range invariant FIRST: invariants are
  // checked in order, and a later one may read s[p] only because an earlier one bounds p.
  method R2_index(s: seq<int>, lo: nat) returns (p: nat)
    requires lo < |s| && Even(s[lo])
    ensures lo <= p < |s| && Even(s[p])
  {
    p := lo;
    for j := lo + 1 to |s|
      invariant lo <= p < j       // ◀ R2
      invariant Even(s[p])
    {
      // ? assert p < |s|;
      if Even(s[j]) { p := j; }
    }
  }

  // R3 · "the candidate beats everything scanned": `forall k :: lo <= k < j ==> R(k, best)` changes
  // the GOAL LIST (proved at j = lo + 1, kept by each pass, used at j = n). When the candidate
  // moves to element j, the old facts were about the old candidate; the verifier chains them
  // itself (|rows[k]| <= |old best| < |rows[j]|), so the new candidate beats them too.
  method R3_longest(rows: seq<seq<int>>, lo: nat) returns (best: seq<int>)
    requires lo < |rows|
    ensures forall k :: lo <= k < |rows| ==> |rows[k]| <= |best|
  {
    best := rows[lo];
    for j := lo + 1 to |rows|
      invariant forall k :: lo <= k < j ==> |rows[k]| <= |best|   // ◀ R3
    {
      // ? assert |rows[j]| <= |best|;
      if |rows[j]| > |best| {
        // ? assert forall k :: lo <= k < j ==> |rows[k]| < |rows[j]|;
        best := rows[j];
      }
    }
  }
}
