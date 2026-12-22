/* Guide for M280 (A falling-sand gravity tick conserves grains).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M280_falling_sand_conserves_grains/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M280` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a row of readers passing books).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices, induction by
a recursive lemma call).
*/
module M280Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sum(s) = the sum of s. It peels off the LAST element: Sum(s) is defined from s[..|s| - 1].
  function Sum(s: seq<int>): int { if s == [] then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] }

  // Dbl(s): every element doubled. Element k of the result depends on s[k] alone.
  function Dbl(s: seq<int>): seq<int> { seq(|s|, k requires 0 <= k < |s| => 2 * s[k]) }

  // Odds(n) = how many of the numbers 0 .. n - 1 are odd.
  function Odds(n: nat): nat { if n == 0 then 0 else Odds(n - 1) + (n - 1) % 2 }

  // A row of readers; s[i] is the number of books reader i holds. At a signal everyone who holds
  // a book hands one to the reader on the right, all at the same time. The last reader has nobody
  // on the right and keeps everything. Gives(s, i): how many books reader i hands over (0 or 1).
  function Gives(s: seq<int>, i: int): int
    requires 0 <= i < |s|
  {
    if i + 1 < |s| && s[i] > 0 then 1 else 0
  }

  // Pass(s): the books after the signal. Element i depends on s[i] and on its neighbour s[i - 1].
  function Pass(s: seq<int>): seq<int>
  {
    seq(|s|, i requires 0 <= i < |s| =>
      s[i] - Gives(s, i) + (if i > 0 then Gives(s, i - 1) else 0))
  }

  // For a list of lists: double every one, and add up all the sums.
  function DblEach(ss: seq<seq<int>>): seq<seq<int>>
  {
    seq(|ss|, j requires 0 <= j < |ss| => Dbl(ss[j]))
  }

  function Grand(ss: seq<seq<int>>): int
  {
    if ss == [] then 0 else Grand(ss[..|ss| - 1]) + Sum(ss[|ss| - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a sequence comprehension `seq(n, k requires 0 <= k < n => e)` puts two facts into the
  // CONTEXT: its length is n, and its element k is e. (The `requires` in the lambda is there so
  // that s[k] inside e is in range.) What it does not give is anything about a recursive function
  // of the new sequence.
  lemma R1_comprehension(s: seq<int>, k: nat)
    requires k < |s|
  {
    // ? assert |Dbl(s)| == |s|;
    // ? assert Dbl(s)[k] == 2 * s[k];
    // ? assert Sum(Dbl(s)) == 2 * Sum(s);
  }

  // R2 · `assert t[..k][..k - 1] == t[..k - 1];` changes the CONTEXT. Sum(t[..k]) unfolds to
  // Sum(t[..k][..k - 1]) plus the last element: a slice of a slice. The verifier does not see by
  // itself that this is t[..k - 1]. The assert makes it compare the two sequences element by
  // element (extensionality); then Sum(t[..k]) is Sum(t[..k - 1]) + t[k - 1].
  lemma R2_unfold(t: seq<int>, k: nat)
    requires 0 < k <= |t|
    ensures Sum(t[..k]) == Sum(t[..k - 1]) + t[k - 1]
  {
    // ? assert t[..k][k - 1] == t[k - 1];
    assert t[..k][..k - 1] == t[..k - 1];               // ◀ R2
  }

  // R3 · a prefix lemma: the sequence s stays the same and the induction is on k, the length of
  // the prefix. The recursive call changes the CONTEXT: the fact for the prefix of length k - 1
  // becomes known. Both sides are recursive functions of a slice, so each needs its own R2 step.
  // ({:induction false} turns off Dafny's automatic induction, which would make the call for us.)
  lemma {:induction false} R3_prefix(s: seq<int>, k: nat)
    requires k <= |s|
    ensures Sum(Dbl(s)[..k]) == 2 * Sum(s[..k])
  {
    if k > 0 {
      R3_prefix(s, k - 1);                              // ◀ R3
      assert s[..k][..k - 1] == s[..k - 1];             // ◀ R3
      assert Dbl(s)[..k][..k - 1] == Dbl(s)[..k - 1];   // ◀ R3
    }
  }

  // The whole sequence is the prefix of length |s|. The verifier has to be told so, once for each
  // of the two sequences.
  lemma R3_whole(s: seq<int>)
    ensures Sum(Dbl(s)) == 2 * Sum(s)
  {
    R3_prefix(s, |s|);                                  // ◀ R3
    assert s[..|s|] == s;                               // ◀ R3
    assert Dbl(s)[..|s|] == Dbl(s);                     // ◀ R3
  }

  // R4 · a correction term changes the GOAL. "For an even n, half of the numbers below n are odd"
  // cannot be proved by induction as it stands: n - 1 is odd, and there the two sides differ. So
  // compute the difference at every n, put it into the statement, and prove that. The term is 0 at
  // the n we care about, so the first claim follows by one call.
  lemma {:induction false} R4_every(n: nat)
    ensures 2 * Odds(n) == n
      - n % 2                                           // ◀ R4
  {
    if n > 0 {
      R4_every(n - 1);                                  // ◀ R4
    }
  }

  lemma {:induction false} R4_even(n: nat)
    requires n % 2 == 0
    ensures 2 * Odds(n) == n
  {
    // ? assert n > 0 ==> 2 * Odds(n - 1) == n - 1;
    R4_every(n);                                        // ◀ R4
  }

  // R5 · `assert DblEach(ss)[..n] == DblEach(ss[..n]);` changes the CONTEXT. Element j of
  // DblEach(ss) depends on ss[j] alone, so cutting the list before or after makes no difference.
  // The verifier does not see that by itself; the assert makes it compare element by element. The
  // same equation can be false when the elements look at a neighbour: the cut removes the
  // neighbour of the last element, or makes it the last one (the probe in W1's prefix lemma).
  lemma R5_cut(ss: seq<seq<int>>, n: nat)
    requires n <= |ss|
    ensures Grand(DblEach(ss)[..n]) == Grand(DblEach(ss[..n]))
  {
    assert DblEach(ss)[..n] == DblEach(ss[..n]);        // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: passing books keeps their number. Elements look at a neighbour, so the
  // prefix sums of Pass(s) and of s are not equal: the reader just inside the cut hands a book to
  // the reader just outside. That book is the correction term. It is 0 for the empty prefix, and
  // for the whole row, where the last reader keeps everything.
  lemma {:induction false} W1_prefix(s: seq<int>, k: nat)
    requires k <= |s|
    ensures Sum(Pass(s)[..k]) == Sum(s[..k])
      - (if k > 0 then Gives(s, k - 1) else 0)          // ◀ W1
  {
    // ? assert Pass(s)[..k] == Pass(s[..k]);
    if k > 0 {
      W1_prefix(s, k - 1);                              // ◀ W1
      assert s[..k][..k - 1] == s[..k - 1];             // ◀ W1
      assert Pass(s)[..k][..k - 1] == Pass(s)[..k - 1]; // ◀ W1
    }
  }

  lemma W1_pass(s: seq<int>)
    ensures Sum(Pass(s)) == Sum(s)
  {
    W1_prefix(s, |s|);                                  // ◀ W1
    // ? assert |s| > 0 ==> Gives(s, |s| - 1) == 0;
    assert s[..|s|] == s && Pass(s)[..|s|] == Pass(s);  // ◀ W1
  }

  // W2 · R3 + R5: a fact about one list, lifted to a list of lists. Induction on ss without its
  // last list: the call gives the fact for ss[..n], R3_whole gives it for the last list, and the
  // R5 step says that the first n lists of the result come from the first n lists.
  lemma {:induction false} W2_lift(ss: seq<seq<int>>)
    ensures Grand(DblEach(ss)) == 2 * Grand(ss)
  {
    if ss != [] {
      var n := |ss| - 1;
      W2_lift(ss[..n]);                                 // ◀ W2
      R3_whole(ss[n]);                                  // ◀ W2
      assert DblEach(ss)[..n] == DblEach(ss[..n]);      // ◀ W2
    }
  }
}
