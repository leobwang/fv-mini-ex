/* Guide for M291 (Store buffer forwarding).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M291_store_buffer_forwarding/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M291` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (decimal digits, even numbers).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, `for` loops with
invariants, sequences and slices, maps).
*/
module M291Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Dec(acc, s) reads the digits s after the number acc: Dec(12, [3, 4]) = 1234. It peels the FRONT
  // of s: the first digit goes into the accumulator acc, and the recursion runs on s[1..].
  ghost function Dec(acc: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then acc else Dec(10 * acc + s[0], s[1..])
  }

  // LastEven(d, s) is the last even element of s, or d when s has none. It peels the front too:
  // an even s[0] replaces d.
  ghost function LastEven(d: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then d else LastEven(if s[0] % 2 == 0 then s[0] else d, s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `L(acc', s[1..]);` changes the CONTEXT: L's ensures at the smaller
  // sequence becomes known (the induction hypothesis). Dec changes its accumulator on the way, so
  // the call must use the SAME new accumulator as Dec's own recursion. {:induction false} turns
  // Dafny's own induction off, so the hypothesis is known only where you call the lemma.
  lemma {:induction false} R1_grows(acc: int, s: seq<int>)
    requires acc >= 0
    requires forall i :: 0 <= i < |s| ==> s[i] >= 0
    ensures Dec(acc, s) >= acc
    decreases |s|
  {
    if |s| > 0 {
      // ? assert Dec(acc, s) == Dec(10 * acc + s[0], s[1..]);
      // ? assert Dec(10 * acc + s[0], s[1..]) >= 10 * acc + s[0];
      R1_grows(10 * acc + s[0], s[1..]);          // ◀ R1
    }
  }

  // R2 · `assert (s + [d])[1..] == s[1..] + [d];` changes the CONTEXT. Dec(acc, s + [d]) unfolds to
  // Dec at (s + [d])[1..]. The hypothesis (here the second requires) speaks of s[1..] + [d]. The two
  // are the same sequence, but the verifier sees that only when asked to compare them.
  lemma R2_front(acc: int, s: seq<int>, d: int)
    requires |s| > 0
    requires Dec(10 * acc + s[0], s[1..] + [d]) == 10 * Dec(10 * acc + s[0], s[1..]) + d
    ensures Dec(acc, s + [d]) == 10 * Dec(acc, s) + d
  {
    // ? assert (s + [d])[0] == s[0];
    // ? assert Dec(acc, s + [d]) == Dec(10 * acc + s[0], s[1..] + [d]);
    assert (s + [d])[1..] == s[1..] + [d];        // ◀ R2
  }

  // R3 · a lemma call `L(0, s, d);` in a method changes the CONTEXT: L's ensures at these arguments
  // becomes known from that line on. It costs nothing at run time. A method that puts d on the END
  // of s needs it, because Dec unfolds from the front. (The lemma is W1 below.)
  method R3_append(s: seq<int>, d: int) returns (t: seq<int>)
    ensures t == s + [d]
    ensures Dec(0, t) == 10 * Dec(0, s) + d
  {
    // ? assert Dec(0, s + [d]) == 10 * Dec(0, s) + d;
    W1_snoc(0, s, d);                             // ◀ R3
    t := s + [d];
  }

  // R4 · `for i := hi downto 0` with an early `return` changes the GOAL LIST. In the body i has
  // already gone down, so i is the entry being looked at and 0 <= i < hi. The invariant speaks of
  // the entries seen so far, i .. hi - 1. At `return e;` the ensures are goals with v == e, and the
  // facts of that pass (the if's condition, the invariant one step up) are known.
  ghost predicate LastEvenAt(s: seq<int>, i: int)
  {
    0 <= i < |s| && s[i] % 2 == 0 && forall j :: i < j < |s| ==> s[j] % 2 != 0
  }

  method R4_last_even(s: seq<int>) returns (v: int)
    ensures (exists i :: LastEvenAt(s, i) && v == s[i])
         || ((forall i :: 0 <= i < |s| ==> s[i] % 2 != 0) && v == -1)
  {
    for i := |s| downto 0
      invariant forall j :: i <= j < |s| ==> s[j] % 2 != 0   // ◀ R4
    {
      // ? assert 0 <= i < |s|;
      // ? assert s[i] % 2 != 0;
      // ? assert forall j :: i < j < |s| ==> s[j] % 2 != 0;
      if s[i] % 2 == 0 {
        // ? assert LastEvenAt(s, i);
        return s[i];
      }
    }
    return -1;
  }

  // R5 · two equations between slices change the CONTEXT. A loop that keeps a fact about s[..i] needs
  // both: s[..|s|] is all of s (where a backward loop starts), and s[..i + 1] is s[..i] with one
  // element on the end (one pass). Without them, F(s[..|s|]) and F(s) are different terms.
  lemma R5_whole(s: seq<int>)
    ensures Dec(0, s[..|s|]) == Dec(0, s)
  {
    assert s[..|s|] == s;                         // ◀ R5
  }

  lemma R5_one_more(s: seq<int>, i: int)
    requires 0 <= i < |s|
    ensures Dec(0, s[..i + 1]) == 10 * Dec(0, s[..i]) + s[i]
  {
    W1_snoc(0, s[..i], s[i]);
    // ? assert Dec(0, s[..i] + [s[i]]) == 10 * Dec(0, s[..i]) + s[i];
    assert s[..i + 1] == s[..i] + [s[i]];         // ◀ R5
  }

  // R6 · a map update `m[k := v]` changes the CONTEXT: k now has value v, and every OTHER key keeps
  // its value. So an update at k leaves the lookup at j alone when j != k, although the two maps
  // differ. A fact about one key survives updates that a fact about the whole map does not.
  lemma R6_other_key(m: map<int, int>, k: int, v: int, j: int)
    requires j in m
    requires j != k                               // ◀ R6
    ensures m[k := v][j] == m[j]
  {
    // ? assert m[k := v][k] == v;
    // ? assert m[k := v] == m;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a digit on the END of s. Dec peels the front, so unfolding never reaches d; the
  // induction carries it there. For s == [] two unfoldings are enough and no step is needed.
  lemma {:induction false} W1_snoc(acc: int, s: seq<int>, d: int)
    ensures Dec(acc, s + [d]) == 10 * Dec(acc, s) + d
    decreases |s|
  {
    if |s| > 0 {
      W1_snoc(10 * acc + s[0], s[1..], d);        // ◀ W1
      assert (s + [d])[1..] == s[1..] + [d];      // ◀ W1
    }
  }

  // The same lemma for LastEven, proved the same way (W2 uses it): an even x on the end wins.
  lemma {:induction false} LastEvenSnoc(d: int, s: seq<int>, x: int)
    ensures LastEven(d, s + [x]) == if x % 2 == 0 then x else LastEven(d, s)
    decreases |s|
  {
    if |s| > 0 {
      LastEvenSnoc(if s[0] % 2 == 0 then s[0] else d, s[1..], x);
      assert (s + [x])[1..] == s[1..] + [x];
    }
  }

  // W2 · R3 + R4 + R5: compute the ghost LastEven(d, s) by scanning backwards and stopping early.
  //   invariant: the part not scanned yet, s[..i], has the same answer as all of s;
  //   on entry:  s[..|s|] is s (R5);
  //   each pass: s[..i + 1] is s[..i] with s[i] on the end (R5), and the lemma says what s[i] does
  //              to the answer (R3): even, it IS the answer; odd, it changes nothing.
  method W2_last_even(d: int, s: seq<int>) returns (v: int)
    ensures v == LastEven(d, s)
  {
    assert s[..|s|] == s;                                    // ◀ W2
    for i := |s| downto 0
      invariant LastEven(d, s[..i]) == LastEven(d, s)        // ◀ W2
    {
      // ? assert LastEven(d, s[..i + 1]) == LastEven(d, s);
      // ? assert LastEven(d, s[..i]) == LastEven(d, s);
      assert s[..i + 1] == s[..i] + [s[i]];                  // ◀ W2
      LastEvenSnoc(d, s[..i], s[i]);                         // ◀ W2
      if s[i] % 2 == 0 { return s[i]; }
    }
    return d;
  }
}
