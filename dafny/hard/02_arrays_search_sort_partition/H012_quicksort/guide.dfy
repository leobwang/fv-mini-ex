/* Guide for H012 (Quicksort).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H012_quicksort/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H012` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorting, no pivot).
Assumed: Dafny basics (methods, `requires`/`ensures`, loops with invariants, arrays, sequences,
slices and multisets).
*/
module H012Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // AllPos(s): every element of s is positive. NonInc(s): s never goes up (each element is >= every
  // later one).
  predicate AllPos(s: seq<int>) { forall x :: x in s ==> x > 0 }
  predicate NonInc(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] >= s[j] }

  // Rot3(a, lo): rotate the three cells a[lo], a[lo + 1], a[lo + 2] one place to the left. Its
  // contract says only that the other cells are unchanged; R1 shows how such a body is proved.
  method Rot3(a: array<int>, lo: int)
    requires 0 <= lo && lo + 3 <= a.Length
    modifies a
    ensures forall k :: 0 <= k < lo || lo + 3 <= k < a.Length ==> a[k] == old(a[k])
  {
    a[lo], a[lo + 1], a[lo + 2] := a[lo + 1], a[lo + 2], a[lo];
  }

  // ==== Part R ===============================================================================

  // R1 · `a[i], a[j], a[k] := a[j], a[k], a[i];` (simultaneous assignment) changes the CONTEXT: all
  // right-hand sides are read first, then all cells are written, so each cell gets an old value and
  // every other cell keeps its value. The multiset of the WHOLE array is then known, but the
  // multiset of a SLICE a[lo..hi] is a different term: for a two-cell swap the verifier still
  // finds it (measured), for this three-cell rotation it needs the slice spelled out as a sequence
  // display.
  method R1_rotate(a: array<int>, lo: int)
    requires 0 <= lo && lo + 3 <= a.Length
    modifies a
    ensures a[lo] == old(a[lo + 1]) && a[lo + 1] == old(a[lo + 2]) && a[lo + 2] == old(a[lo])
    ensures multiset(a[lo..lo + 3]) == multiset(old(a[lo..lo + 3]))
  {
    a[lo], a[lo + 1], a[lo + 2] := a[lo + 1], a[lo + 2], a[lo];             // ◀ R1
    // ? assert multiset(a[..]) == multiset(old(a[..]));
    // ? assert multiset(a[lo..lo + 3]) == multiset(old(a[lo..lo + 3]));
    assert a[lo..lo + 3] == [old(a[lo + 1]), old(a[lo + 2]), old(a[lo])];   // ◀ R1
  }

  // R2 · a frame postcondition `ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] ==
  // old(a[k])` changes the CONTEXT of every CALLER. After a call to a method with `modifies a`, the
  // caller knows nothing about a's cells except what the callee's ensures say. A range method
  // therefore promises two things: the range is a permutation (multiset) and the outside is
  // unchanged.
  method R2_SwapEnds(a: array<int>, lo: int, hi: int)
    requires 0 <= lo < hi <= a.Length
    modifies a
    ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
    ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])   // ◀ R2
  {
    a[lo], a[hi - 1] := a[hi - 1], a[lo];
  }

  method R2_caller(a: array<int>)
    requires a.Length >= 4
    modifies a
    ensures a[0] == old(a[0]) && a[3] == old(a[3])
  {
    R2_SwapEnds(a, 1, 3);
    // ? assert multiset(a[1..3]) == multiset(old(a[1..3]));
    // ? assert a[1] == old(a[1]);
  }

  // R3 · in a loop that writes a, `invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))` and
  // the frame invariant change the GOAL LIST. A loop forgets everything about the cells of an
  // array it may write, so the range method's two promises must be carried through the loop as
  // invariants (old(...) in a loop invariant means the method's start, like in ensures).
  method R3_reverse(a: array<int>, lo: int, hi: int)
    requires 0 <= lo <= hi <= a.Length
    modifies a
    ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
    ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])
  {
    for t := 0 to (hi - lo) / 2
      invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))                      // ◀ R3
      invariant forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])  // ◀ R3
    {
      a[lo + t], a[hi - 1 - t] := a[hi - 1 - t], a[lo + t];
    }
  }

  // R4 · `assert x in multiset(t);` changes the CONTEXT. The verifier knows `x in multiset(s) <==>
  // x in s`, but only uses it for a term `x in multiset(...)` that occurs in the proof. Naming it
  // makes membership travel across a multiset equality: x in t, so x in multiset(t) == multiset(s),
  // so x in s.
  lemma R4_member(s: seq<int>, t: seq<int>, x: int)
    requires multiset(s) == multiset(t)
    requires x in t
    ensures x in s
  {
    // ? assert x in s;
    assert x in multiset(t);   // ◀ R4
  }

  // R5 · `forall i, j | 0 <= i < j < |u| ensures u[i] >= u[j] { … }` over a concatenation u changes
  // the CONTEXT: the body proves one pair (i, j) at a time, split by where i and j fall. When one
  // index falls in a part known only through a membership fact (`forall y :: y in s ==> …`), name
  // the element's membership (`assert u[i] in s;`) so that fact applies to it.
  lemma R5_append(s: seq<int>, x: int)
    requires NonInc(s)
    requires forall y :: y in s ==> y >= x
    ensures NonInc(s + [x])
  {
    forall i, j | 0 <= i < j < |s + [x]| ensures (s + [x])[i] >= (s + [x])[j] {
      // ? assert (s + [x])[i] == s[i];
      if j == |s| { assert (s + [x])[i] in s; }   // ◀ R5
    }
  }

  // R6 · `decreases hi - lo` changes the GOAL LIST of a recursive method: each recursive call must
  // make hi - lo smaller (and it stays >= 0). Dafny's guess is the parameters in order (a, lo, hi);
  // a is the same at every call, so lo decides, and it grows on the right part.
  method R6_sum(a: array<int>, lo: int, hi: int) returns (r: int)
    requires 0 <= lo <= hi <= a.Length
    decreases hi - lo   // ◀ R6
  {
    if hi - lo == 0 { return 0; }
    var m := (lo + hi) / 2;
    var x := R6_sum(a, lo, m);
    var y := R6_sum(a, m + 1, hi);
    r := x + a[m] + y;
  }

  // R7 · `ghost var s0 := a[0..3];` before a call, and a lemma call on s0 after it, change the
  // CONTEXT. old(...) means the method's START; a snapshot names the array's contents at any later
  // point, so a lemma can relate "before the call" (s0) to "after the call" (a[0..3]). A fact that
  // holds for every element needs the lemma once per element, inside a forall statement.
  method R7_snapshot(a: array<int>)
    requires a.Length >= 3
    modifies a
    ensures AllPos(a[0..3])
  {
    a[0], a[1], a[2] := 1, 2, 3;
    ghost var s0 := a[0..3];
    R3_reverse(a, 0, 3);
    // ? assert multiset(a[0..3]) == multiset(s0);
    forall x | x in a[0..3] ensures x > 0 {
      R4_member(s0, a[0..3], x);   // ◀ R7
    }
  }

  // R8 · `assert a[3..5] == old(a[3..5]);` after a call that changed other cells changes the
  // CONTEXT. The frame gives each cell (a[3] == old(a[3])), but a function of the slice (multiset,
  // a predicate) needs the slices to be EQUAL: the assert compares them element by element.
  method R8_untouched(a: array<int>)
    requires a.Length >= 5
    modifies a
    ensures multiset(a[3..5]) == multiset(old(a[3..5]))
  {
    Rot3(a, 0);
    // ? assert a[3] == old(a[3]) && a[4] == old(a[4]);
    assert a[3..5] == old(a[3..5]);  // ◀ R8
  }

  // R9 · `assert s[lo..hi] == s[lo..m] + [s[m]] + s[m + 1..hi];` changes the CONTEXT: a fact about
  // the parts becomes a fact about the whole range (and back), because the verifier knows how
  // membership, indexing and multisets distribute over `+`.
  lemma R9_split(s: seq<int>, lo: int, m: int, hi: int)
    requires 0 <= lo <= m < hi <= |s|
    requires AllPos(s[lo..m]) && s[m] > 0 && AllPos(s[m + 1..hi])
    ensures AllPos(s[lo..hi])
  {
    assert s[lo..hi] == s[lo..m] + [s[m]] + s[m + 1..hi];   // ◀ R9
  }

  // R10 · `assert a[1..a.Length] == a[1..];` and the same inside old(...) change the CONTEXT. A
  // callee's ensures speak of a[lo..hi] with hi = a.Length; your goal may say a[1..] (or a[..]).
  // These are different terms until an assert equates them, once in the current heap and once in
  // the heap at the start of the method.
  method R10_suffix(a: array<int>)
    requires 1 <= a.Length
    modifies a
    ensures multiset(a[1..]) == multiset(old(a[1..]))
  {
    R3_reverse(a, 1, a.Length);
    assert a[1..a.Length] == a[1..];             // ◀ R10
    assert old(a[1..a.Length]) == old(a[1..]);   // ◀ R10
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: one pass that carries the largest element of a[lo..hi) to a[hi - 1].
  //   the role invariant: everything scanned so far is <= the current cell a[j];
  //   the range method's promises (multiset, frame) as invariants (R3);
  //   in the body: a two-cell swap (R1; the verifier keeps the range multiset by itself).
  method W1_max_to_end(a: array<int>, lo: int, hi: int)
    requires 0 <= lo < hi <= a.Length
    modifies a
    ensures forall k :: lo <= k < hi ==> a[k] <= a[hi - 1]
    ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
    ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])
  {
    for j := lo to hi - 1
      invariant forall k :: lo <= k <= j ==> a[k] <= a[j]                              // ◀ W1
      invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))                      // ◀ W1
      invariant forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])  // ◀ W1
    {
      if a[j] > a[j + 1] { a[j], a[j + 1] := a[j + 1], a[j]; }
    }
  }

  // W2 · R6 + R2: recursion on index ranges. Set a[lo..hi) to zero by zeroing the middle cell and
  // recursing on both sides. The second call must not undo the first: only its frame says so.
  method W2_zero(a: array<int>, lo: int, hi: int)
    requires 0 <= lo <= hi <= a.Length
    modifies a
    ensures forall k :: lo <= k < hi ==> a[k] == 0
    ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])   // ◀ W2
    decreases hi - lo                                                               // ◀ W2
  {
    if hi - lo == 0 { return; }
    var m := (lo + hi) / 2;
    a[m] := 0;
    W2_zero(a, lo, m);
    W2_zero(a, m + 1, hi);
  }

  // W3 · R7 + R8 + R4: two range calls in a row keep "all positive" on the first range.
  //   snapshot the first range after the first call (R7);
  //   after the second call, that range equals its snapshot (R8: the second call's frame);
  //   then each element of the final range is in the original one (R4, once per element).
  method W3_two_calls(a: array<int>)
    requires a.Length >= 6 && AllPos(a[0..3])
    modifies a
    ensures AllPos(a[0..3])
  {
    R3_reverse(a, 0, 3);
    ghost var s1 := a[0..3];
    R3_reverse(a, 3, 6);
    assert a[0..3] == s1;                       // ◀ W3
    forall x | x in a[0..3] ensures x > 0 {
      R4_member(old(a[0..3]), a[0..3], x);      // ◀ W3
    }
  }
}
