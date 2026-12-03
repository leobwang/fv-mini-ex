/* Guide for E037 (Blit).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E037_blit/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E037` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no copying between arrays).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
`modifies`, `old(a[i])`).
*/
module E037Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry works on one or two `array<int>`. Two arrays that agree on a range (R1), a
  // prefix set to 0 (R2), one write to b (R3), and a range filled with one value (W1).

  // ==== Part R ===============================================================================

  // R1 · a slice `a[lo..hi]` of an array is a SEQUENCE: the elements a[lo], …, a[hi - 1] as they
  // are now (it reads the heap). `a[..k]` is a[0..k], `a[k..]` is a[k..a.Length], `a[..]` is the
  // whole array. Index j of a slice is element lo + j of the array. An equation between slices as
  // a GOAL is proved element by element (equal lengths, equal elements at every index), so it
  // needs the pointwise facts: here the `requires`. Notation in the probes: `|s|` is the length
  // of sequence s, and `s + t` is the sequence s followed by t (concatenation).
  lemma R1_slice(a: array<int>, b: array<int>, lo: nat, hi: nat)
    requires lo <= hi <= a.Length && hi <= b.Length
    requires forall k :: lo <= k < hi ==> a[k] == b[k]   // ◀ R1
    ensures a[lo..hi] == b[lo..hi]
  {
    // ? assert |a[lo..hi]| == hi - lo;
    // ? assert forall j :: 0 <= j < hi - lo ==> a[lo..hi][j] == a[lo + j];
    // ? assert a[..] == a[..lo] + a[lo..];
  }

  // R2 · `old(a[lo..hi])` is the slice as it was when the method started: `old` reads the whole
  // expression inside it in the heap at method entry. A slice equation `a[m..] == old(a[m..])` in
  // an `ensures` changes the GOAL LIST like any other: the loop must carry the pointwise frame
  // invariant `forall k :: m <= k < a.Length ==> a[k] == old(a[k])`, and from it the verifier
  // proves the slice equation element by element (R1).
  method R2_old_slice(a: array<int>, m: nat)
    requires m <= a.Length
    modifies a
    ensures forall k :: 0 <= k < m ==> a[k] == 0
    ensures a[m..] == old(a[m..])
  {
    // ? assert a[..] == old(a[..]);
    for i := 0 to m
      invariant forall k :: 0 <= k < i ==> a[k] == 0
      invariant forall k :: m <= k < a.Length ==> a[k] == old(a[k])   // ◀ R2
    {
      // ? assert a[m..] == old(a[m..]);
      a[i] := 0;
    }
  }

  // R3 · aliasing: `requires a != b` changes the CONTEXT. Two array parameters may be the SAME
  // array. Writing b leaves a unchanged only when the verifier knows they are different arrays,
  // and for parameters only a `requires` can say so.
  method R3_alias(a: array<int>, b: array<int>)
    requires b.Length > 0
    requires a != b             // ◀ R3
    modifies b
    ensures a[..] == old(a[..])
  {
    b[0] := 1;
    // ? assert b[..] == old(b[..]);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: fill a[lo..hi] with v and leave the rest of a unchanged. The loop runs over the
  // range itself, so the array splits into three zones, one invariant each:
  //   before the range: unchanged (R2);
  //   the part of the range already filled: v;
  //   from i on: unchanged (R2).
  // The two slice postconditions then follow element by element (R1).
  method W1_fill_range(a: array<int>, lo: nat, hi: nat, v: int)
    requires lo <= hi <= a.Length
    modifies a
    ensures a[..lo] == old(a[..lo])
    ensures forall k :: lo <= k < hi ==> a[k] == v
    ensures a[hi..] == old(a[hi..])
  {
    for i := lo to hi
      invariant forall k :: 0 <= k < lo ==> a[k] == old(a[k])          // ◀ W1
      invariant forall k :: lo <= k < i ==> a[k] == v                  // ◀ W1
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])    // ◀ W1
    {
      a[i] := v;
    }
  }
}
